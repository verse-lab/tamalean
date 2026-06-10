import TamaleanMinimal.Rule
import TamaleanMinimal.Term

/-!
# Backward Solver Generic Framework

Protocol-independent backward search infrastructure. Defines the core types
(BackwardSearchState, FactSourceEnumeration, StepResult), the search step
(factResolutionStep, performStep), and the replay/proof system
(ProofReplay, validateReplay, replayToProof).

Protocol-specific FSE instances and examples are in BackwardSolver.lean.
-/

-- ============================================================================
-- Type-Safe Meta Variable IDs
-- ============================================================================

/-- Opaque ID for index meta variables. Distinct from Nat (concrete indices)
    and from TermMetaId to prevent mix-ups. -/
structure IndexMetaId where
  val : Nat
  deriving DecidableEq, Repr, BEq, Hashable, Ord

instance : LT IndexMetaId := ⟨fun a b => a.val < b.val⟩
instance : DecidableRel (α := IndexMetaId) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val))

/-- Opaque ID for term meta variables. Distinct from IndexMetaId
    and from Term to prevent mix-ups. -/
structure TermMetaId where
  val : Nat
  deriving DecidableEq, Repr, BEq, Hashable, Ord

instance : LT TermMetaId := ⟨fun a b => a.val < b.val⟩
instance : DecidableRel (α := TermMetaId) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val))

-- ============================================================================
-- Index Variables and Constraints
-- ============================================================================

/-- Index variable: either a concrete trace step index, a meta variable
    to be determined by constraint solving, or a named Skolem constant. -/
inductive IndexVar where
  | concrete : Nat → IndexVar
  | metaIdx : IndexMetaId → IndexVar
  | skolem : String → Nat → IndexVar
  deriving DecidableEq, Repr, BEq, Hashable

/-- Ordering constraint: smaller < larger -/
structure IndexConstraint where
  smaller : IndexVar
  larger : IndexVar
  deriving DecidableEq, Repr

/-- Assignment of index meta variables to concrete indices -/
abbrev IndexValuation := IndexMetaId → Nat

def IndexVar.eval : IndexVar → IndexValuation → Nat
  | .concrete n, _ => n
  | .metaIdx id, v => v id
  | .skolem _ n, _ => n

def IndexVar.describe : IndexVar → String
  | .concrete n => toString n
  | .metaIdx id => s!"?i{id.val}"
  | .skolem name _ => name

def IndexConstraint.describe (ic : IndexConstraint) : String :=
  s!"{IndexVar.describe ic.smaller} < {IndexVar.describe ic.larger}"

/-- All meta variable indices in this IndexVar are strictly less than bound.
    Used to express that nextIndexMeta is fresh w.r.t. existing index variables. -/
def IndexVar.metaLt : IndexVar → IndexMetaId → Prop
  | .concrete _, _ => True
  | .metaIdx id, bound => id < bound
  | .skolem _ _, _ => True

/-- metaLt is monotone: if iv.metaLt n then iv.metaLt (n+1) -/
lemma IndexVar.metaLt_succ {iv : IndexVar} {n : IndexMetaId}
    (h : iv.metaLt n) : iv.metaLt ⟨n.val + 1⟩ := by
  cases iv with
  | concrete _ => trivial
  | metaIdx id => exact Nat.lt_succ_of_lt h
  | skolem _ _ => trivial

/-- If iv.metaLt bound, then evaluations agree when valuations agree below bound -/
lemma IndexVar.eval_eq_of_metaLt {iv : IndexVar} {bound : IndexMetaId}
    (hlt : iv.metaLt bound) (v₁ v₂ : IndexValuation)
    (heq : ∀ x : IndexMetaId, x < bound → v₁ x = v₂ x) :
    iv.eval v₁ = iv.eval v₂ := by
  cases iv with
  | concrete n => rfl
  | metaIdx id => exact heq id hlt
  | skolem name n => rfl

-- ============================================================================
-- Term Variables
-- ============================================================================

/-- Term variable: either a concrete term, a meta variable to be determined,
    or a named Skolem constant (concrete term with a human-readable display name). -/
inductive TermVar where
  | concrete : Term → TermVar
  | metaVar : TermMetaId → TermVar
  | skolem : String → Term → TermVar
  deriving DecidableEq, Repr, BEq, Hashable

/-- Assignment of term meta variables to concrete terms -/
abbrev TermValuation := TermMetaId → Term

def TermVar.eval : TermVar → TermValuation → Term
  | .concrete t, _ => t
  | .metaVar id, tv => tv id
  | .skolem _ t, _ => t

def TermVar.describe : TermVar → String
  | .concrete t => toString t
  | .metaVar id => s!"?t{id.val}"
  | .skolem name _ => name

/-- Name-based equality for TermVar: for skolem variables, compares only the name,
    not the carried Term witness. Soundness requires SkolemConsistent to bridge
    nameEq to propositional equality. -/
def TermVar.nameEq : TermVar → TermVar → Bool
  | .concrete t1, .concrete t2 => t1 == t2
  | .metaVar id1, .metaVar id2 => id1 == id2
  | .skolem s1 _, .skolem s2 _ => s1 == s2
  | _, _ => false

def TermVar.metaLt : TermVar → TermMetaId → Prop
  | .concrete _, _ => True
  | .metaVar id, bound => id < bound
  | .skolem _ _, _ => True

def TermVar.isConcrete : TermVar → Prop
  | .concrete _ => True
  | _ => False

lemma TermVar.isConcrete_exists {tv : TermVar} (h : tv.isConcrete) :
    ∃ t, tv = .concrete t := by
  cases tv with
  | concrete t => exact ⟨t, rfl⟩
  | metaVar _ => simp [TermVar.isConcrete] at h
  | skolem _ _ => simp [TermVar.isConcrete] at h

lemma TermVar.metaLt_mono {tv : TermVar} {b1 b2 : TermMetaId}
    (h : tv.metaLt b1) (hle : b1.val ≤ b2.val) : tv.metaLt b2 := by
  cases tv with
  | concrete _ => trivial
  | metaVar id => exact Nat.lt_of_lt_of_le h hle
  | skolem _ _ => trivial

lemma TermVar.eval_eq_of_metaLt {tv : TermVar} {bound : TermMetaId}
    (hlt : tv.metaLt bound) (val₁ val₂ : TermValuation)
    (heq : ∀ x : TermMetaId, x < bound → val₁ x = val₂ x) :
    tv.eval val₁ = tv.eval val₂ := by
  cases tv with
  | concrete t => rfl
  | metaVar id => exact heq id hlt
  | skolem name t => rfl

-- ============================================================================
-- Term Patterns and Fact Patterns
-- ============================================================================

/-- Structured term patterns for facts/premises. -/
inductive TermPattern where
  | var : TermVar → TermPattern
  | concrete : Term → TermPattern
  | hash : TermPattern → TermPattern
  | senc : TermPattern → TermPattern → TermPattern
  | pair : TermPattern → TermPattern → TermPattern
  deriving Repr

instance : Coe TermVar TermPattern where
  coe
  | .concrete t => .concrete t
  | tv => .var tv

instance : Coe Term TermPattern where
  coe := .concrete

def TermPattern.metaVar (id : TermMetaId) : TermPattern := .var (.metaVar id)

def TermPattern.skolem (name : String) (t : Term) : TermPattern := .var (.skolem name t)

def TermPattern.eval : TermPattern → TermValuation → Term
  | .var tv, val => tv.eval val
  | .concrete t, _ => t
  | .hash t, val => .Hash (t.eval val)
  | .senc m k, val => .SEnc (m.eval val) (k.eval val)
  | .pair a b, val => .Pair (a.eval val) (b.eval val)

def TermPattern.describe : TermPattern → String
  | .var tv => tv.describe
  | .concrete t => toString t
  | .hash t => s!"h({t.describe})"
  | .senc m k => s!"senc({m.describe}, {k.describe})"
  | .pair a b => s!"<{a.describe}, {b.describe}>"

def TermPattern.termVars : TermPattern → List TermVar
  | .var tv => [tv]
  | .concrete _ => []
  | .hash t => t.termVars
  | .senc m k => m.termVars ++ k.termVars
  | .pair a b => a.termVars ++ b.termVars

@[simp] lemma TermPattern.eval_metaVar (id : TermMetaId) (val : TermValuation) :
    (TermPattern.metaVar id).eval val = val id := by
  rfl

@[simp] lemma TermPattern.eval_skolem (name : String) (t : Term) (val : TermValuation) :
    (TermPattern.skolem name t).eval val = t := by
  rfl

@[simp] lemma TermPattern.termVars_metaVar (id : TermMetaId) :
    (TermPattern.metaVar id).termVars = [TermVar.metaVar id] := by
  rfl

@[simp] lemma TermPattern.termVars_skolem (name : String) (t : Term) :
    (TermPattern.skolem name t).termVars = [TermVar.skolem name t] := by
  rfl

@[simp] lemma TermPattern.termVars_coe (tv : TermVar) :
    (tv : TermPattern).termVars =
      match tv with
      | .concrete _ => []
      | _ => [tv] := by
  cases tv <;> rfl

def TermPattern.metaLt : TermPattern → TermMetaId → Prop
  | .var tv, bound => tv.metaLt bound
  | .concrete _, _ => True
  | .hash t, bound => t.metaLt bound
  | .senc m k, bound => m.metaLt bound ∧ k.metaLt bound
  | .pair a b, bound => a.metaLt bound ∧ b.metaLt bound

@[simp] lemma TermPattern.metaLt_coe (tv : TermVar) (bound : TermMetaId) :
    (tv : TermPattern).metaLt bound = tv.metaLt bound := by
  cases tv <;> rfl

lemma TermPattern.metaLt_mono {tp : TermPattern} {b1 b2 : TermMetaId}
    (h : tp.metaLt b1) (hle : b1.val ≤ b2.val) : tp.metaLt b2 := by
  induction tp with
  | var tv => exact TermVar.metaLt_mono h hle
  | concrete _ => trivial
  | hash _ ih => exact ih h
  | senc _ _ ihm ihk => exact ⟨ihm h.1, ihk h.2⟩
  | pair _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩

/-- The smallest meta ID not used by this TermVar (exclusive upper bound). -/
def TermVar.nextFreeMeta : TermVar → Nat
  | .metaVar ⟨k⟩ => k + 1
  | .concrete _ => 0
  | .skolem _ _ => 0

/-- The smallest meta ID not used by this TermPattern (exclusive upper bound). -/
def TermPattern.nextFreeMeta : TermPattern → Nat
  | .var tv => tv.nextFreeMeta
  | .concrete _ => 0
  | .hash t => t.nextFreeMeta
  | .senc m k => max m.nextFreeMeta k.nextFreeMeta
  | .pair a b => max a.nextFreeMeta b.nextFreeMeta

lemma TermVar.metaLt_nextFreeMeta (tv : TermVar) : tv.metaLt ⟨tv.nextFreeMeta⟩ := by
  cases tv with
  | metaVar id => exact Nat.lt_succ_of_le (Nat.le_refl _)
  | concrete _ => trivial
  | skolem _ _ => trivial

lemma TermPattern.metaLt_nextFreeMeta (tp : TermPattern) : tp.metaLt ⟨tp.nextFreeMeta⟩ := by
  induction tp with
  | var tv => exact TermVar.metaLt_nextFreeMeta tv
  | concrete _ => trivial
  | hash _ ih => exact ih
  | senc _ _ ihm ihk =>
    exact ⟨TermPattern.metaLt_mono ihm (Nat.le_max_left _ _),
           TermPattern.metaLt_mono ihk (Nat.le_max_right _ _)⟩
  | pair _ _ iha ihb =>
    exact ⟨TermPattern.metaLt_mono iha (Nat.le_max_left _ _),
           TermPattern.metaLt_mono ihb (Nat.le_max_right _ _)⟩

lemma TermPattern.eval_eq_of_metaLt {tp : TermPattern} {bound : TermMetaId}
    (hlt : tp.metaLt bound) (tv₁ tv₂ : TermValuation)
    (heq : ∀ x : TermMetaId, x < bound → tv₁ x = tv₂ x) :
    tp.eval tv₁ = tp.eval tv₂ := by
  induction tp generalizing bound tv₁ tv₂ with
  | var tv =>
    exact TermVar.eval_eq_of_metaLt hlt tv₁ tv₂ heq
  | concrete t =>
    rfl
  | hash t ih =>
    simpa [TermPattern.eval] using congrArg Term.Hash (ih hlt tv₁ tv₂ heq)
  | senc m k ihm ihk =>
    calc
      Term.SEnc (m.eval tv₁) (k.eval tv₁)
          = Term.SEnc (m.eval tv₂) (k.eval tv₁) := by
              simpa using congrArg (fun x => Term.SEnc x (k.eval tv₁)) (ihm hlt.1 tv₁ tv₂ heq)
      _ = Term.SEnc (m.eval tv₂) (k.eval tv₂) := by
              simpa using congrArg (fun x => Term.SEnc (m.eval tv₂) x) (ihk hlt.2 tv₁ tv₂ heq)
  | pair a b iha ihb =>
    calc
      Term.Pair (a.eval tv₁) (b.eval tv₁)
          = Term.Pair (a.eval tv₂) (b.eval tv₁) := by
              simpa using congrArg (fun x => Term.Pair x (b.eval tv₁)) (iha hlt.1 tv₁ tv₂ heq)
      _ = Term.Pair (a.eval tv₂) (b.eval tv₂) := by
              simpa using congrArg (fun x => Term.Pair (a.eval tv₂) x) (ihb hlt.2 tv₁ tv₂ heq)

@[simp] lemma TermPattern.eval_coe (tv : TermVar) (val : TermValuation) :
    (tv : TermPattern).eval val = tv.eval val := by
  cases tv <;> rfl

def TermPattern.toTermVar? : TermPattern → Option TermVar
  | .var tv => some tv
  | .concrete t => some (.concrete t)
  | .hash _ | .senc _ _ | .pair _ _ => none

lemma TermPattern.metaLt_implies_termVars {tp : TermPattern} {bound : TermMetaId}
    (h : tp.metaLt bound) : ∀ tv ∈ tp.termVars, tv.metaLt bound := by
  induction tp with
  | var tv =>
    intro tv' hmem
    simp [TermPattern.termVars] at hmem
    subst hmem
    simpa [TermPattern.metaLt] using h
  | concrete t =>
    intro tv hmem
    simp [TermPattern.termVars] at hmem
  | hash t ih =>
    intro tv hmem
    exact ih (by simpa [TermPattern.metaLt] using h) tv (by simpa [TermPattern.termVars] using hmem)
  | senc m k ihm ihk =>
    intro tv hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact ihm h.1 tv hmem
    · exact ihk h.2 tv hmem
  | pair a b iha ihb =>
    intro tv hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact iha h.1 tv hmem
    · exact ihb h.2 tv hmem

lemma TermPattern.metaLt_of_termVars {tp : TermPattern} {bound : TermMetaId}
    (h : ∀ tv ∈ tp.termVars, tv.metaLt bound) : tp.metaLt bound := by
  induction tp with
  | var tv =>
    exact h tv (by simp [TermPattern.termVars])
  | concrete t =>
    simp [TermPattern.metaLt]
  | hash t ih =>
    exact ih (by
      intro tv htv
      exact h tv (by simpa [TermPattern.termVars] using htv))
  | senc m k ihm ihk =>
    constructor
    · exact ihm (by
        intro tv htv
        exact h tv (by simp [TermPattern.termVars, htv]))
    · exact ihk (by
        intro tv htv
        exact h tv (by simp [TermPattern.termVars, htv]))
  | pair a b iha ihb =>
    constructor
    · exact iha (by
        intro tv htv
        exact h tv (by simp [TermPattern.termVars, htv]))
    · exact ihb (by
        intro tv htv
        exact h tv (by simp [TermPattern.termVars, htv]))

/-- A fact pattern mirrors TamarinFact but uses TermPattern arguments. -/
inductive FactPattern where
  | In : TermPattern → FactPattern
  | Out : TermPattern → FactPattern
  | Fr : TermPattern → FactPattern
  | Psk : TermPattern → TermPattern → TermPattern → FactPattern
  | KD : TermPattern → FactPattern
  | KU : TermPattern → FactPattern
  | Setup_I : TermPattern → TermPattern → TermPattern → TermPattern → FactPattern
  | Setup_R : TermPattern → TermPattern → TermPattern → TermPattern → FactPattern
  | St_I_1 : TermPattern → TermPattern → TermPattern → TermPattern → TermPattern → FactPattern
  | St_R_1 : TermPattern → TermPattern → TermPattern → TermPattern → TermPattern → FactPattern
  | St_I_2 : TermPattern → TermPattern → TermPattern → TermPattern → TermPattern → FactPattern
  | St_R_2 : TermPattern → TermPattern → TermPattern → TermPattern → TermPattern → FactPattern
  deriving Repr

def FactPattern.eval (fp : FactPattern) (tv : TermValuation) : TamarinFact :=
  match fp with
  | .In t => .In (t.eval tv)
  | .Out t => .Out (t.eval tv)
  | .Fr t => .Fr (t.eval tv)
  | .Psk a b c => .Psk (a.eval tv) (b.eval tv) (c.eval tv)
  | .KD t => .KD (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .Setup_I a b c d => .Setup_I (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv)
  | .Setup_R a b c d => .Setup_R (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv)
  | .St_I_1 a b c d e => .St_I_1 (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv) (e.eval tv)
  | .St_R_1 a b c d e => .St_R_1 (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv) (e.eval tv)
  | .St_I_2 a b c d e => .St_I_2 (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv) (e.eval tv)
  | .St_R_2 a b c d e => .St_R_2 (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv) (e.eval tv)

def FactPattern.describe (fp : FactPattern) : String :=
  match fp with
  | .In t => s!"In({t.describe})"
  | .Out t => s!"Out({t.describe})"
  | .Fr t => s!"Fr({t.describe})"
  | .Psk a b c => s!"Psk({a.describe}, {b.describe}, {c.describe})"
  | .KD t => s!"KD({t.describe})"
  | .KU t => s!"KU({t.describe})"
  | .Setup_I a b c d => s!"Setup_I({a.describe}, {b.describe}, {c.describe}, {d.describe})"
  | .Setup_R a b c d => s!"Setup_R({a.describe}, {b.describe}, {c.describe}, {d.describe})"
  | .St_I_1 a b c d e => s!"St_I_1({a.describe}, {b.describe}, {c.describe}, {d.describe}, {e.describe})"
  | .St_R_1 a b c d e => s!"St_R_1({a.describe}, {b.describe}, {c.describe}, {d.describe}, {e.describe})"
  | .St_I_2 a b c d e => s!"St_I_2({a.describe}, {b.describe}, {c.describe}, {d.describe}, {e.describe})"
  | .St_R_2 a b c d e => s!"St_R_2({a.describe}, {b.describe}, {c.describe}, {d.describe}, {e.describe})"

/-- Wrap a concrete TamarinFact as a FactPattern with all-concrete TermVars -/
def FactPattern.ofFact : TamarinFact → FactPattern
  | .In t => .In t
  | .Out t => .Out t
  | .Fr t => .Fr t
  | .Psk a b c => .Psk a b c
  | .KD t => .KD t
  | .KU t => .KU t
  | .Setup_I a b c d => .Setup_I a b c d
  | .Setup_R a b c d => .Setup_R a b c d
  | .St_I_1 a b c d e => .St_I_1 a b c d e
  | .St_R_1 a b c d e => .St_R_1 a b c d e
  | .St_I_2 a b c d e => .St_I_2 a b c d e
  | .St_R_2 a b c d e => .St_R_2 a b c d e

@[simp] lemma FactPattern.eval_ofFact (f : TamarinFact) (tv : TermValuation) :
    (FactPattern.ofFact f).eval tv = f := by
  cases f <;> rfl

/-- All term meta IDs in this pattern are below the bound -/
def FactPattern.metaLt (fp : FactPattern) (bound : TermMetaId) : Prop :=
  match fp with
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.metaLt bound
  | .Psk a b c => a.metaLt bound ∧ b.metaLt bound ∧ c.metaLt bound
  | .Setup_I a b c d | .Setup_R a b c d =>
    a.metaLt bound ∧ b.metaLt bound ∧ c.metaLt bound ∧ d.metaLt bound
  | .St_I_1 a b c d e | .St_R_1 a b c d e | .St_I_2 a b c d e | .St_R_2 a b c d e =>
    a.metaLt bound ∧ b.metaLt bound ∧ c.metaLt bound ∧ d.metaLt bound ∧ e.metaLt bound

lemma FactPattern.metaLt_mono {fp : FactPattern} {b1 b2 : TermMetaId}
    (h : fp.metaLt b1) (hle : b1.val ≤ b2.val) : fp.metaLt b2 := by
  cases fp <;> simp only [FactPattern.metaLt] at h ⊢ <;>
    (first | exact TermPattern.metaLt_mono h hle
           | exact ⟨TermPattern.metaLt_mono h.1 hle, TermPattern.metaLt_mono h.2.1 hle,
                     TermPattern.metaLt_mono h.2.2 hle⟩
           | exact ⟨TermPattern.metaLt_mono h.1 hle, TermPattern.metaLt_mono h.2.1 hle,
                     TermPattern.metaLt_mono h.2.2.1 hle, TermPattern.metaLt_mono h.2.2.2 hle⟩
           | exact ⟨TermPattern.metaLt_mono h.1 hle, TermPattern.metaLt_mono h.2.1 hle,
                     TermPattern.metaLt_mono h.2.2.1 hle, TermPattern.metaLt_mono h.2.2.2.1 hle,
                     TermPattern.metaLt_mono h.2.2.2.2 hle⟩)

/-- Extract all TermVars from a FactPattern -/
def FactPattern.termVars : FactPattern → List TermVar
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.termVars
  | .Psk a b c => a.termVars ++ b.termVars ++ c.termVars
  | .Setup_I a b c d | .Setup_R a b c d => a.termVars ++ b.termVars ++ c.termVars ++ d.termVars
  | .St_I_1 a b c d e | .St_R_1 a b c d e
  | .St_I_2 a b c d e | .St_R_2 a b c d e =>
    a.termVars ++ b.termVars ++ c.termVars ++ d.termVars ++ e.termVars

/-- fp.metaLt bound implies all termVars satisfy metaLt bound -/
lemma FactPattern.metaLt_implies_termVars {fp : FactPattern} {bound : TermMetaId}
    (h : fp.metaLt bound) : ∀ tv ∈ fp.termVars, tv.metaLt bound := by
  cases fp with
  | In t | Out t | Fr t | KD t | KU t =>
    intro tv htv
    exact TermPattern.metaLt_implies_termVars h tv (by simpa [FactPattern.termVars] using htv)
  | Psk a b c =>
    intro tv htv
    rcases h with ⟨ha, hb, hc⟩
    simp [FactPattern.termVars] at htv
    rcases htv with htv | htv | htv
    · exact TermPattern.metaLt_implies_termVars ha tv htv
    · exact TermPattern.metaLt_implies_termVars hb tv htv
    · exact TermPattern.metaLt_implies_termVars hc tv htv
  | Setup_I a b c d | Setup_R a b c d =>
    intro tv htv
    rcases h with ⟨ha, hb, hc, hd⟩
    simp [FactPattern.termVars] at htv
    rcases htv with htv | htv | htv | htv
    · exact TermPattern.metaLt_implies_termVars ha tv htv
    · exact TermPattern.metaLt_implies_termVars hb tv htv
    · exact TermPattern.metaLt_implies_termVars hc tv htv
    · exact TermPattern.metaLt_implies_termVars hd tv htv
  | St_I_1 a b c d e | St_R_1 a b c d e | St_I_2 a b c d e | St_R_2 a b c d e =>
    intro tv htv
    rcases h with ⟨ha, hb, hc, hd, he⟩
    simp [FactPattern.termVars] at htv
    rcases htv with htv | htv | htv | htv | htv
    · exact TermPattern.metaLt_implies_termVars ha tv htv
    · exact TermPattern.metaLt_implies_termVars hb tv htv
    · exact TermPattern.metaLt_implies_termVars hc tv htv
    · exact TermPattern.metaLt_implies_termVars hd tv htv
    · exact TermPattern.metaLt_implies_termVars he tv htv

/-- All termVars satisfying metaLt bound implies fp.metaLt bound -/
lemma FactPattern.metaLt_of_termVars {fp : FactPattern} {bound : TermMetaId}
    (h : ∀ tv ∈ fp.termVars, tv.metaLt bound) : fp.metaLt bound := by
  cases fp with
  | In t | Out t | Fr t | KD t | KU t =>
    exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simpa [FactPattern.termVars] using htv))
  | Psk a b c =>
    refine ⟨?_, ?_, ?_⟩
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
  | Setup_I a b c d | Setup_R a b c d =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
  | St_I_1 a b c d e | St_R_1 a b c d e | St_I_2 a b c d e | St_R_2 a b c d e =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))
    · exact TermPattern.metaLt_of_termVars (fun tv htv => h tv (by simp [FactPattern.termVars, htv]))

lemma FactPattern.eval_eq_of_metaLt {fp : FactPattern} {bound : TermMetaId}
    (hlt : fp.metaLt bound) (tv₁ tv₂ : TermValuation)
    (heq : ∀ x : TermMetaId, x < bound → tv₁ x = tv₂ x) :
    fp.eval tv₁ = fp.eval tv₂ := by
  cases fp <;> simp [FactPattern.eval, FactPattern.metaLt] at hlt ⊢ <;>
    (try exact TermPattern.eval_eq_of_metaLt hlt tv₁ tv₂ heq) <;>
    (try (obtain ⟨h1, h2, h3⟩ := hlt
          exact ⟨TermPattern.eval_eq_of_metaLt h1 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h2 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h3 tv₁ tv₂ heq⟩)) <;>
    (try (obtain ⟨h1, h2, h3, h4⟩ := hlt
          exact ⟨TermPattern.eval_eq_of_metaLt h1 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h2 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h3 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h4 tv₁ tv₂ heq⟩)) <;>
    (try (obtain ⟨h1, h2, h3, h4, h5⟩ := hlt
          exact ⟨TermPattern.eval_eq_of_metaLt h1 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h2 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h3 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h4 tv₁ tv₂ heq,
                 TermPattern.eval_eq_of_metaLt h5 tv₁ tv₂ heq⟩))

/-- An action fact pattern mirrors ActionFact but uses TermVar instead of Term,
    allowing term meta variables in action fact arguments. -/
inductive ActionFactPattern where
  | Fresh : TermVar → ActionFactPattern
  | Register : TermVar → TermVar → TermVar → ActionFactPattern
  | Reveal : TermVar → ActionFactPattern
  | K : TermVar → ActionFactPattern
  | KU : TermVar → ActionFactPattern
  | Running : TermVar → TermVar → TermVar → ActionFactPattern
  | Commit : TermVar → TermVar → TermVar → ActionFactPattern
  | Secret : TermVar → TermVar → TermVar → ActionFactPattern
  | Honest : TermVar → ActionFactPattern
  | Finish : ActionFactPattern
  deriving Repr, BEq

def ActionFactPattern.eval (afp : ActionFactPattern) (tv : TermValuation) : ActionFact :=
  match afp with
  | .Fresh t => .Fresh (t.eval tv)
  | .Register a b c => .Register (a.eval tv) (b.eval tv) (c.eval tv)
  | .Reveal t => .Reveal (t.eval tv)
  | .K t => .K (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .Running a b c => .Running (a.eval tv) (b.eval tv) (c.eval tv)
  | .Commit a b c => .Commit (a.eval tv) (b.eval tv) (c.eval tv)
  | .Secret a b c => .Secret (a.eval tv) (b.eval tv) (c.eval tv)
  | .Honest t => .Honest (t.eval tv)
  | .Finish => .Finish

def ActionFactPattern.describe (afp : ActionFactPattern) : String :=
  match afp with
  | .Fresh t => s!"Fresh({t.describe})"
  | .Register a b c => s!"Register({a.describe}, {b.describe}, {c.describe})"
  | .Reveal t => s!"Reveal({t.describe})"
  | .K t => s!"K({t.describe})"
  | .KU t => s!"KU({t.describe})"
  | .Running a b c => s!"Running({a.describe}, {b.describe}, {c.describe})"
  | .Commit a b c => s!"Commit({a.describe}, {b.describe}, {c.describe})"
  | .Secret a b c => s!"Secret({a.describe}, {b.describe}, {c.describe})"
  | .Honest t => s!"Honest({t.describe})"
  | .Finish => "Finish"

/-- Name-based equality for ActionFactPattern: uses TermVar.nameEq to compare
    term variables, ignoring concrete Term values in skolem variables. -/
def ActionFactPattern.nameEq : ActionFactPattern → ActionFactPattern → Bool
  | .Fresh t1, .Fresh t2 => t1.nameEq t2
  | .Register a1 b1 c1, .Register a2 b2 c2 => a1.nameEq a2 && b1.nameEq b2 && c1.nameEq c2
  | .Reveal t1, .Reveal t2 => t1.nameEq t2
  | .K t1, .K t2 => t1.nameEq t2
  | .KU t1, .KU t2 => t1.nameEq t2
  | .Running a1 b1 c1, .Running a2 b2 c2 => a1.nameEq a2 && b1.nameEq b2 && c1.nameEq c2
  | .Commit a1 b1 c1, .Commit a2 b2 c2 => a1.nameEq a2 && b1.nameEq b2 && c1.nameEq c2
  | .Secret a1 b1 c1, .Secret a2 b2 c2 => a1.nameEq a2 && b1.nameEq b2 && c1.nameEq c2
  | .Honest t1, .Honest t2 => t1.nameEq t2
  | .Finish, .Finish => true
  | _, _ => false

/-- Structured action existence constraint: tracks whether an action fact
    is known to exist or known not to exist. Enables runtime contradiction
    detection when both exist and notExist for the same pattern. -/
inductive ActionExistenceConstraint where
  | «exists» : ActionFactPattern → ActionExistenceConstraint
  | notExists : ActionFactPattern → ActionExistenceConstraint
  deriving BEq, Repr

def ActionExistenceConstraint.describe : ActionExistenceConstraint → String
  | .exists afp => s!"∃ k, {afp.describe} @ k"
  | .notExists afp => s!"¬∃ j, {afp.describe} @ j"

/-- Semantic meaning of an action existence constraint on a concrete trace.
    `.exists afp` means the action fact pattern occurs somewhere;
    `.notExists afp` means it never occurs. -/
def ActionExistenceConstraint.semanticMeaning {Proto : Protocol}
    (ac : ActionExistenceConstraint) (dt : DetailedTrace Proto) (tv : TermValuation) : Prop :=
  match ac with
  | .exists afp => ∃ k, @detailedAtIdx Proto dt (afp.eval tv) k
  | .notExists afp => ¬∃ j, @detailedAtIdx Proto dt (afp.eval tv) j

/-- Extract the inner ActionFactPattern from an ActionExistenceConstraint -/
def ActionExistenceConstraint.pattern : ActionExistenceConstraint → ActionFactPattern
  | .exists afp => afp
  | .notExists afp => afp

/-- Extract all TermVars from an ActionFactPattern -/
def ActionFactPattern.termVars : ActionFactPattern → List TermVar
  | .Fresh t | .Reveal t | .K t | .KU t | .Honest t => [t]
  | .Register a b c | .Running a b c | .Commit a b c | .Secret a b c => [a, b, c]
  | .Finish => []

/-- All term meta IDs in this action fact pattern are below the bound -/
def ActionFactPattern.metaLt (afp : ActionFactPattern) (bound : TermMetaId) : Prop :=
  match afp with
  | .Fresh t | .Reveal t | .K t | .KU t | .Honest t => t.metaLt bound
  | .Running a b c | .Commit a b c | .Secret a b c | .Register a b c =>
    a.metaLt bound ∧ b.metaLt bound ∧ c.metaLt bound
  | .Finish => True

lemma ActionFactPattern.eval_eq_of_metaLt {afp : ActionFactPattern} {bound : TermMetaId}
    (hlt : afp.metaLt bound) (tv₁ tv₂ : TermValuation)
    (heq : ∀ x : TermMetaId, x < bound → tv₁ x = tv₂ x) :
    afp.eval tv₁ = afp.eval tv₂ := by
  cases afp <;> simp [ActionFactPattern.eval, ActionFactPattern.metaLt] at hlt ⊢ <;>
    (try exact TermVar.eval_eq_of_metaLt hlt tv₁ tv₂ heq) <;>
    (try (obtain ⟨h1, h2, h3⟩ := hlt
          exact ⟨TermVar.eval_eq_of_metaLt h1 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h2 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h3 tv₁ tv₂ heq⟩))

/-- Extract all TermVars from an ActionExistenceConstraint -/
def ActionExistenceConstraint.termVars : ActionExistenceConstraint → List TermVar
  | .exists afp | .notExists afp => afp.termVars

-- ============================================================================
-- Backward Search Goals
-- ============================================================================

/-- Structured goal type: inspectable at runtime, derives proposition via toProp -/
inductive BackwardSearchGoal {Proto : Protocol} where
  | factGoal : FactPattern → IndexVar → BackwardSearchGoal
  | actionGoal : ActionFactPattern → IndexVar → BackwardSearchGoal
  | custom : String → (DetailedTrace Proto → TermValuation → Prop) → BackwardSearchGoal

/-- Convert structured goal to its underlying proposition.
    factGoal goals depend on both index and term valuations; custom goals ignore index valuation. -/
def BackwardSearchGoal.toProp {Proto : Protocol}
    : @BackwardSearchGoal Proto → DetailedTrace Proto → IndexValuation → TermValuation → Prop
  | .factGoal fp iv => fun dt v tv => factOccursAt dt (fp.eval tv) (iv.eval v)
  | .actionGoal afp iv => fun dt v tv => @detailedAtIdx Proto dt (afp.eval tv) (iv.eval v)
  | .custom _ p => fun dt _ tv => p dt tv

@[simp] lemma BackwardSearchGoal.toProp_factGoal {Proto : Protocol}
    (fp : FactPattern) (iv : IndexVar) (dt : DetailedTrace Proto) (v : IndexValuation) (tv : TermValuation) :
    (@BackwardSearchGoal.factGoal Proto fp iv).toProp dt v tv ↔ factOccursAt dt (fp.eval tv) (iv.eval v) :=
  Iff.rfl

@[simp] lemma BackwardSearchGoal.toProp_actionGoal {Proto : Protocol}
    (afp : ActionFactPattern) (iv : IndexVar) (dt : DetailedTrace Proto) (v : IndexValuation) (tv : TermValuation) :
    (@BackwardSearchGoal.actionGoal Proto afp iv).toProp dt v tv ↔ @detailedAtIdx Proto dt (afp.eval tv) (iv.eval v) :=
  Iff.rfl

/-- Human-readable description of a structured goal -/
def BackwardSearchGoal.describe {Proto : Protocol}
    : @BackwardSearchGoal Proto → String
  | .factGoal fp iv => s!"{fp.describe} at {iv.describe}"
  | .actionGoal afp iv => s!"{afp.describe} at {iv.describe}"
  | .custom desc _ => desc

-- ============================================================================
-- Backward Search State
-- ============================================================================

structure BackwardSearchState {Proto : Protocol} where
  constraints : (dt : DetailedTrace Proto) → TermValuation → Prop
  goals : List (@BackwardSearchGoal Proto)
  indexConstraints : List IndexConstraint
  actionConstraints : List ActionExistenceConstraint
  nextIndexMeta : IndexMetaId
  nextTermMeta : TermMetaId

/-- Check if the action constraints contain a contradiction:
    some action fact pattern appears in both an `exists` and a `notExists` constraint. -/
def BackwardSearchState.hasActionContradiction {Proto : Protocol}
    (s : @BackwardSearchState Proto) : Bool :=
  s.actionConstraints.any fun c1 =>
    s.actionConstraints.any fun c2 =>
      match c1, c2 with
      | .notExists afp1, .exists afp2 => afp1.nameEq afp2
      | _, _ => false

/-- Well-formedness: all meta variable indices in the state are < nextIndexMeta/nextTermMeta,
    and constraints only depend on term metas < nextTermMeta. -/
def BackwardSearchState.wf {Proto : Protocol} (s : @BackwardSearchState Proto) : Prop :=
  (∀ ic ∈ s.indexConstraints,
    ic.smaller.metaLt s.nextIndexMeta ∧ ic.larger.metaLt s.nextIndexMeta) ∧
  (∀ g ∈ s.goals,
    (∀ fp iv, g = @BackwardSearchGoal.factGoal Proto fp iv →
      iv.metaLt s.nextIndexMeta ∧ fp.metaLt s.nextTermMeta) ∧
    (∀ afp iv, g = @BackwardSearchGoal.actionGoal Proto afp iv →
      iv.metaLt s.nextIndexMeta ∧ afp.metaLt s.nextTermMeta) ∧
    (∀ desc p, g = @BackwardSearchGoal.custom Proto desc p →
      ∀ dt tv₁ tv₂, (∀ id : TermMetaId, id < s.nextTermMeta → tv₁ id = tv₂ id) → p dt tv₁ → p dt tv₂)) ∧
  (∀ dt tv tv', (∀ id : TermMetaId, id.val < s.nextTermMeta.val → tv id = tv' id) →
    s.constraints dt tv → s.constraints dt tv')

def BackwardSearchState.proved {Proto : Protocol} (s : @BackwardSearchState Proto) : (DetailedTrace Proto) → Prop :=
  fun dt => DetailedTraces dt → DetailedValid dt →
    ∃ tv : TermValuation, s.constraints dt tv ∧
      ∃ v : IndexValuation,
        (∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v) ∧
        ∀ g ∈ s.goals, g.toProp dt v tv

def BackwardSearchState.contradicts {Proto : Protocol} (s : @BackwardSearchState Proto) : (DetailedTrace Proto) → Prop :=
  fun dt => DetailedTraces dt → DetailedValid dt →
    ∀ tv : TermValuation, s.constraints dt tv →
      ∀ v : IndexValuation,
        (∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v) →
        ∃ g ∈ s.goals, ¬(g.toProp dt v tv)

abbrev BackwardSearchState.mkContradiction {Proto : Protocol}
    (constraints : (dt : DetailedTrace Proto) → Prop) :=
  BackwardSearchState.mk (fun dt _ => constraints dt) [] [] [] ⟨0⟩ ⟨0⟩

lemma BackwardSearchState.mkContradictionProof {Proto : Protocol}
    (constraints : (dt : DetailedTrace Proto) → Prop)
    (hcontra : ∀ dt, DetailedValid dt → constraints dt → False) :
    ∀ dt, (BackwardSearchState.mkContradiction constraints).contradicts dt := by
  intro dt _htraces hvalid _tv hconst _v _hic
  exfalso
  exact hcontra dt hvalid hconst

-- ============================================================================
-- Action Constraint Invariants (for replayToProof)
-- ============================================================================

/-- Skolem consistency: any two skolem TermVars with the same name carry the same Term.
    This ensures nameEq implies propositional equality. -/
def SkolemConsistent (tvs : List TermVar) : Prop :=
  ∀ name t1 t2, TermVar.skolem name t1 ∈ tvs → TermVar.skolem name t2 ∈ tvs → t1 = t2

/-- Skolem consistency for action constraints: all TermVars appearing in
    action constraints are skolem-consistent. -/
def BackwardSearchState.skolemConsistentAC {Proto : Protocol}
    (s : @BackwardSearchState Proto) : Prop :=
  SkolemConsistent (s.actionConstraints.flatMap ActionExistenceConstraint.termVars)

/-- Extract TermVars from a goal (only factGoals have TermVars) -/
def BackwardSearchGoal.termVars {Proto : Protocol} : @BackwardSearchGoal Proto → List TermVar
  | .factGoal fp _ => fp.termVars
  | .actionGoal afp _ => afp.termVars
  | .custom _ _ => []

/-- Broader skolem consistency: all TermVars in action constraints AND goals
    are consistent. This is needed to prove that resolving a goal and adding
    its action facts preserves skolemConsistentAC. -/
def BackwardSearchState.skolemConsistentAll {Proto : Protocol}
    (s : @BackwardSearchState Proto) : Prop :=
  SkolemConsistent (
    s.actionConstraints.flatMap ActionExistenceConstraint.termVars ++
    s.goals.flatMap BackwardSearchGoal.termVars)

/-- Action constraint invariant: each action constraint is semantically implied
    by the opaque constraints. This bridges the structured actionConstraints
    with the opaque constraints field. -/
def ActionConstraintInvariant {Proto : Protocol} (s : @BackwardSearchState Proto) : Prop :=
  ∀ ac ∈ s.actionConstraints, ∀ dt tv,
    DetailedTraces (Proto := Proto) dt → DetailedValid dt → s.constraints dt tv →
    ac.semanticMeaning dt tv

-- ============================================================================
-- Generic Backward Search Framework (Protocol-Independent)
-- ============================================================================

/-- Result of a backward search step: successor states + soundness proof.
    - .successors: computable data — Lean can reduce this to a concrete list
    - .soundness: proof (Prop) — erased at runtime, used only during typechecking -/
structure StepResult {Proto : Protocol} (s : @BackwardSearchState Proto) where
  successors : List (@BackwardSearchState Proto)
  soundness :
    s.wf →
    (∀ succ ∈ successors, ∀ dt, succ.contradicts dt) →
    ∀ dt, s.contradicts dt

-- TODO: make a separate function State.contradictory such that we can use it instead of
-- of ∀ dt, succ.contradicts dt. Internally, this function should use IsValid dt (instead of succ.contradicts)

/-- One source: a rule that can produce a fact.
    Specifies the rule name, any additional constraints learned,
    and the premises of the rule (as FactPatterns).
    The backward search framework handles introducing index meta variables
    and ordering constraints — the source just lists its premises. -/
structure FactSource {Proto : Protocol} where
  name : String
  /-- Additional constraints learned from this source (e.g., ∃ k, Fresh n at k) -/
  newConstraints : (dt : DetailedTrace Proto) → TermValuation → Prop
  /-- Premises of the producing rule — become factGoal subgoals at the rule's step index -/
  premises : List FactPattern
  /-- Number of new term meta variables introduced by this source (e.g., for KD decomposition).
      Meta IDs 0..newTermMetaCount-1 in premises are fresh; they get offset by nextTermMeta at resolution. -/
  newTermMetaCount : Nat := 0
  /-- Action facts emitted by this rule application -/
  actionFacts : List ActionFactPattern
  /-- Soundness: each action fact in actionFacts is semantically implied by newConstraints.
      This bridges structured actionConstraints with opaque constraints. -/
  actionFactsSound : ∀ afp ∈ actionFacts, ∀ dt tv,
    newConstraints dt tv → (ActionExistenceConstraint.exists afp).semanticMeaning dt tv
  /-- Sources with new metas don't have action facts (avoids remapSource mismatch). -/
  actionFactsCompat : newTermMetaCount > 0 → actionFacts = [] -- TODO: does this hold?

/-- Complete enumeration of rules producing a fact matching pattern fp.
    The protocol must provide this for each fact type.
    Completeness: for any occurrence of fp.eval tv at step i, some source explains it
    via a rule application at step j < i, with all premises holding at j under the same tv. -/
structure FactSourceEnumeration {Proto : Protocol} (fp : FactPattern) where
  sources : List (@FactSource Proto)
  complete : ∀ dt (i : Nat) (tv : TermValuation),
    DetailedTraces dt → DetailedValid dt →
    factOccursAt dt (fp.eval tv) i →
    ∃ src ∈ sources, ∃ tv' : TermValuation,
      (∀ id : TermMetaId, ¬(id.val < src.newTermMetaCount) → tv' id = tv id) ∧
      ∃ j, j < i ∧
        src.newConstraints dt tv' ∧
        ∀ p ∈ src.premises, factOccursAt dt (p.eval tv') j
  /-- All TermVars in sources' action facts come from the fact pattern.
      TermVars in premises either come from the fact pattern or are fresh metas
      (IDs < newTermMetaCount). This ensures resolving a goal preserves skolem consistency. -/
  sourceTermVarsFromFP : ∀ src ∈ sources,
    (∀ tv ∈ src.actionFacts.flatMap ActionFactPattern.termVars, tv ∈ fp.termVars) ∧
    (∀ tv ∈ src.premises.flatMap FactPattern.termVars,
      tv ∈ fp.termVars ∨ ∃ id, id.val < src.newTermMetaCount ∧ tv = .metaVar id)
  /-- newConstraints depends only on fp term vars and new metas (< newTermMetaCount).
      If two valuations agree on these, newConstraints is preserved. -/
  newConstraintsInvariance : ∀ src ∈ sources, ∀ dt tv tv',
    (∀ id : TermMetaId, id.val < src.newTermMetaCount → tv id = tv' id) →
    fp.eval tv = fp.eval tv' →
    src.newConstraints dt tv → src.newConstraints dt tv'

/-- Built-in FSE for `In(t)`: produced by built-in `isend` from premise `KU(t)`.
    This is protocol-agnostic, requiring only that protocol-specific rules do not
    produce `In` facts. -/
def builtInInSourceEnumeration {Proto : Protocol}
    (protocol_no_In : ∀ P L Q x, Proto.ProtocolRule P L Q → TamarinFact.In x ∉ Q)
    (t : TermPattern) : @FactSourceEnumeration Proto (.In t) where
  sources := [{ name := BuiltInRule.isendName
                newConstraints := fun _ _ => True
                premises := [.KU t]
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem
                actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem
    simp at hmem
    subst hmem
    exact ⟨by intro tv htv; simp at htv,
           by intro tv htv; left; simpa [FactPattern.termVars] using htv⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem; subst hmem
    intros; trivial
  complete := by
    intro dt i tv htraces hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir =>
      cases bir with
      | @isend x =>
        simp at hq
        refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        subst hp
        have hku : factOccursAt dt (TamarinFact.KU x) idx' :=
          ruleAppliedAt_factOccursAt
            (r := Rule.builtIn (@BuiltInRule.isend x))
            (p := TamarinFact.KU x)
            (hp := by simp) hraa
        simpa [FactPattern.eval, hq] using hku
      | fr _ => simp at hq
      | coerce => simp at hq
      | pub _ => simp at hq
      | gen_fresh => simp at hq
      | irecv => simp at hq
      | iequality => simp at hq
      | ku_pair => simp at hq
      | ku_senc => simp at hq
      | ku_hash => simp at hq
      | kd_fst => simp at hq
      | kd_snd => simp at hq
      | kd_sdec => simp at hq
    | protocol pr =>
      exact False.elim ((protocol_no_In P L Q (t.eval tv) pr) hq)

/-- Built-in FSE for `KD(t)`: KD facts are produced by irecv, kd_fst, kd_snd, kd_sdec.
    New meta variables for decomposition unknowns are placed at ID `t.nextFreeMeta`
    to avoid conflicts with existing metas in the fact pattern. -/
def builtInKDSourceEnumeration {Proto : Protocol}
    (protocol_no_KD : ∀ P L Q t, Proto.ProtocolRule P L Q → TamarinFact.KD t ∉ Q)
    (t : TermPattern) : @FactSourceEnumeration Proto (.KD t) where
  sources :=
    [{ name := BuiltInRule.irecvName
       newConstraints := fun _ _ => True
       premises := [.Out t]
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := BuiltInRule.kdFstName
       newConstraints := fun _ _ => True
       premises := [.KD (.pair t (TermPattern.metaVar ⟨t.nextFreeMeta⟩))]
       newTermMetaCount := t.nextFreeMeta + 1
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := BuiltInRule.kdSndName
       newConstraints := fun _ _ => True
       premises := [.KD (.pair (TermPattern.metaVar ⟨t.nextFreeMeta⟩) t)]
       newTermMetaCount := t.nextFreeMeta + 1
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := BuiltInRule.kdSdecName
       newConstraints := fun _ _ => True
       premises := [.KD (.senc t (TermPattern.metaVar ⟨t.nextFreeMeta⟩)),
                     .KU (TermPattern.metaVar ⟨t.nextFreeMeta⟩)]
       newTermMetaCount := t.nextFreeMeta + 1
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem
    simp at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · -- irecv: premises = [.Out t], no new metas
      exact ⟨by intro tv htv; simp at htv,
             by intro tv htv; left; simpa [FactPattern.termVars] using htv⟩
    all_goals refine ⟨by intro tv htv; simp at htv, ?_⟩
    all_goals intro tv htv
    all_goals simp [FactPattern.termVars, TermPattern.termVars, TermPattern.metaVar] at htv
    all_goals rcases htv with h | h
    all_goals first
      | (left; simpa [FactPattern.termVars] using h)
      | (right; exact ⟨⟨t.nextFreeMeta⟩, Nat.lt_succ_of_le (Nat.le_refl _), h⟩)
  newConstraintsInvariance := by
    intro src hmem; simp at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> intros <;> trivial
  complete := by
    intro dt i tv htraces hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir =>
      cases bir with
      | @irecv x =>
        simp at hq
        refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp; simp at hp; subst hp
        simpa [FactPattern.eval, hq] using
          ruleAppliedAt_factOccursAt (r := Rule.builtIn BuiltInRule.irecv) (by simp) hraa
      | @kd_fst x y =>
        simp at hq
        refine ⟨_, List.Mem.tail _ (List.Mem.head _),
          fun id => if id = ⟨t.nextFreeMeta⟩ then y else tv id,
          fun id hid => by simp only; exact if_neg (fun h => by subst h; dsimp at hid; omega),
          idx', hidx, trivial, ?_⟩
        intro p hp; simp at hp; subst hp
        simp only [FactPattern.eval, TermPattern.eval, TermPattern.metaVar, TermVar.eval, if_pos rfl]
        rw [TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
          (fun x hx => if_neg (fun h => by subst h; exact Nat.lt_irrefl _ hx)), hq]
        exact ruleAppliedAt_factOccursAt (r := Rule.builtIn (@BuiltInRule.kd_fst x y)) (by simp) hraa
      | @kd_snd x y =>
        simp at hq
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
          fun id => if id = ⟨t.nextFreeMeta⟩ then x else tv id,
          fun id hid => by simp only; exact if_neg (fun h => by subst h; dsimp at hid; omega),
          idx', hidx, trivial, ?_⟩
        intro p hp; simp at hp; subst hp
        simp only [FactPattern.eval, TermPattern.eval, TermPattern.metaVar, TermVar.eval, if_pos rfl]
        rw [TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
          (fun x hx => if_neg (fun h => by subst h; exact Nat.lt_irrefl _ hx)), hq]
        exact ruleAppliedAt_factOccursAt (r := Rule.builtIn (@BuiltInRule.kd_snd x y)) (by simp) hraa
      | @kd_sdec m k =>
        simp at hq
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
          fun id => if id = ⟨t.nextFreeMeta⟩ then k else tv id,
          fun id hid => by simp only; exact if_neg (fun h => by subst h; dsimp at hid; omega),
          idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [FactPattern.eval, TermPattern.eval, TermPattern.metaVar, TermVar.eval, if_pos rfl]
          rw [TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
            (fun x hx => if_neg (fun h => by subst h; exact Nat.lt_irrefl _ hx)), hq]
          exact ruleAppliedAt_factOccursAt (r := Rule.builtIn (@BuiltInRule.kd_sdec m k)) (by simp) hraa
        · simp only [FactPattern.eval, TermPattern.eval, TermPattern.metaVar, TermVar.eval, if_pos rfl]
          exact ruleAppliedAt_factOccursAt (r := Rule.builtIn (@BuiltInRule.kd_sdec m k)) (by simp) hraa
      | fr _ => simp at hq
      | coerce => simp at hq
      | pub _ => simp at hq
      | gen_fresh => simp at hq
      | isend => simp at hq
      | iequality => simp at hq
      | ku_pair => simp at hq
      | ku_senc => simp at hq
      | ku_hash => simp at hq
    | protocol pr =>
      exact False.elim ((protocol_no_KD P L Q (t.eval tv) pr) hq)

/-- Built-in FSE for `KU(t)`: KU facts are produced by coerce, ku_pair, ku_senc, ku_hash, pub, gen_fresh.
    For composition rules (ku_pair, ku_senc, ku_hash), new meta variables are introduced
    for sub-terms, with structural constraints relating them to the original term.
    New metas start at `t.nextFreeMeta` to avoid conflicts. -/
def builtInKUSourceEnumeration {Proto : Protocol}
    (protocol_no_KU : ∀ P L Q t, Proto.ProtocolRule P L Q → TamarinFact.KU t ∉ Q)
    (t : TermPattern) : @FactSourceEnumeration Proto (.KU t) where
  sources :=
    [{ name := BuiltInRule.coerceName
       newConstraints := fun _ _ => True
       premises := [.KD t]
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := BuiltInRule.kuPairName
       newConstraints := fun _ tv =>
         t.eval tv = Term.Pair (tv ⟨t.nextFreeMeta⟩) (tv ⟨t.nextFreeMeta + 1⟩)
       premises := [.KU (TermPattern.metaVar ⟨t.nextFreeMeta⟩),
                     .KU (TermPattern.metaVar ⟨t.nextFreeMeta + 1⟩)]
       newTermMetaCount := t.nextFreeMeta + 2
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := BuiltInRule.kuSencName
       newConstraints := fun _ tv =>
         t.eval tv = Term.SEnc (tv ⟨t.nextFreeMeta⟩) (tv ⟨t.nextFreeMeta + 1⟩)
       premises := [.KU (TermPattern.metaVar ⟨t.nextFreeMeta⟩),
                     .KU (TermPattern.metaVar ⟨t.nextFreeMeta + 1⟩)]
       newTermMetaCount := t.nextFreeMeta + 2
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := BuiltInRule.kuHashName
       newConstraints := fun _ tv =>
         t.eval tv = Term.Hash (tv ⟨t.nextFreeMeta⟩)
       premises := [.KU (TermPattern.metaVar ⟨t.nextFreeMeta⟩)]
       newTermMetaCount := t.nextFreeMeta + 1
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := BuiltInRule.pubName
       newConstraints := fun _ tv => IsConst (t.eval tv)
       premises := []
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := BuiltInRule.genFreshName
       newConstraints := fun _ _ => True
       premises := [.Fr t]
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem
    simp at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · -- coerce
      exact ⟨by intro tv htv; simp at htv,
             by intro tv htv; left; simpa [FactPattern.termVars] using htv⟩
    · -- ku_pair
      exact ⟨by intro tv htv; simp at htv, by
        intro tv htv
        simp [FactPattern.termVars, TermPattern.termVars, TermPattern.metaVar] at htv
        rcases htv with rfl | rfl
        · right; exact ⟨⟨t.nextFreeMeta⟩, by dsimp; omega, rfl⟩
        · right; exact ⟨⟨t.nextFreeMeta + 1⟩, by dsimp; omega, rfl⟩⟩
    · -- ku_senc
      exact ⟨by intro tv htv; simp at htv, by
        intro tv htv
        simp [FactPattern.termVars, TermPattern.termVars, TermPattern.metaVar] at htv
        rcases htv with rfl | rfl
        · right; exact ⟨⟨t.nextFreeMeta⟩, by dsimp; omega, rfl⟩
        · right; exact ⟨⟨t.nextFreeMeta + 1⟩, by dsimp; omega, rfl⟩⟩
    · -- ku_hash
      exact ⟨by intro tv htv; simp at htv, by
        intro tv htv
        simp [FactPattern.termVars, TermPattern.termVars, TermPattern.metaVar] at htv
        right; exact ⟨⟨t.nextFreeMeta⟩, by dsimp; omega, htv⟩⟩
    · -- pub
      exact ⟨by intro tv htv; simp at htv,
             by intro tv htv; simp at htv⟩
    · -- gen_fresh
      exact ⟨by intro tv htv; simp at htv,
             by intro tv htv; left; simpa [FactPattern.termVars] using htv⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · intros; trivial  -- coerce: True
    · -- ku_pair: structural constraint
      intro dt tv tv' hmetas hfp hnc
      show t.eval tv' = Term.Pair (tv' ⟨t.nextFreeMeta⟩) (tv' ⟨t.nextFreeMeta + 1⟩)
      have hfp' : t.eval tv = t.eval tv' := by simpa [FactPattern.eval] using hfp
      rw [← hfp', hnc, hmetas ⟨t.nextFreeMeta⟩ (by dsimp; omega), hmetas ⟨t.nextFreeMeta + 1⟩ (by dsimp; omega)]
    · -- ku_senc: structural constraint
      intro dt tv tv' hmetas hfp hnc
      show t.eval tv' = Term.SEnc (tv' ⟨t.nextFreeMeta⟩) (tv' ⟨t.nextFreeMeta + 1⟩)
      have hfp' : t.eval tv = t.eval tv' := by simpa [FactPattern.eval] using hfp
      rw [← hfp', hnc, hmetas ⟨t.nextFreeMeta⟩ (by dsimp; omega), hmetas ⟨t.nextFreeMeta + 1⟩ (by dsimp; omega)]
    · -- ku_hash: structural constraint
      intro dt tv tv' hmetas hfp hnc
      show t.eval tv' = Term.Hash (tv' ⟨t.nextFreeMeta⟩)
      have hfp' : t.eval tv = t.eval tv' := by simpa [FactPattern.eval] using hfp
      rw [← hfp', hnc, hmetas ⟨t.nextFreeMeta⟩ (by dsimp; omega)]
    · -- pub: IsConst
      intro dt tv tv' _ hfp hnc
      show IsConst (t.eval tv')
      have hfp' : t.eval tv = t.eval tv' := by simpa [FactPattern.eval] using hfp
      rwa [← hfp']
    · intros; trivial  -- gen_fresh: True
  complete := by
    intro dt i tv htraces hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir =>
      cases bir with
      | @coerce x =>
        simp at hq
        refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp; simp at hp; subst hp
        simpa [FactPattern.eval, hq] using
          ruleAppliedAt_factOccursAt (r := Rule.builtIn BuiltInRule.coerce) (by simp) hraa
      | @ku_pair x y =>
        simp at hq
        have hne : (⟨t.nextFreeMeta + 1⟩ : TermMetaId) ≠ ⟨t.nextFreeMeta⟩ := by simp
        let tv' : TermValuation := fun id =>
          if id = ⟨t.nextFreeMeta⟩ then x
          else if id = ⟨t.nextFreeMeta + 1⟩ then y
          else tv id
        refine ⟨_, List.Mem.tail _ (List.Mem.head _),
          tv', ?_, idx', hidx, ?_, ?_⟩
        · intro id hid
          have h1 : id ≠ ⟨t.nextFreeMeta⟩ := fun h => by subst h; dsimp at hid; omega
          have h2 : id ≠ ⟨t.nextFreeMeta + 1⟩ := fun h => by subst h; dsimp at hid; omega
          simp only [tv', if_neg h1, if_neg h2]
        · show t.eval tv' = Term.Pair (tv' ⟨t.nextFreeMeta⟩) (tv' ⟨t.nextFreeMeta + 1⟩)
          have htv1 : tv' ⟨t.nextFreeMeta⟩ = x := if_pos rfl
          have htv2 : tv' ⟨t.nextFreeMeta + 1⟩ = y := by
            show (if (⟨t.nextFreeMeta + 1⟩ : TermMetaId) = ⟨t.nextFreeMeta⟩ then x
                  else if (⟨t.nextFreeMeta + 1⟩ : TermMetaId) = ⟨t.nextFreeMeta + 1⟩ then y
                  else tv ⟨t.nextFreeMeta + 1⟩) = y
            rw [if_neg hne, if_pos rfl]
          rw [htv1, htv2]
          rw [TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
            (fun xid hx =>
              have h1 : xid ≠ ⟨t.nextFreeMeta⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hx
              have h2 : xid ≠ ⟨t.nextFreeMeta + 1⟩ := fun h => by
                subst h; exact absurd (show t.nextFreeMeta + 1 < t.nextFreeMeta from hx) (by omega)
              by simp only [tv', if_neg h1, if_neg h2]), hq]
        · intro p hp; simp at hp
          rcases hp with rfl | rfl
          · simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval]
            show factOccursAt dt (TamarinFact.KU (tv' ⟨t.nextFreeMeta⟩)) idx'
            rw [show tv' ⟨t.nextFreeMeta⟩ = x from if_pos rfl]
            exact ruleAppliedAt_factOccursAt
              (r := Rule.builtIn (@BuiltInRule.ku_pair x y)) (by simp) hraa
          · simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval]
            show factOccursAt dt (TamarinFact.KU (tv' ⟨t.nextFreeMeta + 1⟩)) idx'
            have : tv' ⟨t.nextFreeMeta + 1⟩ = y := by
              show (if (⟨t.nextFreeMeta + 1⟩ : TermMetaId) = ⟨t.nextFreeMeta⟩ then x
                    else if (⟨t.nextFreeMeta + 1⟩ : TermMetaId) = ⟨t.nextFreeMeta + 1⟩ then y
                    else tv ⟨t.nextFreeMeta + 1⟩) = y
              rw [if_neg hne, if_pos rfl]
            rw [this]
            exact ruleAppliedAt_factOccursAt
              (r := Rule.builtIn (@BuiltInRule.ku_pair x y)) (by simp) hraa
      | @ku_senc m k =>
        simp at hq
        have hne : (⟨t.nextFreeMeta + 1⟩ : TermMetaId) ≠ ⟨t.nextFreeMeta⟩ := by simp
        let tv' : TermValuation := fun id =>
          if id = ⟨t.nextFreeMeta⟩ then m
          else if id = ⟨t.nextFreeMeta + 1⟩ then k
          else tv id
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
          tv', ?_, idx', hidx, ?_, ?_⟩
        · intro id hid
          have h1 : id ≠ ⟨t.nextFreeMeta⟩ := fun h => by subst h; dsimp at hid; omega
          have h2 : id ≠ ⟨t.nextFreeMeta + 1⟩ := fun h => by subst h; dsimp at hid; omega
          simp only [tv', if_neg h1, if_neg h2]
        · show t.eval tv' = Term.SEnc (tv' ⟨t.nextFreeMeta⟩) (tv' ⟨t.nextFreeMeta + 1⟩)
          have htv1 : tv' ⟨t.nextFreeMeta⟩ = m := if_pos rfl
          have htv2 : tv' ⟨t.nextFreeMeta + 1⟩ = k := by
            show (if (⟨t.nextFreeMeta + 1⟩ : TermMetaId) = ⟨t.nextFreeMeta⟩ then m
                  else if (⟨t.nextFreeMeta + 1⟩ : TermMetaId) = ⟨t.nextFreeMeta + 1⟩ then k
                  else tv ⟨t.nextFreeMeta + 1⟩) = k
            rw [if_neg hne, if_pos rfl]
          rw [htv1, htv2]
          rw [TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
            (fun xid hx =>
              have h1 : xid ≠ ⟨t.nextFreeMeta⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hx
              have h2 : xid ≠ ⟨t.nextFreeMeta + 1⟩ := fun h => by
                subst h; exact absurd (show t.nextFreeMeta + 1 < t.nextFreeMeta from hx) (by omega)
              by simp only [tv', if_neg h1, if_neg h2]), hq]
        · intro p hp; simp at hp
          rcases hp with rfl | rfl
          · simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval]
            show factOccursAt dt (TamarinFact.KU (tv' ⟨t.nextFreeMeta⟩)) idx'
            rw [show tv' ⟨t.nextFreeMeta⟩ = m from if_pos rfl]
            exact ruleAppliedAt_factOccursAt
              (r := Rule.builtIn (@BuiltInRule.ku_senc m k)) (by simp) hraa
          · simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval]
            show factOccursAt dt (TamarinFact.KU (tv' ⟨t.nextFreeMeta + 1⟩)) idx'
            have : tv' ⟨t.nextFreeMeta + 1⟩ = k := by
              show (if (⟨t.nextFreeMeta + 1⟩ : TermMetaId) = ⟨t.nextFreeMeta⟩ then m
                    else if (⟨t.nextFreeMeta + 1⟩ : TermMetaId) = ⟨t.nextFreeMeta + 1⟩ then k
                    else tv ⟨t.nextFreeMeta + 1⟩) = k
              rw [if_neg hne, if_pos rfl]
            rw [this]
            exact ruleAppliedAt_factOccursAt
              (r := Rule.builtIn (@BuiltInRule.ku_senc m k)) (by simp) hraa
      | @ku_hash x =>
        simp at hq
        let tv' : TermValuation := fun id =>
          if id = ⟨t.nextFreeMeta⟩ then x else tv id
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
          tv', ?_, idx', hidx, ?_, ?_⟩
        · intro id hid
          have h1 : id ≠ ⟨t.nextFreeMeta⟩ := fun h => by subst h; dsimp at hid; omega
          simp only [tv', if_neg h1]
        · show t.eval tv' = Term.Hash (tv' ⟨t.nextFreeMeta⟩)
          simp only [tv', if_pos rfl]
          rw [TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
            (fun xid hx =>
              have h1 : xid ≠ ⟨t.nextFreeMeta⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hx
              by simp only [tv', if_neg h1]), hq]
        · intro p hp; simp at hp; subst hp
          simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval,
                      tv', if_pos rfl]
          exact ruleAppliedAt_factOccursAt
            (r := Rule.builtIn (@BuiltInRule.ku_hash x)) (by simp) hraa
      | @pub x hconst =>
        simp at hq
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _)))), tv, fun _ _ => rfl, idx', hidx, ?_, ?_⟩
        · show IsConst (t.eval tv); rw [hq]; exact hconst
        · intro p hp; simp at hp
      | @gen_fresh x =>
        simp at hq
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.head _))))), tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp; simp at hp; subst hp
        simpa [FactPattern.eval, hq] using
          ruleAppliedAt_factOccursAt (r := Rule.builtIn BuiltInRule.gen_fresh) (by simp) hraa
      | fr _ => simp at hq
      | isend => simp at hq
      | irecv => simp at hq
      | iequality => simp at hq
      | kd_fst => simp at hq
      | kd_snd => simp at hq
      | kd_sdec => simp at hq
    | protocol pr =>
      exact False.elim ((protocol_no_KU P L Q (t.eval tv) pr) hq)

/-- Helper: offset meta variable IDs in a TermVar by a constant -/
def TermVar.offsetMeta (offset : Nat) : TermVar → TermVar
  | .metaVar ⟨k⟩ => .metaVar ⟨k + offset⟩
  | .concrete t => .concrete t
  | .skolem s t => .skolem s t

/-- Helper: offset meta variable IDs in a TermPattern by a constant -/
def TermPattern.offsetMeta (offset : Nat) : TermPattern → TermPattern
  | .var tv => .var (tv.offsetMeta offset)
  | .concrete t => .concrete t
  | .hash t => .hash (t.offsetMeta offset)
  | .senc m k => .senc (m.offsetMeta offset) (k.offsetMeta offset)
  | .pair a b => .pair (a.offsetMeta offset) (b.offsetMeta offset)

@[simp] lemma TermPattern.offsetMeta_coe (offset : Nat) (tv : TermVar) :
    (tv : TermPattern).offsetMeta offset = (tv.offsetMeta offset : TermPattern) := by
  cases tv <;> rfl

/-- Helper: offset meta variable IDs in a FactPattern by a constant -/
def FactPattern.offsetMeta (offset : Nat) : FactPattern → FactPattern
  | .In t => .In (t.offsetMeta offset)
  | .Out t => .Out (t.offsetMeta offset)
  | .Fr t => .Fr (t.offsetMeta offset)
  | .Psk a b c => .Psk (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset)
  | .KD t => .KD (t.offsetMeta offset)
  | .KU t => .KU (t.offsetMeta offset)
  | .Setup_I a b c d => .Setup_I (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset) (d.offsetMeta offset)
  | .Setup_R a b c d => .Setup_R (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset) (d.offsetMeta offset)
  | .St_I_1 a b c d e => .St_I_1 (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset) (d.offsetMeta offset) (e.offsetMeta offset)
  | .St_R_1 a b c d e => .St_R_1 (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset) (d.offsetMeta offset) (e.offsetMeta offset)
  | .St_I_2 a b c d e => .St_I_2 (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset) (d.offsetMeta offset) (e.offsetMeta offset)
  | .St_R_2 a b c d e => .St_R_2 (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset) (d.offsetMeta offset) (e.offsetMeta offset)

/-- Remap only new metas (IDs < newCount) by adding offset, leaving others unchanged. -/
def TermVar.remapNewMetas (offset newCount : Nat) : TermVar → TermVar
  | .metaVar ⟨k⟩ => if k < newCount then .metaVar ⟨k + offset⟩ else .metaVar ⟨k⟩
  | .concrete t => .concrete t
  | .skolem s t => .skolem s t

def TermPattern.remapNewMetas (offset newCount : Nat) : TermPattern → TermPattern
  | .var tv => .var (tv.remapNewMetas offset newCount)
  | .concrete t => .concrete t
  | .hash t => .hash (t.remapNewMetas offset newCount)
  | .senc m k => .senc (m.remapNewMetas offset newCount) (k.remapNewMetas offset newCount)
  | .pair a b => .pair (a.remapNewMetas offset newCount) (b.remapNewMetas offset newCount)

def FactPattern.remapNewMetas (offset newCount : Nat) : FactPattern → FactPattern
  | .In t => .In (t.remapNewMetas offset newCount)
  | .Out t => .Out (t.remapNewMetas offset newCount)
  | .Fr t => .Fr (t.remapNewMetas offset newCount)
  | .Psk a b c => .Psk (a.remapNewMetas offset newCount) (b.remapNewMetas offset newCount) (c.remapNewMetas offset newCount)
  | .KD t => .KD (t.remapNewMetas offset newCount)
  | .KU t => .KU (t.remapNewMetas offset newCount)
  | .Setup_I a b c d => .Setup_I (a.remapNewMetas offset newCount) (b.remapNewMetas offset newCount) (c.remapNewMetas offset newCount) (d.remapNewMetas offset newCount)
  | .Setup_R a b c d => .Setup_R (a.remapNewMetas offset newCount) (b.remapNewMetas offset newCount) (c.remapNewMetas offset newCount) (d.remapNewMetas offset newCount)
  | .St_I_1 a b c d e => .St_I_1 (a.remapNewMetas offset newCount) (b.remapNewMetas offset newCount) (c.remapNewMetas offset newCount) (d.remapNewMetas offset newCount) (e.remapNewMetas offset newCount)
  | .St_R_1 a b c d e => .St_R_1 (a.remapNewMetas offset newCount) (b.remapNewMetas offset newCount) (c.remapNewMetas offset newCount) (d.remapNewMetas offset newCount) (e.remapNewMetas offset newCount)
  | .St_I_2 a b c d e => .St_I_2 (a.remapNewMetas offset newCount) (b.remapNewMetas offset newCount) (c.remapNewMetas offset newCount) (d.remapNewMetas offset newCount) (e.remapNewMetas offset newCount)
  | .St_R_2 a b c d e => .St_R_2 (a.remapNewMetas offset newCount) (b.remapNewMetas offset newCount) (c.remapNewMetas offset newCount) (d.remapNewMetas offset newCount) (e.remapNewMetas offset newCount)

/-- Remap a term valuation: redirect source-local new metas (< newCount) to offset positions. -/
def TermValuation.remapSource (tv : TermValuation) (offset newCount : Nat) : TermValuation :=
  fun id => if id.val < newCount then tv ⟨id.val + offset⟩ else tv id

/-- Evaluating a remapped TermVar under tv_ext equals evaluating the original under tv',
    provided tv_ext places tv' values at the offset positions and agrees with tv elsewhere,
    and the var is either a new meta (< newCount) or an old meta (< offset, >= newCount). -/
private lemma TermVar.remapNewMetas_eval
    {tv_ext tv' tv : TermValuation} {offset newCount : Nat}
    (hext_new : ∀ k, k < newCount → tv_ext ⟨k + offset⟩ = tv' ⟨k⟩)
    (hext_old : ∀ id : TermMetaId, id.val < offset → ¬(id.val ≥ offset ∧ id.val < offset + newCount) →
      tv_ext id = tv id)
    (htv'_agree : ∀ id : TermMetaId, ¬(id.val < newCount) → tv' id = tv id)
    (tvar : TermVar)
    (hvar : tvar.metaLt ⟨offset⟩ ∨ (∃ id, id.val < newCount ∧ tvar = .metaVar id))
    : (tvar.remapNewMetas offset newCount).eval tv_ext = tvar.eval tv' := by
  cases tvar with
  | concrete t => rfl
  | skolem s t => rfl
  | metaVar id =>
    simp [TermVar.remapNewMetas, TermVar.eval]
    by_cases hlt : id.val < newCount
    · simp [hlt]
      exact hext_new id.val hlt
    · simp [hlt]
      rcases hvar with h | ⟨id', hid', heq⟩
      · simp only [TermVar.metaLt, LT.lt] at h
        have hid_lt : id.val < offset := h
        rw [hext_old id hid_lt (by omega)]
        rw [htv'_agree id hlt]
      · cases heq; omega

/-- Lift remapNewMetas_eval to TermPattern level. -/
private lemma TermPattern.remapNewMetas_eval
    {tv_ext tv' tv : TermValuation} {offset newCount : Nat}
    (hext_new : ∀ k, k < newCount → tv_ext ⟨k + offset⟩ = tv' ⟨k⟩)
    (hext_old : ∀ id : TermMetaId, id.val < offset → ¬(id.val ≥ offset ∧ id.val < offset + newCount) →
      tv_ext id = tv id)
    (htv'_agree : ∀ id : TermMetaId, ¬(id.val < newCount) → tv' id = tv id)
    (tp : TermPattern)
    (hvar : ∀ tvar ∈ tp.termVars,
      tvar.metaLt ⟨offset⟩ ∨ (∃ id, id.val < newCount ∧ tvar = .metaVar id))
    : (tp.remapNewMetas offset newCount).eval tv_ext = tp.eval tv' := by
  induction tp with
  | var tvar =>
    simp [TermPattern.remapNewMetas, TermPattern.eval]
    exact TermVar.remapNewMetas_eval hext_new hext_old htv'_agree tvar
      (hvar tvar (by simp [TermPattern.termVars]))
  | concrete t => rfl
  | hash t ih =>
    simp [TermPattern.remapNewMetas, TermPattern.eval]
    exact ih (fun v hv => hvar v (by simpa [TermPattern.termVars] using hv))
  | senc m k ihm ihk =>
    simp [TermPattern.remapNewMetas, TermPattern.eval]
    exact ⟨ihm (fun v hv => hvar v (by simp [TermPattern.termVars, hv])),
           ihk (fun v hv => hvar v (by simp [TermPattern.termVars, hv]))⟩
  | pair a b iha ihb =>
    simp [TermPattern.remapNewMetas, TermPattern.eval]
    exact ⟨iha (fun v hv => hvar v (by simp [TermPattern.termVars, hv])),
           ihb (fun v hv => hvar v (by simp [TermPattern.termVars, hv]))⟩

/-- Lift remapNewMetas_eval to FactPattern level. -/
private lemma FactPattern.remapNewMetas_eval
    {tv_ext tv' tv : TermValuation} {offset newCount : Nat}
    (hext_new : ∀ k, k < newCount → tv_ext ⟨k + offset⟩ = tv' ⟨k⟩)
    (hext_old : ∀ id : TermMetaId, id.val < offset → ¬(id.val ≥ offset ∧ id.val < offset + newCount) →
      tv_ext id = tv id)
    (htv'_agree : ∀ id : TermMetaId, ¬(id.val < newCount) → tv' id = tv id)
    (fp : FactPattern)
    (hvar : ∀ tvar ∈ fp.termVars,
      tvar.metaLt ⟨offset⟩ ∨ (∃ id, id.val < newCount ∧ tvar = .metaVar id))
    : (fp.remapNewMetas offset newCount).eval tv_ext = fp.eval tv' := by
  cases fp with
  | In t | Out t | Fr t | KD t | KU t =>
    simp [FactPattern.remapNewMetas, FactPattern.eval]
    exact TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _
      (fun v hv => hvar v (by simpa [FactPattern.termVars] using hv))
  | Psk a b c =>
    simp [FactPattern.remapNewMetas, FactPattern.eval]
    exact ⟨TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv]))⟩
  | Setup_I a b c d | Setup_R a b c d =>
    simp [FactPattern.remapNewMetas, FactPattern.eval]
    exact ⟨TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv]))⟩
  | St_I_1 a b c d e | St_R_1 a b c d e | St_I_2 a b c d e | St_R_2 a b c d e =>
    simp [FactPattern.remapNewMetas, FactPattern.eval]
    exact ⟨TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv])),
           TermPattern.remapNewMetas_eval hext_new hext_old htv'_agree _ (fun v hv => hvar v (by simp [FactPattern.termVars, hv]))⟩

/-- remapNewMetas preserves metaLt when the bound is large enough. -/
private lemma TermVar.remapNewMetas_metaLt {tv : TermVar} {offset newCount : Nat} {bound : TermMetaId}
    (hvar : tv.metaLt ⟨offset⟩ ∨ (∃ id, id.val < newCount ∧ tv = .metaVar id))
    (hbound : offset + newCount ≤ bound.val) :
    (tv.remapNewMetas offset newCount).metaLt bound := by
  cases tv with
  | concrete _ => trivial
  | skolem _ _ => trivial
  | metaVar id =>
    simp only [TermVar.remapNewMetas, TermVar.metaLt, LT.lt]
    by_cases hlt : id.val < newCount
    · simp [hlt]; omega
    · simp [hlt]
      rcases hvar with h | ⟨id', hid', heq⟩
      · have hid_lt : id.val < offset := h
        omega
      · cases heq; omega

/-- Lift remapNewMetas_metaLt to TermPattern level. -/
private lemma TermPattern.remapNewMetas_metaLt {tp : TermPattern} {offset newCount : Nat} {bound : TermMetaId}
    (hvar : ∀ tvar ∈ tp.termVars,
      tvar.metaLt ⟨offset⟩ ∨ (∃ id, id.val < newCount ∧ tvar = .metaVar id))
    (hbound : offset + newCount ≤ bound.val) :
    (tp.remapNewMetas offset newCount).metaLt bound := by
  induction tp with
  | var tv =>
    simp [TermPattern.remapNewMetas, TermPattern.metaLt]
    exact TermVar.remapNewMetas_metaLt (hvar tv (by simp [TermPattern.termVars])) hbound
  | concrete _ => simp [TermPattern.remapNewMetas, TermPattern.metaLt]
  | hash t ih =>
    simp [TermPattern.remapNewMetas, TermPattern.metaLt]
    exact ih (fun v hv => hvar v (by simpa [TermPattern.termVars] using hv))
  | senc m k ihm ihk =>
    simp [TermPattern.remapNewMetas, TermPattern.metaLt]
    exact ⟨ihm (fun v hv => hvar v (by simp [TermPattern.termVars, hv])),
           ihk (fun v hv => hvar v (by simp [TermPattern.termVars, hv]))⟩
  | pair a b iha ihb =>
    simp [TermPattern.remapNewMetas, TermPattern.metaLt]
    exact ⟨iha (fun v hv => hvar v (by simp [TermPattern.termVars, hv])),
           ihb (fun v hv => hvar v (by simp [TermPattern.termVars, hv]))⟩

/-- Lift remapNewMetas_metaLt to FactPattern level. -/
private lemma FactPattern.remapNewMetas_metaLt {fp : FactPattern} {offset newCount : Nat} {bound : TermMetaId}
    (hvar : ∀ tvar ∈ fp.termVars,
      tvar.metaLt ⟨offset⟩ ∨ (∃ id, id.val < newCount ∧ tvar = .metaVar id))
    (hbound : offset + newCount ≤ bound.val) :
    (fp.remapNewMetas offset newCount).metaLt bound := by
  cases fp with
  | In t | Out t | Fr t | KD t | KU t =>
    simp [FactPattern.remapNewMetas, FactPattern.metaLt]
    exact TermPattern.remapNewMetas_metaLt
      (fun v hv => hvar v (by simpa [FactPattern.termVars] using hv)) hbound
  | Psk a b c =>
    simp [FactPattern.remapNewMetas, FactPattern.metaLt]
    exact ⟨TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound⟩
  | Setup_I a b c d | Setup_R a b c d =>
    simp [FactPattern.remapNewMetas, FactPattern.metaLt]
    exact ⟨TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound⟩
  | St_I_1 a b c d e | St_R_1 a b c d e | St_I_2 a b c d e | St_R_2 a b c d e =>
    simp [FactPattern.remapNewMetas, FactPattern.metaLt]
    exact ⟨TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound,
           TermPattern.remapNewMetas_metaLt (fun v hv => hvar v (by simp [FactPattern.termVars, hv])) hbound⟩

/-- A source for an action fact: which rule produces it and what premises it requires.
    Similar to FactSource but for action facts. May introduce new term meta variables
    for unknowns in the premises (e.g., session IDs not mentioned in the action fact).
    Premises use metaVar IDs 0..newTermMetaCount-1 for introduced variables. -/
structure ActionFactSource {Proto : Protocol} where
  name : String
  newConstraints : (dt : DetailedTrace Proto) → TermValuation → Prop
  premises : List FactPattern
  /-- Number of new term meta variables introduced by this source -/
  newTermMetaCount : Nat
  actionFacts : List ActionFactPattern
  actionFactsSound : ∀ afp ∈ actionFacts, ∀ dt tv,
    newConstraints dt tv → (ActionExistenceConstraint.exists afp).semanticMeaning dt tv

/-- Complete enumeration of rules producing an action fact matching pattern afp.
    Similar to FactSourceEnumeration but for action facts.
    Key difference: premises occur at the SAME step as the action (not j < i).
    May introduce new term meta variables (offset by the state's nextTermMeta). -/
structure ActionFactSourceEnumeration {Proto : Protocol} (afp : ActionFactPattern) where
  sources : List (@ActionFactSource Proto)
  /-- TermVars in action facts come from the action fact pattern -/
  sourceActionTermVarsFromAFP : ∀ src ∈ sources,
    ∀ tv ∈ src.actionFacts.flatMap ActionFactPattern.termVars, tv ∈ afp.termVars
  complete : ∀ dt (i : Nat) (tv : TermValuation),
    DetailedTraces dt → DetailedValid dt →
    (∀ x ∈ afp.termVars, x.isConcrete) →
    @detailedAtIdx Proto dt (afp.eval tv) i →
    ∃ src ∈ sources, ∃ tv' : TermValuation,
      (∀ id : TermMetaId, ¬(id.val < src.newTermMetaCount) → tv' id = tv id) ∧
      src.newConstraints dt tv' ∧
      ∀ p ∈ src.premises, factOccursAt dt (p.eval tv') i

/-- Decompose a compound TermVar: extract first element of a pair. -/
def TermVar.pairFst : TermVar → TermVar
  | .concrete (Term.Pair a _) => .concrete a
  | .skolem _ (Term.Pair a _) => .concrete a
  | x => x

/-- Decompose a compound TermVar: extract second element of a pair. -/
def TermVar.pairSnd : TermVar → TermVar
  | .concrete (Term.Pair _ b) => .concrete b
  | .skolem _ (Term.Pair _ b) => .concrete b
  | x => x

/-- Check if two TermVars could potentially match. Returns false only when both
    have known (concrete/skolem) underlying Terms that differ. MetaVars can match anything. -/
def TermVar.canMatch : TermVar → TermVar → Bool
  | .concrete t1, .concrete t2 => t1 == t2
  | .skolem _ t1, .concrete t2 => t1 == t2
  | .concrete t1, .skolem _ t2 => t1 == t2
  | .skolem _ t1, .skolem _ t2 => t1 == t2
  | _, _ => true  -- metaVar can match anything

/-- Helper: offset meta variable IDs in an ActionFactPattern by a constant -/
def ActionFactPattern.offsetMeta (offset : Nat) : ActionFactPattern → ActionFactPattern
  | .Fresh t => .Fresh (t.offsetMeta offset)
  | .Register a b c => .Register (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset)
  | .Reveal t => .Reveal (t.offsetMeta offset)
  | .K t => .K (t.offsetMeta offset)
  | .KU t => .KU (t.offsetMeta offset)
  | .Running a b c => .Running (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset)
  | .Commit a b c => .Commit (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset)
  | .Secret a b c => .Secret (a.offsetMeta offset) (b.offsetMeta offset) (c.offsetMeta offset)
  | .Honest t => .Honest (t.offsetMeta offset)
  | .Finish => .Finish

/-- Helper: describe an ActionFactPattern (for action goal display in REPL) -/
def ActionFactSource.describe {Proto : Protocol} (src : @ActionFactSource Proto) : String :=
  s!"→ {src.name}"

/-- Helper: construct successor states from action goal resolution (runtime only, no soundness proof).
    Used by the REPL to resolve actionGoals interactively. -/
def performActionStep {Proto : Protocol}
    (s : @BackwardSearchState Proto) (goalIdx : Nat)
    (afseLookup : (afp : ActionFactPattern) → Option (@ActionFactSourceEnumeration Proto afp))
    : Option (List (@BackwardSearchState Proto)) :=
  match s.goals[goalIdx]? with
  | some (.actionGoal afp iv) =>
    match afseLookup afp with
    | some afse =>
      some (afse.sources.map fun src =>
        @BackwardSearchState.mk Proto
          (fun dt tv => s.constraints dt tv ∧ src.newConstraints dt tv)
          (src.premises.map (fun p => @BackwardSearchGoal.factGoal Proto
              (p.offsetMeta s.nextTermMeta.val) iv) ++ s.goals.eraseIdx goalIdx)
          s.indexConstraints
          (s.actionConstraints ++ src.actionFacts.map .exists)
          s.nextIndexMeta
          ⟨s.nextTermMeta.val + src.newTermMetaCount⟩)
    | none => none
  | _ => none

/-- Helper: if l[n]? = some a then a ∈ l -/
private lemma mem_of_getElem?_eq_some {α : Type*} {l : List α} {n : Nat} {a : α}
    (h : l[n]? = some a) : a ∈ l := by
  simp [List.getElem?_eq_some_iff] at h
  obtain ⟨hlt, heq⟩ := h
  exact heq ▸ List.getElem_mem hlt

/-- Helper: membership in eraseIdx implies membership in original -/
private lemma mem_of_mem_eraseIdx {α : Type*} {l : List α} {i : Nat} {a : α}
    (h : a ∈ l.eraseIdx i) : a ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact List.Mem.tail _ (by simpa [List.eraseIdx] using h)
    | succ i =>
      simp [List.eraseIdx] at h
      cases h with
      | inl h => exact h ▸ List.Mem.head _
      | inr h => exact List.Mem.tail _ (ih h)

/-- Internal: construct a StepResult from a completeness proof.
    If all goals hold under some valuations, some successor is fully satisfied
    under an extended index valuation and (possibly extended) term valuation. -/
def goalResolution {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (successors : List (@BackwardSearchState Proto))
    (hcomplete : s.wf → ∀ dt v tv, DetailedTraces dt → DetailedValid dt → s.constraints dt tv →
      (∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v) →
      (∀ g ∈ s.goals, g.toProp dt v tv) →
      ∃ succ ∈ successors, ∃ v' tv',
        succ.constraints dt tv' ∧
        (∀ ic ∈ succ.indexConstraints, ic.smaller.eval v' < ic.larger.eval v') ∧
        (∀ sg ∈ succ.goals, sg.toProp dt v' tv'))
    : StepResult s :=
  { successors := successors
    soundness := by
      intro hwf hAllContra dt
      unfold BackwardSearchState.contradicts
      intro htraces hvalid tv hconst v hic
      by_contra hnotContra
      push_neg at hnotContra
      obtain ⟨succ, hsucc_mem, v', tv', hsucc_const, hsucc_ic, hsucc_goals⟩ :=
        hcomplete hwf dt v tv htraces hvalid hconst hic hnotContra
      have hcontra := hAllContra succ hsucc_mem dt
      unfold BackwardSearchState.contradicts at hcontra
      obtain ⟨sg, hsg_mem, hsg_neg⟩ := hcontra htraces hvalid tv' hsucc_const v' hsucc_ic
      exact hsg_neg (hsucc_goals sg hsg_mem) }

/-- One step of backward search for a factOccursAt goal.
    The framework introduces a fresh index meta variable jMeta for the rule
    application step, adds constraint jMeta < iv, and creates factGoal subgoals
    for each premise at jMeta.
    Executable: computes successors from fse.sources (one per source).
    Intrinsic: .soundness proves that closing all successors implies s contradicts. -/
def factResolutionStep {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (goalIdx : Nat)
    (fp : FactPattern) (iv : IndexVar)
    (hGoalIsFact : s.goals[goalIdx]? = some (.factGoal fp iv))
    (fse : @FactSourceEnumeration Proto fp)
    : StepResult s :=
  let jMeta := IndexVar.metaIdx s.nextIndexMeta
  let offset := s.nextTermMeta.val
  goalResolution s
    (fse.sources.map fun src =>
      @BackwardSearchState.mk Proto
        (fun dt tv => s.constraints dt tv ∧
          src.newConstraints dt (tv.remapSource offset src.newTermMetaCount))
        (src.premises.map (fun p => @BackwardSearchGoal.factGoal Proto
            (p.remapNewMetas offset src.newTermMetaCount) jMeta)
          ++ s.goals.eraseIdx goalIdx)
        ({ smaller := jMeta, larger := iv } :: s.indexConstraints)
        (s.actionConstraints ++ src.actionFacts.map .exists)
        ⟨s.nextIndexMeta.val + 1⟩
        ⟨s.nextTermMeta.val + src.newTermMetaCount⟩)
    (by
      intro hwf
      obtain ⟨hFreshIC, hFreshGoals, hConstInv⟩ := hwf
      intro dt v tv htraces hvalid hconst hic hallgoals
      -- The resolved goal holds under v, tv
      have hGoalMem := mem_of_getElem?_eq_some hGoalIsFact
      have hFactHolds : factOccursAt dt (fp.eval tv) (iv.eval v) :=
        (BackwardSearchGoal.toProp_factGoal fp iv dt v tv).mp (hallgoals _ hGoalMem)
      -- FSE completeness gives a source, extended term valuation tv', and step j
      obtain ⟨src, hsrc_mem, tv', htv'_agree, j, hj_lt, hnew_const, hprems⟩ :=
        fse.complete dt (iv.eval v) tv htraces hvalid hFactHolds
      -- The successor for this source is in the mapped list
      refine ⟨_, List.mem_map.mpr ⟨src, hsrc_mem, rfl⟩, ?_⟩
      -- Extended index valuation: maps nextIndexMeta to j, agrees with v elsewhere
      let v' : IndexValuation := fun (x : IndexMetaId) => if x = s.nextIndexMeta then j else v x
      have hv'_agree : ∀ x : IndexMetaId, x < s.nextIndexMeta → v' x = v x :=
        fun x hx => if_neg (by intro heq; subst heq; exact Nat.lt_irrefl _ hx)
      -- Extended term valuation: maps offset new metas to tv' values, agrees with tv elsewhere
      let tv_ext : TermValuation := fun id =>
        if id.val ≥ offset ∧ id.val < offset + src.newTermMetaCount
        then tv' ⟨id.val - offset⟩
        else tv id
      refine ⟨v', tv_ext, ?_, ?_, ?_⟩
      -- Successor constraints: s.constraints dt tv_ext ∧ src.newConstraints dt (tv_ext.remapSource ...)
      · exact ⟨by
          apply hConstInv dt tv tv_ext
          · intro id hid
            simp only [tv_ext]
            have : ¬(id.val ≥ offset ∧ id.val < offset + src.newTermMetaCount) := by omega
            simp [this]
          · exact hconst,
          by
          -- src.newConstraints dt (tv_ext.remapSource offset src.newTermMetaCount) from hnew_const
          -- Key: tv_ext.remapSource agrees with tv' on new metas and fp metas
          have hfp_lt := ((hFreshGoals _ hGoalMem).1 fp iv rfl).2
          apply fse.newConstraintsInvariance src hsrc_mem dt tv' (tv_ext.remapSource offset src.newTermMetaCount)
          · -- ∀ id, id.val < newTermMetaCount → tv' id = (tv_ext.remapSource offset newTermMetaCount) id
            intro id hid
            simp only [TermValuation.remapSource, hid, ↓reduceIte, tv_ext]
            have : id.val + offset ≥ offset ∧ id.val + offset < offset + src.newTermMetaCount := by omega
            simp [this]
          · -- fp.eval tv' = fp.eval (tv_ext.remapSource offset newTermMetaCount)
            symm; exact FactPattern.eval_eq_of_metaLt hfp_lt
              (tv_ext.remapSource offset src.newTermMetaCount) tv' (fun x hx => by
              have hx_nat : x.val < offset := hx
              simp only [TermValuation.remapSource, tv_ext]
              split
              · -- x.val < newCount: remapSource uses tv_ext at offset position
                rename_i hlt
                have : x.val + offset ≥ offset ∧ x.val + offset < offset + src.newTermMetaCount := by omega
                simp [this]
              · -- x.val ≥ newCount: remapSource is identity, tv_ext is identity
                rename_i hge
                have : ¬(x.val ≥ offset ∧ x.val < offset + src.newTermMetaCount) := by omega
                simp [this]
                exact (htv'_agree x hge).symm)
          · exact hnew_const⟩
      -- Index constraints (new + old)
      · intro ic hic_mem
        simp only [List.mem_cons] at hic_mem
        rcases hic_mem with rfl | hic_old
        · -- New constraint: jMeta < iv
          show v' s.nextIndexMeta < iv.eval v'
          simp only [v', if_pos rfl]
          rw [IndexVar.eval_eq_of_metaLt ((hFreshGoals _ hGoalMem).1 fp iv rfl).1 v' v hv'_agree]
          exact hj_lt
        · -- Old constraint: holds under v, transfer to v' via freshness
          have ⟨hsf, hlf⟩ := hFreshIC _ hic_old
          rw [IndexVar.eval_eq_of_metaLt hsf v' v hv'_agree,
              IndexVar.eval_eq_of_metaLt hlf v' v hv'_agree]
          exact hic _ hic_old
      -- Goals (new premises + surviving)
      · intro sg hsg_mem
        simp only [List.mem_append, List.mem_map] at hsg_mem
        rcases hsg_mem with ⟨p, hp_mem, rfl⟩ | hsg_old
        · -- New premise goal: factOccursAt dt ((p.remapNewMetas ...).eval tv_ext) j
          simp only [BackwardSearchGoal.toProp_factGoal, IndexVar.eval]
          show factOccursAt dt ((p.remapNewMetas offset src.newTermMetaCount).eval tv_ext) (v' s.nextIndexMeta)
          simp only [v', if_pos rfl]
          -- (p.remapNewMetas offset newTermMetaCount).eval tv_ext = p.eval tv'
          -- because tv_ext maps offset new metas to tv' values
          have htvs := fse.sourceTermVarsFromFP src hsrc_mem
          have hpremVars : ∀ tvar ∈ p.termVars,
              tvar.metaLt ⟨offset⟩ ∨ (∃ id, id.val < src.newTermMetaCount ∧ tvar = .metaVar id) := by
            intro tvar htvar
            have := htvs.2 tvar (List.mem_flatMap.mpr ⟨p, hp_mem, htvar⟩)
            rcases this with h | h
            · left; exact FactPattern.metaLt_implies_termVars
                ((hFreshGoals _ hGoalMem).1 fp iv rfl).2 tvar h
            · right; exact h
          rw [FactPattern.remapNewMetas_eval
            (fun k hk => by simp [tv_ext]; simp_all; congr 1; omega)
            (fun id hid hne => by simp [tv_ext]; simp_all)
            htv'_agree p hpremVars]
          exact hprems p hp_mem
        · -- Surviving goal from eraseIdx
          have hg_mem := mem_of_mem_eraseIdx hsg_old
          cases sg with
          | factGoal fp' giv =>
            simp only [BackwardSearchGoal.toProp_factGoal]
            have ⟨hiv_lt, hfp_lt⟩ := (hFreshGoals _ hg_mem).1 fp' giv rfl
            rw [IndexVar.eval_eq_of_metaLt hiv_lt v' v hv'_agree]
            -- fp'.eval tv_ext = fp'.eval tv since fp' only uses metas < nextTermMeta
            suffices h : fp'.eval tv_ext = fp'.eval tv by
              rw [h]
              exact (BackwardSearchGoal.toProp_factGoal fp' giv dt v tv).mp (hallgoals _ hg_mem)
            exact FactPattern.eval_eq_of_metaLt hfp_lt tv_ext tv (fun x hx => by
              simp only [tv_ext]
              have hx_lt : x.val < offset := hx
              have : ¬(x.val ≥ offset ∧ x.val < offset + src.newTermMetaCount) := by omega
              simp [this])
          | actionGoal afp' giv =>
            simp only [BackwardSearchGoal.toProp_actionGoal]
            have ⟨hiv_lt, hafp_lt⟩ := (hFreshGoals _ hg_mem).2.1 afp' giv rfl
            rw [IndexVar.eval_eq_of_metaLt hiv_lt v' v hv'_agree]
            suffices h : afp'.eval tv_ext = afp'.eval tv by
              rw [h]
              exact (BackwardSearchGoal.toProp_actionGoal afp' giv dt v tv).mp (hallgoals _ hg_mem)
            exact ActionFactPattern.eval_eq_of_metaLt hafp_lt tv_ext tv (fun x hx => by
              simp only [tv_ext]
              have hx_lt : x.val < offset := hx
              have : ¬(x.val ≥ offset ∧ x.val < offset + src.newTermMetaCount) := by omega
              simp [this])
          | custom desc p =>
            have hcustom_inv := (hFreshGoals _ hg_mem).2.2 desc p rfl
            exact hcustom_inv dt tv tv_ext (fun id hid => by
              simp only [tv_ext]
              have hid_nat : id.val < offset := hid
              have : ¬(id.val ≥ offset ∧ id.val < offset + src.newTermMetaCount) := by omega
              simp [this]) (hallgoals _ hg_mem))

/-- Contradiction from unsatisfiable constraints.
    Returns StepResult with empty successors (vacuously sound). -/
def constraintContradiction {Proto : Protocol} (s : @BackwardSearchState Proto)
    (h : ∀ dt tv, DetailedValid dt → s.constraints dt tv → False) :
    StepResult s :=
  { successors := []
    soundness := fun _ _ dt => by
      unfold BackwardSearchState.contradicts
      intro _htraces hvalid tv hconst _v _hic
      exact False.elim (h dt tv hvalid hconst) }

/-- Contradiction from unsatisfiable index constraints.
    When ordering constraints form a cycle, no valuation can satisfy them. -/
def indexContradiction {Proto : Protocol} (s : @BackwardSearchState Proto)
    (h : ∀ v : IndexValuation, ¬(∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v))
    : StepResult s :=
  { successors := []
    soundness := fun _ _ dt => by
      unfold BackwardSearchState.contradicts
      intro _htraces _hvalid _tv _hconst v hic
      exact absurd hic (h v) }

-- ============================================================================
-- Runtime Step Execution (for REPL)
-- ============================================================================

/-- Attempt a fact resolution step at runtime. Returns none if:
    - goalIdx is out of range
    - goal at goalIdx is not a factGoal
    - no FactSourceEnumeration is available for the fact -/
def performStep {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (goalIdx : Nat)
    (fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp))
    : Option (StepResult s) :=
  match h : s.goals[goalIdx]? with
  | some (.factGoal fp iv) =>
    match fseLookup fp with
    | some fse =>
      some (factResolutionStep s goalIdx fp iv h fse)
    | none => none
  | _ => none

/-- When performStep succeeds, each successor preserves well-formedness. -/
private lemma performStep_preserves_wf {Proto : Protocol}
    {s : @BackwardSearchState Proto}
    {goalIdx : Nat}
    {fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp)}
    (hwf : s.wf) {sr : StepResult s}
    (hPerf : performStep s goalIdx fseLookup = some sr)
    {succ : @BackwardSearchState Proto}
    (hSucc : succ ∈ sr.successors) : succ.wf := by
  simp only [performStep] at hPerf
  split at hPerf
  · rename_i fp iv heq
    split at hPerf
    · rename_i fse hfse
      have := Option.some.inj hPerf
      subst this
      simp only [factResolutionStep, goalResolution] at hSucc
      obtain ⟨src, hsrc_mem, rfl⟩ := List.mem_map.mp hSucc
      obtain ⟨hFreshIC, hFreshGoals, hConstInv⟩ := hwf
      have hGoalMem := mem_of_getElem?_eq_some heq
      have ⟨hiv_lt, hfp_lt⟩ := (hFreshGoals _ hGoalMem).1 fp iv rfl
      refine ⟨?_, ?_, ?_⟩
      · -- Index constraints: { smaller := jMeta, larger := iv } :: s.indexConstraints
        intro ic hic_mem
        simp only [List.mem_cons] at hic_mem
        rcases hic_mem with rfl | hic_old
        · -- New constraint: jMeta.metaLt (n+1) ∧ iv.metaLt (n+1)
          exact ⟨Nat.lt_succ_self _, IndexVar.metaLt_succ hiv_lt⟩
        · -- Old constraints
          have ⟨hsf, hlf⟩ := hFreshIC _ hic_old
          exact ⟨IndexVar.metaLt_succ hsf, IndexVar.metaLt_succ hlf⟩
      · -- Goals: premises (remapped) ++ surviving
        intro g hg_mem
        simp only [List.mem_append, List.mem_map] at hg_mem
        rcases hg_mem with ⟨p, hp_mem, rfl⟩ | hg_old
        · -- New premise goal: .factGoal (p.remapNewMetas ...) jMeta
          constructor
          · intro fp' iv' heq'
            obtain ⟨rfl, rfl⟩ := heq'
            exact ⟨Nat.lt_succ_self _, by
              have htvs := fse.sourceTermVarsFromFP src hsrc_mem
              exact FactPattern.remapNewMetas_metaLt (fun tvar htvar => by
                have := htvs.2 tvar (List.mem_flatMap.mpr ⟨p, hp_mem, htvar⟩)
                rcases this with h | h
                · left; exact FactPattern.metaLt_implies_termVars hfp_lt tvar h
                · right; exact h) (by dsimp; omega)⟩
          · constructor
            · intro afp' iv' heq'; simp at heq'
            · intro desc p heq'; simp at heq'
        · -- Surviving goal from eraseIdx
          have hg_orig := mem_of_mem_eraseIdx hg_old
          have ⟨hfact, haction, hcustom⟩ := hFreshGoals _ hg_orig
          refine ⟨fun fp' iv' heq' => ?_, fun afp' iv' heq' => ?_, fun desc p heq' dt tv₁ tv₂ hagree hp => ?_⟩
          · have ⟨hiv_lt', hfp_lt'⟩ := hfact fp' iv' heq'
            exact ⟨IndexVar.metaLt_succ hiv_lt', FactPattern.metaLt_mono hfp_lt' (by dsimp; omega)⟩
          · have ⟨hiv_lt', hafp_lt'⟩ := haction afp' iv' heq'
            refine ⟨IndexVar.metaLt_succ hiv_lt', ?_⟩
            cases afp' <;> simp only [ActionFactPattern.metaLt] at hafp_lt' ⊢ <;>
              (first
                | exact TermVar.metaLt_mono hafp_lt' (by dsimp; omega)
                | exact ⟨TermVar.metaLt_mono hafp_lt'.1 (by dsimp; omega),
                         TermVar.metaLt_mono hafp_lt'.2.1 (by dsimp; omega),
                         TermVar.metaLt_mono hafp_lt'.2.2 (by dsimp; omega)⟩
                | trivial)
          · exact hcustom desc p heq' dt tv₁ tv₂ (fun id hid => hagree id (Nat.lt_of_lt_of_le hid (by dsimp; omega))) hp
      · -- Constraints invariance: preserved by conjunction
        intro dt tv_a tv_b hagree ⟨hconst_a, hnew_a⟩
        constructor
        · -- s.constraints: depends on metas < offset (= nextTermMeta)
          apply hConstInv dt tv_a tv_b
          · intro id hid; exact hagree id (by dsimp; omega)
          · exact hconst_a
        · -- src.newConstraints dt (tv_a.remapSource ...) → src.newConstraints dt (tv_b.remapSource ...)
          apply fse.newConstraintsInvariance src hsrc_mem dt (tv_a.remapSource s.nextTermMeta.val src.newTermMetaCount) (tv_b.remapSource s.nextTermMeta.val src.newTermMetaCount)
          · -- ∀ id, id.val < newTermMetaCount → (tv_a.remapSource ...) id = (tv_b.remapSource ...) id
            intro id hid
            simp only [TermValuation.remapSource, hid]
            apply hagree
            show id.val + s.nextTermMeta.val < s.nextTermMeta.val + src.newTermMetaCount
            omega
          · -- fp.eval (tv_a.remapSource ...) = fp.eval (tv_b.remapSource ...)
            exact FactPattern.eval_eq_of_metaLt hfp_lt (tv_a.remapSource s.nextTermMeta.val src.newTermMetaCount) (tv_b.remapSource s.nextTermMeta.val src.newTermMetaCount) (fun x hx => by
              simp only [TermValuation.remapSource]
              have hx_lt : x.val < s.nextTermMeta.val := hx
              split
              · rename_i hlt
                apply hagree
                show x.val + s.nextTermMeta.val < s.nextTermMeta.val + src.newTermMetaCount
                omega
              · rename_i hge
                apply hagree
                show x.val < s.nextTermMeta.val + src.newTermMetaCount
                omega)
          · exact hnew_a
    · contradiction
  · contradiction

-- ============================================================================
-- Proof Replay System
-- ============================================================================

/-- A proof replay tree: records the backward search strategy.
    `.step goalIdx cont` resolves the goal at goalIdx using the first source,
    then continues with `cont` on the resulting successor state.
    `.contradiction` marks a leaf where action constraints contradict.
    Note: assumes each FSE has exactly one source (sufficient for MinimalPSK). -/
inductive ProofReplay where
  | contradiction : ProofReplay
  | step : (goalIdx : Nat) → ProofReplay → ProofReplay
  deriving Repr

/-- Validate a proof replay against a backward search state.
    Checks structural validity: goal indices, FSE availability,
    and that leaves have genuine action constraint contradictions.
    Structurally recursive on ProofReplay, giving definitional reduction. -/
def validateReplay {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp))
    (hwf : s.wf)
    : ProofReplay → Bool
  | .contradiction => s.hasActionContradiction
  | .step goalIdx cont =>
    match h : performStep s goalIdx fseLookup with
    | some sr => match hsucc : sr.successors with
      | [succ] =>
          have hmem : succ ∈ sr.successors := by rw [hsucc]; simp
          validateReplay succ fseLookup (performStep_preserves_wf hwf h hmem) cont
      | _ => false
    | none => false

-- ============================================================================
-- Proof Replay: replayToProof
-- ============================================================================

/-- If two TermVars are nameEq and both appear in a skolem-consistent list,
    they are propositionally equal. -/
lemma TermVar.nameEq_implies_eq_of_skolemConsistent
    {tv1 tv2 : TermVar} (tvs : List TermVar)
    (h : tv1.nameEq tv2 = true)
    (hmem1 : tv1 ∈ tvs) (hmem2 : tv2 ∈ tvs)
    (hsc : SkolemConsistent tvs)
    : tv1 = tv2 := by
  cases tv1 <;> cases tv2 <;> simp [TermVar.nameEq] at h
  · subst h; rfl
  · rename_i id1 id2
    have : id1 = id2 := by
      cases id1 with | mk v1 => cases id2 with | mk v2 =>
      change (v1 == v2) = true at h
      exact congrArg _ (eq_of_beq h)
    subst this; rfl
  · rename_i s1 t1 s2 t2
    subst h; congr 1
    exact hsc _ t1 t2 hmem1 hmem2

private lemma nameEq_tv {t1 t2 : TermVar}
    (h : t1.nameEq t2 = true)
    {l1 l2 : List TermVar} (hm1 : t1 ∈ l1) (hm2 : t2 ∈ l2)
    (hsc : SkolemConsistent (l1 ++ l2)) : t1 = t2 :=
  TermVar.nameEq_implies_eq_of_skolemConsistent _
    h (List.mem_append_left _ hm1) (List.mem_append_right _ hm2) hsc

lemma ActionFactPattern.nameEq_implies_eq
    {afp1 afp2 : ActionFactPattern}
    (h : afp1.nameEq afp2 = true)
    (hsc : SkolemConsistent (afp1.termVars ++ afp2.termVars))
    : afp1 = afp2 := by
  cases afp1 <;> cases afp2 <;>
    simp only [ActionFactPattern.nameEq] at h <;>
    (try exact Bool.noConfusion h) <;>
    (try simp only [Bool.and_eq_true] at h) <;>
    simp only [ActionFactPattern.termVars] at hsc <;>
    first
    | rfl
    | (have := nameEq_tv h (by simp) (by simp) hsc; subst this; rfl)
    | (have := nameEq_tv h.1.1 (by simp) (by simp) hsc; subst this
       have := nameEq_tv h.1.2 (by simp) (by simp) hsc; subst this
       have := nameEq_tv h.2 (by simp) (by simp) hsc; subst this
       rfl)

/-- Helper: extract the contradicting pair from hasActionContradiction -/
private lemma hasActionContradiction_witness {Proto : Protocol}
    {s : @BackwardSearchState Proto}
    (h : s.hasActionContradiction = true) :
    ∃ afp1 afp2,
      ActionExistenceConstraint.notExists afp1 ∈ s.actionConstraints ∧
      ActionExistenceConstraint.exists afp2 ∈ s.actionConstraints ∧
      afp1.nameEq afp2 = true := by
  unfold BackwardSearchState.hasActionContradiction at h
  rw [List.any_eq_true] at h
  obtain ⟨c1, hc1_mem, hc1⟩ := h
  rw [List.any_eq_true] at hc1
  obtain ⟨c2, hc2_mem, hmatch⟩ := hc1
  cases c1 with
  | notExists afp1 =>
    cases c2 with
    | «exists» afp2 => exact ⟨afp1, afp2, hc1_mem, hc2_mem, hmatch⟩
    | notExists _ => simp at hmatch
  | «exists» _ =>
    cases c2 <;> simp at hmatch

/-- Helper: TermVar membership in flattened action constraints -/
private lemma termVar_mem_flatMap_of_mem_ac {Proto : Protocol}
    {s : @BackwardSearchState Proto}
    {ac : ActionExistenceConstraint} {tv : TermVar}
    (hac : ac ∈ s.actionConstraints) (htv : tv ∈ ac.termVars) :
    tv ∈ s.actionConstraints.flatMap ActionExistenceConstraint.termVars :=
  List.mem_flatMap.mpr ⟨ac, hac, htv⟩

/-- If hasActionContradiction is true and both the action constraint invariant
    and skolem consistency hold, then the opaque constraints are unsatisfiable. -/
lemma actionContradiction_implies_unsat {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (hInv : ActionConstraintInvariant s)
    (hSC : s.skolemConsistentAC)
    (hContra : s.hasActionContradiction = true)
    : ∀ dt tv, DetailedTraces (Proto := Proto) dt → DetailedValid dt → s.constraints dt tv → False := by
  obtain ⟨afp1, afp2, hne_mem, hex_mem, hname_eq⟩ := hasActionContradiction_witness hContra
  intro dt tv htraces hvalid hconst
  have hne := hInv (.notExists afp1) hne_mem dt tv htraces hvalid hconst
  have hex := hInv (.exists afp2) hex_mem dt tv htraces hvalid hconst
  unfold ActionExistenceConstraint.semanticMeaning at hne hex
  have hsc_tvs : SkolemConsistent (afp1.termVars ++ afp2.termVars) := by
    intro name t1 t2 hmem1 hmem2
    apply hSC name t1 t2
    · rcases List.mem_append.mp hmem1 with h | h
      · exact termVar_mem_flatMap_of_mem_ac hne_mem (by simpa [ActionExistenceConstraint.termVars])
      · exact termVar_mem_flatMap_of_mem_ac hex_mem (by simpa [ActionExistenceConstraint.termVars])
    · rcases List.mem_append.mp hmem2 with h | h
      · exact termVar_mem_flatMap_of_mem_ac hne_mem (by simpa [ActionExistenceConstraint.termVars])
      · exact termVar_mem_flatMap_of_mem_ac hex_mem (by simpa [ActionExistenceConstraint.termVars])
  have heq := ActionFactPattern.nameEq_implies_eq hname_eq hsc_tvs
  subst heq
  exact hne hex

/-- The action constraint invariant is preserved by factResolutionStep successors. -/
lemma actionConstraintInvariant_preserved_step {Proto : Protocol}
    {s : @BackwardSearchState Proto}
    {src : @FactSource Proto}
    {goals : List (@BackwardSearchGoal Proto)}
    {ics : List IndexConstraint}
    {nim : IndexMetaId} {ntm : TermMetaId}
    (hInv : ActionConstraintInvariant s)
    : ActionConstraintInvariant
        (@BackwardSearchState.mk Proto
          (fun dt tv => s.constraints dt tv ∧ src.newConstraints dt tv)
          goals ics
          (s.actionConstraints ++ src.actionFacts.map ActionExistenceConstraint.exists)
          nim ntm) := by
  intro ac hac dt tv htraces hvalid ⟨hconst, hnew⟩
  simp only [List.mem_append] at hac
  cases hac with
  | inl hold =>
    exact hInv ac hold dt tv htraces hvalid hconst
  | inr hnew_ac =>
    simp only [List.mem_map] at hnew_ac
    obtain ⟨afp, hafp_mem, rfl⟩ := hnew_ac
    simp only [ActionExistenceConstraint.semanticMeaning]
    exact src.actionFactsSound afp hafp_mem dt tv hnew

/-- When performStep succeeds, each successor preserves ActionConstraintInvariant. -/
private lemma performStep_preserves_actionInvariant {Proto : Protocol}
    {s : @BackwardSearchState Proto}
    {goalIdx : Nat}
    {fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp)}
    {sr : StepResult s}
    (hPerf : performStep s goalIdx fseLookup = some sr)
    (hInv : ActionConstraintInvariant s)
    {succ : @BackwardSearchState Proto}
    (hSucc : succ ∈ sr.successors)
    : ActionConstraintInvariant succ := by
  simp only [performStep] at hPerf
  split at hPerf
  · rename_i fp iv _
    split at hPerf
    · rename_i fse _
      have := Option.some.inj hPerf
      subst this
      simp only [factResolutionStep, goalResolution] at hSucc
      obtain ⟨src, hsrc_mem, rfl⟩ := List.mem_map.mp hSucc
      -- succ.actionConstraints = s.actionConstraints ++ src.actionFacts.map .exists
      -- succ.constraints dt tv = s.constraints dt tv ∧ src.newConstraints dt (tv.remapSource ...)
      intro ac hac dt tv htraces hvalid ⟨hconst, hnew⟩
      simp only [List.mem_append] at hac
      cases hac with
      | inl hold => exact hInv ac hold dt tv htraces hvalid hconst
      | inr hnew_ac =>
        simp only [List.mem_map] at hnew_ac
        obtain ⟨afp, hafp_mem, rfl⟩ := hnew_ac
        by_cases h : src.newTermMetaCount > 0
        · -- newTermMetaCount > 0: actionFacts = [] by actionFactsCompat
          exact absurd hafp_mem (by simp [src.actionFactsCompat h])
        · -- newTermMetaCount = 0: remapSource is identity
          push_neg at h
          have hzero : src.newTermMetaCount = 0 := Nat.le_zero.mp h
          have : ∀ id, tv.remapSource s.nextTermMeta.val src.newTermMetaCount id = tv id := by
            intro id; simp [TermValuation.remapSource, hzero]
          simp only [ActionExistenceConstraint.semanticMeaning]
          exact src.actionFactsSound afp hafp_mem dt tv (by rwa [show tv.remapSource s.nextTermMeta.val src.newTermMetaCount = tv from funext this] at hnew)
    · contradiction
  · contradiction

/-- SkolemConsistent is preserved when adding a subset of an already-consistent list. -/
private lemma SkolemConsistent.append_subset {l1 l2 : List TermVar}
    (hsc : SkolemConsistent (l1 ++ l2))
    {l3 : List TermVar} (hsub : ∀ tv ∈ l3, tv ∈ l2)
    : SkolemConsistent (l1 ++ l3) := by
  intro name t1 t2 hmem1 hmem2
  apply hsc name t1 t2
  · rcases List.mem_append.mp hmem1 with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (hsub _ h)
  · rcases List.mem_append.mp hmem2 with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (hsub _ h)

/-- SkolemConsistent on a larger list implies it on a sublist (dropping elements). -/
private lemma SkolemConsistent.of_sublist {l1 l2 : List TermVar}
    (hsc : SkolemConsistent l1)
    (hsub : ∀ tv ∈ l2, tv ∈ l1)
    : SkolemConsistent l2 := by
  intro name t1 t2 h1 h2
  exact hsc name t1 t2 (hsub _ h1) (hsub _ h2)

/-- SkolemConsistent is preserved if all skolem vars in the new list are in the old list. -/
private lemma SkolemConsistent.of_skolem_sublist {l1 l2 : List TermVar}
    (hsc : SkolemConsistent l1)
    (hsub : ∀ name t, TermVar.skolem name t ∈ l2 → TermVar.skolem name t ∈ l1)
    : SkolemConsistent l2 := by
  intro name t1 t2 h1 h2
  exact hsc name t1 t2 (hsub _ _ h1) (hsub _ _ h2)

private lemma TermPattern.remapNewMetas_termVars (tp : TermPattern) (offset count : Nat) :
    (tp.remapNewMetas offset count).termVars = tp.termVars.map (TermVar.remapNewMetas offset count) := by
  induction tp with
  | var tv => simp [TermPattern.remapNewMetas, TermPattern.termVars]
  | concrete _ => simp [TermPattern.remapNewMetas, TermPattern.termVars]
  | hash _ ih => simp [TermPattern.remapNewMetas, TermPattern.termVars, ih]
  | senc _ _ ihm ihk => simp [TermPattern.remapNewMetas, TermPattern.termVars, ihm, ihk, List.map_append]
  | pair _ _ iha ihb => simp [TermPattern.remapNewMetas, TermPattern.termVars, iha, ihb, List.map_append]

private lemma FactPattern.remapNewMetas_termVars (fp : FactPattern) (offset count : Nat) :
    (fp.remapNewMetas offset count).termVars = fp.termVars.map (TermVar.remapNewMetas offset count) := by
  cases fp <;> simp [FactPattern.remapNewMetas, FactPattern.termVars,
    TermPattern.remapNewMetas_termVars, List.map_append]

/-- When performStep succeeds, each successor preserves skolemConsistentAll
    (the broad invariant covering both action constraints and goals). -/
private lemma performStep_preserves_skolemConsistentAll {Proto : Protocol}
    {s : @BackwardSearchState Proto}
    {goalIdx : Nat}
    {fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp)}
    {sr : StepResult s}
    (hPerf : performStep s goalIdx fseLookup = some sr)
    (hSCA : s.skolemConsistentAll)
    {succ : @BackwardSearchState Proto}
    (hSucc : succ ∈ sr.successors)
    : succ.skolemConsistentAll := by
  simp only [performStep] at hPerf
  split at hPerf
  · rename_i fp iv heq
    split at hPerf
    · rename_i fse hfse
      have := Option.some.inj hPerf
      subst this
      simp only [factResolutionStep, goalResolution] at hSucc
      obtain ⟨src, hsrc_mem, rfl⟩ := List.mem_map.mp hSucc
      -- succ.actionConstraints = s.actionConstraints ++ src.actionFacts.map .exists
      -- succ.goals = src.premises.map (.factGoal · jMeta) ++ s.goals.eraseIdx goalIdx
      -- Need: SkolemConsistent (succ.actionConstraints.flatMap ACE.termVars ++ succ.goals.flatMap BSG.termVars)
      -- Strategy: show every TermVar in successor's combined set is in s's combined set
      -- successor.actionConstraints = s.actionConstraints ++ src.actionFacts.map .exists
      -- successor.goals = src.premises.map (.factGoal · jMeta) ++ s.goals.eraseIdx goalIdx
      -- New action facts and premises TermVars ⊆ fp.termVars (by sourceTermVarsFromFP)
      -- fp.termVars ⊆ s.goals.flatMap BSG.termVars (since fp comes from goal at goalIdx)
      have htvs := fse.sourceTermVarsFromFP src hsrc_mem
      have hgoal_mem := mem_of_getElem?_eq_some heq
      -- fp.termVars are in the old goals' termVars
      have hfp_in_goals : ∀ tv ∈ fp.termVars,
          tv ∈ s.goals.flatMap BackwardSearchGoal.termVars :=
        fun tv htv => List.mem_flatMap.mpr
          ⟨.factGoal fp iv, hgoal_mem, by simp [BackwardSearchGoal.termVars]; exact htv⟩
      apply SkolemConsistent.of_skolem_sublist hSCA
      intro name t htv
      simp only [List.flatMap_append, List.flatMap_map, List.mem_append] at htv ⊢
      rcases htv with (hold_ac | hnew_af) | (hnew_prem | hold_goal)
      · -- Old action constraint TermVars: directly in left part
        exact Or.inl hold_ac
      · -- New action facts' TermVars: subset of fp.termVars which is in goals
        exact Or.inr (hfp_in_goals _ (htvs.1 _ hnew_af))
      · -- Skolem var in remapped premise: remapNewMetas preserves skolem vars
        obtain ⟨p, hp_mem, htv_p⟩ := List.mem_flatMap.mp hnew_prem
        simp only [BackwardSearchGoal.termVars, FactPattern.remapNewMetas_termVars,
          List.mem_map] at htv_p
        obtain ⟨tv', htv'_mem, htv'_eq⟩ := htv_p
        have htv'_is_skolem : tv' = .skolem name t := by
          cases tv' with
          | skolem => simpa [TermVar.remapNewMetas] using htv'_eq
          | metaVar => simp [TermVar.remapNewMetas] at htv'_eq; split at htv'_eq <;> simp at htv'_eq
          | concrete => simp [TermVar.remapNewMetas] at htv'_eq
        subst htv'_is_skolem
        have := htvs.2 _ (List.mem_flatMap.mpr ⟨p, hp_mem, htv'_mem⟩)
        rcases this with h | ⟨_, _, h⟩
        · exact Or.inr (hfp_in_goals _ h)
        · simp at h
      · -- Surviving goals' TermVars from eraseIdx
        apply Or.inr
        exact List.mem_flatMap.mpr (by
          obtain ⟨g, hg_mem, htv_g⟩ := List.mem_flatMap.mp hold_goal
          exact ⟨g, mem_of_mem_eraseIdx hg_mem, htv_g⟩)
    · contradiction
  · contradiction

/-- When performStep succeeds, each successor preserves skolemConsistentAC
    (follows from the broader skolemConsistentAll preservation). -/
private lemma performStep_preserves_skolemConsistentAC {Proto : Protocol}
    {s : @BackwardSearchState Proto}
    {goalIdx : Nat}
    {fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp)}
    {sr : StepResult s}
    (hPerf : performStep s goalIdx fseLookup = some sr)
    (hSCA : s.skolemConsistentAll)
    {succ : @BackwardSearchState Proto}
    (hSucc : succ ∈ sr.successors)
    : succ.skolemConsistentAC := by
  have hAll := performStep_preserves_skolemConsistentAll hPerf hSCA hSucc
  exact SkolemConsistent.of_sublist hAll (fun tv htv => List.mem_append_left _ htv)

/-- Replay a proof and produce a formal contradiction proof.
    Takes a validated ProofReplay (i.e., `validateReplay` returned `true`)
    and the action constraint invariant + skolem consistency, and produces
    a formal proof that the state contradicts all traces.

    Key idea: at each `.step`, we extract the StepResult from performStep
    and apply its soundness proof. At `.contradiction` leaves, we use
    actionContradiction_implies_unsat to show the opaque constraints
    are unsatisfiable. -/
theorem replayToProof {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp))
    (replay : ProofReplay)
    (hInv : ActionConstraintInvariant s)
    (hSC : s.skolemConsistentAll)
    (hwf : s.wf)
    (hValid : validateReplay s fseLookup hwf replay = true)
    : ∀ dt, s.contradicts dt := by
  induction replay generalizing s with
  | contradiction =>
    -- validateReplay returned true on .contradiction, so hasActionContradiction = true
    simp [validateReplay] at hValid
    have hSCAC : s.skolemConsistentAC :=
      SkolemConsistent.of_sublist hSC (fun tv htv => List.mem_append_left _ htv)
    have hunsat := actionContradiction_implies_unsat s hInv hSCAC hValid
    intro dt htraces hvalid tv hconst _v _hic
    exact absurd hconst (fun hc => hunsat dt tv htraces hvalid hc)
  | step goalIdx cont ih =>
    -- validateReplay for .step unfolds to a match on performStep
    simp only [validateReplay] at hValid
    -- Split on performStep result
    split at hValid
    · -- performStep returned some sr
      rename_i sr heq
      -- Split on sr.successors
      split at hValid
      · -- successors = [succ]
        rename_i succ hsucc
        have hSuccMem : succ ∈ sr.successors := by simp [hsucc]
        have hInv' : ActionConstraintInvariant succ :=
          performStep_preserves_actionInvariant heq hInv hSuccMem
        have hSC' : succ.skolemConsistentAll :=
          performStep_preserves_skolemConsistentAll heq hSC hSuccMem
        have hwf' : succ.wf :=
          performStep_preserves_wf hwf heq hSuccMem
        have hSuccProof := ih succ hInv' hSC' hwf' hValid
        exact sr.soundness hwf (fun s' hs' dt => by
          simp [hsucc] at hs'
          subst hs'
          exact hSuccProof dt)
      · -- successors ≠ [succ]
        contradiction
    · -- performStep returned none
      contradiction

-- ============================================================================
-- Bridge: From `contradicts` to Constraint Unsatisfiability
-- ============================================================================

/-- If all goals of a backward search state are implied by its constraints
    (under some valuation), and the state contradicts all valid detailed traces,
    then the constraints are unsatisfiable on all valid detailed traces.

    This is the key bridge lemma connecting backward search results back to
    security properties: the backward search proves `∀ dt, s.contradicts dt`,
    and this lemma converts that into `∀ dt, ¬(s.constraints dt tv)`,
    which means the negation of the security property is unsatisfiable. -/
theorem contradicts_implies_constraints_unsat {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (hcontradicts : ∀ dt, s.contradicts dt)
    (h_goals_implied : ∀ dt (tv : TermValuation),
      DetailedTraces (Proto := Proto) dt → DetailedValid dt → s.constraints dt tv →
      ∃ v : IndexValuation,
        (∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v) ∧
        ∀ g ∈ s.goals, g.toProp dt v tv) :
    ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt →
      ∀ tv, ¬s.constraints dt tv := by
  intro dt hdt hvalid tv hconst
  obtain ⟨v, hic, hgoals⟩ := h_goals_implied dt tv hdt hvalid hconst
  have hc := hcontradicts dt hdt hvalid tv hconst v hic
  obtain ⟨g, hg_mem, hg_neg⟩ := hc
  exact hg_neg (hgoals g hg_mem)

/-- End-to-end soundness bridge for the standard lemma pattern:
    a backward search state encoding `ante @ i → ∃ j, cons @ j` via its negation,
    with a single actionGoal using concrete TermVars.

    If the backward search proves `∀ dt, s.contradicts dt` for such a state,
    then the security property holds on all valid traces.

    This is the key theorem that closes the gap between:
    - **Step 1**: The security property `forallTraces Proto (ante @ i → ∃ j, cons @ j)`
    - **Step 2**: The backward search state encoding the negation

    The proof works because:
    1. The single actionGoal with concrete TermVars evaluates to `detailedAtIdx dt ante i`
       regardless of the term valuation (concrete terms ignore the valuation).
    2. The constraint also asserts `detailedAtIdx dt ante i`.
    3. So `contradicts` gives: constraints hold → ¬(detailedAtIdx dt ante i),
       which combined with the constraint yields `constraints → False`.
    4. This means `¬(¬∃ j, cons @ j) ∧ ante @ i)`, i.e., `ante @ i → ∃ j, cons @ j`.
    5. Lifting from `DetailedTrace` to `Trace` via conversion lemmas completes the proof. -/
theorem standard_lemma_soundness {Proto : Protocol}
    (ante cons : ActionFact) (i : Nat)
    (afp : ActionFactPattern)
    (h_afp : ∀ tv : TermValuation, afp.eval tv = ante)
    (s : @BackwardSearchState Proto)
    (h_constraints : s.constraints = fun dt _tv =>
      (¬∃ j, @detailedAtIdx Proto dt cons j) ∧ @detailedAtIdx Proto dt ante i)
    (h_goals : s.goals = [.actionGoal afp (.concrete i)])
    (h_ic : s.indexConstraints = [])
    (hcontradicts : ∀ dt, s.contradicts dt) :
    ∀ tr, Traces (Proto := Proto) tr → Valid (Proto := Proto) tr →
      atIdx Proto tr ante i → ∃ j, atIdx Proto tr cons j := by
  apply detailed_implication_implies_traces_implication
  intro dt hdt hvalid hante
  by_contra hnocons
  push_neg at hnocons
  -- The constraints hold on the detailed trace
  have hnocons_dt : ¬∃ j, @detailedAtIdx Proto dt cons j := by
    intro ⟨j, hj⟩
    exact hnocons j (by rw [← (Traces_has_DetailedTrace (DetailedTraces_to_Traces hdt)).choose_spec.2]; exact detailedAtIdx_to_atIdx hj)
  -- Apply contradicts with any term/index valuation
  have hc := hcontradicts dt hdt hvalid (fun _ => Term.Const "")
  rw [h_constraints] at hc
  specialize hc ⟨hnocons_dt, hante⟩ (fun _ => 0) (by simp [h_ic])
  -- The single goal is an actionGoal that evaluates to detailedAtIdx dt ante i
  rw [h_goals] at hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left] at hc
  simp only [BackwardSearchGoal.toProp, IndexVar.eval, h_afp] at hc
  exact hc hante
