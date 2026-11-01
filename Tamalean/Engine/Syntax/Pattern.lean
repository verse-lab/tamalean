module

public import Tamalean.Engine.Syntax.Signature

/-!
# Patterns: terms, facts, and actions with meta variables

Backward search manipulates *patterns* — terms/facts/actions containing meta
variables (`?0`, `?1`, …) whose values are determined during the search.

* `TermMetaId` names an unknown.  The meaning of metas is given by a
  `TermValuation : TermMetaId → GTerm TSig`; a pattern plus a valuation
  evaluates to a ground term/fact/action.
* `GTermPattern` mirrors `GTerm` with one extra leaf, `metaVar`: its other leaves are the
  names, fresh (`fresh n`) and public (`const s`), as Tamarin's terms have literals at the
  leaves, so that a closed term has one spelling (`GTerm.toPattern`).  There is
  deliberately **no skolem constructor**: universally quantified property
  variables are encoded as metas (refutation-style — the backward-search
  `contradicts` semantics quantifies over all valuations), keeping everything
  kernel-computable for `decide`/`rfl`-based validation.  Display names for
  metas, when needed, are a semantic-free side table.
* `GFactPattern`/`GActionPattern` mirror `GFact`/`GAction` with pattern
  arguments.

Definitions recursing through `GTermPattern`'s nested `List` use the
mutual-with-list-helper shape so that they compile structurally and reduce by
`rfl`/`decide` (well-founded definitions would not).
-/

@[expose] public section

namespace Tamalean.Core

-- ============================================================================
-- Meta variable IDs and valuations
-- ============================================================================

/-- Opaque ID for term meta variables.  A distinct type (not `Nat`) to prevent
mix-ups with trace-step indices and their meta variables. -/
structure TermMetaId where
  val : Nat
  deriving DecidableEq, Repr, Hashable, Ord

instance : LT TermMetaId := ⟨fun a b => a.val < b.val⟩
instance : DecidableRel (α := TermMetaId) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val))

-- `==` on TermMetaId goes through `DecidableEq`, which is lawful.
instance : LawfulBEq TermMetaId where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp

/-- Assignment of term meta variables to ground terms. -/
abbrev TermValuation (TSig : GTermSignature) := TermMetaId → GTerm TSig

-- ============================================================================
-- Term patterns
-- ============================================================================

/-- A term with meta variables at the leaves: mirrors `GTerm` plus `metaVar`.  Its other leaves
are the names: a fresh name (`fresh n`, `~n`) and a public name (`const s`, `'s'`). -/
inductive GTermPattern (TSig : GTermSignature) where
  | metaVar : TermMetaId → GTermPattern TSig
  | fresh : Nat → GTermPattern TSig
  | const : String → GTermPattern TSig
  | func : (f : TSig.FunSym) → (args : List (GTermPattern TSig)) → GTermPattern TSig

namespace GTermPattern

variable {TSig : GTermSignature}

-- `deriving DecidableEq` does not support nested inductives; write it manually
-- as mutual recursion with list equality (kernel-reduces, so `decide` works).
mutual

def decEq : (a b : GTermPattern TSig) → Decidable (a = b)
  | .metaVar i, .metaVar j =>
    if h : i = j then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .fresh n, .fresh m =>
    if h : n = m then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .const s, .const s' =>
    if h : s = s' then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .func f args, .func g bs =>
    if hf : f = g then
      match decEqList args bs with
      | isTrue hl => isTrue (by rw [hf, hl])
      | isFalse hl => isFalse (fun heq => by injection heq; contradiction)
    else isFalse (fun heq => by injection heq; contradiction)
  | .metaVar _, .fresh _ => isFalse (fun h => nomatch h)
  | .metaVar _, .const _ => isFalse (fun h => nomatch h)
  | .metaVar _, .func _ _ => isFalse (fun h => nomatch h)
  | .fresh _, .metaVar _ => isFalse (fun h => nomatch h)
  | .fresh _, .const _ => isFalse (fun h => nomatch h)
  | .fresh _, .func _ _ => isFalse (fun h => nomatch h)
  | .const _, .metaVar _ => isFalse (fun h => nomatch h)
  | .const _, .fresh _ => isFalse (fun h => nomatch h)
  | .const _, .func _ _ => isFalse (fun h => nomatch h)
  | .func _ _, .metaVar _ => isFalse (fun h => nomatch h)
  | .func _ _, .fresh _ => isFalse (fun h => nomatch h)
  | .func _ _, .const _ => isFalse (fun h => nomatch h)

def decEqList : (as bs : List (GTermPattern TSig)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match decEq a b, decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (fun heq => by injection heq; contradiction)
    | _, isFalse h2 => isFalse (fun heq => by injection heq; contradiction)
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)

end

instance : DecidableEq (GTermPattern TSig) := decEq

-- Custom induction principle for the nested inductive: the `func` case gets
-- the inductive hypothesis for every argument.
mutual

/-- Custom induction principle for the nested inductive. -/
theorem inductionOn {motive : GTermPattern TSig → Prop}
    (metaVar : ∀ id, motive (.metaVar id))
    (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ q ∈ args, motive q) → motive (.func f args)) :
    (p : GTermPattern TSig) → motive p
  | .metaVar id => metaVar id
  | .fresh n => fresh n
  | .const s => const s
  | .func f args => func f args (inductionOnList metaVar fresh const func args)

theorem inductionOnList {motive : GTermPattern TSig → Prop}
    (metaVar : ∀ id, motive (.metaVar id))
    (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ q ∈ args, motive q) → motive (.func f args)) :
    (ps : List (GTermPattern TSig)) → ∀ q ∈ ps, motive q
  | [], _, hq => nomatch hq
  | p :: ps, q, hq =>
    match List.mem_cons.mp hq with
    | Or.inl heq => heq ▸ inductionOn metaVar fresh const func p
    | Or.inr hmem => inductionOnList metaVar fresh const func ps q hmem

end

-- ----------------------------------------------------------------------------
-- Evaluation
-- ----------------------------------------------------------------------------

mutual

def eval : GTermPattern TSig → TermValuation TSig → GTerm TSig
  | .metaVar id, tv => tv id
  | .fresh n, _ => .fresh n
  | .const s, _ => .const s
  | .func f args, tv => .func f (evalList args tv)

def evalList : List (GTermPattern TSig) → TermValuation TSig → List (GTerm TSig)
  | [], _ => []
  | p :: ps, tv => eval p tv :: evalList ps tv

end

@[simp] theorem evalList_eq (ps : List (GTermPattern TSig)) (tv : TermValuation TSig) :
    evalList ps tv = ps.map (eval · tv) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [evalList, ih]

@[simp] theorem eval_metaVar (id : TermMetaId) (tv : TermValuation TSig) :
    (metaVar (TSig := TSig) id).eval tv = tv id := rfl

@[simp] theorem eval_fresh (n : Nat) (tv : TermValuation TSig) :
    (fresh (TSig := TSig) n).eval tv = .fresh n := rfl

@[simp] theorem eval_const (s : String) (tv : TermValuation TSig) :
    (const (TSig := TSig) s).eval tv = .const s := rfl

@[simp] theorem eval_func (f : TSig.FunSym) (args : List (GTermPattern TSig))
    (tv : TermValuation TSig) :
    (func f args).eval tv = .func f (args.map (eval · tv)) := by
  rw [show (func f args).eval tv = .func f (evalList args tv) from rfl, evalList_eq]

-- ----------------------------------------------------------------------------
-- Meta variables of a pattern
-- ----------------------------------------------------------------------------

mutual

def metas : GTermPattern TSig → List TermMetaId
  | .metaVar id => [id]
  | .fresh _ | .const _ => []
  | .func _ args => metasList args

def metasList : List (GTermPattern TSig) → List TermMetaId
  | [] => []
  | p :: ps => metas p ++ metasList ps

end

@[simp] theorem metasList_eq (ps : List (GTermPattern TSig)) :
    metasList ps = ps.flatMap metas := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [metasList, ih]

@[simp] theorem metas_metaVar (id : TermMetaId) :
    (metaVar (TSig := TSig) id).metas = [id] := rfl

@[simp] theorem metas_fresh (n : Nat) : (fresh (TSig := TSig) n).metas = [] := rfl

@[simp] theorem metas_const (s : String) : (const (TSig := TSig) s).metas = [] := rfl

@[simp] theorem metas_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).metas = args.flatMap metas := by
  rw [show (func f args).metas = metasList args from rfl, metasList_eq]

/-- Evaluation only depends on the valuation's values at the pattern's metas. -/
theorem eval_congr {tv₁ tv₂ : TermValuation TSig} :
    ∀ (p : GTermPattern TSig), (∀ id ∈ p.metas, tv₁ id = tv₂ id) →
      p.eval tv₁ = p.eval tv₂ := by
  intro p
  induction p using inductionOn with
  | metaVar id => intro h; exact h id (by simp)
  | fresh n => intro _; rfl
  | const s => intro _; rfl
  | func f args ih =>
    intro h
    simp only [eval_func]
    congr 1
    exact List.map_congr_left fun q hq =>
      ih q hq fun id hid => h id (by simp [List.mem_flatMap]; exact ⟨q, hq, hid⟩)

/-- Helper: pointwise `eval_congr` over an argument list. -/
theorem map_eval_congr {tv₁ tv₂ : TermValuation TSig} (args : List (GTermPattern TSig))
    (h : ∀ id ∈ args.flatMap metas, tv₁ id = tv₂ id) :
    args.map (eval · tv₁) = args.map (eval · tv₂) :=
  List.map_congr_left fun q hq =>
    eval_congr q fun id hid => h id (List.mem_flatMap.mpr ⟨q, hq, hid⟩)

-- ----------------------------------------------------------------------------
-- Meta bounds
-- ----------------------------------------------------------------------------

/-- All meta IDs in this pattern are below the (exclusive) bound. -/
def metaLt (p : GTermPattern TSig) (bound : TermMetaId) : Prop :=
  ∀ id ∈ p.metas, id < bound

instance (p : GTermPattern TSig) (bound : TermMetaId) : Decidable (p.metaLt bound) :=
  List.decidableBAll _ p.metas

theorem metaLt_mono {p : GTermPattern TSig} {b1 b2 : TermMetaId}
    (h : p.metaLt b1) (hle : b1.val ≤ b2.val) : p.metaLt b2 :=
  fun id hid => Nat.lt_of_lt_of_le (h id hid) hle

theorem eval_eq_of_metaLt {p : GTermPattern TSig} {bound : TermMetaId}
    (hlt : p.metaLt bound) (tv₁ tv₂ : TermValuation TSig)
    (heq : ∀ id : TermMetaId, id < bound → tv₁ id = tv₂ id) :
    p.eval tv₁ = p.eval tv₂ :=
  eval_congr p fun id hid => heq id (hlt id hid)

-- ----------------------------------------------------------------------------
-- Substitution
-- ----------------------------------------------------------------------------

mutual

/-- Substitute meta variables by patterns. -/
def subst (σ : TermMetaId → GTermPattern TSig) : GTermPattern TSig → GTermPattern TSig
  | .metaVar id => σ id
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func f (substList σ args)

def substList (σ : TermMetaId → GTermPattern TSig) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => subst σ p :: substList σ ps

end

@[simp] theorem substList_eq (σ : TermMetaId → GTermPattern TSig)
    (ps : List (GTermPattern TSig)) : substList σ ps = ps.map (subst σ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [substList, ih]

@[simp] theorem subst_metaVar (σ : TermMetaId → GTermPattern TSig) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).subst σ = σ id := rfl

@[simp] theorem subst_fresh (σ : TermMetaId → GTermPattern TSig) (n : Nat) :
    (fresh n).subst σ = .fresh n := rfl

@[simp] theorem subst_const (σ : TermMetaId → GTermPattern TSig) (s : String) :
    (const s).subst σ = .const s := rfl

@[simp] theorem subst_func (σ : TermMetaId → GTermPattern TSig) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).subst σ = .func f (args.map (subst σ)) := by
  rw [show (func f args).subst σ = .func f (substList σ args) from rfl, substList_eq]

/-- The key substitution lemma: evaluating a substituted pattern is evaluating
the original under the composed valuation. -/
theorem eval_subst (σ : TermMetaId → GTermPattern TSig) :
    ∀ (p : GTermPattern TSig) (tv : TermValuation TSig),
      (p.subst σ).eval tv = p.eval (fun id => (σ id).eval tv) := by
  intro p
  induction p using inductionOn with
  | metaVar id => intro tv; rfl
  | fresh n => intro tv; rfl
  | const s => intro tv; rfl
  | func f args ih =>
    intro tv
    simp only [subst_func, eval_func, List.map_map]
    congr 1
    exact List.map_congr_left fun q hq => ih q hq tv

-- ----------------------------------------------------------------------------
-- Syntactic pattern replacement (equation-directed rewriting of observations)
-- ----------------------------------------------------------------------------

mutual

/-- Replace every syntactic occurrence of `src` by `dst`. -/
def replaceP : GTermPattern TSig → GTermPattern TSig → GTermPattern TSig → GTermPattern TSig
  | p@(.func f args), src, dst =>
    if p = src then dst else .func f (replacePList args src dst)
  | p, src, dst => if p = src then dst else p

def replacePList : List (GTermPattern TSig) → GTermPattern TSig → GTermPattern TSig →
    List (GTermPattern TSig)
  | [], _, _ => []
  | p :: ps, src, dst => replaceP p src dst :: replacePList ps src dst

end

@[simp] theorem replacePList_eq (ps : List (GTermPattern TSig)) (src dst : GTermPattern TSig) :
    replacePList ps src dst = ps.map (replaceP · src dst) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [replacePList, ih]

/-- Replacing along an equation that holds under `tv` preserves evaluation. -/
theorem replaceP_eval {tv : TermValuation TSig} {src dst : GTermPattern TSig}
    (h : src.eval tv = dst.eval tv) :
    ∀ p : GTermPattern TSig, (p.replaceP src dst).eval tv = p.eval tv := by
  intro p
  induction p using inductionOn with
  | metaVar id =>
    by_cases hp : (metaVar id : GTermPattern TSig) = src
    · rw [show replaceP (.metaVar id) src dst = dst from by simp [replaceP, hp], ← h, ← hp]
    · rw [show replaceP (.metaVar id) src dst = .metaVar id from by simp [replaceP, hp]]
  | fresh n =>
    by_cases hp : (fresh n : GTermPattern TSig) = src
    · rw [show replaceP (.fresh n) src dst = dst from by simp [replaceP, hp], ← h, ← hp]
    · rw [show replaceP (.fresh n) src dst = .fresh n from by simp [replaceP, hp]]
  | const s =>
    by_cases hp : (const s : GTermPattern TSig) = src
    · rw [show replaceP (.const s) src dst = dst from by simp [replaceP, hp], ← h, ← hp]
    · rw [show replaceP (.const s) src dst = .const s from by simp [replaceP, hp]]
  | func f args ih =>
    by_cases hp : (func f args : GTermPattern TSig) = src
    · rw [show replaceP (.func f args) src dst = dst from by simp [replaceP, hp], ← h, ← hp]
    · rw [show replaceP (.func f args) src dst = .func f (replacePList args src dst) from by
        simp [replaceP, hp]]
      simp only [eval_func, replacePList_eq, List.map_map]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq

-- ----------------------------------------------------------------------------
-- Meta ID renaming (for source-local fresh metas, used by the backward kernel)
-- ----------------------------------------------------------------------------

/-- Shift every meta ID up by `offset`. -/
def offsetMeta (offset : Nat) (p : GTermPattern TSig) : GTermPattern TSig :=
  p.subst fun ⟨k⟩ => .metaVar ⟨k + offset⟩

/-- Shift only "new" metas (IDs < `newCount`) up by `offset`, leaving others
unchanged. -/
def remapNewMetas (offset newCount : Nat) (p : GTermPattern TSig) : GTermPattern TSig :=
  p.subst fun ⟨k⟩ => if k < newCount then .metaVar ⟨k + offset⟩ else .metaVar ⟨k⟩

-- ----------------------------------------------------------------------------
-- Well-formedness and printing
-- ----------------------------------------------------------------------------

mutual

/-- Every function symbol is applied to the declared number of arguments. -/
def wellFormed : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => args.length == TSig.funArity f && wellFormedList args

def wellFormedList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => wellFormed p && wellFormedList ps

end

@[simp] theorem wellFormedList_eq (ps : List (GTermPattern TSig)) :
    wellFormedList ps = ps.all wellFormed := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [wellFormedList, ih]

@[simp] theorem wellFormed_metaVar (id : TermMetaId) :
    (metaVar (TSig := TSig) id).wellFormed = true := rfl

@[simp] theorem wellFormed_fresh (n : Nat) : (fresh (TSig := TSig) n).wellFormed = true := rfl

@[simp] theorem wellFormed_const (s : String) : (const (TSig := TSig) s).wellFormed = true := rfl

@[simp] theorem wellFormed_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).wellFormed = (args.length == TSig.funArity f && args.all wellFormed) := by
  rw [show (func f args).wellFormed
        = (args.length == TSig.funArity f && wellFormedList args) from rfl,
      wellFormedList_eq]

mutual

/-- No destructor symbol occurs anywhere in the pattern (it cannot match or
produce a "stuck" destructor application).  See `GTermSignature.isDestructor`
for the stage-1 no-stuck-terms limitation this enforces. -/
def constructorOnly : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => !TSig.isDestructor f && constructorOnlyList args

def constructorOnlyList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => constructorOnly p && constructorOnlyList ps

end

@[simp] theorem constructorOnlyList_eq (ps : List (GTermPattern TSig)) :
    constructorOnlyList ps = ps.all constructorOnly := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [constructorOnlyList, ih]

@[simp] theorem constructorOnly_metaVar (id : TermMetaId) :
    (metaVar (TSig := TSig) id).constructorOnly = true := rfl

@[simp] theorem constructorOnly_fresh (n : Nat) :
    (fresh (TSig := TSig) n).constructorOnly = true := rfl

@[simp] theorem constructorOnly_const (s : String) :
    (const (TSig := TSig) s).constructorOnly = true := rfl

@[simp] theorem constructorOnly_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).constructorOnly = (!TSig.isDestructor f && args.all constructorOnly) := by
  rw [show (func f args).constructorOnly
        = (!TSig.isDestructor f && constructorOnlyList args) from rfl,
      constructorOnlyList_eq]

mutual

/-- `occursIn sub p`: the pattern `sub` occurs (syntactically) as a subterm of
`p`.  Used to check subterm convergence of rewrite rules. -/
def occursIn (sub : GTermPattern TSig) : GTermPattern TSig → Bool
  | .func f args => decide (sub = .func f args) || occursInList sub args
  | p => decide (sub = p)

def occursInList (sub : GTermPattern TSig) : List (GTermPattern TSig) → Bool
  | [] => false
  | p :: ps => occursIn sub p || occursInList sub ps

end

mutual

def toString : GTermPattern TSig → String
  | .metaVar id => s!"?{natNumeral id.val}"
  | .fresh n => s!"~{natNumeral n}"
  | .const s => s!"${s}"
  | .func f args => s!"{TSig.funName f}({joinSep ", " (toStringList args)})"

def toStringList : List (GTermPattern TSig) → List String
  | [] => []
  | p :: ps => toString p :: toStringList ps

end

instance : ToString (GTermPattern TSig) := ⟨toString⟩

end GTermPattern

-- ----------------------------------------------------------------------------
-- A ground term as a pattern
-- ----------------------------------------------------------------------------

namespace GTerm

variable {TSig : GTermSignature}

mutual

/-- **A ground term as a pattern**: its names are the pattern's leaves and its applications the
pattern's, so that it has no metavariable and is the one pattern of its value
(`eval_toPattern`). -/
def toPattern : GTerm TSig → GTermPattern TSig
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func f (toPatternList args)

/-- `toPattern` of every term of the list. -/
def toPatternList : List (GTerm TSig) → List (GTermPattern TSig)
  | [] => []
  | t :: ts => toPattern t :: toPatternList ts

end

@[simp] theorem toPatternList_eq (ts : List (GTerm TSig)) :
    toPatternList ts = ts.map toPattern := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [toPatternList, ih]

@[simp] theorem toPattern_fresh (n : Nat) : (fresh (TSig := TSig) n).toPattern = .fresh n := rfl

@[simp] theorem toPattern_const (s : String) : (const (TSig := TSig) s).toPattern = .const s := rfl

@[simp] theorem toPattern_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (func f args).toPattern = .func f (args.map toPattern) := by
  rw [show (func f args).toPattern = .func f (toPatternList args) from rfl, toPatternList_eq]

/-- **A ground term's pattern evaluates to the term**, under every valuation. -/
@[simp] theorem eval_toPattern (t : GTerm TSig) (tv : TermValuation TSig) :
    t.toPattern.eval tv = t := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [toPattern_func, GTermPattern.eval_func, List.map_map]
    congr 1
    exact (List.map_congr_left fun a ha => ih a ha).trans (List.map_id' args)

/-- A ground term's pattern has no metavariable. -/
@[simp] theorem metas_toPattern (t : GTerm TSig) : t.toPattern.metas = [] := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [toPattern_func, GTermPattern.metas_func, List.flatMap_map, List.flatMap_eq_nil_iff]
    exact ih

/-- A substitution leaves a ground term's pattern as it is. -/
@[simp] theorem subst_toPattern (σ : TermMetaId → GTermPattern TSig) (t : GTerm TSig) :
    t.toPattern.subst σ = t.toPattern := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [toPattern_func, GTermPattern.subst_func, List.map_map]
    congr 1
    exact List.map_congr_left fun a ha => ih a ha

@[simp] theorem wellFormed_toPattern (t : GTerm TSig) :
    t.toPattern.wellFormed = t.wellFormed := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    rw [toPattern_func, GTermPattern.wellFormed_func,
      show (func f args).wellFormed = (args.length == TSig.funArity f && wellFormedList args)
        from rfl, List.length_map]
    congr 1
    induction args with
    | nil => rfl
    | cons a as iha =>
      simp only [List.map_cons, List.all_cons, wellFormedList,
        ih a List.mem_cons_self, iha fun b hb => ih b (List.mem_cons_of_mem _ hb)]

@[simp] theorem constructorOnly_toPattern (t : GTerm TSig) :
    t.toPattern.constructorOnly = t.constructorOnly := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    rw [toPattern_func, GTermPattern.constructorOnly_func,
      show (func f args).constructorOnly = (!TSig.isDestructor f && constructorOnlyList args)
        from rfl]
    congr 1
    induction args with
    | nil => rfl
    | cons a as iha =>
      simp only [List.map_cons, List.all_cons, constructorOnlyList,
        ih a List.mem_cons_self, iha fun b hb => ih b (List.mem_cons_of_mem _ hb)]

end GTerm

/-- The action signature's term-pattern type. -/
abbrev GActionSignature.GTermPattern (Sig : GActionSignature) : Type :=
  Tamalean.Core.GTermPattern Sig.toGTermSignature

/-- The action signature's term-valuation type. -/
abbrev GActionSignature.TermValuation (Sig : GActionSignature) : Type :=
  Tamalean.Core.TermValuation Sig.toGTermSignature

/-- The protocol's term-pattern type. -/
abbrev GProtocolSignature.GTermPattern (Sig : GProtocolSignature) : Type :=
  Sig.toGActionSignature.GTermPattern

/-- The protocol's term-valuation type. -/
abbrev GProtocolSignature.TermValuation (Sig : GProtocolSignature) : Type :=
  Sig.toGActionSignature.TermValuation

-- ============================================================================
-- Fact patterns
-- ============================================================================

/-- A fact with pattern arguments: mirrors `GFact`. -/
inductive GFactPattern (Sig : GProtocolSignature) where
  | In : Sig.GTermPattern → GFactPattern Sig
  | Out : Sig.GTermPattern → GFactPattern Sig
  | Fr : Sig.GTermPattern → GFactPattern Sig
  | KD : Sig.GTermPattern → GFactPattern Sig
  | KU : Sig.GTermPattern → GFactPattern Sig
  | ProtoFact : (s : Sig.FactSym) → (args : List Sig.GTermPattern) → GFactPattern Sig
  deriving DecidableEq

namespace GFactPattern

variable {Sig : GProtocolSignature}

def eval (fp : GFactPattern Sig) (tv : Sig.TermValuation) : GFact Sig :=
  match fp with
  | .In t => .In (t.eval tv)
  | .Out t => .Out (t.eval tv)
  | .Fr t => .Fr (t.eval tv)
  | .KD t => .KD (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .ProtoFact s args => .ProtoFact s (args.map (·.eval tv))

/-- Embed a ground fact as a pattern (`GTerm.toPattern`). -/
def ofFact : GFact Sig → GFactPattern Sig
  | .In t => .In t.toPattern
  | .Out t => .Out t.toPattern
  | .Fr t => .Fr t.toPattern
  | .KD t => .KD t.toPattern
  | .KU t => .KU t.toPattern
  | .ProtoFact s args => .ProtoFact s (args.map GTerm.toPattern)

@[simp] theorem eval_ofFact (f : GFact Sig) (tv : Sig.TermValuation) :
    (ofFact f).eval tv = f := by
  cases f <;> simp [ofFact, eval, List.map_map, Function.comp_def]

def metas : GFactPattern Sig → List TermMetaId
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.metas
  | .ProtoFact _ args => args.flatMap GTermPattern.metas

@[simp] theorem metas_In (t : Sig.GTermPattern) : (In t).metas = t.metas := rfl
@[simp] theorem metas_Out (t : Sig.GTermPattern) : (Out t).metas = t.metas := rfl
@[simp] theorem metas_Fr (t : Sig.GTermPattern) : (Fr t).metas = t.metas := rfl
@[simp] theorem metas_KD (t : Sig.GTermPattern) : (KD t).metas = t.metas := rfl
@[simp] theorem metas_KU (t : Sig.GTermPattern) : (KU t).metas = t.metas := rfl
@[simp] theorem metas_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).metas = args.flatMap GTermPattern.metas := rfl

/-- All meta IDs in this pattern are below the (exclusive) bound. -/
def metaLt (fp : GFactPattern Sig) (bound : TermMetaId) : Prop :=
  ∀ id ∈ fp.metas, id < bound

instance (fp : GFactPattern Sig) (bound : TermMetaId) : Decidable (fp.metaLt bound) :=
  List.decidableBAll _ fp.metas

theorem metaLt_mono {fp : GFactPattern Sig} {b1 b2 : TermMetaId}
    (h : fp.metaLt b1) (hle : b1.val ≤ b2.val) : fp.metaLt b2 :=
  fun id hid => Nat.lt_of_lt_of_le (h id hid) hle

/-- Evaluation only depends on the valuation's values at the pattern's metas. -/
theorem eval_congr {tv₁ tv₂ : Sig.TermValuation} (fp : GFactPattern Sig)
    (h : ∀ id ∈ fp.metas, tv₁ id = tv₂ id) : fp.eval tv₁ = fp.eval tv₂ := by
  cases fp with
  | In t => exact congrArg GFact.In (GTermPattern.eval_congr t h)
  | Out t => exact congrArg GFact.Out (GTermPattern.eval_congr t h)
  | Fr t => exact congrArg GFact.Fr (GTermPattern.eval_congr t h)
  | KD t => exact congrArg GFact.KD (GTermPattern.eval_congr t h)
  | KU t => exact congrArg GFact.KU (GTermPattern.eval_congr t h)
  | ProtoFact s args =>
    exact congrArg (GFact.ProtoFact s) (GTermPattern.map_eval_congr args h)

theorem eval_eq_of_metaLt {fp : GFactPattern Sig} {bound : TermMetaId}
    (hlt : fp.metaLt bound) (tv₁ tv₂ : Sig.TermValuation)
    (heq : ∀ id : TermMetaId, id < bound → tv₁ id = tv₂ id) :
    fp.eval tv₁ = fp.eval tv₂ :=
  eval_congr fp fun id hid => heq id (hlt id hid)

def subst (σ : TermMetaId → Sig.GTermPattern) : GFactPattern Sig → GFactPattern Sig
  | .In t => .In (t.subst σ)
  | .Out t => .Out (t.subst σ)
  | .Fr t => .Fr (t.subst σ)
  | .KD t => .KD (t.subst σ)
  | .KU t => .KU (t.subst σ)
  | .ProtoFact s args => .ProtoFact s (args.map (·.subst σ))

/-- Replace every occurrence of one term subpattern in a fact pattern. -/
def replaceP (fp : GFactPattern Sig) (src dst : Sig.GTermPattern) : GFactPattern Sig :=
  match fp with
  | .In t => .In (t.replaceP src dst)
  | .Out t => .Out (t.replaceP src dst)
  | .Fr t => .Fr (t.replaceP src dst)
  | .KD t => .KD (t.replaceP src dst)
  | .KU t => .KU (t.replaceP src dst)
  | .ProtoFact s args => .ProtoFact s (args.map (GTermPattern.replaceP · src dst))

theorem replaceP_eval {tv : Sig.TermValuation} {src dst : Sig.GTermPattern}
    (h : src.eval tv = dst.eval tv) (fp : GFactPattern Sig) :
    (fp.replaceP src dst).eval tv = fp.eval tv := by
  cases fp <;> simp [replaceP, eval, List.map_map, Function.comp_def,
    GTermPattern.replaceP_eval h]

theorem eval_subst (σ : TermMetaId → Sig.GTermPattern) (fp : GFactPattern Sig)
    (tv : Sig.TermValuation) :
    (fp.subst σ).eval tv = fp.eval (fun id => (σ id).eval tv) := by
  cases fp <;> simp [subst, eval, List.map_map, GTermPattern.eval_subst]

/-- Fact symbols applied to the declared number of arguments, with all argument
patterns themselves well-formed. -/
def wellFormed : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.wellFormed
  | .ProtoFact s args =>
    args.length == Sig.factArity s && args.all GTermPattern.wellFormed

@[simp] theorem wellFormed_In (t : Sig.GTermPattern) : (In t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_Out (t : Sig.GTermPattern) : (Out t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_Fr (t : Sig.GTermPattern) : (Fr t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_KD (t : Sig.GTermPattern) : (KD t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_KU (t : Sig.GTermPattern) : (KU t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).wellFormed
      = (args.length == Sig.factArity s && args.all GTermPattern.wellFormed) := rfl

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.constructorOnly
  | .ProtoFact _ args => args.all GTermPattern.constructorOnly

@[simp] theorem constructorOnly_In (t : Sig.GTermPattern) :
    (In t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_Out (t : Sig.GTermPattern) :
    (Out t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_Fr (t : Sig.GTermPattern) :
    (Fr t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_KD (t : Sig.GTermPattern) :
    (KD t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_KU (t : Sig.GTermPattern) :
    (KU t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).constructorOnly = args.all GTermPattern.constructorOnly := rfl

def toString : GFactPattern Sig → String
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .ProtoFact s args =>
    s!"{Sig.factName s}({joinSep ", " (args.map GTermPattern.toString)})"

instance : ToString (GFactPattern Sig) := ⟨toString⟩

end GFactPattern

-- ============================================================================
-- Action patterns
-- ============================================================================

/-- An action fact with pattern arguments: mirrors `GAction`. -/
inductive GActionPattern (Sig : GActionSignature) where
  /-- The built-in freshness action (`GAction.Fresh`), logged by the attacker's `fr` rule. -/
  | Fresh : Sig.GTermPattern → GActionPattern Sig
  | K : Sig.GTermPattern → GActionPattern Sig
  | KU : Sig.GTermPattern → GActionPattern Sig
  | ProtoAction : (a : Sig.ActionSym) → (args : List Sig.GTermPattern) → GActionPattern Sig
  deriving DecidableEq

namespace GActionPattern

variable {Sig : GActionSignature}

def eval (ap : GActionPattern Sig) (tv : Sig.TermValuation) : GAction Sig :=
  match ap with
  | .Fresh t => .Fresh (t.eval tv)
  | .K t => .K (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .ProtoAction a args => .ProtoAction a (args.map (·.eval tv))

/-- Embed a ground action as a pattern (`GTerm.toPattern`). -/
def ofAction : GAction Sig → GActionPattern Sig
  | .Fresh t => .Fresh t.toPattern
  | .K t => .K t.toPattern
  | .KU t => .KU t.toPattern
  | .ProtoAction a args => .ProtoAction a (args.map GTerm.toPattern)

@[simp] theorem eval_ofAction (a : GAction Sig) (tv : Sig.TermValuation) :
    (ofAction a).eval tv = a := by
  cases a <;> simp [ofAction, eval, List.map_map, Function.comp_def]

def metas : GActionPattern Sig → List TermMetaId
  | .Fresh t | .K t | .KU t => t.metas
  | .ProtoAction _ args => args.flatMap GTermPattern.metas

@[simp] theorem metas_Fresh (t : Sig.GTermPattern) : (Fresh t).metas = t.metas := rfl
@[simp] theorem metas_K (t : Sig.GTermPattern) : (K t).metas = t.metas := rfl
@[simp] theorem metas_KU (t : Sig.GTermPattern) : (KU t).metas = t.metas := rfl
@[simp] theorem metas_ProtoAction (a : Sig.ActionSym) (args : List Sig.GTermPattern) :
    (ProtoAction a args).metas = args.flatMap GTermPattern.metas := rfl

/-- All meta IDs in this pattern are below the (exclusive) bound. -/
def metaLt (ap : GActionPattern Sig) (bound : TermMetaId) : Prop :=
  ∀ id ∈ ap.metas, id < bound

instance (ap : GActionPattern Sig) (bound : TermMetaId) : Decidable (ap.metaLt bound) :=
  List.decidableBAll _ ap.metas

theorem metaLt_mono {ap : GActionPattern Sig} {b1 b2 : TermMetaId}
    (h : ap.metaLt b1) (hle : b1.val ≤ b2.val) : ap.metaLt b2 :=
  fun id hid => Nat.lt_of_lt_of_le (h id hid) hle

/-- Evaluation only depends on the valuation's values at the pattern's metas. -/
theorem eval_congr {tv₁ tv₂ : Sig.TermValuation} (ap : GActionPattern Sig)
    (h : ∀ id ∈ ap.metas, tv₁ id = tv₂ id) : ap.eval tv₁ = ap.eval tv₂ := by
  cases ap with
  | Fresh t => exact congrArg GAction.Fresh (GTermPattern.eval_congr t h)
  | K t => exact congrArg GAction.K (GTermPattern.eval_congr t h)
  | KU t => exact congrArg GAction.KU (GTermPattern.eval_congr t h)
  | ProtoAction a args =>
    exact congrArg (GAction.ProtoAction a) (GTermPattern.map_eval_congr args h)

theorem eval_eq_of_metaLt {ap : GActionPattern Sig} {bound : TermMetaId}
    (hlt : ap.metaLt bound) (tv₁ tv₂ : Sig.TermValuation)
    (heq : ∀ id : TermMetaId, id < bound → tv₁ id = tv₂ id) :
    ap.eval tv₁ = ap.eval tv₂ :=
  eval_congr ap fun id hid => heq id (hlt id hid)

def subst (σ : TermMetaId → Sig.GTermPattern) : GActionPattern Sig → GActionPattern Sig
  | .Fresh t => .Fresh (t.subst σ)
  | .K t => .K (t.subst σ)
  | .KU t => .KU (t.subst σ)
  | .ProtoAction a args => .ProtoAction a (args.map (·.subst σ))

theorem eval_subst (σ : TermMetaId → Sig.GTermPattern) (ap : GActionPattern Sig)
    (tv : Sig.TermValuation) :
    (ap.subst σ).eval tv = ap.eval (fun id => (σ id).eval tv) := by
  cases ap <;> simp [subst, eval, List.map_map, GTermPattern.eval_subst]

/-- Replace every syntactic occurrence of `src` by `dst` in the argument terms. -/
def replaceP (ap : GActionPattern Sig) (src dst : Sig.GTermPattern) : GActionPattern Sig :=
  match ap with
  | .Fresh t => .Fresh (t.replaceP src dst)
  | .K t => .K (t.replaceP src dst)
  | .KU t => .KU (t.replaceP src dst)
  | .ProtoAction a args => .ProtoAction a (args.map (GTermPattern.replaceP · src dst))

/-- Replacing along an equation that holds under `tv` preserves evaluation. -/
theorem replaceP_eval {tv : Sig.TermValuation} {src dst : Sig.GTermPattern}
    (h : src.eval tv = dst.eval tv) (ap : GActionPattern Sig) :
    (ap.replaceP src dst).eval tv = ap.eval tv := by
  cases ap <;> simp [replaceP, eval, List.map_map, Function.comp_def,
    GTermPattern.replaceP_eval h]

/-- Action symbols applied to the declared number of arguments, with all
argument patterns themselves well-formed. -/
def wellFormed : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.wellFormed
  | .ProtoAction a args =>
    args.length == Sig.actionArity a && args.all GTermPattern.wellFormed

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.constructorOnly
  | .ProtoAction _ args => args.all GTermPattern.constructorOnly

@[simp] theorem constructorOnly_Fresh (t : Sig.GTermPattern) :
    (Fresh t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_K (t : Sig.GTermPattern) :
    (K t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_KU (t : Sig.GTermPattern) :
    (KU t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_ProtoAction (a : Sig.ActionSym) (args : List Sig.GTermPattern) :
    (ProtoAction a args).constructorOnly = args.all GTermPattern.constructorOnly := rfl

/-- Printed as `GAction.toString` prints actions: the built-in `Fresh` as `FreshBuiltin(t)`. -/
def toString : GActionPattern Sig → String
  | .Fresh t => s!"FreshBuiltin({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .ProtoAction a args =>
    s!"{Sig.actionName a}({joinSep ", " (args.map GTermPattern.toString)})"

instance : ToString (GActionPattern Sig) := ⟨toString⟩

end GActionPattern

end Tamalean.Core
