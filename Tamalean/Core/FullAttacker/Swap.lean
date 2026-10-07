import Tamalean.Core.FullAttacker.RenamingInvarianceSound
import Tamalean.Core.Normalized.WellFormed

/-!
# Swapping the stuck terms of a trace with stand-ins

The bridge to the full attacker, which also applies destructors, turns a trace of the full
registry into one of the registry by exchanging every stuck term it builds, such as `sdec('a', 'b')`,
with a *stand-in*: a public constant used nowhere else, which the registry's attacker builds with
`pub`.  This file defines the exchange and proves its laws.

**Stand-ins** (`standInName N i`): the stand-in number `i` above the bound `N` is the constant made
of `N + i` copies of one character.  Two stand-ins have different lengths, and each is at least
`N` long; so when `N` exceeds the length of every constant of the trace, of the rules and of the
formula (`GTerm.constBound`, `GProtocolRule.constBound`), the stand-ins occur nowhere else.

**The swap** (`GTerm.swapStuck L N`), for a list `L` of stuck terms (applications of a destructor,
in normal form, without duplicates: `StuckList`): the entry `L[i]` becomes the stand-in number `i`
and that stand-in becomes `L[i]`; every other constant, fresh name and destructor application is
left alone; the swap goes down through every other application.  It is an involution of all terms
(`swapStuck_swapStuck`), fixes fresh names and the constructor-only terms whose constants are
shorter than `N` (`swapStuck_id`), commutes with every constructor (`swapStuck_ctor`), and maps
normal forms to normal forms under a carrier that is structural at constructors
(`swapStuck_normal`).  So it is a renaming of normal forms (`swapRenaming`, a `NormalRenaming`), the
interface under which a formula that meets the bridge's side condition keeps its value
(`TraceFormula.evalT_congr_renaming`).

**What a rule step needs** (`GFactPattern.evalT_swapStuck`, `GActionPattern.evalT_swapStuck`,
`GTermCondition.evalT_swapStuck`): a constructor-only rule fired at the swapped normal valuation has
the swapped premises, actions and conclusions, and its side conditions still hold, when the
constants of its patterns and the constants its side conditions read are shorter than `N`.
-/

namespace Tamalean.Core

/-! ## Stand-in names -/

/-- **The name of the stand-in number `i` above the bound `N`**: `N + i` copies of one character.
Stand-ins with different numbers have different lengths, and each is at least `N` long, so it is
none of the constants shorter than `N`. -/
def standInName (N i : Nat) : String := String.ofList (List.replicate (N + i) '#')

@[simp] theorem standInName_length (N i : Nat) : (standInName N i).length = N + i := by
  simp [standInName, String.length_ofList]

theorem standInName_injective {N i j : Nat} (h : standInName N i = standInName N j) : i = j := by
  have := congrArg String.length h
  simp only [standInName_length] at this
  omega

/-- The number of a stand-in name above `N`, if the name is one. -/
def standInIdx? (N : Nat) (c : String) : Option Nat :=
  if N ≤ c.length ∧ c = standInName N (c.length - N) then some (c.length - N) else none

theorem standInIdx?_standInName (N i : Nat) : standInIdx? N (standInName N i) = some i := by
  have h : N + i - N = i := by omega
  simp [standInIdx?, h]

theorem eq_standInName_of_standInIdx? {N i : Nat} {c : String} (h : standInIdx? N c = some i) :
    c = standInName N i := by
  unfold standInIdx? at h
  split at h
  · rename_i hc
    cases h
    exact hc.2
  · cases h

theorem standInIdx?_of_length_lt {N : Nat} {c : String} (h : c.length < N) :
    standInIdx? N c = none := by
  unfold standInIdx?
  split
  · rename_i hc
    exact absurd hc.1 (by omega)
  · rfl

/-- An entry of a list of numbers is at most their sum. -/
theorem le_sum_of_mem_nat {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega

/-! ## Bounds on the constants of terms, patterns and rules -/

section Bounds

variable {TSig : GTermSignature}

mutual

/-- **A bound on the constants of a term**: every constant occurring in it is shorter
(`GTerm.length_lt_constBound`). -/
def GTerm.constBound : GTerm TSig → Nat
  | .fresh _ => 0
  | .const c => c.length + 1
  | .func _ args => GTerm.constBoundList args

def GTerm.constBoundList : List (GTerm TSig) → Nat
  | [] => 0
  | t :: ts => GTerm.constBound t + GTerm.constBoundList ts

end

@[simp] theorem GTerm.constBoundList_eq (ts : List (GTerm TSig)) :
    GTerm.constBoundList ts = (ts.map GTerm.constBound).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [GTerm.constBoundList, ih]

@[simp] theorem GTerm.constBound_fresh (n : Nat) : (GTerm.fresh (TSig := TSig) n).constBound = 0 :=
  rfl

@[simp] theorem GTerm.constBound_const (c : String) :
    (GTerm.const (TSig := TSig) c).constBound = c.length + 1 := rfl

@[simp] theorem GTerm.constBound_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (GTerm.func f args).constBound = (args.map GTerm.constBound).sum := by
  rw [show (GTerm.func f args).constBound = GTerm.constBoundList args from rfl,
    GTerm.constBoundList_eq]

theorem GTerm.constBound_le_of_mem {f : TSig.FunSym} {args : List (GTerm TSig)} {a : GTerm TSig}
    (ha : a ∈ args) : a.constBound ≤ (GTerm.func f args).constBound := by
  rw [GTerm.constBound_func]
  exact le_sum_of_mem_nat (List.mem_map_of_mem ha)

/-- Every constant of a term is shorter than its bound. -/
theorem GTerm.length_lt_constBound {c : String} {t : GTerm TSig}
    (h : (GTerm.const c).IsSubterm t) : c.length < t.constBound := by
  generalize hs : GTerm.const (TSig := TSig) c = s at h
  induction h with
  | refl => subst hs; simp
  | func ha _ ih => exact Nat.lt_of_lt_of_le ih (GTerm.constBound_le_of_mem ha)

mutual

/-- A bound on the constants of a pattern's concrete parts. -/
def GTermPattern.constBound : GTermPattern TSig → Nat
  | .metaVar _ => 0
  | .concrete t => t.constBound
  | .func _ args => GTermPattern.constBoundList args

def GTermPattern.constBoundList : List (GTermPattern TSig) → Nat
  | [] => 0
  | p :: ps => GTermPattern.constBound p + GTermPattern.constBoundList ps

end

@[simp] theorem GTermPattern.constBoundList_eq (ps : List (GTermPattern TSig)) :
    GTermPattern.constBoundList ps = (ps.map GTermPattern.constBound).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [GTermPattern.constBoundList, ih]

@[simp] theorem GTermPattern.constBound_metaVar (x : TermMetaId) :
    (GTermPattern.metaVar (TSig := TSig) x).constBound = 0 := rfl

@[simp] theorem GTermPattern.constBound_concrete (t : GTerm TSig) :
    (GTermPattern.concrete t).constBound = t.constBound := rfl

@[simp] theorem GTermPattern.constBound_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).constBound = (args.map GTermPattern.constBound).sum := by
  rw [show (GTermPattern.func f args).constBound = GTermPattern.constBoundList args from rfl,
    GTermPattern.constBoundList_eq]

theorem GTermPattern.constBound_le_of_mem {f : TSig.FunSym} {args : List (GTermPattern TSig)}
    {p : GTermPattern TSig} (hp : p ∈ args) :
    p.constBound ≤ (GTermPattern.func f args).constBound := by
  rw [GTermPattern.constBound_func]
  exact le_sum_of_mem_nat (List.mem_map_of_mem hp)

/-- The pattern of a side condition. -/
def GTermCondition.pattern : GTermCondition TSig → GTermPattern TSig
  | .isFresh p | .isConst p => p

theorem GTermCondition.metas_eq (c : GTermCondition TSig) : c.metas = c.pattern.metas := by
  cases c <;> rfl

end Bounds

section RuleBounds

variable {Sig : GProtocolSignature}

/-- A bound on the constants of a fact pattern. -/
def GFactPattern.constBound : GFactPattern Sig → Nat
  | .In p | .Out p | .Fr p | .KD p | .KU p => p.constBound
  | .ProtoFact _ args => (args.map GTermPattern.constBound).sum

/-- A bound on the constants of an action pattern. -/
def GActionPattern.constBound {ASig : GActionSignature} : GActionPattern ASig → Nat
  | .Fresh p | .K p | .KU p => p.constBound
  | .ProtoAction _ args => (args.map GTermPattern.constBound).sum

/-- **A bound on the constants of a rule**: of its premises, actions, conclusions and side
conditions. -/
def GProtocolRule.constBound (r : GProtocolRule Sig) : Nat :=
  (r.premises.map GFactPattern.constBound).sum + (r.actions.map GActionPattern.constBound).sum +
    (r.conclusions.map GFactPattern.constBound).sum +
    (r.sideConditions.map (·.pattern.constBound)).sum

variable {r : GProtocolRule Sig}

theorem GProtocolRule.constBound_premise {F : GFactPattern Sig} (h : F ∈ r.premises) :
    F.constBound ≤ r.constBound := by
  have := le_sum_of_mem_nat (List.mem_map_of_mem (f := GFactPattern.constBound) h)
  unfold GProtocolRule.constBound
  omega

theorem GProtocolRule.constBound_action {A : GActionPattern Sig} (h : A ∈ r.actions) :
    A.constBound ≤ r.constBound := by
  have := le_sum_of_mem_nat (List.mem_map_of_mem (f := GActionPattern.constBound) h)
  unfold GProtocolRule.constBound
  omega

theorem GProtocolRule.constBound_conclusion {F : GFactPattern Sig} (h : F ∈ r.conclusions) :
    F.constBound ≤ r.constBound := by
  have := le_sum_of_mem_nat (List.mem_map_of_mem (f := GFactPattern.constBound) h)
  unfold GProtocolRule.constBound
  omega

theorem GProtocolRule.constBound_sideCondition {c : GTermCondition Sig.toGTermSignature}
    (h : c ∈ r.sideConditions) : c.pattern.constBound ≤ r.constBound := by
  have := le_sum_of_mem_nat (List.mem_map_of_mem (f := fun c : GTermCondition _ =>
    c.pattern.constBound) h)
  unfold GProtocolRule.constBound
  omega

end RuleBounds

/-! ## The swap -/

section Swap

variable {TSig : GTermSignature}

mutual

/-- **The swap of the stuck terms `L` with their stand-ins above `N`**: the entry `L[i]` becomes
the constant `standInName N i`, and that constant becomes `L[i]`; the swap goes down through every
application of a symbol that is not a destructor, and leaves every other term alone. -/
def GTerm.swapStuck (L : List (GTerm TSig)) (N : Nat) : GTerm TSig → GTerm TSig
  | .fresh n => .fresh n
  | .const c =>
      match standInIdx? N c with
      | some i => L.getD i (.const c)
      | none => .const c
  | .func f args =>
      if TSig.isDestructor f then
        if GTerm.func f args ∈ L then .const (standInName N (L.idxOf (GTerm.func f args)))
        else .func f args
      else .func f (GTerm.swapStuckList L N args)

def GTerm.swapStuckList (L : List (GTerm TSig)) (N : Nat) :
    List (GTerm TSig) → List (GTerm TSig)
  | [] => []
  | t :: ts => GTerm.swapStuck L N t :: GTerm.swapStuckList L N ts

end

namespace GTerm

variable {L : List (GTerm TSig)} {N : Nat}

@[simp] theorem swapStuckList_eq (ts : List (GTerm TSig)) :
    swapStuckList L N ts = ts.map (swapStuck L N) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [swapStuckList, ih]

@[simp] theorem swapStuck_fresh (n : Nat) : swapStuck L N (.fresh n) = .fresh n := rfl

/-- The swap commutes with every symbol that is not a destructor. -/
theorem swapStuck_ctor {f : TSig.FunSym} (hf : TSig.isDestructor f = false)
    (args : List (GTerm TSig)) :
    swapStuck L N (.func f args) = .func f (args.map (swapStuck L N)) := by
  simp [swapStuck, hf]

theorem swapStuck_dtor_mem {f : TSig.FunSym} {args : List (GTerm TSig)}
    (hf : TSig.isDestructor f = true) (h : GTerm.func f args ∈ L) :
    swapStuck L N (.func f args) = .const (standInName N (L.idxOf (GTerm.func f args))) := by
  simp [swapStuck, hf, h]

theorem swapStuck_dtor_not_mem {f : TSig.FunSym} {args : List (GTerm TSig)}
    (hf : TSig.isDestructor f = true) (h : GTerm.func f args ∉ L) :
    swapStuck L N (.func f args) = .func f args := by
  simp [swapStuck, hf, h]

/-- A constant shorter than `N` is no stand-in: the swap fixes it. -/
theorem swapStuck_const_of_length_lt {c : String} (h : c.length < N) :
    swapStuck L N (.const c) = .const c := by
  simp [swapStuck, standInIdx?_of_length_lt h]

/-- The stand-in number `i` becomes `L[i]`. -/
theorem swapStuck_standIn {i : Nat} (hi : i < L.length) :
    swapStuck L N (.const (standInName N i)) = L[i] := by
  simp [swapStuck, standInIdx?_standInName, List.getD_eq_getElem?_getD, hi]

/-- A constant that is no stand-in of an entry of `L` stays. -/
theorem swapStuck_const_of_not_standIn {c : String}
    (h : ∀ i, i < L.length → c ≠ standInName N i) : swapStuck L N (.const c) = .const c := by
  cases hc : standInIdx? N c with
  | none => simp [swapStuck, hc]
  | some i =>
      have hi : ¬ i < L.length := fun hi => h i hi (eq_standInName_of_standInIdx? hc)
      simp [swapStuck, hc, List.getD_eq_getElem?_getD, hi]

/-- Every entry of `L` is an application of a destructor. -/
def StuckHeads (L : List (GTerm TSig)) : Prop :=
  ∀ u ∈ L, ∃ d args, u = .func d args ∧ TSig.isDestructor d = true

/-- An entry of `L` becomes its stand-in. -/
theorem swapStuck_of_mem (hL : StuckHeads L) {u : GTerm TSig} (hu : u ∈ L) :
    swapStuck L N u = .const (standInName N (L.idxOf u)) := by
  obtain ⟨d, args, rfl, hd⟩ := hL _ hu
  exact swapStuck_dtor_mem hd hu

/-- **The swap is an involution** of all terms. -/
theorem swapStuck_swapStuck (hnd : L.Nodup) (hL : StuckHeads L) :
    ∀ t, swapStuck L N (swapStuck L N t) = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const c =>
      cases hc : standInIdx? N c with
      | none => simp [swapStuck, hc]
      | some i =>
          have hci := eq_standInName_of_standInIdx? hc
          by_cases hi : i < L.length
          · have h1 : swapStuck L N (.const c) = L[i] := by
              subst hci
              exact swapStuck_standIn hi
            rw [h1, swapStuck_of_mem hL (List.getElem_mem hi), List.Nodup.idxOf_getElem hnd i hi,
              hci]
          · have h1 : swapStuck L N (.const c) = .const c := by
              simp [swapStuck, hc, List.getD_eq_getElem?_getD, hi]
            rw [h1, h1]
  | func f args ih =>
      cases hf : TSig.isDestructor f with
      | false =>
          rw [swapStuck_ctor hf, swapStuck_ctor hf, List.map_map]
          congr 1
          conv_rhs => rw [← List.map_id args]
          exact List.map_congr_left fun a ha => ih a ha
      | true =>
          by_cases hm : GTerm.func f args ∈ L
          · have hk : L.idxOf (GTerm.func f args) < L.length := List.idxOf_lt_length_of_mem hm
            rw [swapStuck_dtor_mem hf hm, swapStuck_standIn hk, List.getElem_idxOf hk]
          · rw [swapStuck_dtor_not_mem hf hm, swapStuck_dtor_not_mem hf hm]

/-- **The swap is injective.** -/
theorem swapStuck_injective (hnd : L.Nodup) (hL : StuckHeads L) :
    Function.Injective (swapStuck L N) :=
  Function.LeftInverse.injective (swapStuck_swapStuck hnd hL)

/-- **The swap fixes every constructor-only term whose constants are shorter than `N`.** -/
theorem swapStuck_id :
    ∀ t : GTerm TSig, t.constructorOnly = true → t.constBound ≤ N → swapStuck L N t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intros; rfl
  | const c =>
      intro _ hb
      exact swapStuck_const_of_length_lt (by simp at hb; omega)
  | func f args ih =>
      intro hco hb
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      have hf : TSig.isDestructor f = false := by simpa using hco.1
      rw [swapStuck_ctor hf]
      congr 1
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left fun a ha =>
        ih a ha (hco.2 a ha) (le_trans (GTerm.constBound_le_of_mem ha) hb)

end GTerm

/-- **The swap commutes with evaluating a constructor-only pattern** whose constants are shorter
than `N`. -/
theorem GTermPattern.eval_swapStuck {L : List (GTerm TSig)} {N : Nat} :
    ∀ p : GTermPattern TSig, p.constructorOnly = true → p.constBound ≤ N →
      ∀ σ : TermValuation TSig,
        p.eval (fun x => GTerm.swapStuck L N (σ x)) = GTerm.swapStuck L N (p.eval σ) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => intros; rfl
  | concrete t =>
      intro hco hb σ
      exact (GTerm.swapStuck_id t hco hb).symm
  | func f args ih =>
      intro hco hb σ
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      have hf : TSig.isDestructor f = false := by simpa using hco.1
      rw [GTermPattern.eval_func, GTermPattern.eval_func, GTerm.swapStuck_ctor hf, List.map_map]
      congr 1
      exact List.map_congr_left fun q hq =>
        ih q hq (hco.2 q hq) (le_trans (GTermPattern.constBound_le_of_mem hq) hb) σ

end Swap

/-! ## Stuck lists, and the renaming of normal forms -/

section Renaming

variable {Sig : GProtocolSignature}

/-- **A list of stuck terms the swap may exchange with stand-ins**: without duplicates, every entry
an application of a destructor, and a normal form of the carrier. -/
structure GTheory.StuckList (T : GTheory Sig) (L : List Sig.GTerm) : Prop where
  nodup : L.Nodup
  heads : GTerm.StuckHeads L
  normal : ∀ u ∈ L, T.normTerm u = u

variable {T : GTheory Sig} {L : List Sig.GTerm} {N : Nat}

/-- The normal forms that are no constructor application stay normal forms. -/
theorem GTerm.swapStuck_normal_atom (hs : T.ConstructorStructural) (hL : T.StuckList L) :
    ∀ t, T.normTerm t = t → (∀ f args, t = .func f args → Sig.isDestructor f = true) →
      T.normTerm (GTerm.swapStuck L N t) = GTerm.swapStuck L N t := by
  intro t ht hhead
  cases t with
  | fresh n => simp [hs.fresh]
  | const c =>
      cases hc : standInIdx? N c with
      | none => simp [GTerm.swapStuck, hc, hs.const]
      | some i =>
          by_cases hi : i < L.length
          · simp only [GTerm.swapStuck, hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              Option.getD_some]
            exact hL.normal _ (List.getElem_mem hi)
          · simp [GTerm.swapStuck, hc, List.getD_eq_getElem?_getD, hi, hs.const]
  | func f args =>
      have hf := hhead f args rfl
      by_cases hm : GTerm.func f args ∈ L
      · rw [GTerm.swapStuck_dtor_mem hf hm, hs.const]
      · rw [GTerm.swapStuck_dtor_not_mem hf hm, ht]

/-- **The swap maps normal forms to normal forms**, under a carrier that is structural at
constructors. -/
theorem GTerm.swapStuck_normal (hs : T.ConstructorStructural) (hL : T.StuckList L) :
    ∀ t, T.normTerm t = t → T.normTerm (GTerm.swapStuck L N t) = GTerm.swapStuck L N t :=
  NormalRenaming.normal_of_structural hs (fun _ hf args => GTerm.swapStuck_ctor hf args)
    (GTerm.swapStuck_normal_atom hs hL)

/-- **The swap is a renaming of normal forms** (`NormalRenaming`), under a carrier that is
structural at constructors: the interface of the formula side of the bridge. -/
def GTheory.StuckList.renaming (hs : T.ConstructorStructural) (hL : T.StuckList L) (N : Nat) :
    NormalRenaming T :=
  NormalRenaming.ofStructural hs (GTerm.swapStuck L N) (GTerm.swapStuck_swapStuck hL.nodup hL.heads)
    (fun _ => rfl) (fun _ hf args => GTerm.swapStuck_ctor hf args)
    (GTerm.swapStuck_normal_atom hs hL)

@[simp] theorem GTheory.StuckList.renaming_ren (hs : T.ConstructorStructural) (hL : T.StuckList L)
    (N : Nat) : (hL.renaming hs N).ren = GTerm.swapStuck L N := rfl

/-! ## Rule steps at the swapped valuation -/

/-- **A constructor-only pattern at the swapped normal valuation** normalizes to the swapped normal
form. -/
theorem GTermPattern.normTerm_eval_swapStuck (hs : T.ConstructorStructural) (hL : T.StuckList L)
    (p : Sig.GTermPattern) (hp : p.constructorOnly = true) (hb : p.constBound ≤ N)
    (v : Sig.TermValuation) :
    T.normTerm (p.eval fun x => GTerm.swapStuck L N (T.normTerm (v x))) =
      GTerm.swapStuck L N (T.normTerm (p.eval v)) := by
  rw [GTermPattern.normTerm_eval_of_structural hs p hp, GTermPattern.normTerm_eval_of_structural hs p hp]
  have : (fun m => T.normTerm (GTerm.swapStuck L N (T.normTerm (v m)))) =
      fun m => GTerm.swapStuck L N (T.normTerm (v m)) :=
    funext fun m => GTerm.swapStuck_normal hs hL _ (T.normTerm_idempotent _)
  rw [this]
  exact GTermPattern.eval_swapStuck p hp hb _

/-- **A constructor-only fact pattern at the swapped normal valuation** evaluates to the swapped
fact. -/
theorem GFactPattern.evalT_swapStuck (hs : T.ConstructorStructural) (hL : T.StuckList L)
    (F : GFactPattern Sig) (hF : F.constructorOnly = true) (hb : F.constBound ≤ N)
    (v : Sig.TermValuation) :
    F.evalT T (fun x => GTerm.swapStuck L N (T.normTerm (v x))) =
      (F.evalT T v).mapTerms (GTerm.swapStuck L N) := by
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms]
      rw [GTermPattern.normTerm_eval_swapStuck hs hL p hF hb]
  | ProtoFact s args =>
      simp only [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms, List.map_map]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      simp only [Function.comp_apply]
      exact GTermPattern.normTerm_eval_swapStuck hs hL q
        ((List.all_eq_true.mp (by simpa [GFactPattern.constructorOnly] using hF)) q hq)
        (le_trans (le_sum_of_mem_nat (List.mem_map_of_mem hq)) hb) v

/-- **A constructor-only action pattern at the swapped normal valuation** evaluates to the swapped
action. -/
theorem GActionPattern.evalT_swapStuck (hs : T.ConstructorStructural) (hL : T.StuckList L)
    (A : GActionPattern Sig.toGActionSignature) (hA : A.constructorOnly = true)
    (hb : A.constBound ≤ N) (v : Sig.TermValuation) :
    A.evalT T (fun x => GTerm.swapStuck L N (T.normTerm (v x))) =
      (A.evalT T v).mapTerms (GTerm.swapStuck L N) := by
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GActionPattern.evalT, T.normAction_eq, GActionPattern.eval, GAction.mapTerms]
      rw [GTermPattern.normTerm_eval_swapStuck hs hL p hA hb]
  | ProtoAction a args =>
      simp only [GActionPattern.evalT, T.normAction_eq, GActionPattern.eval, GAction.mapTerms,
        List.map_map]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      simp only [Function.comp_apply]
      exact GTermPattern.normTerm_eval_swapStuck hs hL q
        ((List.all_eq_true.mp (by simpa [GActionPattern.constructorOnly] using hA)) q hq)
        (le_trans (le_sum_of_mem_nat (List.mem_map_of_mem hq)) hb) v

/-- A pattern that evaluates to a constant is that constant, or a metavariable whose value it is. -/
theorem GTermPattern.eq_const_of_eval {TSig : GTermSignature} {p : GTermPattern TSig}
    {σ : TermValuation TSig} {c : String} (h : p.eval σ = .const c) :
    p = .concrete (.const c) ∨ ∃ x ∈ p.metas, σ x = .const c := by
  cases p with
  | metaVar x => exact .inr ⟨x, by simp, h⟩
  | concrete t => exact .inl (by simp only [GTermPattern.eval_concrete] at h; rw [h])
  | func f args => simp at h

/-- **A side condition still holds at the swapped normal valuation**, when its pattern is
constructor-only, its constants are shorter than `N`, and so are those of the values it reads. -/
theorem GTermCondition.evalT_swapStuck (hs : T.ConstructorStructural) (hL : T.StuckList L)
    (c : GTermCondition Sig.toGTermSignature) (hc : c.pattern.constructorOnly = true)
    (hb : c.pattern.constBound ≤ N) {v : Sig.TermValuation}
    (hv : ∀ x ∈ c.metas, (T.normTerm (v x)).constBound ≤ N) (h : c.evalT T v) :
    c.evalT T (fun x => GTerm.swapStuck L N (T.normTerm (v x))) := by
  cases c with
  | isFresh p =>
      simp only [GTermCondition.evalT] at h ⊢
      rw [GTermPattern.normTerm_eval_swapStuck hs hL p hc hb]
      cases hu : T.normTerm (p.eval v) with
      | fresh n => trivial
      | const _ | func _ _ => rw [hu] at h; exact h.elim
  | isConst p =>
      simp only [GTermCondition.evalT] at h ⊢
      rw [GTermPattern.normTerm_eval_swapStuck hs hL p hc hb]
      cases hu : T.normTerm (p.eval v) with
      | fresh _ | func _ _ => rw [hu] at h; exact h.elim
      | const k =>
          have he : p.eval (fun m => T.normTerm (v m)) = .const k := by
            rw [← GTermPattern.normTerm_eval_of_structural hs p hc, hu]
          have hk : k.length < N := by
            rcases GTermPattern.eq_const_of_eval he with hp | ⟨x, hx, hxv⟩
            · subst hp
              have := GTerm.length_lt_constBound (TSig := Sig.toGTermSignature) (.refl (.const k))
              simp only [GTermCondition.pattern, GTermPattern.constBound_concrete] at hb
              omega
            · have h1 := hv x (by rw [GTermCondition.metas_eq]; exact hx)
              rw [hxv] at h1
              simp at h1
              omega
          rw [GTerm.swapStuck_const_of_length_lt hk]
          trivial

end Renaming

end Tamalean.Core
