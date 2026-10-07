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
`N` long; so when `N` exceeds the length of every constant that matters (`GTerm.constBound`,
`GTermPattern.constBound`), the stand-ins occur nowhere else.

**The swap** (`GTerm.swapStuck L N`), for a list `L` of stuck terms (applications of a destructor,
in normal form, without duplicates: `GTheory.StuckList`): the entry `L[i]` becomes the stand-in
number `i` and that stand-in becomes `L[i]`; every other constant, fresh name and destructor
application is left alone; the swap goes down through every other application.  It is an
involution of all terms (`swapStuck_swapStuck`), fixes fresh names and the constructor-only terms
whose constants are shorter than `N` (`swapStuck_id`), and commutes with every constructor
(`swapStuck_ctor`).

**The carriers** (`GTheory.GroundNormal`): the normalizer fixes the atoms and, at a constructor
applied to normal arguments, is the identity except at the instances of some *ground equations*
`g(p₁, …, pₙ) = c` (Tamarin's `verify(sign(m, k), m, pk(k)) = true`), whose right-hand side is a
public constant or a nullary application.  A carrier structural at constructors has none
(`GTheory.groundNormal_of_structural`).  Under such a carrier the swap maps normal forms to normal
forms (`swapStuck_normal`) and commutes with normalization at every constructor
(`swapStuck_func`): an instance of a ground equation stays one, since the swap is an involution
that commutes with the equation's constructor-only patterns, and its right-hand side is fixed.
So it is a renaming of normal forms (`GTheory.StuckList.renaming`, a `NormalRenaming`), the
interface under which a formula that meets the bridge's side condition keeps its value
(`TraceFormula.evalT_congr_renaming`).

**What a rule step needs**, for any renaming of normal forms (`GFactPattern.evalT_rename`,
`GActionPattern.evalT_rename`, `GTermCondition.evalT_rename`): a constructor-only rule fired at the
renamed normal valuation has the renamed premises, actions and conclusions, and its side conditions
still hold, when the renaming fixes the normal forms of the rule's concrete terms
(`GProtocolRule.concretes`) and the constant a side condition reads.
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

/-! ## The concrete terms of facts and rules -/

section Concretes

variable {Sig : GProtocolSignature}

/-- The concrete terms of a fact pattern's arguments. -/
def GFactPattern.concretes : GFactPattern Sig → List Sig.GTerm
  | .In p | .Out p | .Fr p | .KD p | .KU p => p.concretes
  | .ProtoFact _ args => args.flatMap GTermPattern.concretes

/-- **The concrete terms of a rule**: of its premises, actions, conclusions and side conditions.
A renaming has to fix their normal forms for the rule fired at renamed values to have the renamed
facts (`GFactPattern.evalT_rename`). -/
def GProtocolRule.concretes (r : GProtocolRule Sig) : List Sig.GTerm :=
  r.premises.flatMap GFactPattern.concretes ++ r.actions.flatMap GActionPattern.concretes ++
    r.conclusions.flatMap GFactPattern.concretes ++ r.sideConditions.flatMap (·.pattern.concretes)

variable {r : GProtocolRule Sig} {t : Sig.GTerm}

theorem GProtocolRule.mem_concretes_premise {F : GFactPattern Sig} (hF : F ∈ r.premises)
    (ht : t ∈ F.concretes) : t ∈ r.concretes := by
  simp only [GProtocolRule.concretes, List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inl ⟨F, hF, ht⟩))

theorem GProtocolRule.mem_concretes_action {A : GActionPattern Sig} (hA : A ∈ r.actions)
    (ht : t ∈ A.concretes) : t ∈ r.concretes := by
  simp only [GProtocolRule.concretes, List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inr ⟨A, hA, ht⟩))

theorem GProtocolRule.mem_concretes_conclusion {F : GFactPattern Sig} (hF : F ∈ r.conclusions)
    (ht : t ∈ F.concretes) : t ∈ r.concretes := by
  simp only [GProtocolRule.concretes, List.mem_append, List.mem_flatMap]
  exact .inl (.inr ⟨F, hF, ht⟩)

theorem GProtocolRule.mem_concretes_sideCondition {c : GTermCondition Sig.toGTermSignature}
    (hc : c ∈ r.sideConditions) (ht : t ∈ c.pattern.concretes) : t ∈ r.concretes := by
  simp only [GProtocolRule.concretes, List.mem_append, List.mem_flatMap]
  exact .inr ⟨c, hc, ht⟩

/-- The concrete terms of a constructor-only pattern are constructor-only. -/
theorem GTermPattern.concretes_constructorOnly {TSig : GTermSignature} :
    ∀ p : GTermPattern TSig, p.constructorOnly = true → ∀ t ∈ p.concretes,
      t.constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro _ t ht; simp at ht
  | concrete t =>
      intro hp u hu
      simp only [GTermPattern.concretes_concrete, List.mem_singleton] at hu
      subst hu
      exact hp
  | func f args ih =>
      intro hp t ht
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hp
      simp only [GTermPattern.concretes_func, List.mem_flatMap] at ht
      obtain ⟨q, hq, ht⟩ := ht
      exact ih q hq (hp.2 q hq) t ht

theorem GActionPattern.concretes_constructorOnly (A : GActionPattern Sig)
    (hA : A.constructorOnly = true) : ∀ t ∈ A.concretes, t.constructorOnly = true := by
  cases A with
  | Fresh p | K p | KU p => exact GTermPattern.concretes_constructorOnly p hA
  | ProtoAction a args =>
      intro t ht
      simp only [GActionPattern.concretes, List.mem_flatMap] at ht
      obtain ⟨q, hq, ht⟩ := ht
      exact GTermPattern.concretes_constructorOnly q (List.all_eq_true.mp hA q hq) t ht

theorem GFactPattern.concretes_constructorOnly (F : GFactPattern Sig)
    (hF : F.constructorOnly = true) : ∀ t ∈ F.concretes, t.constructorOnly = true := by
  cases F with
  | In p | Out p | Fr p | KD p | KU p => exact GTermPattern.concretes_constructorOnly p hF
  | ProtoFact s args =>
      intro t ht
      simp only [GFactPattern.concretes, List.mem_flatMap] at ht
      obtain ⟨q, hq, ht⟩ := ht
      exact GTermPattern.concretes_constructorOnly q (List.all_eq_true.mp hF q hq) t ht

/-- **The concrete terms of a constructor-only rule with constructor-only side conditions** are
constructor-only. -/
theorem GProtocolRule.concretes_constructorOnly (hco : r.constructorOnly = true)
    (hsc : ∀ c ∈ r.sideConditions, c.pattern.constructorOnly = true) :
    ∀ t ∈ r.concretes, t.constructorOnly = true := by
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
  intro t ht
  simp only [GProtocolRule.concretes, List.mem_append, List.mem_flatMap] at ht
  rcases ht with ((⟨F, hF, ht⟩ | ⟨A, hA, ht⟩) | ⟨F, hF, ht⟩) | ⟨c, hc, ht⟩
  · exact GFactPattern.concretes_constructorOnly F (hco.1.1 F hF) t ht
  · exact GActionPattern.concretes_constructorOnly A (hco.1.2 A hA) t ht
  · exact GFactPattern.concretes_constructorOnly F (hco.2 F hF) t ht
  · exact GTermPattern.concretes_constructorOnly _ (hsc c hc) t ht

end Concretes

/-! ## Carriers whose only equations at constructors are ground -/

section Carrier

variable {Sig : GProtocolSignature}

/-- **The shape of a ground equation** `g(p₁, …, pₙ) = c`: its head is no destructor, its argument
patterns are constructor-only, and its right-hand side is a public constant or a nullary
application of a constructor other than `g` (Tamarin's `verify(sign(m, k), m, pk(k)) = true`).
Decidable. -/
def GRewriteRule.groundShapeB (r : GRewriteRule Sig.toGTermSignature) : Bool :=
  !Sig.isDestructor r.head && r.args.all GTermPattern.constructorOnly &&
    match r.rhs with
    | .concrete (.const _) => true
    | .func c [] => !Sig.isDestructor c && decide (c ≠ r.head)
    | _ => false

namespace GRewriteRule

variable {r : GRewriteRule Sig.toGTermSignature} (h : r.groundShapeB = true)
include h

theorem groundShape_head : Sig.isDestructor r.head = false := by
  simp only [groundShapeB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1

theorem groundShape_args : ∀ p ∈ r.args, p.constructorOnly = true := by
  simp only [groundShapeB, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2

theorem groundShape_rhs :
    (∃ c, r.rhs = .concrete (.const c)) ∨
      ∃ c, r.rhs = .func c [] ∧ Sig.isDestructor c = false ∧ c ≠ r.head := by
  simp only [groundShapeB, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i c hc
    exact .inl ⟨c, hc⟩
  · rename_i c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact .inr ⟨c, hc, h⟩
  · cases h

/-- The right-hand side is constructor-only. -/
theorem groundShape_rhs_constructorOnly : r.rhs.constructorOnly = true := by
  rcases groundShape_rhs h with ⟨c, hc⟩ | ⟨c, hc, hd, -⟩
  · rw [hc]; rfl
  · rw [hc]; simp [hd]

/-- An instance of the right-hand side is the right-hand side. -/
theorem groundShape_eval (σ τ : Sig.TermValuation) : r.rhs.eval σ = r.rhs.eval τ := by
  rcases groundShape_rhs h with ⟨c, hc⟩ | ⟨c, hc, -, -⟩ <;> rw [hc] <;> rfl

/-- An instance of the right-hand side is no application of the head, nor of anything to an
argument. -/
theorem groundShape_eval_func {σ : Sig.TermValuation} {f : Sig.FunSym} {bs : List Sig.GTerm}
    (he : r.rhs.eval σ = .func f bs) : bs = [] ∧ f ≠ r.head := by
  rcases groundShape_rhs h with ⟨c, hc⟩ | ⟨c, hc, -, hne⟩
  · rw [hc] at he; cases he
  · rw [hc] at he
    simp only [GTermPattern.eval_func, List.map_nil, GTerm.func.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, hne⟩

end GRewriteRule

/-- **A carrier whose only equations at constructors are the ground equations `G`**: it fixes the
atoms; at a constructor applied to normal arguments it is the identity, unless the arguments are an
instance of the left-hand side of an equation of `G` for that constructor, whose right-hand side
the normal form then is; and every such instance does normalize to it.  A carrier that is
structural at constructors has it with no equation (`GTheory.groundNormal_of_structural`); the
carrier the frontend builds for a model with ground equations and no equational builtin has it
with its ground equations (`GTheory.destructorNormal_withGround`, `Requirements.lean`). -/
structure GTheory.GroundNormal (T : GTheory Sig) (G : List (GRewriteRule Sig.toGTermSignature)) :
    Prop where
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c
  shape : ∀ r ∈ G, r.groundShapeB = true
  ctor : ∀ f, Sig.isDestructor f = false → ∀ args : List Sig.GTerm,
    (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func f args) = .func f args ∨
        ∃ r ∈ G, r.head = f ∧ ∃ σ : Sig.TermValuation,
          args = r.args.map (·.eval σ) ∧ T.normTerm (.func f args) = r.rhs.eval σ
  complete : ∀ r ∈ G, ∀ σ : Sig.TermValuation,
    (∀ p ∈ r.args, T.normTerm (p.eval σ) = p.eval σ) →
      T.normTerm (.func r.head (r.args.map (·.eval σ))) = r.rhs.eval σ

/-- **A carrier structural at constructors has no equation at constructors.** -/
theorem GTheory.groundNormal_of_structural {T : GTheory Sig} (hs : T.ConstructorStructural) :
    T.GroundNormal [] where
  fresh := hs.fresh
  const := hs.const
  shape := by simp
  ctor f hf args hargs := by
    left
    rw [hs.argwise f hf]
    congr 1
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  complete := by simp

theorem eq_of_map_eq_self {α : Type _} {f : α → α} :
    ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact eq_of_map_eq_self h.2 a ha

namespace GTheory.GroundNormal

variable {T : GTheory Sig} {G : List (GRewriteRule Sig.toGTermSignature)} (hc : T.GroundNormal G)
include hc

omit hc in
/-- Normalizing the arguments first changes nothing. -/
theorem normTerm_func (f : Sig.FunSym) (args : List Sig.GTerm) :
    T.normTerm (.func f args) = T.normTerm (.func f (args.map T.normTerm)) :=
  T.normFunc_congr f _ _ (by simp [List.map_map, Function.comp_def, T.normTerm_idempotent])

omit hc in
theorem normal_map (args : List Sig.GTerm) : ∀ a ∈ args.map T.normTerm, T.normTerm a = a := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  exact T.normTerm_idempotent b

/-- **At a constructor without a ground equation, normalization is argument-wise.** -/
theorem argwise {f : Sig.FunSym} (hf : Sig.isDestructor f = false) (hG : ∀ r ∈ G, r.head ≠ f)
    (args : List Sig.GTerm) : T.normTerm (.func f args) = .func f (args.map T.normTerm) := by
  rw [normTerm_func]
  rcases hc.ctor f hf _ (normal_map args) with h | ⟨r, hr, hrf, -⟩
  · exact h
  · exact absurd hrf (hG r hr)

/-- The arguments of a normal application of a constructor are normal. -/
theorem args_normal {f : Sig.FunSym} {args : List Sig.GTerm} (hf : Sig.isDestructor f = false)
    (h : T.normTerm (.func f args) = .func f args) : ∀ a ∈ args, T.normTerm a = a := by
  rw [normTerm_func] at h
  rcases hc.ctor f hf _ (normal_map args) with h' | ⟨r, hr, hrf, σ, -, h'⟩
  · rw [h', GTerm.func.injEq] at h
    exact eq_of_map_eq_self h.2
  · rw [h'] at h
    exact absurd hrf.symm (GRewriteRule.groundShape_eval_func (hc.shape r hr) h).2

/-- **Normalization keeps a term constructor-only.** -/
theorem normTerm_constructorOnly :
    ∀ t : Sig.GTerm, t.constructorOnly = true → (T.normTerm t).constructorOnly = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rw [hc.fresh]; rfl
  | const c => intro _; rw [hc.const]; rfl
  | func f args ih =>
      intro h
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      have hf : Sig.isDestructor f = false := by simpa using h.1
      rw [normTerm_func]
      rcases hc.ctor f hf _ (normal_map args) with h' | ⟨r, hr, -, σ, -, h'⟩
      · rw [h', GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
        refine ⟨by simp [hf], fun b hb => ?_⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact ih a ha (h.2 a ha)
      · rw [h']
        rcases GRewriteRule.groundShape_rhs (hc.shape r hr) with ⟨c, hcr⟩ | ⟨c, hcr, hd, -⟩
        · rw [hcr]; rfl
        · rw [hcr]; simp [hd]

end GTheory.GroundNormal

/-- The constants of the ground equations' patterns are shorter than `N`. -/
def GroundBounded (G : List (GRewriteRule Sig.toGTermSignature)) (N : Nat) : Prop :=
  ∀ r ∈ G, (∀ p ∈ r.args, p.constBound ≤ N) ∧ r.rhs.constBound ≤ N

/-- A bound for the constants of the ground equations. -/
def groundBound (G : List (GRewriteRule Sig.toGTermSignature)) : Nat :=
  (G.map fun r => (r.args.map GTermPattern.constBound).sum + r.rhs.constBound).sum

theorem groundBounded_of_le {G : List (GRewriteRule Sig.toGTermSignature)} {N : Nat}
    (h : groundBound G ≤ N) : GroundBounded G N := by
  intro r hr
  have h1 := le_sum_of_mem_nat (List.mem_map_of_mem (f := fun r : GRewriteRule _ =>
    (r.args.map GTermPattern.constBound).sum + r.rhs.constBound) hr)
  refine ⟨fun p hp => ?_, ?_⟩
  · have := le_sum_of_mem_nat (List.mem_map_of_mem (f := GTermPattern.constBound) hp)
    unfold groundBound at h
    omega
  · unfold groundBound at h
    omega

end Carrier

/-! ## Stuck lists, and the renaming of normal forms -/

section Renaming

variable {Sig : GProtocolSignature}

/-- **A list of stuck terms the swap may exchange with stand-ins**: without duplicates, every entry
an application of a destructor, and a normal form of the carrier. -/
structure GTheory.StuckList (T : GTheory Sig) (L : List Sig.GTerm) : Prop where
  nodup : L.Nodup
  heads : GTerm.StuckHeads L
  normal : ∀ u ∈ L, T.normTerm u = u

variable {T : GTheory Sig} {G : List (GRewriteRule Sig.toGTermSignature)} {L : List Sig.GTerm}
  {N : Nat}

/-- The normal forms that are no constructor application stay normal forms. -/
theorem GTerm.swapStuck_normal_atom (hc : T.GroundNormal G) (hL : T.StuckList L) :
    ∀ t, T.normTerm t = t → (∀ f args, t = .func f args → Sig.isDestructor f = true) →
      T.normTerm (GTerm.swapStuck L N t) = GTerm.swapStuck L N t := by
  intro t ht hhead
  cases t with
  | fresh n => simp [hc.fresh]
  | const c =>
      cases hcs : standInIdx? N c with
      | none => simp [GTerm.swapStuck, hcs, hc.const]
      | some i =>
          by_cases hi : i < L.length
          · simp only [GTerm.swapStuck, hcs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              Option.getD_some]
            exact hL.normal _ (List.getElem_mem hi)
          · simp [GTerm.swapStuck, hcs, List.getD_eq_getElem?_getD, hi, hc.const]
  | func f args =>
      have hf := hhead f args rfl
      by_cases hm : GTerm.func f args ∈ L
      · rw [GTerm.swapStuck_dtor_mem hf hm, hc.const]
      · rw [GTerm.swapStuck_dtor_not_mem hf hm, ht]

/-- The swap commutes with instantiating a ground equation's argument patterns. -/
theorem GTerm.swapStuck_ground_args (hL : T.StuckList L) {r : GRewriteRule Sig.toGTermSignature}
    (hshape : r.groundShapeB = true) (hb : ∀ p ∈ r.args, p.constBound ≤ N)
    {args : List Sig.GTerm} {σ : Sig.TermValuation}
    (h : args.map (GTerm.swapStuck L N) = r.args.map (·.eval σ)) :
    args = r.args.map (·.eval fun x => GTerm.swapStuck L N (σ x)) := by
  have h2 := congrArg (List.map (GTerm.swapStuck L N)) h
  rw [List.map_map, List.map_map] at h2
  have hid : (GTerm.swapStuck L N ∘ GTerm.swapStuck L N) = id :=
    funext (GTerm.swapStuck_swapStuck hL.nodup hL.heads)
  rw [hid, List.map_id] at h2
  rw [h2]
  exact List.map_congr_left fun p hp =>
    (GTermPattern.eval_swapStuck p (GRewriteRule.groundShape_args hshape p hp) (hb p hp) σ).symm

/-- **The swap maps normal forms to normal forms.** -/
theorem GTerm.swapStuck_normal (hc : T.GroundNormal G) (hL : T.StuckList L)
    (hb : GroundBounded G N) :
    ∀ t, T.normTerm t = t → T.normTerm (GTerm.swapStuck L N t) = GTerm.swapStuck L N t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro h; exact GTerm.swapStuck_normal_atom hc hL _ h (fun _ _ h' => by cases h')
  | const c => intro h; exact GTerm.swapStuck_normal_atom hc hL _ h (fun _ _ h' => by cases h')
  | func f args ih =>
      intro ht
      cases hf : Sig.isDestructor f with
      | true =>
          exact GTerm.swapStuck_normal_atom hc hL _ ht (fun g bs h' => by
            simp only [GTerm.func.injEq] at h'
            obtain ⟨rfl, -⟩ := h'
            exact hf)
      | false =>
          have hargs := hc.args_normal hf ht
          rw [GTerm.swapStuck_ctor hf]
          have hargs' : ∀ a ∈ args.map (GTerm.swapStuck L N), T.normTerm a = a := by
            intro a ha
            obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha
            exact ih b hb' (hargs b hb')
          rcases hc.ctor f hf _ hargs' with h | ⟨r, hr, hrf, σ, hσ, -⟩
          · exact h
          · exfalso
            have heq := GTerm.swapStuck_ground_args hL (hc.shape r hr) (hb r hr).1 hσ
            have hcomp := hc.complete r hr _ (fun p hp => by
              have : p.eval (fun x => GTerm.swapStuck L N (σ x)) ∈ args := by
                rw [heq]; exact List.mem_map_of_mem hp
              exact hargs _ this)
            rw [← heq, hrf, ht] at hcomp
            exact (GRewriteRule.groundShape_eval_func (hc.shape r hr) hcomp.symm).2 hrf.symm

/-- **The swap commutes with normalization at every constructor**, on normal arguments. -/
theorem GTerm.swapStuck_func (hc : T.GroundNormal G) (hL : T.StuckList L)
    (hb : GroundBounded G N) {f : Sig.FunSym} (hf : Sig.isDestructor f = false)
    (args : List Sig.GTerm) (hargs : ∀ a ∈ args, T.normTerm a = a) :
    T.normTerm (.func f (args.map (GTerm.swapStuck L N))) =
      GTerm.swapStuck L N (T.normTerm (.func f args)) := by
  have hargs' : ∀ a ∈ args.map (GTerm.swapStuck L N), T.normTerm a = a := by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha
    exact GTerm.swapStuck_normal hc hL hb b (hargs b hb')
  rcases hc.ctor f hf args hargs with h | ⟨r, hr, hrf, σ, hσ, hred⟩
  · rw [h, GTerm.swapStuck_ctor hf]
    rcases hc.ctor f hf _ hargs' with h' | ⟨r, hr, hrf, σ, hσ', -⟩
    · exact h'
    · exfalso
      have heq := GTerm.swapStuck_ground_args hL (hc.shape r hr) (hb r hr).1 hσ'
      have hcomp := hc.complete r hr _ (fun p hp => by
        have : p.eval (fun x => GTerm.swapStuck L N (σ x)) ∈ args := by
          rw [heq]; exact List.mem_map_of_mem hp
        exact hargs _ this)
      rw [← heq, hrf, h] at hcomp
      exact (GRewriteRule.groundShape_eval_func (hc.shape r hr) hcomp.symm).2 hrf.symm
  · have hσs : args.map (GTerm.swapStuck L N) =
        r.args.map (·.eval fun x => GTerm.swapStuck L N (σ x)) := by
      rw [hσ, List.map_map]
      exact List.map_congr_left fun p hp =>
        (GTermPattern.eval_swapStuck p (GRewriteRule.groundShape_args (hc.shape r hr) p hp)
          ((hb r hr).1 p hp) σ).symm
    rw [hred, hσs, ← hrf, hc.complete r hr _ (fun p hp => hargs' _ (by
      rw [hσs]; exact List.mem_map_of_mem hp))]
    exact GTermPattern.eval_swapStuck r.rhs
      (GRewriteRule.groundShape_rhs_constructorOnly (hc.shape r hr)) (hb r hr).2 σ

/-- **The swap is a renaming of normal forms** (`NormalRenaming`), the interface of the formula
side of the bridge, for a carrier whose only equations at constructors are ground, when the
stand-ins are longer than the ground equations' constants. -/
def GTheory.StuckList.renaming (hL : T.StuckList L) (hc : T.GroundNormal G) (N : Nat)
    (hb : GroundBounded G N) : NormalRenaming T where
  ren := GTerm.swapStuck L N
  ren_ren := GTerm.swapStuck_swapStuck hL.nodup hL.heads
  normal := GTerm.swapStuck_normal hc hL hb
  fresh t _ ht := by
    cases t with
    | fresh n => trivial
    | const _ | func _ _ => exact ht.elim
  func _ hf args hargs := GTerm.swapStuck_func hc hL hb hf args hargs

@[simp] theorem GTheory.StuckList.renaming_ren (hL : T.StuckList L) (hc : T.GroundNormal G)
    (N : Nat) (hb : GroundBounded G N) : (hL.renaming hc N hb).ren = GTerm.swapStuck L N := rfl

/-- The swap fixes the normal form of a constructor-only term whose normal form's constants are
shorter than `N`. -/
theorem GTerm.swapStuck_normTerm_id (hc : T.GroundNormal G) {t : Sig.GTerm}
    (ht : t.constructorOnly = true) (hb : (T.normTerm t).constBound ≤ N) :
    GTerm.swapStuck L N (T.normTerm t) = T.normTerm t :=
  GTerm.swapStuck_id _ (hc.normTerm_constructorOnly t ht) hb

end Renaming

/-! ## Rule steps at renamed values -/

section Steps

variable {Sig : GProtocolSignature} {T : GTheory Sig} (β : NormalRenaming T)

/-- **A constructor-only pattern at the renamed normal valuation** normalizes to the renamed normal
form, when the renaming fixes the normal forms of its concrete terms. -/
theorem GTermPattern.normTerm_eval_rename (p : Sig.GTermPattern) (hp : p.constructorOnly = true)
    (hfix : ∀ t ∈ p.concretes, β.ren (T.normTerm t) = T.normTerm t) (v : Sig.TermValuation) :
    T.normTerm (p.eval fun x => β.ren (T.normTerm (v x))) = β.ren (T.normTerm (p.eval v)) := by
  rw [GTermPattern.evalT_normalize_valuation T p v]
  exact β.normTerm_eval p hp (fun x _ => ⟨T.normTerm_idempotent _, rfl⟩) hfix

/-- **A constructor-only fact pattern at the renamed normal valuation** evaluates to the renamed
fact. -/
theorem GFactPattern.evalT_rename (F : GFactPattern Sig) (hF : F.constructorOnly = true)
    (hfix : ∀ t ∈ F.concretes, β.ren (T.normTerm t) = T.normTerm t) (v : Sig.TermValuation) :
    F.evalT T (fun x => β.ren (T.normTerm (v x))) = (F.evalT T v).mapTerms β.ren := by
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms]
      rw [GTermPattern.normTerm_eval_rename β p hF hfix v]
  | ProtoFact s args =>
      simp only [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms, List.map_map]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      simp only [Function.comp_apply]
      exact GTermPattern.normTerm_eval_rename β q
        ((List.all_eq_true.mp (by simpa [GFactPattern.constructorOnly] using hF)) q hq)
        (fun t ht => hfix t (by
          simp only [GFactPattern.concretes, List.mem_flatMap]; exact ⟨q, hq, ht⟩)) v

/-- **A constructor-only action pattern at the renamed normal valuation** evaluates to the renamed
action. -/
theorem GActionPattern.evalT_rename (A : GActionPattern Sig) (hA : A.constructorOnly = true)
    (hfix : ∀ t ∈ A.concretes, β.ren (T.normTerm t) = T.normTerm t) (v : Sig.TermValuation) :
    A.evalT T (fun x => β.ren (T.normTerm (v x))) = (A.evalT T v).mapTerms β.ren := by
  rw [GActionPattern.evalT_normalize_valuation T A v]
  exact β.evalT_action A hA (fun x _ => ⟨T.normTerm_idempotent _, rfl⟩) hfix

/-- **A side condition still holds at the renamed normal valuation**, when its pattern is
constructor-only, the renaming fixes the normal forms of its concrete terms, and it fixes the
constant the condition reads, if it reads one. -/
theorem GTermCondition.evalT_rename (c : GTermCondition Sig.toGTermSignature)
    (hc : c.pattern.constructorOnly = true)
    (hfix : ∀ t ∈ c.pattern.concretes, β.ren (T.normTerm t) = T.normTerm t)
    {v : Sig.TermValuation}
    (hconst : ∀ k, T.normTerm (c.pattern.eval v) = .const k → β.ren (.const k) = .const k)
    (h : c.evalT T v) : c.evalT T (fun x => β.ren (T.normTerm (v x))) := by
  cases c with
  | isFresh p =>
      simp only [GTermCondition.evalT] at h ⊢
      rw [GTermPattern.normTerm_eval_rename β p hc hfix v]
      exact β.fresh _ (T.normTerm_idempotent _) h
  | isConst p =>
      simp only [GTermCondition.evalT] at h ⊢
      rw [GTermPattern.normTerm_eval_rename β p hc hfix v]
      cases hu : T.normTerm (p.eval v) with
      | fresh _ | func _ _ => rw [hu] at h; exact h.elim
      | const k =>
          rw [hconst k hu]
          trivial

end Steps

end Tamalean.Core
