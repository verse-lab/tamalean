module

public import Tamalean.Core.FullAttacker.RenamingInvarianceSound
public import Tamalean.Core.Normalized.WellFormed
public import Tamalean.Core.Theory.GroundLayerSound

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

**The carriers** (`GTheory.SwapLaw`): the normalizer fixes the atoms; at a constructor outside the
model's builtin theory applied to normal arguments it is the identity except at the instances of
some *ground equations* `g(p₁, …, pₙ) = c` (Tamarin's `verify(sign(m, k), m, pk(k)) = true`); and
at a symbol of the builtin theory (multiset union, say) normalization commutes, up to
normalization, with every map of terms that commutes with the theory's symbols.  A carrier
structural at constructors has neither (`GTheory.swapLaw_of_structural`).

**The renaming** is the swap followed by normalization, on normal forms (`GTerm.swapNorm`): a
swapped normal form need not be normal, since the theory's normal forms are sorted.  Under the
carrier's law, normalizing before the swap changes nothing (`GTerm.swapStuck_normTerm`, by
induction: at a theory symbol it is the theory's law, at an instance of a ground equation both
sides are its right-hand side, elsewhere normalization is argument-wise).  So the renaming is an
involution and commutes with normalization at every constructor: a renaming of normal forms
(`GTheory.SwapLaw.renaming`, a `NormalRenaming`), the interface under which a formula that meets
the bridge's side condition keeps its value (`TraceFormula.evalT_congr_renaming`).

**What a rule step needs**, for any renaming of normal forms (`GFactPattern.evalT_rename`,
`GActionPattern.evalT_rename`, `GTermCondition.evalT_rename`): a constructor-only rule fired at the
renamed normal valuation has the renamed premises, actions and conclusions, and its side conditions
still hold, when the renaming fixes the normal forms of the rule's concrete terms
(`GProtocolRule.concretes`) and the constant a side condition reads.
-/

@[expose] public section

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

/-- A bound on the public names of a pattern. -/
def GTermPattern.constBound : GTermPattern TSig → Nat
  | .metaVar _ | .fresh _ => 0
  | .const c => c.length + 1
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

@[simp] theorem GTermPattern.constBound_fresh (n : Nat) :
    (GTermPattern.fresh (TSig := TSig) n).constBound = 0 := rfl

@[simp] theorem GTermPattern.constBound_const (c : String) :
    (GTermPattern.const (TSig := TSig) c).constBound = c.length + 1 := rfl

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
  | fresh n => intro _ hb σ; exact (GTerm.swapStuck_id (.fresh n) rfl hb).symm
  | const c => intro _ hb σ; exact (GTerm.swapStuck_id (.const c) rfl hb).symm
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
  | fresh _ | const _ =>
      intro _ u hu
      simp only [GTermPattern.concretes_fresh, GTermPattern.concretes_const,
        List.mem_singleton] at hu
      subst hu
      rfl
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

/-! ## Carriers whose equations at constructors are ground or a theory's -/

section Carrier

variable {Sig : GProtocolSignature}

/-- **The shape of a ground equation** `g(p₁, …, pₙ) = c`: its head is no destructor, its argument
patterns are constructor-only, and its right-hand side is a public constant or a nullary
application of a constructor other than `g` (Tamarin's `verify(sign(m, k), m, pk(k)) = true`).
Decidable. -/
def GRewriteRule.groundShapeB (r : GRewriteRule Sig.toGTermSignature) : Bool :=
  !Sig.isDestructor r.head && r.args.all GTermPattern.constructorOnly &&
    match r.rhs with
    | .const _ => true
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
    (∃ c, r.rhs = .const c) ∨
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

/-- The symbol heads one of the ground equations `G`. -/
def groundHead (G : List (GRewriteRule Sig.toGTermSignature)) (f : Sig.FunSym) : Bool :=
  G.any fun r => decide (r.head = f)

theorem groundHead_eq_false {G : List (GRewriteRule Sig.toGTermSignature)} {f : Sig.FunSym}
    (h : groundHead G f = false) : ∀ r ∈ G, r.head ≠ f := by
  intro r hr hrf
  have : groundHead G f = true := List.any_eq_true.mpr ⟨r, hr, by simp [hrf]⟩
  rw [h] at this
  cases this

/-- **A carrier whose equations at constructors are the ground equations `G` and those of a
theory of the symbols `Th`** (multiset union, for instance):

* it fixes the atoms, and the arguments of a normal application are normal;
* at a constructor outside the theory applied to normal arguments it is the identity, unless the
  arguments are an instance of the left-hand side of an equation of `G` for that constructor,
  whose right-hand side the normal form then is; every such instance does normalize to it; the
  equations of `G` have the ground shape, and their argument patterns apply neither a symbol of
  the theory nor a head of `G`;
* the theory's symbols are constructors; normalizing at one of them commutes, up to
  normalization, with every map of terms that commutes with the theory's symbols (it depends
  only on the arguments' theory structure, not on what sits below it).

Whether the theory cancels (`x ⊕ x = 0`) is not part of the law: the renaming does not care, the
walk of the simulation does (`GTheory.TheoryRoots`, `Requirements.lean`).

A carrier structural at constructors has it with neither (`GTheory.swapLaw_of_structural`). -/
structure GTheory.SwapLaw (T : GTheory Sig) (Th : Sig.FunSym → Bool)
    (G : List (GRewriteRule Sig.toGTermSignature)) : Prop where
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c
  sub : ∀ f (args : List Sig.GTerm), T.normTerm (.func f args) = .func f args →
    ∀ a ∈ args, T.normTerm a = a
  shape : ∀ r ∈ G, r.groundShapeB = true ∧ Th r.head = false ∧
    ∀ p ∈ r.args, patAvoids (fun f => Th f || groundHead G f) p = true
  theory_ctor : ∀ f, Th f = true → Sig.isDestructor f = false
  ctor : ∀ f, Sig.isDestructor f = false → Th f = false → ∀ args : List Sig.GTerm,
    (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func f args) = .func f args ∨
        ∃ r ∈ G, r.head = f ∧ ∃ σ : Sig.TermValuation,
          args = r.args.map (·.eval σ) ∧ T.normTerm (.func f args) = r.rhs.eval σ
  complete : ∀ r ∈ G, ∀ σ : Sig.TermValuation,
    (∀ p ∈ r.args, T.normTerm (p.eval σ) = p.eval σ) →
      T.normTerm (.func r.head (r.args.map (·.eval σ))) = r.rhs.eval σ
  theory : ∀ f, Th f = true → ∀ β : Sig.GTerm → Sig.GTerm,
    (∀ g, Th g = true → ∀ args, β (.func g args) = .func g (args.map β)) →
    ∀ args : List Sig.GTerm, (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (β (T.normTerm (.func f args))) = T.normTerm (.func f (args.map β))

/-- **A carrier structural at constructors** has neither ground equations nor a theory. -/
theorem GTheory.swapLaw_of_structural {T : GTheory Sig} (hs : T.ConstructorStructural)
    (hsub : ∀ f (args : List Sig.GTerm), T.normTerm (.func f args) = .func f args →
      ∀ a ∈ args, T.normTerm a = a) :
    T.SwapLaw (fun _ => false) [] where
  fresh := hs.fresh
  const := hs.const
  sub := hsub
  shape := by simp
  theory_ctor := by simp
  ctor f hf _ args hargs := by
    left
    rw [hs.argwise f hf]
    congr 1
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  complete := by simp
  theory := by simp

theorem eq_of_map_eq_self {α : Type _} {f : α → α} :
    ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact eq_of_map_eq_self h.2 a ha

/-- Normalizing the arguments first changes nothing. -/
theorem GTheory.normTerm_func_normalize (T : GTheory Sig) (f : Sig.FunSym)
    (args : List Sig.GTerm) :
    T.normTerm (.func f args) = T.normTerm (.func f (args.map T.normTerm)) :=
  T.normFunc_congr f _ _ (by simp [List.map_map, Function.comp_def, T.normTerm_idempotent])

theorem GTheory.normal_map (T : GTheory Sig) (args : List Sig.GTerm) :
    ∀ a ∈ args.map T.normTerm, T.normTerm a = a := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  exact T.normTerm_idempotent b

namespace GTheory.SwapLaw

variable {T : GTheory Sig} {Th : Sig.FunSym → Bool} {G : List (GRewriteRule Sig.toGTermSignature)}
  (hc : T.SwapLaw Th G)
include hc

/-- **At a constructor outside the theory without a ground equation, normalization is
argument-wise.** -/
theorem argwise {f : Sig.FunSym} (hf : Sig.isDestructor f = false) (hTh : Th f = false)
    (hG : ∀ r ∈ G, r.head ≠ f) (args : List Sig.GTerm) :
    T.normTerm (.func f args) = .func f (args.map T.normTerm) := by
  rw [T.normTerm_func_normalize]
  rcases hc.ctor f hf hTh _ (T.normal_map args) with h | ⟨r, hr, hrf, -⟩
  · exact h
  · exact absurd hrf (hG r hr)

/-- A pattern that applies neither a symbol of the theory nor a ground head is evaluated
argument-wise. -/
theorem eval_avoid (τ : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true →
      patAvoids (fun f => Th f || groundHead G f) p = true →
      T.normTerm (p.eval τ) = p.eval fun x => T.normTerm (τ x) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => intros; rfl
  | fresh n => intro _ _; exact hc.fresh n
  | const c => intro _ _; exact hc.const c
  | func f ps ih =>
      intro hco ha
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [show patAvoids (fun f => Th f || groundHead G f) (.func f ps) =
          (!(Th f || groundHead G f) && patAvoidsList (fun f => Th f || groundHead G f) ps)
          from rfl, Bool.and_eq_true, patAvoidsList_iff] at ha
      have hf : Sig.isDestructor f = false := by simpa using hco.1
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at ha
      rw [GTermPattern.eval_func, GTermPattern.eval_func, hc.argwise hf ha.1.1
        (groundHead_eq_false ha.1.2), List.map_map]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq (hco.2 q hq) (ha.2 q hq)

end GTheory.SwapLaw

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

/-- **Every destructor application reachable through constructors is normal**: the terms the
swap's commutation with normalization is proved for. -/
inductive GTerm.CtorNormal (T : GTheory Sig) : Sig.GTerm → Prop
  | fresh (n : Nat) : GTerm.CtorNormal T (.fresh n)
  | const (c : String) : GTerm.CtorNormal T (.const c)
  | dest {d : Sig.FunSym} {args : List Sig.GTerm} : Sig.isDestructor d = true →
      T.normTerm (.func d args) = .func d args → GTerm.CtorNormal T (.func d args)
  | ctor {f : Sig.FunSym} {args : List Sig.GTerm} : Sig.isDestructor f = false →
      (∀ a ∈ args, GTerm.CtorNormal T a) → GTerm.CtorNormal T (.func f args)

variable {T : GTheory Sig} {Th : Sig.FunSym → Bool} {G : List (GRewriteRule Sig.toGTermSignature)}
  {L : List Sig.GTerm} {N : Nat}

/-- A normal form is. -/
theorem GTerm.ctorNormal_of_normal (hc : T.SwapLaw Th G) :
    ∀ t : Sig.GTerm, T.normTerm t = t → GTerm.CtorNormal T t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; exact .fresh n
  | const c => intro _; exact .const c
  | func f args ih =>
      intro h
      cases hf : Sig.isDestructor f with
      | true => exact .dest hf h
      | false => exact .ctor hf fun a ha => ih a ha (hc.sub f args h a ha)

/-- So is a constructor-only term. -/
theorem GTerm.ctorNormal_of_constructorOnly :
    ∀ t : Sig.GTerm, t.constructorOnly = true → GTerm.CtorNormal T t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; exact .fresh n
  | const c => intro _; exact .const c
  | func f args ih =>
      intro h
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      exact .ctor (by simpa using h.1) fun a ha => ih a ha (h.2 a ha)

/-- And so is the swap of a normal form. -/
theorem GTerm.ctorNormal_swapStuck (hc : T.SwapLaw Th G) (hL : T.StuckList L) :
    ∀ t : Sig.GTerm, T.normTerm t = t → GTerm.CtorNormal T (GTerm.swapStuck L N t) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; exact .fresh n
  | const c =>
      intro _
      cases hcs : standInIdx? N c with
      | none => simp only [GTerm.swapStuck, hcs]; exact .const c
      | some i =>
          by_cases hi : i < L.length
          · simp only [GTerm.swapStuck, hcs, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi, Option.getD_some]
            obtain ⟨d, args, hd, hdes⟩ := hL.heads _ (List.getElem_mem hi)
            rw [hd]
            exact .dest hdes (hd ▸ hL.normal _ (List.getElem_mem hi))
          · simp only [GTerm.swapStuck, hcs, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
            exact .const c
  | func f args ih =>
      intro h
      cases hf : Sig.isDestructor f with
      | true =>
          by_cases hm : GTerm.func f args ∈ L
          · rw [GTerm.swapStuck_dtor_mem hf hm]; exact .const _
          · rw [GTerm.swapStuck_dtor_not_mem hf hm]; exact .dest hf h
      | false =>
          rw [GTerm.swapStuck_ctor hf]
          refine .ctor hf fun a ha => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact ih b hb (hc.sub f args h b hb)

/-- **The swap commutes with normalization, up to normalization**, on the terms whose destructor
applications below constructors are normal: normalizing first changes nothing.  At a symbol of the
theory this is the theory's law; at a ground head whose equation applies, both sides are its
right-hand side, since the swap keeps the instance an instance; elsewhere normalization is
argument-wise. -/
theorem GTerm.swapStuck_normTerm (hc : T.SwapLaw Th G) (hb : GroundBounded G N) :
    ∀ x : Sig.GTerm, GTerm.CtorNormal T x →
      T.normTerm (GTerm.swapStuck L N (T.normTerm x)) = T.normTerm (GTerm.swapStuck L N x) := by
  intro x hx
  induction hx with
  | fresh n => rw [hc.fresh]
  | const c => rw [hc.const]
  | dest _ h => rw [h]
  | @ctor f args hf _ ih =>
      obtain ⟨b, hbdef⟩ : ∃ b, b = args.map T.normTerm := ⟨_, rfl⟩
      have hbn : ∀ a ∈ b, T.normTerm a = a := hbdef ▸ T.normal_map args
      -- the right-hand side, from the normal arguments
      have hrhs : T.normTerm (GTerm.swapStuck L N (.func f args)) =
          T.normTerm (.func f (b.map (GTerm.swapStuck L N))) := by
        rw [hbdef, GTerm.swapStuck_ctor hf,
          T.normTerm_func_normalize f (args.map (GTerm.swapStuck L N)),
          T.normTerm_func_normalize f ((args.map T.normTerm).map (GTerm.swapStuck L N)),
          List.map_map, List.map_map, List.map_map]
        congr 2
        exact List.map_congr_left fun a ha => (ih a ha).symm
      rw [hrhs, T.normTerm_func_normalize f args, ← hbdef]
      cases hTh : Th f with
      | true =>
          exact hc.theory f hTh (GTerm.swapStuck L N) (fun g hg args' =>
            GTerm.swapStuck_ctor (hc.theory_ctor g hg) args') b hbn
      | false =>
          rcases hc.ctor f hf hTh b hbn with h | ⟨r, hr, hrf, σ, hσ, hred⟩
          · rw [h, GTerm.swapStuck_ctor hf]
          · obtain ⟨hshape, -, havoid⟩ := hc.shape r hr
            have hrco := GRewriteRule.groundShape_rhs_constructorOnly hshape
            -- the swap fixes the right-hand side
            have hfixed : (GTerm.swapStuck L N) (r.rhs.eval σ) = r.rhs.eval σ := by
              rw [← GTermPattern.eval_swapStuck r.rhs hrco (hb r hr).2 σ]
              exact GRewriteRule.groundShape_eval hshape _ _
            rw [hred, hfixed, ← hred, T.normTerm_idempotent, hred]
            -- the swapped arguments are an instance, which the normalizer reduces
            have hinst : (b.map (GTerm.swapStuck L N)).map T.normTerm =
                r.args.map (·.eval fun x => T.normTerm ((GTerm.swapStuck L N) (σ x))) := by
              rw [hσ, List.map_map, List.map_map]
              refine List.map_congr_left fun p hp => ?_
              simp only [Function.comp_apply]
              rw [← GTermPattern.eval_swapStuck p (GRewriteRule.groundShape_args hshape p hp)
                ((hb r hr).1 p hp) σ]
              exact hc.eval_avoid _ p (GRewriteRule.groundShape_args hshape p hp) (havoid p hp)
            rw [T.normTerm_func_normalize f (b.map (GTerm.swapStuck L N)), hinst, ← hrf,
              hc.complete r hr _ (fun p hp => by
                rw [hc.eval_avoid _ p (GRewriteRule.groundShape_args hshape p hp) (havoid p hp)]
                congr 1
                funext x
                exact T.normTerm_idempotent _)]
            exact GRewriteRule.groundShape_eval hshape _ _

/-- **The swap followed by normalization**, on normal forms; the identity elsewhere. -/
def GTerm.swapNorm (T : GTheory Sig) (L : List Sig.GTerm) (N : Nat) (t : Sig.GTerm) :
    Sig.GTerm :=
  if T.normTerm t = t then T.normTerm (GTerm.swapStuck L N t) else t

theorem GTerm.swapNorm_of_normal {t : Sig.GTerm} (h : T.normTerm t = t) :
    GTerm.swapNorm T L N t = T.normTerm (GTerm.swapStuck L N t) := by
  simp [GTerm.swapNorm, h]

/-- **The swap is a renaming of normal forms** (`NormalRenaming`), the interface of the formula
side of the bridge, once followed by normalization: an involution, since normalizing before the
swap changes nothing (`GTerm.swapStuck_normTerm`), and it commutes with normalization at every
constructor for the same reason.  The stand-ins are taken longer than the ground equations'
constants. -/
def GTheory.SwapLaw.renaming (hc : T.SwapLaw Th G) (hL : T.StuckList L) (N : Nat)
    (hb : GroundBounded G N) : NormalRenaming T where
  ren := GTerm.swapNorm T L N
  ren_ren t := by
    by_cases ht : T.normTerm t = t
    · rw [GTerm.swapNorm_of_normal ht, GTerm.swapNorm_of_normal (T.normTerm_idempotent _),
        GTerm.swapStuck_normTerm hc hb _ (GTerm.ctorNormal_swapStuck hc hL t ht),
        GTerm.swapStuck_swapStuck hL.nodup hL.heads, ht]
    · simp [GTerm.swapNorm, ht]
  normal t ht := by
    rw [GTerm.swapNorm_of_normal ht]
    exact T.normTerm_idempotent _
  fresh t ht hf := by
    cases t with
    | fresh n => rw [GTerm.swapNorm_of_normal ht, GTerm.swapStuck_fresh, hc.fresh]; trivial
    | const _ | func _ _ => exact hf.elim
  func f hf args hargs := by
    rw [GTerm.swapNorm_of_normal (T.normTerm_idempotent _),
      GTerm.swapStuck_normTerm hc hb _
        (.ctor hf fun a ha => GTerm.ctorNormal_of_normal hc a (hargs a ha)),
      GTerm.swapStuck_ctor hf, T.normTerm_func_normalize f (args.map _),
      T.normTerm_func_normalize f (args.map (GTerm.swapStuck L N)), List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp_apply, GTerm.swapNorm_of_normal (hargs a ha), T.normTerm_idempotent]

@[simp] theorem GTheory.SwapLaw.renaming_ren (hc : T.SwapLaw Th G) (hL : T.StuckList L)
    (N : Nat) (hb : GroundBounded G N) : (hc.renaming hL N hb).ren = GTerm.swapNorm T L N := rfl

/-! ### What the renaming does -/

/-- A stuck term of the list becomes its stand-in. -/
theorem GTerm.swapNorm_of_mem (hc : T.SwapLaw Th G) (hL : T.StuckList L) {u : Sig.GTerm}
    (hu : u ∈ L) : GTerm.swapNorm T L N u = .const (standInName N (L.idxOf u)) := by
  rw [GTerm.swapNorm_of_normal (hL.normal u hu), GTerm.swapStuck_of_mem hL.heads hu, hc.const]

/-- A constant shorter than `N` stays. -/
theorem GTerm.swapNorm_const_of_length_lt (hc : T.SwapLaw Th G) {c : String}
    (h : c.length < N) : GTerm.swapNorm T L N (.const c) = .const c := by
  rw [GTerm.swapNorm_of_normal (hc.const c), GTerm.swapStuck_const_of_length_lt h, hc.const]

/-- **The normal form of a constructor-only term whose constants are shorter than `N` stays.** -/
theorem GTerm.swapNorm_normTerm_id (hc : T.SwapLaw Th G) (hb : GroundBounded G N)
    {t : Sig.GTerm} (ht : t.constructorOnly = true) (htb : t.constBound ≤ N) :
    GTerm.swapNorm T L N (T.normTerm t) = T.normTerm t := by
  rw [GTerm.swapNorm_of_normal (T.normTerm_idempotent _),
    GTerm.swapStuck_normTerm hc hb t (GTerm.ctorNormal_of_constructorOnly t ht),
    GTerm.swapStuck_id t ht htb]

/-- **At a constructor outside the theory without a ground equation, the renaming goes down
through the application.** -/
theorem GTerm.swapNorm_ctor (hc : T.SwapLaw Th G) (hL : T.StuckList L) (hb : GroundBounded G N)
    {g : Sig.FunSym} (hg : Sig.isDestructor g = false) (hTh : Th g = false)
    (hG : ∀ r ∈ G, r.head ≠ g) {xs : List Sig.GTerm} (hxs : ∀ x ∈ xs, T.normTerm x = x) :
    GTerm.swapNorm T L N (.func g xs) = .func g (xs.map (GTerm.swapNorm T L N)) := by
  have hfunc := (hc.renaming hL N hb).func g hg xs hxs
  simp only [GTheory.SwapLaw.renaming_ren] at hfunc
  have hn : T.normTerm (.func g xs) = .func g xs := by
    rw [hc.argwise hg hTh hG]
    congr 1
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left hxs
  rw [hn] at hfunc
  rw [← hfunc, hc.argwise hg hTh hG, List.map_map]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  exact (hc.renaming hL N hb).normal x (hxs x hx)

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
