module

public import Tamalean.Engine.Normalized.ConstraintLanguage
public import Tamalean.Engine.Proof.Checker.KernelTwins

/-!
# Equality of actions, facts, formulas, nodes and constraints, decided for the kernel

A derived `DecidableEq` compares two values through matchers on both, their constructor indices
and proofs carried along; a context of the checker is searched by it at every node of a plan.
Here each equality is a `Bool` function written with the recursor of its first argument and then
of its second (`abeqK`, `factBeqK`, `condBeqK`, `atomBeqK`, `nbeqK`, `nodeBeqK`, `cbeqK`), with the
theorem that it is `decide (a = b)`, and the instance it gives (`…decEqK`) with the equation that
it is the derived one (`…decEqK_eqc`), for `kernel_form … using`.  On the contexts of NSLPK3 and
WireGuard the kernel compares constraints 4 to 9 times faster by them
(`bench/tracks/prims/REPORT.md`).  Generated from `bench/tracks/prims/KernelEq.tmpl`.

Two nodes are compared by their instances first, and by their rules only when the instances are
equal: the rule's own equality is the original one.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Engine.Refutation.Checker.KernelEq

open Tamalean.Spec.GTermPattern (beqK beqListK beqK_eq beqListK_eq)

theorem rec_and (a b : Bool) : Bool.rec (motive := fun _ => Bool) false b a = (a && b) := by
  cases a <;> rfl

theorem natBeq_time (a b : TimeMetaId) : Nat.beq a.val b.val = decide (a = b) := by
  cases a; cases b
  rw [Bool.eq_iff_iff]
  simp

theorem natBeq_term (a b : TermMetaId) : Nat.beq a.val b.val = decide (a = b) := by
  cases a; cases b
  rw [Bool.eq_iff_iff]
  simp

theorem val_inj_time (a b : TimeMetaId) : (a.val = b.val) = (a = b) := by
  cases a; cases b; simp

theorem natBeq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp

/-! ## Actions, facts, sort conditions -/

section
variable {ASig : GActionSignature}

noncomputable def abeqK (A B : GActionPattern ASig) : Bool :=
  GAction.rec (motive := fun _ => Bool)
    (fun t => (GAction.rec (motive := fun _ => Bool) (fun u => beqK t u) (fun _ => false) (fun _ => false) (fun _ _ => false) B))
    (fun t => (GAction.rec (motive := fun _ => Bool) (fun _ => false) (fun u => beqK t u) (fun _ => false) (fun _ _ => false) B))
    (fun t => (GAction.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun u => beqK t u) (fun _ _ => false) B))
    (fun a as => (GAction.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ => false) (fun b bs => Bool.rec (motive := fun _ => Bool) false (beqListK as bs) (decide (a = b))) B))
    A

theorem abeqK_eq (A B : GActionPattern ASig) : abeqK A B = decide (A = B) := by
  cases A with
  | Fresh t => cases B with
    | Fresh u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | K t => cases B with
    | K u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | KU t => cases B with
    | KU u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | ProtoAction a as => cases B with
    | ProtoAction b bs =>
        show Bool.rec (motive := fun _ => Bool) false (beqListK as bs) (decide (a = b)) = _
        rw [beqListK_eq, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl

/-- The equality of action patterns, decided by `abeqK`. -/
noncomputable def actionDecEqK (ASig : GActionSignature) : DecidableEq (GActionPattern ASig) :=
  fun A B => decidable_of_bool (abeqK A B) (by rw [abeqK_eq]; simp)

theorem actionDecEqK_eqc : @actionDecEqK = @instDecidableEqGActionPattern := by
  funext ASig A B
  exact Subsingleton.elim _ _
end

section
variable {Sig : GProtocolSignature}

noncomputable def factBeqK (F G : GFactPattern Sig) : Bool :=
  GFact.rec (motive := fun _ => Bool)
    (fun t => (GFact.rec (motive := fun _ => Bool) (fun u => beqK t u) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ _ => false) G))
    (fun t => (GFact.rec (motive := fun _ => Bool) (fun _ => false) (fun u => beqK t u) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ _ => false) G))
    (fun t => (GFact.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun u => beqK t u) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ _ => false) G))
    (fun t => (GFact.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ => false) (fun u => beqK t u) (fun _ => false) (fun _ => false) (fun _ _ => false) G))
    (fun t => (GFact.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun u => beqK t u) (fun _ => false) (fun _ _ => false) G))
    (fun t => (GFact.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun u => beqK t u) (fun _ _ => false) G))
    (fun a as => (GFact.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun b bs => Bool.rec (motive := fun _ => Bool) false (beqListK as bs) (decide (a = b))) G))
    F

theorem factBeqK_eq (F G : GFactPattern Sig) : factBeqK F G = decide (F = G) := by
  cases F with
  | In t => cases G with
    | In u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | Out t => cases G with
    | Out u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | Fr t => cases G with
    | Fr u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | KD t => cases G with
    | KD u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | KU t => cases G with
    | KU u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | K t => cases G with
    | K u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | ProtoFact a as => cases G with
    | ProtoFact b bs =>
        show Bool.rec (motive := fun _ => Bool) false (beqListK as bs) (decide (a = b)) = _
        rw [beqListK_eq, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl

/-- The equality of fact patterns, decided by `factBeqK`. -/
noncomputable def factDecEqK (Sig : GProtocolSignature) : DecidableEq (GFactPattern Sig) :=
  fun F G => decidable_of_bool (factBeqK F G) (by rw [factBeqK_eq]; simp)

theorem factDecEqK_eqc : @factDecEqK = @instDecidableEqGFactPattern := by
  funext Sig F G
  exact Subsingleton.elim _ _
end

section
variable {TSig : GTermSignature}

noncomputable def condBeqK (c d : GTermCondition TSig) : Bool :=
  GTermCondition.rec (motive := fun _ => Bool)
    (fun t => (GTermCondition.rec (motive := fun _ => Bool) (fun u => beqK t u) (fun _ => false) d))
    (fun t => (GTermCondition.rec (motive := fun _ => Bool) (fun _ => false) (fun u => beqK t u) d)) c

theorem condBeqK_eq (c d : GTermCondition TSig) : condBeqK c d = decide (c = d) := by
  cases c with
  | isFresh t => cases d with
    | isFresh u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | isConst t => cases d with
    | isConst u => show beqK t u = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl

/-- The equality of sort conditions, decided by `condBeqK`. -/
noncomputable def condDecEqK {TSig : GTermSignature} : DecidableEq (GTermCondition TSig) :=
  fun c d => decidable_of_bool (condBeqK c d) (by rw [condBeqK_eq]; simp)

theorem condDecEqK_eqc : @condDecEqK = @instDecidableEqGTermCondition := by
  funext TSig c d
  exact Subsingleton.elim _ _
end

/-! ## Formulas -/

section
variable {Sig : GProtocolSignature}

noncomputable def atomBeqK (a b : FormulaAtom Sig) : Bool :=
  FormulaAtom.rec (motive := fun _ => Bool)
    (fun A i => (FormulaAtom.rec (motive := fun _ => Bool) (fun B j => Bool.rec (motive := fun _ => Bool) false (abeqK A B) (Nat.beq i.val j.val)) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) b))
    (fun i j => (FormulaAtom.rec (motive := fun _ => Bool) (fun _ _ => false) (fun i' j' => Bool.rec (motive := fun _ => Bool) false (Nat.beq j.val j'.val) (Nat.beq i.val i'.val)) (fun _ _ => false) (fun _ _ => false) b))
    (fun i j => (FormulaAtom.rec (motive := fun _ => Bool) (fun _ _ => false) (fun _ _ => false) (fun i' j' => Bool.rec (motive := fun _ => Bool) false (Nat.beq j.val j'.val) (Nat.beq i.val i'.val)) (fun _ _ => false) b))
    (fun l r => (FormulaAtom.rec (motive := fun _ => Bool) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun l' r' => Bool.rec (motive := fun _ => Bool) false (beqK r r') (beqK l l')) b)) a

theorem atomBeqK_eq (a b : FormulaAtom Sig) : atomBeqK a b = decide (a = b) := by
  cases a with
  | action A i => cases b with
    | action B j =>
        show Bool.rec (motive := fun _ => Bool) false (abeqK A B) (Nat.beq i.val j.val) = _
        rw [abeqK_eq, natBeq_time, rec_and, Bool.eq_iff_iff]; simp [and_comm]
    | _ => rfl
  | tLt i j => cases b with
    | tLt i' j' =>
        show Bool.rec (motive := fun _ => Bool) false (Nat.beq j.val j'.val) (Nat.beq i.val i'.val) = _
        rw [natBeq_time, natBeq_time, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | tEq i j => cases b with
    | tEq i' j' =>
        show Bool.rec (motive := fun _ => Bool) false (Nat.beq j.val j'.val) (Nat.beq i.val i'.val) = _
        rw [natBeq_time, natBeq_time, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | mEq l r => cases b with
    | mEq l' r' =>
        show Bool.rec (motive := fun _ => Bool) false (beqK r r') (beqK l l') = _
        rw [beqK_eq, beqK_eq, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl

/-- The equality of atoms, decided by `atomBeqK`. -/
noncomputable def atomDecEqK {Sig : GProtocolSignature} : DecidableEq (FormulaAtom Sig) :=
  fun a b => decidable_of_bool (atomBeqK a b) (by rw [atomBeqK_eq]; simp)

theorem atomDecEqK_eqc : @atomDecEqK = @instDecidableEqFormulaAtom := by
  funext Sig a b
  exact Subsingleton.elim _ _

noncomputable def nbeqK (φ : NNFFormula Sig) : NNFFormula Sig → Bool :=
  NNFFormula.rec (motive := fun _ => NNFFormula Sig → Bool)
    (fun ψ => (NNFFormula.rec (motive := fun _ => Bool) (true) false (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) ψ))
    (fun ψ => (NNFFormula.rec (motive := fun _ => Bool) false (true) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) ψ))
    (fun b a ψ => (NNFFormula.rec (motive := fun _ => Bool) false false (fun b' a' => Bool.rec (motive := fun _ => Bool) false (atomBeqK a a') (decide (b = b'))) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) ψ))
    (fun _ _ ihl ihr ψ => (NNFFormula.rec (motive := fun _ => Bool) false false (fun _ _ => false) (fun l' r' _ _ => Bool.rec (motive := fun _ => Bool) false (ihr r') (ihl l')) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) ψ))
    (fun _ _ ihl ihr ψ => (NNFFormula.rec (motive := fun _ => Bool) false false (fun _ _ => false) (fun _ _ _ _ => false) (fun l' r' _ _ => Bool.rec (motive := fun _ => Bool) false (ihr r') (ihl l')) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) ψ))
    (fun s x _ ih ψ => (NNFFormula.rec (motive := fun _ => Bool) false false (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun s' x' b' _ => Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (ih b') (Nat.beq x.val x'.val)) (decide (s = s'))) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) ψ))
    (fun s x _ ih ψ => (NNFFormula.rec (motive := fun _ => Bool) false false (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun s' x' b' _ => Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (ih b') (Nat.beq x.val x'.val)) (decide (s = s'))) (fun _ _ _ => false) (fun _ _ _ => false) ψ))
    (fun i _ ih ψ => (NNFFormula.rec (motive := fun _ => Bool) false false (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun i' b' _ => Bool.rec (motive := fun _ => Bool) false (ih b') (Nat.beq i.val i'.val)) (fun _ _ _ => false) ψ))
    (fun i _ ih ψ => (NNFFormula.rec (motive := fun _ => Bool) false false (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun i' b' _ => Bool.rec (motive := fun _ => Bool) false (ih b') (Nat.beq i.val i'.val)) ψ))
    φ

theorem nbeqK_eq (φ ψ : NNFFormula Sig) : nbeqK φ ψ = decide (φ = ψ) := by
  induction φ generalizing ψ with
  | tt => cases ψ <;> rfl
  | ff => cases ψ <;> rfl
  | atom b a => cases ψ with
    | atom b' a' =>
        show Bool.rec (motive := fun _ => Bool) false (atomBeqK a a') (decide (b = b')) = _
        rw [atomBeqK_eq, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | and l r ihl ihr => cases ψ with
    | and l' r' =>
        show Bool.rec (motive := fun _ => Bool) false (nbeqK r r') (nbeqK l l') = _
        rw [ihl, ihr, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | or l r ihl ihr => cases ψ with
    | or l' r' =>
        show Bool.rec (motive := fun _ => Bool) false (nbeqK r r') (nbeqK l l') = _
        rw [ihl, ihr, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | allM s x b ih => cases ψ with
    | allM s' x' b' =>
        show Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false (nbeqK b b') (Nat.beq x.val x'.val)) (decide (s = s')) = _
        rw [ih, natBeq_term, rec_and, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | exM s x b ih => cases ψ with
    | exM s' x' b' =>
        show Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false (nbeqK b b') (Nat.beq x.val x'.val)) (decide (s = s')) = _
        rw [ih, natBeq_term, rec_and, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | allT i b ih => cases ψ with
    | allT i' b' =>
        show Bool.rec (motive := fun _ => Bool) false (nbeqK b b') (Nat.beq i.val i'.val) = _
        rw [ih, natBeq_time, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | exT i b ih => cases ψ with
    | exT i' b' =>
        show Bool.rec (motive := fun _ => Bool) false (nbeqK b b') (Nat.beq i.val i'.val) = _
        rw [ih, natBeq_time, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl

/-- The equality of formulas, decided by `nbeqK`. -/
noncomputable def nnfDecEqK {Sig : GProtocolSignature} : DecidableEq (NNFFormula Sig) :=
  fun φ ψ => decidable_of_bool (nbeqK φ ψ) (by rw [nbeqK_eq]; simp)

theorem nnfDecEqK_eqc : @nnfDecEqK = @instDecidableEqNNFFormula := by
  funext Sig φ ψ
  exact Subsingleton.elim _ _

/-! ## Nodes and constraints -/

noncomputable def nodeBeqK (a b : Node Sig) : Bool :=
  Node.rec (motive := fun _ => Bool) (fun r₁ i₁ =>
    Node.rec (motive := fun _ => Bool) (fun r₂ i₂ =>
      Bool.rec (motive := fun _ => Bool) false (decide (r₁ = r₂)) (beqListK i₁ i₂)) b) a

theorem nodeBeqK_eq (a b : Node Sig) : nodeBeqK a b = decide (a = b) := by
  cases a with
  | mk r₁ i₁ => cases b with
    | mk r₂ i₂ =>
        show Bool.rec (motive := fun _ => Bool) false (decide (r₁ = r₂)) (beqListK i₁ i₂) = _
        rw [beqListK_eq, rec_and, Bool.eq_iff_iff]; simp [and_comm]

/-- The equality of nodes, decided by `nodeBeqK`. -/
noncomputable def nodeDecEqK {Sig : GProtocolSignature} : DecidableEq (Node Sig) :=
  fun a b => decidable_of_bool (nodeBeqK a b) (by rw [nodeBeqK_eq]; simp)

theorem nodeDecEqK_eqc : @nodeDecEqK = @instDecidableEqNode := by
  funext Sig a b
  exact Subsingleton.elim _ _

noncomputable def cbeqK (c d : Constraint Sig) : Bool :=
  Constraint.rec (motive := fun _ => Bool)
    (fun φ => (Constraint.rec (motive := fun _ => Bool) (fun ψ => nbeqK φ ψ) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) d))
    (fun a => (Constraint.rec (motive := fun _ => Bool) (fun _ => false) (fun b => condBeqK a b) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) d))
    (fun s n => (Constraint.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun s' n' => Bool.rec (motive := fun _ => Bool) false (nodeBeqK n n') (Nat.beq s.val s'.val)) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) d))
    (fun s k t l => (Constraint.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ => false) (fun s' k' t' l' => Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq l l') (Nat.beq t.val t'.val)) (Nat.beq k k')) (Nat.beq s.val s'.val)) (fun _ _ _ _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) d))
    (fun s k t l => (Constraint.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun s' k' t' l' => Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (Nat.beq l l') (Nat.beq t.val t'.val)) (Nat.beq k k')) (Nat.beq s.val s'.val)) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) d))
    (fun p => (Constraint.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun q => beqK p q) (fun _ => false) (fun _ => false) (fun _ => false) d))
    (fun p => (Constraint.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ => false) (fun q => beqK p q) (fun _ => false) (fun _ => false) d))
    (fun s => (Constraint.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ => false) (fun _ => false) (fun s' => Nat.beq s.val s'.val) (fun _ => false) d))
    (fun φ => (Constraint.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (fun ψ => nbeqK φ ψ) d))
    c

theorem cbeqK_eq (c d : Constraint Sig) : cbeqK c d = decide (c = d) := by
  cases c with
  | formula φ => cases d with
    | formula ψ => show nbeqK φ ψ = _; rw [nbeqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | termCondition a => cases d with
    | termCondition b => show condBeqK a b = _; rw [condBeqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | node s n => cases d with
    | node s' n' =>
        show Bool.rec (motive := fun _ => Bool) false (nodeBeqK n n') (Nat.beq s.val s'.val) = _
        rw [nodeBeqK_eq, natBeq_time, rec_and, Bool.eq_iff_iff]; simp
    | _ => rfl
  | edge s k t l => cases d with
    | edge s' k' t' l' =>
        show Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false (Nat.beq l l') (Nat.beq t.val t'.val)) (Nat.beq k k'))
          (Nat.beq s.val s'.val) = _
        rw [natBeq_time, natBeq_time, natBeq, natBeq, rec_and, rec_and, rec_and, Bool.eq_iff_iff]
        simp [val_inj_time]
    | _ => rfl
  | chain s k t l => cases d with
    | chain s' k' t' l' =>
        show Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false (Nat.beq l l') (Nat.beq t.val t'.val)) (Nat.beq k k'))
          (Nat.beq s.val s'.val) = _
        rw [natBeq_time, natBeq_time, natBeq, natBeq, rec_and, rec_and, rec_and, Bool.eq_iff_iff]
        simp [val_inj_time]
    | _ => rfl
  | irreducible p => cases d with
    | irreducible q => show beqK p q = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | irreducibleAC p => cases d with
    | irreducibleAC q => show beqK p q = _; rw [beqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl
  | last s => cases d with
    | last s' => show Nat.beq s.val s'.val = _; rw [natBeq_time, Bool.eq_iff_iff]; simp
    | _ => rfl
  | solved φ => cases d with
    | solved ψ => show nbeqK φ ψ = _; rw [nbeqK_eq, Bool.eq_iff_iff]; simp
    | _ => rfl

/-- The equality of constraints, decided by `cbeqK`. -/
noncomputable def constraintDecEqK {Sig : GProtocolSignature} : DecidableEq (Constraint Sig) :=
  fun c d => decidable_of_bool (cbeqK c d) (by rw [cbeqK_eq]; simp)

theorem constraintDecEqK_eqc : @constraintDecEqK = @instDecidableEqConstraint := by
  funext Sig c d
  exact Subsingleton.elim _ _
end

end Tamalean.Engine.Refutation.Checker.KernelEq
