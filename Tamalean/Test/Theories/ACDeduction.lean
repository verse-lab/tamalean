module

public import Tamalean
meta import Tamalean

/-!
# The built-in criteria over an associative and commutative symbol

The model of `ac_comb_key.spthy` with `comb` associative and commutative (`Comb.theory`, added to
the model the reader reads, as `Tamalean/Examples/UserTheory` on #694 does) passes the checks of
the criteria over AC symbols (`AC.DeductionRequirements`), which the kernel decides; its carrier
never cancels (`AC.acNormal_withDestructors`) and has the construction laws.  So its lemmas over
every trace may be proved over the traces the criteria keep, with no hypothesis.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.ACDeduction

namespace Comb

/-- The symbol of the theory and its arity. -/
structure Symbols (TSig : GTermSignature) where
  /-- the associative and commutative symbol -/
  comb : TSig.FunSym
  /-- the arity of `comb` -/
  arities : [comb].map TSig.funArity = [2]

/-- **The theory**: `comb` associative and commutative, with no attacker rule.  A builtin has a
kind, and none is for a theory of one's own: this one borrows `hashing`'s, which only the check
that a model names each kind once reads. -/
instance theory : BuiltinTheory Symbols where
  kind := .hashing
  symbols S := [S.comb]
  equations S := Theories.AC.equations S.comb
  attackerRules _ := []

end Comb

tamarin_theory_file "../Spthy/spthy/ac_comb_key.spthy"

namespace Patched

open Tamalean.Metatheory Tamalean.Engine CombKey

/-- `comb` as the symbol of the theory. -/
def combSymbols : Comb.Symbols protocolSig.toGTermSignature := ⟨.comb, rfl⟩

/-- **The model**: the file's, with the theory of `comb` among its builtins. -/
def model : DYModel protocolSig where
  builtins := CombKey.model.builtins ++ [⟨combSymbols⟩]
  userEquations := CombKey.model.userEquations
  protocolRules := CombKey.model.protocolRules
  restrictions := CombKey.model.restrictions
  protocol := CombKey.model.protocol

/-- The theory's rewrite theory. -/
abbrev base : RTheory protocolSig.toGTermSignature := RTheory.ofAC (AC.acSpec₁ Fun.comb)

/-- The theory's rewrite theory with the model's destructor equations. -/
def rtheory : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors base destructors (AC.ofAC_composable _) ⟨by decide, by decide, by decide⟩

abbrev registry : GRuleRegistry protocolSig := SplitAttacker.registry model

instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩

theorem registry_split :
    KnowledgeInvariant.ProtocolSplit registry axioms [A_send, B_reply, A_finish, Reveal]
      [Fun.comb] [] :=
  SplitAttacker.protocolSplit model (by decide +kernel)

/-- Normal construction's requirements, as the frontend builds them for a model over xor. -/
def normal : NormalConstruction.Requirements registry :=
  ⟨RTheory.theorySymbol base, ⟨_, _, _, registry_split⟩, by decide +kernel,
    RTheory.withDestructors_layerAtomsLaw base destructors _ _ (AC.ofAC_layerAtomsClosed _),
    GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)⟩

/-- **The model passes the checks** of the criteria over AC symbols. -/
def requirements : Theories.AC.DeductionRequirements registry :=
  ⟨normal, Theories.AC.acNormal_withDestructors _ _ _ _, by decide +kernel, ⟨by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

/-- `comb` is a union of the carrier: its normal forms are combs of sorted elements. -/
theorem gate : registry.theory.UnionGate .comb :=
  ⟨(RTheory.withDestructors_unionAt _ destructors _ _ (RTheory.ofAC_unionAt _ rfl)).carrier
    (RTheory.unionRoots rtheory (by decide +kernel) _), by decide, by decide⟩

/-- **The carrier has the construction laws**, as multiset union's. -/
theorem constructionLaws : registry.theory.ConstructionLaws :=
  .of_union_argwise gate (withDestructors_theory_normFreshSubterm _ _ _ _)
    (by intro f hf hfu; cases f <;> first | rfl | exact absurd hf (by decide) | exact absurd rfl hfu)

/-- The registry's pairing head, as the frontend declares it for a model with criteria. -/
def head : TransparentHead registry :=
  ⟨.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
      AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig .pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

/-- **A bridgeable lemma holds on every trace exactly when it holds on the traces the criteria
keep**, with no hypothesis. -/
example {φ : TraceFormula protocolSig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔
      φ.HoldsNonRedundant registry (requirements.criteria [head] constructionLaws) :=
  requirements.holds_iff [head] constructionLaws hb

/-- Every deconstruction at `comb` is forbidden: the forbidden patterns read it off the rule. -/
example : (requirements.requirements.patterns.never .comb 0 &&
    requirements.requirements.patterns.never .comb 1) = true := rfl

/--
info: 'Tamalean.Metatheory.Theories.AC.DeductionRequirements.holds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theories.AC.DeductionRequirements.holds_iff

/--
info: 'Tamalean.Test.Theories.ACDeduction.Patched.requirements' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms requirements

end Patched

end Tamalean.Test.Theories.ACDeduction
