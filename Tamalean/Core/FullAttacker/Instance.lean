import Tamalean.Core.FullAttacker.Bridge
import Tamalean.Core.Proof.Checker.LemmaReuseSound

/-!
# The bridge's requirements, where the tactics find them

`certify`, `certify_all_traces` and the step tactics take a lemma stated against the full attacker
(`GRuleRegistry.withDestructorConstructions`) to the registry's attacker through the bridge
(`Bridge.lean`), which needs the model's `DestructorConstructions.Requirements`.  They find them
as an instance of `FullAttackerRequirements`.

The frontend declares one for every model it generates that meets them, without an equational
builtin or over multiset union, xor or Diffie-Hellman, with ground equations or without (for a
model with ground equations, for the model and for the model without them, `baseRegistry`).
Most of the check (`DestructorConstructions.okB`) holds of every registry built the standard way
(`okB_of_default`), and the kernel decides the rest (`okRestB`).  For a model it declares none
for, it records why as a `FullAttackerDiagnostic`: the requirements that fail
(`DestructorConstructions.checks`, the parts of `okB`).  The tactics' refusal of a lemma over that
model's full registry repeats it.

A lemma proved against the full attacker is reused, in a proof the tactics make against the
registry's attacker, as the lemma it implies there (`ReusableLemma.ofFullAttacker`).
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **A model's requirements for the bridge to its full attacker**, for the tactics to find by
instance search: a lemma stated against `registry.withDestructorConstructions` is taken to
`registry` through `ModuloTheory.holds_withDestructorConstructions_iff` with them. -/
class FullAttackerRequirements (registry : GRuleRegistry Sig) where
  requirements : DestructorConstructions.Requirements registry

/-- **Why a model has no `FullAttackerRequirements`**, as the frontend recorded it: the tactics
add it to their refusal of a lemma stated against the model's full attacker. -/
class FullAttackerDiagnostic (registry : GRuleRegistry Sig) where
  why : String

namespace DestructorConstructions

open DeconstructionFirst

/-! ## The check on a registry built the standard way

A model the frontend generates has the default attacker's rules, then rules of protocol role
(`defaultAttackerRules … ++ protoRules`).  Most of `okB` holds of every such registry, whatever
the signature, the destructor equations, the theory symbols and the union symbols: only the
attacker's knowledge rules conclude `KU`, and only `fr` concludes `Fr`, whose side condition says
the name is fresh; `coerce` and `pub` are among the rules; the default attacker's side
conditions are on variables.  What is left to decide per model reads its protocol rules and its
destructor equations only (`okRestB`): `okB_of_default`. -/

section Default

variable (Sig)

/-- **Only the attacker's knowledge rules conclude `KU`**, among the default attacker's rules: of
them, `coerce`, `pub`, `gen_fresh` and the construction rules conclude `KU`, and no other. -/
theorem kuRuleOkB_of_default (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (thys unions : List Sig.FunSym) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys unions, kuRuleOkB lr = true := by
  intro lr hlr
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
  · rcases hlr with h | h | h | h | h | h | h <;> subst h <;>
      simp [kuRuleOkB, concludesKU, kuArg?, AttackerRules.fr, AttackerRules.isend,
        AttackerRules.irecv, AttackerRules.iequality]
  · rw [AttackerRules.kuApplyRules, List.mem_map] at hlr
    obtain ⟨⟨f, hf⟩, -, rfl⟩ := hlr
    have hnd : Sig.isDestructor f = false := by simpa using (List.mem_filter.mp hf).2
    simp only [kuRuleOkB, Bool.or_eq_true]
    right
    simp only [isConstruction, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    exact ⟨f, Sig.funSymbols_complete f, hnd, rfl⟩
  · obtain ⟨ax, -, h⟩ := AttackerRules.mem_kdApplyRules Sig hlr
    simp [kuRuleOkB, concludesKU, kuArg?, AttackerRules.kdRulesOf_conclusions Sig h]
  · obtain ⟨f, -, -, i, -, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hlr
    simp [kuRuleOkB, concludesKU, kuArg?, hr, AttackerRules.kdTheoryRule]
  · obtain ⟨f, -, -, -, hr, -⟩ := AttackerRules.mem_kdUnionRules Sig hlr
    simp [kuRuleOkB, concludesKU, kuArg?, hr, AttackerRules.kdUnionRule]

/-- The default attacker's side conditions are on variables. -/
theorem sideConditionsConstructorOnly_of_default
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (thys unions : List Sig.FunSym) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys unions,
      sideConditionsConstructorOnly lr = true := by
  intro lr hlr
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
  · rcases hlr with h | h | h | h | h | h | h <;> subst h <;>
      simp [sideConditionsConstructorOnly, AttackerRules.fr, AttackerRules.coerce,
        AttackerRules.pub, AttackerRules.genFresh, AttackerRules.isend, AttackerRules.irecv,
        AttackerRules.iequality, GTermCondition.pattern, AttackerRules.x]
  · rw [AttackerRules.kuApplyRules, List.mem_map] at hlr
    obtain ⟨⟨f, -⟩, -, rfl⟩ := hlr
    simp [sideConditionsConstructorOnly, AttackerRules.kuApplyRule]
  · obtain ⟨ax, -, h⟩ := AttackerRules.mem_kdApplyRules Sig hlr
    rcases AttackerRules.mem_kdRulesOf Sig h with ⟨-, rfl⟩ | ⟨d, -, hr, -⟩
    · rfl
    · simp [sideConditionsConstructorOnly, hr, AttackerRules.kdRule]
  · obtain ⟨f, -, -, i, -, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hlr
    simp [sideConditionsConstructorOnly, hr, AttackerRules.kdTheoryRule]
  · obtain ⟨f, -, -, -, hr, -⟩ := AttackerRules.mem_kdUnionRules Sig hlr
    simp [sideConditionsConstructorOnly, hr, AttackerRules.kdUnionRule]

variable {Sig}

/-- **A protocol rule concludes no `KU`**: its validity allows `Out` and protocol facts only. -/
theorem kuRuleOkB_of_protocol {lr : GLawfulProtocolRule Sig} (h : lr.role = .protocol) :
    kuRuleOkB lr = true := by
  have hv := lr.valid
  rw [h] at hv
  have hc := GProtocolRule.conclusionsProtocolOnly_of_valid hv
  have hku : concludesKU lr.rule = false := by
    rw [Bool.eq_false_iff]
    intro hk
    simp only [concludesKU, List.any_eq_true] at hk
    obtain ⟨C, hC, hs⟩ := hk
    have := List.all_eq_true.mp hc C hC
    cases C <;> simp_all [kuArg?]
  simp [kuRuleOkB, hku]

/-- **Fresh names come from `fr` alone** on a registry built the standard way: `fr` concludes `Fr`
under the side condition that the name is fresh, and no other default attacker rule nor any
protocol rule concludes `Fr`. -/
theorem freshPayloadCheck_of_default {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys unions : List Sig.FunSym}
    {protoRules : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys unions ++ protoRules)
    (hrole : ∀ lr ∈ protoRules, lr.role = .protocol) : registry.freshPayloadCheck = true := by
  unfold GRuleRegistry.freshPayloadCheck
  rw [List.all_eq_true]
  intro lr hlr
  rw [hrules, List.mem_append] at hlr
  rcases hlr with hlr | hlr
  · simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hlr
    rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
    · rcases hlr with h | h | h | h | h | h | h <;> subst h <;>
        simp [AttackerRules.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
          AttackerRules.isend, AttackerRules.irecv, AttackerRules.iequality]
    · rw [AttackerRules.kuApplyRules, List.mem_map] at hlr
      obtain ⟨⟨f, -⟩, -, rfl⟩ := hlr
      simp [AttackerRules.kuApplyRule]
    · obtain ⟨ax, -, h⟩ := AttackerRules.mem_kdApplyRules Sig hlr
      simp [AttackerRules.kdRulesOf_conclusions Sig h]
    · obtain ⟨f, -, -, i, -, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hlr
      simp [hr, AttackerRules.kdTheoryRule]
    · obtain ⟨f, -, -, -, hr, -⟩ := AttackerRules.mem_kdUnionRules Sig hlr
      simp [hr, AttackerRules.kdUnionRule]
  · have hv := lr.valid
    rw [hrole lr hlr] at hv
    have hc := GProtocolRule.conclusionsProtocolOnly_of_valid hv
    rw [List.all_eq_true]
    intro C hC
    have := List.all_eq_true.mp hc C hC
    cases C <;> simp_all

/-- **What is left of the check on a registry built the standard way**, for its protocol rules
`protoRules` and destructor equations `D`: the protocol rules are of protocol role with
constructor-only side conditions, and the walks from the top of the equations are closed through
argument-wise symbols. -/
def okRestB (registry : GRuleRegistry Sig) (protoRules : List (GLawfulProtocolRule Sig))
    (D : DestructorRules Sig.toGTermSignature) : Bool :=
  protoRules.all (fun lr => decide (lr.role = .protocol) && sideConditionsConstructorOnly lr) &&
    D.rules.all (topWalkB registry.rules) && D.rules.all (argsArgwiseB registry)

/-- **The check on a registry built the standard way** is its constructor-only flag and what is
left (`okRestB`), which reads the protocol rules and the destructor equations only: the frontend
decides that part, by the kernel, for the model it generates. -/
theorem okB_of_default {registry : GRuleRegistry Sig} {D : DestructorRules Sig.toGTermSignature}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys unions : List Sig.FunSym}
    {protoRules : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys unions ++ protoRules)
    (hco : registry.constructorOnly = true) (hrest : okRestB registry protoRules D = true) :
    okB registry D = true := by
  simp only [okRestB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrest
  obtain ⟨⟨hproto, hwalk⟩, hargs⟩ := hrest
  have hrole : ∀ lr ∈ protoRules, lr.role = .protocol := fun lr h => (hproto lr h).1
  have hmem : ∀ lr ∈ defaultAttackerRules Sig axioms thys unions, lr ∈ registry.rules :=
    fun lr h => hrules ▸ List.mem_append_left _ h
  have hall : ∀ (p : GLawfulProtocolRule Sig → Bool),
      (∀ lr ∈ defaultAttackerRules Sig axioms thys unions, p lr = true) →
      (∀ lr ∈ protoRules, p lr = true) → registry.rules.all p = true := by
    intro p hd hp
    rw [List.all_eq_true, hrules]
    intro lr hlr
    rcases List.mem_append.mp hlr with h | h
    · exact hd lr h
    · exact hp lr h
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨freshPayloadCheck_of_default hrules hrole, hmem _ ?_⟩, hmem _ ?_⟩,
    hall _ (kuRuleOkB_of_default Sig axioms thys unions)
      (fun lr h => kuRuleOkB_of_protocol (hrole lr h))⟩, hco⟩,
    hall _ (sideConditionsConstructorOnly_of_default Sig axioms thys unions)
      (fun lr h => (hproto lr h).2)⟩, List.all_eq_true.mpr hwalk⟩, List.all_eq_true.mpr hargs⟩
  · simp [defaultAttackerRules]
  · simp [defaultAttackerRules]

end Default

/-- **The parts of `okB`, each with its outcome**, for the frontend's diagnostic of a model that
fails it, the parts about the destructor equations one equation at a time.  Untrusted: no proof
reads it. -/
def checks (registry : GRuleRegistry Sig) (D : DestructorRules Sig.toGTermSignature) :
    List (String × Bool) :=
  [("fresh names come from `fr` alone (`freshPayloadCheck`)", registry.freshPayloadCheck),
    ("`coerce` is a rule", decide (AttackerRules.coerce Sig ∈ registry.rules)),
    ("`pub` is a rule", decide (AttackerRules.pub Sig ∈ registry.rules)),
    ("only the attacker's knowledge rules conclude `KU` (`kuRuleOkB`)",
      registry.rules.all kuRuleOkB),
    ("the rules are constructor-only (the registry's flag)", registry.constructorOnly),
    ("the side conditions' patterns are constructor-only",
      registry.rules.all sideConditionsConstructorOnly)] ++
  D.rules.map (fun r =>
    (s!"the walk from the top of the equation of `{Sig.funName r.head}` is closed (`topWalkB`)",
      topWalkB registry.rules r)) ++
  D.rules.map fun r =>
    (s!"the argument patterns of the equation of `{Sig.funName r.head}` apply argument-wise \
      symbols only (`argsArgwiseB`)", argsArgwiseB registry r)

/-- **The check carries over to a registry with the same rules**, save the one part that reads the
normalizer (`argsArgwiseB`): the frontend decides `okB` once for a model with ground equations, for
`baseRegistry`, and takes it to `registry`, whose rules are the same, with that part alone. -/
theorem okB_of_sameRules {registry registry' : GRuleRegistry Sig}
    {D : DestructorRules Sig.toGTermSignature} (h : okB registry D = true)
    (hrules : registry'.rules = registry.rules)
    (hco : registry'.constructorOnly = registry.constructorOnly)
    (hargs : D.rules.all (argsArgwiseB registry') = true) : okB registry' D = true := by
  simp only [okB, GRuleRegistry.freshPayloadCheck, hrules, hco, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, hargs⟩

/-- `checks` are the parts of `okB`. -/
theorem okB_iff_checks (registry : GRuleRegistry Sig) (D : DestructorRules Sig.toGTermSignature) :
    okB registry D = (checks registry D).all (·.2) := by
  simp only [okB, checks, List.all_append, List.all_cons, List.all_nil, List.all_map,
    Function.comp_def, Bool.and_true, Bool.and_assoc]

end DestructorConstructions

/-! ## The destructors a formula applies

What the tactics name when they refuse a lemma whose formula is not constructor-only
(`TraceFormula.constructorOnly`).  Untrusted: no proof reads it. -/

mutual

/-- The destructor symbols a term applies, in order of occurrence. -/
def GTerm.destructorSymbols {TSig : GTermSignature} : GTerm TSig → List TSig.FunSym
  | .fresh _ | .const _ => []
  | .func f args =>
      (if TSig.isDestructor f then [f] else []) ++ GTerm.destructorSymbolsList args

def GTerm.destructorSymbolsList {TSig : GTermSignature} : List (GTerm TSig) → List TSig.FunSym
  | [] => []
  | t :: ts => GTerm.destructorSymbols t ++ GTerm.destructorSymbolsList ts

end

mutual

/-- The destructor symbols a pattern applies, in order of occurrence, those of the concrete
terms it holds included. -/
def GTermPattern.destructorSymbols {TSig : GTermSignature} : GTermPattern TSig → List TSig.FunSym
  | .metaVar _ => []
  | .concrete t => GTerm.destructorSymbols t
  | .func f args =>
      (if TSig.isDestructor f then [f] else []) ++ GTermPattern.destructorSymbolsList args

def GTermPattern.destructorSymbolsList {TSig : GTermSignature} :
    List (GTermPattern TSig) → List TSig.FunSym
  | [] => []
  | p :: ps => GTermPattern.destructorSymbols p ++ GTermPattern.destructorSymbolsList ps

end

/-- The destructor symbols an action pattern applies. -/
def GActionPattern.destructorSymbols {ASig : GActionSignature} :
    GActionPattern ASig → List ASig.FunSym
  | .Fresh t | .K t | .KU t => t.destructorSymbols
  | .ProtoAction _ args => GTermPattern.destructorSymbolsList args

/-- The destructor symbols the term patterns of a formula apply. -/
def TraceFormula.destructorSymbols : TraceFormula Sig → List Sig.FunSym
  | .tt | .ff | .tLt _ _ | .tEq _ _ => []
  | .action A _ => A.destructorSymbols
  | .mEq a b => a.destructorSymbols ++ b.destructorSymbols
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.destructorSymbols
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.destructorSymbols ++ ψ.destructorSymbols

/-- Their names, each once, in order of first occurrence. -/
def TraceFormula.destructorNames (φ : TraceFormula Sig) : List String :=
  φ.destructorSymbols.eraseDups.map Sig.funName

/-! ## Reusing a lemma proved against the full attacker

The tactics seed reusable lemmas into a refutation over the registry's traces
(`ReusableLemma registry`).  A lemma proved against the full attacker holds against the registry's,
for every formula (the inclusion), so it is reused there as it is stated. -/

namespace ReusableLemma

variable {registry : GRuleRegistry Sig}

/-- **The lemma of a proved closed formula stated against the full attacker**, which is what
`tamarinProperty` and the `.spthy` reader state: it holds against the registry's attacker
(`ModuloTheory.holds_of_holds_withDestructorConstructions`), where the tactics reuse it. -/
def ofFullAttacker [ModuloTheory registry] {ψ : TraceFormula Sig}
    (h : ModuloTheory.Holds registry.withDestructorConstructions ψ)
    (hc : (ψ.toNNF true).closed = true := by decide) : ReusableLemma registry :=
  ofModuloHolds (ModuloTheory.holds_of_holds_withDestructorConstructions h) hc

/-- The lemma of a proof against the full attacker holds. -/
theorem ofFullAttacker_holds [ModuloTheory registry] {ψ : TraceFormula Sig}
    (h : ModuloTheory.Holds registry.withDestructorConstructions ψ)
    (hc : (ψ.toNNF true).closed = true) : (ofFullAttacker h hc).Holds :=
  ofModuloHolds_holds _ hc

end ReusableLemma

end Tamalean.Core
