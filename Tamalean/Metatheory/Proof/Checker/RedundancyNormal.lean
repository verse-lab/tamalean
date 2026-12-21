module

public import Tamalean.Metatheory.Proof.Checker.RedundancyPairingSound
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Engine.Proof.Checker.RedundancyShapes
import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Proof.Sources.Deduction

/-!
# Normal construction: the redundancy criterion of a theory whose constructions cancel

Under Diffie-Hellman or xor the attacker can *construct* a pair without knowing its components:
from `KU(<a, b>^x)` and `KU(x⁻¹)` the construction rule of `exp` concludes `KU(<a, b>)`, since
`(<a, b>^x)^(x⁻¹)` normalizes to the pair; likewise `x ⊕ (x ⊕ <a, b>)` under xor.  Tamarin
excludes such derivations by its first normal-form condition (CSF'12, §V-C, N1): every rule
instance of a normal dependency graph is ↓-normal.  A construction `c_g` instantiated so that its
conclusion `g(x₁, …, xₙ)` is reducible is not, and an instance whose conclusion would have to be
normalized to a term that is no longer an application of a symbol of the theory certainly is not.

* **The criterion** (`NormalConstruction`, step-local): a construction step at a symbol of the
  theory (`inT`) concludes a term on the theory's layer (`onLayer`): an application of one of
  its symbols, not one of the layer atoms (`Theory/LayerAtoms`) its premises carry.  A pair is
  such a layer atom, so on the traces the criterion keeps only the pair's own construction rule
  concludes `KU(<a, b>)`; that is what the pairing evidence needs (`transparentSplit_normal`).
* **The redundancy elimination** (`normalEliminate`, a local rewriting that reads the original
  steps before).  A construction at `g` concluding a layer atom `w` has a premise `KU v` with
  `w` a layer atom of `v` (the theory's layer-atom law).  How was `KU v` obtained?
  - From a construction that keeps `w` as a layer atom of one of its arguments, recursively; and
    in the end
  - either from a step that made `w` itself known: then `KU w` is known already, and the step is
    dropped;
  - or by a `coerce` of a `KD` the attacker deconstructed: then the theory's deconstruction
    rules (`AttackerRules.kdTheoryRule`, Tamarin's `d_exp`, `d_xor`) replay the constructions
    as deconstructions, with the same valuations (`kdRoute`), from that `KD` to `KD w`, and a
    `coerce` makes it `KU w`.  For `(<a, b>^x)^(x⁻¹)` coerced from a received `<a, b>^x`, that
    is `d_exp(<a, b>^x, x⁻¹)` and `coerce(<a, b>)`; the coerced pair is then taken apart and
    rebuilt by pairing's elimination, which comes next.
  The replacement concludes what the step concluded, logs only `KU` actions, and has no
  construction at all, so the trace stays valid with the same `kuFreeLabels`
  (`normalEliminate_valid`) and meets the criterion (`normalEliminate_criterion`).
* **The checker hook**: the forbidden pattern `kuOffLayer` (`ForbiddenPattern.ofLoggedResolved`):
  a context that names a step of the construction rule of a symbol of the theory and logs at its
  slot the `KU` of a term off the theory's layer.  An attacker's step records no conclusion; a
  construction logs the `KU` of the term it concludes, so the pattern reads that action, after
  the context's definitions, and the terms the context's equations equate the logged term with.
  A term is off the layer under every valuation when the context sorts it (a fresh name, a public
  constant), when it is a name whose normal form is off the layer, or when it is an application
  of a constructor outside the theory, whose root the carrier keeps off the layer
  (`offLayerPattern`).  An application of a symbol of the theory to open terms may normalize to
  anything, and is not such a term.  Under Diffie-Hellman the cases "`KU(~x)` by `ku_exp`, by
  `ku_mult`, by `ku_inv`" of a fresh name have that shape, and the checker over non-redundant
  traces closes them.
* **What it needs of a registry** (`NormalConstruction.Requirements`): the default attacker
  followed by protocol rules, fresh names from `fr` alone, `coerce`, a symbol predicate `inT`
  whose symbols are constructors that are not argument-wise and have the theory's deconstruction
  rule at every argument position (all decided by the kernel, `okB`), the carrier's layer-atom law
  (`GTheory.LayerAtomsLaw`), proved once per theory (`Tamalean.Metatheory.Theories.DHGroup.rtheory_layerAtomsClosed`,
  `Tamalean.Metatheory.Theories.Xor.rtheory_layerAtomsClosed`) and lifted through the model's destructors
  and ground equations (`RTheory.withDestructors_layerAtomsLaw`), and that the carrier keeps every
  other constructor's root off the layer (`GTheory.OffLayerRoots`: argument-wise there,
  `offLayerRoots_of_argwise`, or a ground head, which normalizes to itself or to a constant,
  `RTheory.withDestructors_offLayerRoots`).

The criterion asks of a construction's conclusion only that its root stays on the theory's
layer, which is all eager splitting reads; Tamarin's ↓-normality of the whole instance is
stronger.  It comes first among the built-in criteria, before normal deduction and pairing
(`Builtin.deductionCriteria`), so its elimination has no earlier criterion to keep.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The theory's layer -/

/-- A term off the layer is its own only layer atom. -/
theorem layerAtoms_of_onLayer {inT : Sig.FunSym → Bool} {t : Sig.GTerm}
    (h : onLayer inT t = false) : layerAtoms inT t = [t] := by
  cases t with
  | metaVar e => exact e.elim
  | fresh n => simp
  | const c => simp
  | func g args => exact layerAtoms_func_out h args

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The layer-atom law of a carrier**, for the theory symbols `inT`: at a theory symbol, every
layer atom of the normal form of an application is a layer atom of the normal form of one of its
arguments.  The normalizer rearranges and cancels layer atoms, and never makes one. -/
def GTheory.LayerAtomsLaw (T : GTheory Sig) (inT : Sig.FunSym → Bool) : Prop :=
  ∀ g, inT g = true → ∀ (vs : List Sig.GTerm) (w : Sig.GTerm),
    w ∈ layerAtoms inT (T.normTerm (.func g vs)) → ∃ v ∈ vs, w ∈ layerAtoms inT (T.normTerm v)

/-- **A theory's layer-atom law survives the model's destructors**: the carrier of a rewrite
theory `R` with destructor equations `D` has the law for `R`'s symbols, from `R`'s own
(`LayerAtomsClosed`). -/
theorem RTheory.withDestructors_layerAtomsLaw (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).LayerAtomsLaw
      (fun f => !R.isOpaque f) :=
  fun _ hg vs _ hw => (destrTop_layerAtomsClosed R D hd hR).norm_func hg vs hw

/-- The layer-atom law of a theory, for its combination with the model's destructors. -/
theorem RTheory.withDestructors_layerAtomsClosed (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top) :
    LayerAtomsClosed (fun f => !R.isOpaque f) (RTheory.withDestructors R D hc hd).top :=
  destrTop_layerAtomsClosed R D hd hR

/-- **The carrier keeps the other constructors' roots off the layer**: normalizing an
application of a constructor that is not a symbol of the theory yields a term off the layer,
and no application of another argument-wise symbol. -/
def GTheory.OffLayerRoots (T : GTheory Sig) (inT : Sig.FunSym → Bool) : Prop :=
  ∀ g, Sig.isDestructor g = false → inT g = false → ∀ vs : List Sig.GTerm,
    onLayer inT (T.normTerm (.func g vs)) = false ∧
      ∀ f, T.argwise f = true → ∀ bs, T.normTerm (.func g vs) = .func f bs → g = f

/-- A carrier argument-wise at every constructor that is not a symbol of the theory keeps their
roots. -/
theorem GTheory.offLayerRoots_of_argwise (T : GTheory Sig) (inT : Sig.FunSym → Bool)
    (h : Sig.funSymbols.all (fun g => Sig.isDestructor g || inT g || T.argwise g) = true) :
    T.OffLayerRoots inT := by
  intro g hd hg vs
  have hw : T.argwise g = true := by
    have := List.all_eq_true.mp h g (Sig.funSymbols_complete g)
    simpa [hd, hg] using this
  rw [T.argwise_sound g hw]
  exact ⟨hg, fun f _ bs heq => by injection heq⟩

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization in
/-- **The layer of a model's equations keeps them too**, when every constructor off the theory is
opaque to the theory below (which then keeps its head) and has no rule or a ground one, and no
symbol opaque to it is a theory symbol: a ground rule's head normalizes to itself or to a ground
right-hand side, a quoted constant or a nullary symbol opaque to the theory below, which is off
the layer and not argument-wise. -/
theorem RTheory.withDestructors_offLayerRoots (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (inT : Sig.FunSym → Bool)
    (h : Sig.funSymbols.all (fun g =>
      (Sig.isDestructor g || inT g ||
        (R.isOpaque g && (D.ruleFor g).all fun r => GRewriteRule.publicGround r.rhs)) &&
      (!R.isOpaque g || !inT g)) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).OffLayerRoots inT := by
  have hg' : ∀ g, (Sig.isDestructor g || inT g ||
        (R.isOpaque g && (D.ruleFor g).all fun r => GRewriteRule.publicGround r.rhs)) = true ∧
      (!R.isOpaque g || !inT g) = true := fun g => by
    have := List.all_eq_true.mp h g (Sig.funSymbols_complete g)
    simpa only [Bool.and_eq_true] using this
  intro g hd' hg vs
  have hop : R.isOpaque g = true ∧ (D.ruleFor g).all (fun r => GRewriteRule.publicGround r.rhs) =
      true := by simpa [hd', hg] using (hg' g).1
  change onLayer inT (Normalization.norm (destrTop R D) (.func g vs)) = false ∧
    ∀ f, destrOpaque R D f = true → ∀ bs,
      Normalization.norm (destrTop R D) (.func g vs) = .func f bs → g = f
  rw [Normalization.norm_func]
  have hcs : ∀ c ∈ vs.map (Normalization.norm (destrTop R D)), Canon R.top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)
  -- `R` keeps the head of `g`, on the layer's (canonical) arguments
  have hkeep : R.top g (vs.map (Normalization.norm (destrTop R D))) =
      .func g (vs.map (Normalization.norm (destrTop R D))) := top_opaque_id R hop.1 hcs
  have kept : onLayer inT (.func g (vs.map (Normalization.norm (destrTop R D)))) = false ∧
      ∀ f, destrOpaque R D f = true → ∀ bs,
        GTerm.func g (vs.map (Normalization.norm (destrTop R D))) = .func f bs → g = f :=
    ⟨hg, fun f _ bs heq => by injection heq⟩
  cases hr : D.ruleFor g with
  | none => rw [destrTop_of_none R D hr, hkeep]; exact kept
  | some r =>
      cases hm : dmatchList r.args (vs.map (Normalization.norm (destrTop R D))) [] with
      | none => rw [destrTop_of_nomatch R D hr hm, hkeep]; exact kept
      | some σ =>
          rw [destrTop_of_match R D hr hm]
          obtain ⟨hrmem, -⟩ := D.ruleFor_some hr
          have hground : GRewriteRule.publicGround r.rhs = true := by
            simpa [hr] using hop.2
          rcases ground_result_cases R D hd hrmem hground (DBind.toVal σ) with ⟨s, hs⟩ |
            ⟨c, -, hv, hc', -, hrhs⟩
          · rw [hs]; exact ⟨rfl, fun f _ bs heq => by cases heq⟩
          · rw [hv]
            refine ⟨?_, fun f hf bs heq => ?_⟩
            · have := (hg' c).2
              simp only [hc', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at this
              exact this
            · injection heq with hcf _
              subst hcf
              have := ((destrOpaque_iff R D).mp hf).2.2
              rw [hrhs] at this
              cases this

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Construction steps -/

section Construction

variable (inT : Sig.FunSym → Bool)

/-- The theory symbol at which the step is a construction (`ku_g`), if any. -/
def theoryConstruction? (st : GStep Sig) : Option Sig.FunSym :=
  match st.lawfulRule.rule.conclusions with
  | [.KU (.func g _)] =>
      if inT g && decide (st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) then some g
      else none
  | _ => none

variable {inT}

theorem theoryConstruction?_eq_some {st : GStep Sig} {g : Sig.FunSym} :
    theoryConstruction? inT st = some g ↔
      inT g = true ∧ st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g := by
  constructor
  · intro h
    unfold theoryConstruction? at h
    split at h
    · rename_i g' _ _
      split at h
      · rename_i hc
        cases h
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
      · cases h
    · cases h
  · rintro ⟨hg, hr⟩
    unfold theoryConstruction?
    rw [hr]
    simp [AttackerRules.kuApplyRule, hg]

/-- The construction rule of a symbol determines the symbol. -/
theorem kuApplyRule_inj {g g' : Sig.FunSym}
    (h : AttackerRules.kuApplyRule Sig g = AttackerRules.kuApplyRule Sig g') : g = g' := by
  have := congrArg GProtocolRule.conclusions h
  simp only [AttackerRules.kuApplyRule, List.cons.injEq, GFact.KU.injEq,
    GTerm.func.injEq, and_true] at this
  exact this.1

/-- The arguments of a construction at `g`, as its valuation gives them. -/
def constructionArgs (σ : Sig.TermValuation) (g : Sig.FunSym) : List Sig.GTerm :=
  (List.range (Sig.funArity g)).map fun k => σ ⟨k⟩

theorem kuApply_conclusion_eval (T : GTheory Sig) (σ : Sig.TermValuation) (g : Sig.FunSym) :
    (GFactPattern.KU (.func g ((List.range (Sig.funArity g)).map fun i => .metaVar ⟨i⟩))).evalT
      T σ = GFact.KU (T.normTerm (.func g (constructionArgs σ g))) := by
  simp [evalT_KU, constructionArgs, Function.comp_def]


  variable {st : GStep Sig} {g : Sig.FunSym} (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g)
include hr

/-- A construction at `g` concludes `KU` of the normal form of `g` applied to its arguments… -/
theorem construction_mem_conclusion {f : GFact Sig} :
    f ∈ st.conclusion ↔ f = GFact.KU (st.theory.normTerm (.func g (constructionArgs st.valuation g))) := by
  rw [GStep.conclusion, hr]
  simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, kuApply_conclusion_eval]

/-- …logs only `KU`… -/
theorem construction_label_isKU : ∀ a ∈ st.label, a.isKU = true := by
  intro a ha
  rw [GStep.label, hr] at ha
  simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton] at ha
  subst ha
  simp [evalT_actKU, GAction.isKU]

/-- …the `KU` of the term it concludes, and nothing else… -/
theorem construction_mem_label {a : GAction Sig} :
    a ∈ st.label ↔
      a = GAction.KU (st.theory.normTerm (.func g (constructionArgs st.valuation g))) := by
  rw [GStep.label, hr]
  simp [AttackerRules.kuApplyRule, evalT_actKU, constructionArgs, Function.comp_def]

/-- …and has the premise `KU` of each normalized argument. -/
theorem construction_mem_premise {k : Nat} (hk : k < Sig.funArity g) :
    GFact.KU (st.theory.normTerm (st.valuation ⟨k⟩)) ∈ st.premise := by
  rw [GStep.mem_premise, hr]
  refine ⟨.KU (.metaVar ⟨k⟩), ?_, by simp⟩
  simp only [AttackerRules.kuApplyRule, List.mem_map, List.mem_range]
  exact ⟨.metaVar ⟨k⟩, ⟨k, hk, rfl⟩, rfl⟩

end Construction

/-! ## The criterion -/

/-- **A normal construction**: a construction step at a symbol of the theory (`inT`) concludes a
term on the theory's layer, not one of the layer atoms its premises carry.  It is the root of
Tamarin's ↓-normality (N1) for construction instances: a construction `c_g` whose conclusion is
normal up to AC is an application of `g`. -/
def NormalConstruction (inT : Sig.FunSym → Bool) (st : GStep Sig) : Prop :=
  ∀ g, inT g = true → st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
    ∀ t, GFact.KU t ∈ st.conclusion → onLayer inT t = true

/-- **The normal-construction criterion**: every construction step at a symbol of the theory
concludes a term on the theory's layer. -/
def normalConstructionCriterion (inT : Sig.FunSym → Bool) : GDetailedTrace Sig → Prop :=
  StepLocal (NormalConstruction inT)

/-! ## What it needs of a registry -/

/-- Tamarin's deconstruction rule of the theory symbol `g` at its argument position `i`
(`AttackerRules.kdTheoryRule`: `d_exp`, `d_xor`), as the default attacker has it. -/
def AttackerRules.kdTheory (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    (g : Sig.FunSym) (i : Nat)
    (_hg : Sig.isDestructor g = false) : GLawfulProtocolRule Sig where
  rule := AttackerRules.kdTheoryRule Sig g i
  role := .attacker
  valid := AttackerRules.kdTheoryRule_valid Sig g i

namespace NormalConstruction

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)

/-- **What the criterion needs of one symbol**: a destructor is no theory symbol; a theory symbol
is not argument-wise, and the registry has its deconstruction rule at every argument position.
(The other constructors are the carrier's law, `GTheory.OffLayerRoots`.) -/
def symbolOkB (g : Sig.FunSym) : Bool :=
  match h : Sig.isDestructor g with
  | true => !inT g
  | false =>
      if inT g then
        !registry.theory.argwise g && (List.range (Sig.funArity g)).all fun i =>
          decide (AttackerRules.kdTheory Sig g i h ∈ registry.rules)
      else true

/-- **The decidable part of the requirements**: `coerce`, fresh names from `fr` alone, and every
symbol `symbolOkB`.  Decided once per model by the kernel. -/
def okB : Bool :=
  decide (AttackerRules.coerce Sig ∈ registry.rules) && registry.freshPayloadCheck &&
    Sig.funSymbols.all (symbolOkB registry inT)

/-- **A registry's evidence that it passes the criterion's requirements**: the theory symbols
`inT`, the registry's shape (the default attacker followed by protocol rules, without union
deconstruction: the criterion is for theories whose constructions cancel, and a union's do
not), the decidable part (`okB`), the carrier's layer-atom law for `inT`, and that it keeps the
other constructors' roots off the layer (`GTheory.OffLayerRoots`: argument-wise there, or a
ground head).  A structure in `Type` (it holds the symbol predicate), so
that the built-in criteria can take it as an option. -/
structure Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Type where
  /-- The symbols of the theory whose constructions may cancel. -/
  inT : Sig.FunSym → Bool
  split : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys
  ok : okB registry inT = true
  layer : registry.theory.LayerAtomsLaw inT
  roots : registry.theory.OffLayerRoots inT

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] (hn : Requirements registry)
include hn

private theorem parts : AttackerRules.coerce Sig ∈ registry.rules ∧
    registry.freshPayloadCheck = true ∧ ∀ g, symbolOkB registry hn.inT g = true := by
  have h := hn.ok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun g => h.2 g (Sig.funSymbols_complete g)⟩

theorem coerce_mem : AttackerRules.coerce Sig ∈ registry.rules := hn.parts.1

theorem payload : registry.freshPayloadCheck = true := hn.parts.2.1

/-- A theory symbol is a constructor. -/
theorem not_destructor {g : Sig.FunSym} (hg : hn.inT g = true) : Sig.isDestructor g = false := by
  have h := hn.parts.2.2 g
  unfold symbolOkB at h
  split at h
  · simp [hg] at h
  · assumption

/-- A theory symbol is not argument-wise. -/
theorem not_argwise {g : Sig.FunSym} (hg : hn.inT g = true) :
    registry.theory.argwise g = false := by
  have h := hn.parts.2.2 g
  unfold symbolOkB at h
  split at h
  · simp [hg] at h
  · simp only [hg, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact h.1

/-- The registry has the deconstruction rule of a theory symbol at each of its positions. -/
theorem kdTheory_mem {g : Sig.FunSym} (hg : hn.inT g = true) (hgd : Sig.isDestructor g = false)
    {i : Nat} (hi : i < Sig.funArity g) : AttackerRules.kdTheory Sig g i hgd ∈ registry.rules := by
  have h := hn.parts.2.2 g
  unfold symbolOkB at h
  split at h
  · simp [hg] at h
  · simp only [hg, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    exact h.2 i hi

end Requirements

end NormalConstruction

/-! ## The deconstruction route -/

section Route

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)

/-- Tamarin's deconstruction rule of `g` at position `i` with the valuation `σ` of a construction
at `g`, as a step: from `KD` of the `i`-th argument and `KU` of the others, `KD` of what the
construction concluded. -/
def kdTheoryStep (g : Sig.FunSym) (i : Nat) (hg : Sig.isDestructor g = false)
    (σ : Sig.TermValuation) : GStep Sig :=
  ⟨AttackerRules.kdTheory Sig g i hg, σ, registry.theory⟩

/-- The first argument of a construction at `g` (valuation `σ`) whose normal form has `w` as a
layer atom. -/
def firstArg (w : Sig.GTerm) (σ : Sig.TermValuation) (g : Sig.FunSym) : Option Nat :=
  (List.range (Sig.funArity g)).find? fun k =>
    decide (w ∈ layerAtoms inT (registry.theory.normTerm (σ ⟨k⟩)))

/-- **The deconstruction route to `KD u`**, read off the steps before (last step first), for the
layer atom `w`: the last step concluding `KU u` was a `coerce` (the route is empty: `KD u` is
known), or a construction at a theory symbol `g` with an argument `v` that has `w` as a layer
atom (the route to `KD v`, then `g`'s deconstruction rule at `v`'s position, with the
construction's valuation).  `none` when the knowledge of `w` came from construction alone. -/
def kdRouteRev (w : Sig.GTerm) : List (GStep Sig) → Sig.GTerm → Option (GDetailedTrace Sig)
  | [], _ => none
  | st :: rest, u =>
      if GFact.KU u ∈ st.conclusion then
        if st.lawfulRule = AttackerRules.coerce Sig then some []
        else
          match theoryConstruction? inT st with
          | some g =>
              if hg : Sig.isDestructor g = false then
                match firstArg registry inT w st.valuation g with
                | some i =>
                    (kdRouteRev w rest (registry.theory.normTerm (st.valuation ⟨i⟩))).map
                      (· ++ [kdTheoryStep registry g i hg st.valuation])
                | none => none
              else none
          | none => none
      else kdRouteRev w rest u

/-- The deconstruction route to `KD u` from the steps `pre`, for the layer atom `w`. -/
def kdRoute (w : Sig.GTerm) (pre : GDetailedTrace Sig) (u : Sig.GTerm) :
    Option (GDetailedTrace Sig) :=
  kdRouteRev registry inT w pre.reverse u

theorem kdRoute_snoc (w : Sig.GTerm) (pre : GDetailedTrace Sig) (st : GStep Sig) (u : Sig.GTerm) :
    kdRoute registry inT w (pre ++ [st]) u = kdRouteRev registry inT w (st :: pre.reverse) u := by
  simp [kdRoute]

/-- Every step of a route is a theory deconstruction. -/
theorem kdRouteRev_steps (w : Sig.GTerm) :
    ∀ (rpre : List (GStep Sig)) (u : Sig.GTerm) (D : GDetailedTrace Sig),
      kdRouteRev registry inT w rpre u = some D → ∀ st ∈ D,
        ∃ g i hg σ, st = kdTheoryStep registry g i hg σ
  | [], _, _, h => by simp [kdRouteRev] at h
  | st :: rest, u, D, h => by
      intro st' hst'
      by_cases hc : GFact.KU u ∈ st.conclusion
      · by_cases hco : st.lawfulRule = AttackerRules.coerce Sig
        · simp [kdRouteRev, hc, hco] at h
          subst h; cases hst'
        · cases hgc : theoryConstruction? inT st with
          | none => simp [kdRouteRev, hc, hco, hgc] at h
          | some g =>
              by_cases hg : Sig.isDestructor g = false
              · cases hi : firstArg registry inT w st.valuation g with
                | none => simp [kdRouteRev, hc, hco, hgc, hg, hi] at h
                | some i =>
                    simp only [kdRouteRev, hc, hco, hgc, hg, hi, ↓reduceIte, ↓reduceDIte,
                      Option.map_eq_some_iff] at h
                    obtain ⟨D', hD', rfl⟩ := h
                    rcases List.mem_append.mp hst' with h' | h'
                    · exact kdRouteRev_steps w rest _ D' hD' st' h'
                    · simp only [List.mem_singleton] at h'
                      exact ⟨g, i, hg, st.valuation, h'⟩
              · simp [kdRouteRev, hc, hco, hgc, hg] at h
      · simp only [kdRouteRev, hc, ↓reduceIte] at h
        exact kdRouteRev_steps w rest u D h st' hst'

end Route

/-! ### Facts about one theory deconstruction -/

section KdStep

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {g : Sig.FunSym} {i : Nat}
  {hg : Sig.isDestructor g = false} {σ : Sig.TermValuation}

theorem kdTheoryStep_label : (kdTheoryStep registry g i hg σ).label = 0 := by
  simp [GStep.label, kdTheoryStep, AttackerRules.kdTheory, AttackerRules.kdTheoryRule]

theorem kdTheoryStep_conclusion {f : GFact Sig} :
    f ∈ (kdTheoryStep registry g i hg σ).conclusion ↔
      f = GFact.KD (registry.theory.normTerm (.func g (constructionArgs σ g))) := by
  simp [GStep.conclusion, kdTheoryStep, AttackerRules.kdTheory, AttackerRules.kdTheoryRule,
    evalT_KD, constructionArgs, Function.comp_def]

theorem kdTheoryStep_premise {f : GFact Sig} :
    f ∈ (kdTheoryStep registry g i hg σ).premise ↔ ∃ k < Sig.funArity g,
      f = if k = i then GFact.KD (registry.theory.normTerm (σ ⟨k⟩))
        else GFact.KU (registry.theory.normTerm (σ ⟨k⟩)) := by
  simp only [GStep.premise, kdTheoryStep, AttackerRules.kdTheory, AttackerRules.kdTheoryRule,
    List.map_map, Multiset.mem_coe, List.mem_map, List.mem_range, Function.comp_def]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    split <;> simp [evalT_KD, evalT_KU]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    split <;> simp [evalT_KD, evalT_KU]

theorem kdTheoryStep_noLinear : filterLinear (kdTheoryStep registry g i hg σ).premise = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro f hf
  obtain ⟨k, -, rfl⟩ := kdTheoryStep_premise.mp hf
  split <;> simp

/-- A theory deconstruction is no construction. -/
theorem kdTheoryStep_not_construction {g' : Sig.FunSym} :
    (kdTheoryStep registry g i hg σ).lawfulRule.rule ≠ AttackerRules.kuApplyRule Sig g' := by
  intro h
  have := congrArg GProtocolRule.conclusions h
  simp [kdTheoryStep, AttackerRules.kdTheory, AttackerRules.kdTheoryRule,
    AttackerRules.kuApplyRule] at this

end KdStep

/-- `coerce` is no construction. -/
theorem coerce_not_construction {g : Sig.FunSym} :
    (AttackerRules.coerce Sig).rule ≠ AttackerRules.kuApplyRule Sig g := by
  intro h
  have := congrArg GProtocolRule.conclusions h
  simp [AttackerRules.coerce, AttackerRules.kuApplyRule, GTermPattern.x] at this

/-! ### What a route does -/

section RouteSpec

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hn : NormalConstruction.Requirements registry)

/-- A persistent premise of a step is in the persistent part of the state it fires from. -/
theorem GTransition.persistent_premise {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ st.premise)
    (hp : f.isPersistent = true) : f ∈ s.persistent := by
  cases h with
  | mk _ frame _ _ _ hpers => exact hpers (by simp [filterPersistent, hf, hp])

/-- A persistent fact after a step was there before, or the step concluded it. -/
theorem GTransition.persistent_origin {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ s'.persistent) :
    f ∈ s.persistent ∨ f ∈ st.conclusion := by
  cases h with
  | mk _ frame _ _ _ _ =>
    rcases Finset.mem_union.mp hf with hf | hf
    · exact .inl hf
    · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
      exact .inr hf.1

/-- The first argument found has the layer atom, and is an argument. -/
theorem firstArg_spec {inT : Sig.FunSym → Bool} {w : Sig.GTerm} {σ : Sig.TermValuation}
    {g : Sig.FunSym} {i : Nat} (h : firstArg registry inT w σ g = some i) :
    i < Sig.funArity g ∧ w ∈ layerAtoms inT (registry.theory.normTerm (σ ⟨i⟩)) := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  exact ⟨List.mem_range.mp hm, hp⟩

/-- An argument with the layer atom is found. -/
theorem firstArg_isSome {inT : Sig.FunSym → Bool} {w : Sig.GTerm} {σ : Sig.TermValuation}
    {g : Sig.FunSym} (h : ∃ v ∈ constructionArgs σ g, w ∈ layerAtoms inT (registry.theory.normTerm v)) :
    (firstArg registry inT w σ g).isSome := by
  obtain ⟨v, hv, hw⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
  rw [firstArg, List.find?_isSome]
  exact ⟨k, hk, by simpa using hw⟩

/-- **A route runs**, given the deconstruction rules of the layer's symbols: from any state with the persistent facts of the state the steps before
reach, it ends with `KD u`, only adding facts. -/
theorem kdRoute_runs_of {inT : Sig.FunSym → Bool}
    (hmem : ∀ {g : Sig.FunSym}, inT g = true → ∀ (hgd : Sig.isDestructor g = false) {i : Nat},
      i < Sig.funArity g → AttackerRules.kdTheory Sig g i hgd ∈ registry.rules)
    {w : Sig.GTerm} {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) :
    ∀ {u : Sig.GTerm} {D : GDetailedTrace Sig}, kdRoute registry inT w pre u = some D →
      ∀ t : GState Sig, s.persistent ⊆ t.persistent →
        ∃ t', GSteps registry t D t' ∧ t.Le t' ∧ GFact.KD u ∈ t'.persistent := by
  induction pre using List.reverseRecOn generalizing s with
  | nil => intro u D h; simp [kdRoute, kdRouteRev] at h
  | append_singleton dt ra ih =>
      obtain ⟨s₁, hdt, hra⟩ := hpre.snoc_inv
      intro u D h t hsub
      have hsub₁ : s₁.persistent ⊆ t.persistent := fun _ hf => hsub (hra.persistent_subset hf)
      rw [kdRoute_snoc] at h
      simp only [kdRouteRev] at h
      split at h
      · rename_i hc
        split at h
        · -- a `coerce`: its `KD` premise is known
          rename_i hco
          cases h
          refine ⟨t, .refl t, .refl t, ?_⟩
          rw [coerce_mem_conclusion hco] at hc
          cases hc
          exact hsub₁ (hra.persistent_premise (coerce_mem_premise hco) rfl)
        · split at h
          · rename_i g hgc
            split at h
            · rename_i hgd
              split at h
              · rename_i i hi
                obtain ⟨D', hD', rfl⟩ := Option.map_eq_some_iff.mp h
                obtain ⟨hgT, hr⟩ := theoryConstruction?_eq_some.mp hgc
                obtain ⟨hik, -⟩ := firstArg_spec hi
                have hth : ra.theory = registry.theory := hra.theory_eq
                obtain ⟨t₁, g₁, le₁, hKD⟩ := ih hdt hD' t hsub₁
                -- the deconstruction fires
                obtain ⟨t₂, g₂, le₂, hc₂⟩ := fire_available registry
                  (st := kdTheoryStep registry g i hgd ra.valuation)
                  (hmem hgT hgd hik) rfl
                  (by simp [kdTheoryStep, AttackerRules.kdTheory, AttackerRules.kdTheoryRule])
                  kdTheoryStep_noLinear
                  (by
                    intro f hf
                    obtain ⟨k, hk, rfl⟩ := kdTheoryStep_premise.mp hf
                    split
                    · rename_i hki; subst hki; exact hKD
                    · refine le₁.2 (hsub₁ (hra.persistent_premise ?_ rfl))
                      have := construction_mem_premise hr hk
                      rwa [hth] at this)
                refine ⟨t₂, g₁.append (GSteps.single g₂), le₁.trans le₂, hc₂ _ ?_ rfl⟩
                rw [kdTheoryStep_conclusion]
                rw [construction_mem_conclusion hr, hth] at hc
                cases hc
                rfl
              · cases h
            · cases h
          · cases h
      · exact ih hdt h t hsub₁

/-- **Without a route, the layer atom is known**, on steps before whose constructions off the
layer conclude terms off it: when the steps before give no route to
`KD u`, the attacker knows `KU w` for every layer atom `w` of `u`. -/
theorem kdRoute_none_of {inT : Sig.FunSym → Bool}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {thys unions : List Sig.FunSym}
    (hs : ProtocolSplit registry axioms ps thys unions) (hpay : registry.freshPayloadCheck = true)
    (hlayer : registry.theory.LayerAtomsLaw inT) {w : Sig.GTerm} {pre : GDetailedTrace Sig}
    {s : GState Sig} (hpre : GSteps registry initialState pre s)
    (hroots : ∀ st ∈ pre, ∀ g, Sig.isDestructor g = false → inT g = false →
      st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
      onLayer inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) = false) :
    ∀ {u : Sig.GTerm}, GFact.KU u ∈ s.persistent → w ∈ layerAtoms inT u →
      kdRoute registry inT w pre u = none → GFact.KU w ∈ s.persistent := by
  induction pre using List.reverseRecOn generalizing s with
  | nil => intro u hu; rw [hpre.nil_inv] at hu; simp at hu
  | append_singleton dt ra ih =>
      obtain ⟨s₁, hdt, hra⟩ := hpre.snoc_inv
      intro u hu hwu h
      rw [kdRoute_snoc] at h
      have hth : ra.theory = registry.theory := hra.theory_eq
      by_cases hc : GFact.KU u ∈ ra.conclusion
      · -- the step concluded `KU u`: how?
        -- `u` off the layer is its own layer atom, and known
        have offLayer : onLayer inT u = false → GFact.KU w ∈ s.persistent := by
          intro hu'
          rw [layerAtoms_of_onLayer hu', List.mem_singleton] at hwu
          rw [hwu]; exact hu
        simp only [kdRouteRev, hc, ↓reduceIte] at h
        rcases ku_producer hs hra.rule_mem hc with hco | hp | hgf | ⟨g, hgd, hr⟩
        · simp [hco] at h
        · -- `pub`: a constant
          refine offLayer ?_
          have := AttackerRules.pub_concludes_const (dt := [ra]) (p := 0) (by simp) hp hc hra.side
          rcases u with e | _ | _ | ⟨_, _⟩
          · exact e.elim
          · simp [GTerm.IsConst] at this
          · rfl
          · simp [GTerm.IsConst] at this
        · -- `gen_fresh`: a fresh name
          refine offLayer ?_
          have hFr := AttackerRules.genFresh_consumes_fresh (dt := [ra]) (p := 0) (by simp) hgf hc
          have hFrs : GFact.Fr u ∈ s₁ := hra.premise_avail _ (Multiset.mem_of_mem_filter hFr)
          have := reachable_Fr_isFresh registry hpay (dt := dt) (i := dt.length)
            (by rwa [List.take_length]) hFrs
          rcases u with e | _ | _ | ⟨_, _⟩
          · exact e.elim
          · rfl
          · simp [GTerm.IsFresh] at this
          · simp [GTerm.IsFresh] at this
        · cases hgT : inT g with
          | false =>
              -- a construction off the theory: its root stays off the layer
              refine offLayer ?_
              rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hc
              subst hc
              exact hroots ra (by simp) g hgd hgT hr
          | true =>
              -- a construction at a theory symbol: the layer atom is in an argument
              have hco : ra.lawfulRule ≠ AttackerRules.coerce Sig := by
                intro heq; rw [heq] at hr; exact coerce_not_construction hr
              simp only [hco, ↓reduceIte, theoryConstruction?_eq_some.mpr ⟨hgT, hr⟩] at h
              rw [dite_eq_left hgd] at h
              rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hc
              subst hc
              obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
                (firstArg_isSome (registry := registry) (hlayer g hgT _ w hwu))
              simp only [hi, Option.map_eq_none_iff] at h
              obtain ⟨hik, hwi⟩ := firstArg_spec hi
              have hKUi : GFact.KU (registry.theory.normTerm (ra.valuation ⟨i⟩)) ∈ s₁.persistent := by
                have := construction_mem_premise hr hik
                rw [hth] at this
                exact hra.persistent_premise this rfl
              exact hra.persistent_subset (ih hdt (fun st h => hroots st (List.mem_append_left _ h)) hKUi hwi h)
      · simp only [kdRouteRev] at h
        simp only [hc, ↓reduceIte] at h
        rcases hra.persistent_origin hu with hu₁ | hu₁
        · exact hra.persistent_subset (ih hdt (fun st h => hroots st (List.mem_append_left _ h)) hu₁ hwu h)
        · exact absurd hu₁ hc

include hn

/-- **A route runs**: from any state with the persistent facts of the state the steps before
reach, it ends with `KD u`, only adding facts. -/
theorem kdRoute_runs {w : Sig.GTerm} {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) :
    ∀ {u : Sig.GTerm} {D : GDetailedTrace Sig}, kdRoute registry hn.inT w pre u = some D →
      ∀ t : GState Sig, s.persistent ⊆ t.persistent →
        ∃ t', GSteps registry t D t' ∧ t.Le t' ∧ GFact.KD u ∈ t'.persistent :=
  kdRoute_runs_of (fun hgT hgd _ hi => hn.kdTheory_mem hgT hgd hi) hpre

/-- **Without a route, the layer atom is known**: when the steps before give no route to
`KD u`, the attacker knows `KU w` for every layer atom `w` of `u`. -/
theorem kdRoute_none {w : Sig.GTerm} {pre : GDetailedTrace Sig}
    {s : GState Sig} (hpre : GSteps registry initialState pre s) :
    ∀ {u : Sig.GTerm}, GFact.KU u ∈ s.persistent → w ∈ layerAtoms hn.inT u →
      kdRoute registry hn.inT w pre u = none → GFact.KU w ∈ s.persistent :=
  let ⟨_, _, _, hs⟩ := hn.split
  kdRoute_none_of hs hn.payload hn.layer hpre fun _ _ g hgd hgT _ => (hn.roots g hgd hgT _).1

end RouteSpec

/-! ## The redundancy elimination -/

section Eliminate

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)

/-- What the elimination puts in the place of a step.  A construction at a theory symbol `g` that
concludes a layer atom `w` becomes the route from the `KD` of a coerced term to `KD w` through
the argument that carries `w`, `g`'s deconstruction rule there, and `coerce w`; or nothing, when
`w` is known by construction.  Every other step is kept. -/
def normalBlock (pre : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  match theoryConstruction? inT st with
  | some g =>
      if onLayer inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) then [st]
      else if hg : Sig.isDestructor g = false then
        match firstArg registry inT
            (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) st.valuation g with
        | some i =>
            match kdRoute registry inT
                (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) pre
                (registry.theory.normTerm (st.valuation ⟨i⟩)) with
            | some D => D ++ [kdTheoryStep registry g i hg st.valuation,
                coerceStep registry (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))]
            | none => []
        | none => [st]
      else [st]
  | none => [st]

/-- **The normal-construction elimination**: every construction at a theory symbol that concludes
a layer atom is replaced by its deconstruction route and a `coerce`, or dropped when the layer
atom is known by construction. -/
def normalEliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite fun pre st => normalBlock registry inT pre st

variable {registry}

/-- The cases of a block: the step itself, nothing, or a route, a deconstruction and a `coerce`
for a construction at a theory symbol concluding a layer atom. -/
theorem normalBlock_cases (pre : GDetailedTrace Sig) (st : GStep Sig) :
    normalBlock registry inT pre st = [st] ∨
      ∃ g, theoryConstruction? inT st = some g ∧
        onLayer inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) = false ∧
        ∃ hg : Sig.isDestructor g = false, ∃ i, firstArg registry inT
          (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) st.valuation g = some i ∧
          ((kdRoute registry inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))
              pre (registry.theory.normTerm (st.valuation ⟨i⟩)) = none ∧
              normalBlock registry inT pre st = []) ∨
            ∃ D, kdRoute registry inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))
              pre (registry.theory.normTerm (st.valuation ⟨i⟩)) = some D ∧
              normalBlock registry inT pre st = D ++ [kdTheoryStep registry g i hg st.valuation,
                coerceStep registry
                  (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))]) := by
  cases hgc : theoryConstruction? inT st with
  | none => left; simp [normalBlock, hgc]
  | some g =>
      by_cases hl : onLayer inT
          (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) = true
      · left; simp [normalBlock, hgc, hl]
      · simp only [Bool.not_eq_true] at hl
        by_cases hgd : Sig.isDestructor g = false
        · cases hi : firstArg registry inT
              (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) st.valuation g with
          | none => left; simp [normalBlock, hgc, hl, hgd, hi]
          | some i =>
              right
              refine ⟨g, by rfl, hl, hgd, i, hi, ?_⟩
              cases hD : kdRoute registry inT
                  (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) pre
                  (registry.theory.normTerm (st.valuation ⟨i⟩)) with
              | none =>
                  exact .inl ⟨by rfl, by simp [normalBlock, hgc, hl, hgd, hi, hD]⟩
              | some D =>
                  exact .inr ⟨D, by rfl, by simp [normalBlock, hgc, hl, hgd, hi, hD]⟩
        · left; simp [normalBlock, hgc, hl, hgd]

/-- **The block simulates its step**, given the facts its route reads: from any state offering at least what the step starts
from, it runs to a state offering at least what the step leads to. -/
theorem normalBlock_spec_of {inT : Sig.FunSym → Bool}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys unions : List Sig.FunSym} (hs : ProtocolSplit registry axioms ps thys unions)
    (hpay : registry.freshPayloadCheck = true) (hco : AttackerRules.coerce Sig ∈ registry.rules)
    (hmem : ∀ {g : Sig.FunSym}, inT g = true → ∀ (hgd : Sig.isDestructor g = false) {i : Nat},
      i < Sig.funArity g → AttackerRules.kdTheory Sig g i hgd ∈ registry.rules)
    (hlayer : registry.theory.LayerAtomsLaw inT)
    {pre : GDetailedTrace Sig} {st : GStep Sig} {s s' t : GState Sig}
    (hpre : GSteps registry initialState pre s)
    (hroots : ∀ st ∈ pre, ∀ g, Sig.isDestructor g = false → inT g = false →
      st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
      onLayer inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) = false)
    (hst : GTransition registry s st s') (hle : s.Le t) :
    ∃ t', GSteps registry t (normalBlock registry inT pre st) t' ∧ s'.Le t' := by
  rcases normalBlock_cases (registry := registry)
      inT pre st with hb | ⟨g, hgc, hl, hgd, i, hi, hcase⟩
  · rw [hb]
    obtain ⟨t', g', le'⟩ := hst.mono hle
    exact ⟨t', GSteps.single g', le'⟩
  · obtain ⟨hgT, hr⟩ := theoryConstruction?_eq_some.mp hgc
    have hth : st.theory = registry.theory := hst.theory_eq
    obtain ⟨hik, hwi⟩ := firstArg_spec hi
    set w := registry.theory.normTerm (.func g (constructionArgs st.valuation g)) with hw
    have hconc : ∀ f ∈ st.conclusion, f = GFact.KU w := by
      intro f hf; rw [construction_mem_conclusion hr, hth] at hf; exact hf
    have hKUi : GFact.KU (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ s.persistent := by
      have := construction_mem_premise hr hik
      rw [hth] at this
      exact hst.persistent_premise this rfl
    rcases hcase with ⟨hD, hb⟩ | ⟨D, hD, hb⟩
    · -- nothing: `KU w` is known
      rw [hb]
      have hKUw := kdRoute_none_of hs hpay hlayer hpre hroots hKUi hwi hD
      refine ⟨t, .refl t, (hst.le_of_concluded fun f hf => ?_).trans hle⟩
      rw [hconc f hf]
      exact ⟨rfl, hKUw⟩
    · -- the route, the deconstruction and `coerce w`
      rw [hb]
      obtain ⟨t₁, g₁, le₁, hKD⟩ := kdRoute_runs_of hmem hpre hD t hle.2
      obtain ⟨t₂, g₂, le₂, hc₂⟩ := fire_available registry
        (st := kdTheoryStep registry g i hgd st.valuation) (hmem hgT hgd hik) rfl
        (by simp [kdTheoryStep, AttackerRules.kdTheory, AttackerRules.kdTheoryRule])
        kdTheoryStep_noLinear
        (by
          intro f hf
          obtain ⟨k, hk, rfl⟩ := kdTheoryStep_premise.mp hf
          split
          · rename_i hki; subst hki; exact hKD
          · refine le₁.2 (hle.2 (hst.persistent_premise ?_ rfl))
            have := construction_mem_premise hr hk
            rwa [hth] at this)
      have hKDw : GFact.KD w ∈ t₂.persistent := hc₂ _ (kdTheoryStep_conclusion.mpr rfl) rfl
      have hnorm : registry.theory.normTerm w = w := registry.theory.normTerm_idempotent _
      obtain ⟨t₃, g₃, le₃, hc₃⟩ := fire_available registry (st := coerceStep registry w)
        hco rfl rfl
        (by
          apply Multiset.filter_eq_nil.mpr
          intro f hf
          rw [GStep.premise] at hf
          simp only [coerceStep, AttackerRules.coerce, List.map_cons, List.map_nil,
            Multiset.mem_coe, List.mem_singleton] at hf
          subst hf
          simp [evalT_KD])
        (by
          intro f hf
          rw [GStep.premise] at hf
          simp only [coerceStep, AttackerRules.coerce, List.map_cons, List.map_nil,
            Multiset.mem_coe, List.mem_singleton] at hf
          subst hf
          simpa [evalT_KD, GTermPattern.x, hnorm] using hKDw)
      have hKUw : GFact.KU w ∈ t₃.persistent := by
        refine hc₃ _ ?_ rfl
        rw [coerce_mem_conclusion rfl]
        simp [coerceTerm, coerceStep, hnorm]
      have gall : GSteps registry t (D ++ [kdTheoryStep registry g i hgd st.valuation,
          coerceStep registry w]) t₃ := g₁.append ((GSteps.single g₂).append (GSteps.single g₃))
      refine ⟨t₃, gall, hst.le_of_replacement hle gall ?_ fun f hf => ?_⟩
      · intro st' hst'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst'
        rcases hst' with hst' | rfl | rfl
        · obtain ⟨g', i', hg', σ', rfl⟩ := kdRouteRev_steps registry inT w _ _ _ hD st' hst'
          exact kdTheoryStep_noLinear
        · exact kdTheoryStep_noLinear
        · apply Multiset.filter_eq_nil.mpr
          intro f hf
          rw [GStep.premise] at hf
          simp only [coerceStep, AttackerRules.coerce, List.map_cons, List.map_nil,
            Multiset.mem_coe, List.mem_singleton] at hf
          subst hf
          simp [evalT_KD]
      · rw [hconc f hf]
        exact ⟨rfl, hKUw⟩

variable (hn : NormalConstruction.Requirements registry)
include hn

/-- **The block simulates its step**: from any state offering at least what the step starts
from, it runs to a state offering at least what the step leads to. -/
theorem normalBlock_spec {pre : GDetailedTrace Sig} {st : GStep Sig} {s s' t : GState Sig}
    (hpre : GSteps registry initialState pre s) (hst : GTransition registry s st s')
    (hle : s.Le t) :
    ∃ t', GSteps registry t (normalBlock registry hn.inT pre st) t' ∧ s'.Le t' :=
  let ⟨_, _, _, hs⟩ := hn.split
  normalBlock_spec_of hs hn.payload hn.coerce_mem (fun hgT hgd _ hi => hn.kdTheory_mem hgT hgd hi)
    hn.layer hpre (fun _ _ g hgd hgT _ => (hn.roots g hgd hgT _).1) hst hle

omit hn in
/-- A list of steps that log only `KU` actions adds nothing to `kuFreeLabels`. -/
private theorem kuFreeLabels_eq_nil_of {dt : GDetailedTrace Sig}
    (h : ∀ st ∈ dt, ∀ a ∈ st.label, a.isKU = true) : dt.kuFreeLabels = [] := by
  induction dt with
  | nil => rfl
  | cons st dt ih =>
      rw [show st :: dt = [st] ++ dt from rfl, GDetailedTrace.kuFreeLabels_append,
        GDetailedTrace.kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
        ih fun st' hst' => h st' (List.mem_cons_of_mem _ hst'), List.nil_append]

/-- The block of a step has the step's `kuFreeLabels`. -/
theorem kuFreeLabels_normalBlock (pre : GDetailedTrace Sig) (st : GStep Sig) :
    (normalBlock registry hn.inT pre st).kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  rcases normalBlock_cases (registry := registry)
      hn.inT pre st with hb | ⟨g, hgc, -, hgd, i, -, hcase⟩
  · rw [hb]
  · obtain ⟨-, hr⟩ := theoryConstruction?_eq_some.mp hgc
    rw [GDetailedTrace.kuFreeLabels_singleton_eq_nil (construction_label_isKU hr)]
    rcases hcase with ⟨-, hb⟩ | ⟨D, hD, hb⟩
    · rw [hb]; rfl
    · rw [hb]
      refine kuFreeLabels_eq_nil_of fun st' hst' a ha => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst'
      rcases hst' with hst' | rfl | rfl
      · obtain ⟨g', i', hg', σ', rfl⟩ := kdRouteRev_steps registry hn.inT _ _ _ _ hD st' hst'
        simp [kdTheoryStep_label] at ha
      · simp [kdTheoryStep_label] at ha
      · exact coerce_label_isKU rfl a ha

/-- The elimination keeps the trace's `kuFreeLabels`. -/
theorem kuFreeLabels_normalEliminate (dt : GDetailedTrace Sig) :
    (normalEliminate registry hn.inT dt).kuFreeLabels = dt.kuFreeLabels :=
  GDetailedTrace.kuFreeLabels_rewrite fun pre st _ => kuFreeLabels_normalBlock hn pre st

/-- The elimination keeps a trace a trace of the registry. -/
theorem normalEliminate_traces {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    registry.DetailedTraces (normalEliminate registry hn.inT dt) :=
  htr.rewrite fun _ _ _ _ _ _ hpre hst hle => normalBlock_spec hn hpre hst hle

/-- **The elimination keeps a trace valid.** -/
theorem normalEliminate_valid {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) :
    registry.ValidTrace (normalEliminate registry hn.inT dt) :=
  hv.of_kuFreeLabels (normalEliminate_traces hn hv.1) (kuFreeLabels_normalEliminate hn dt)

omit hn in
/-- A step the elimination keeps is a normal construction, given the layer-atom law. -/
theorem normalConstruction_of_kept_of {inT : Sig.FunSym → Bool}
    (hlayer : registry.theory.LayerAtomsLaw inT)
    (hnd : ∀ {g : Sig.FunSym}, inT g = true → Sig.isDestructor g = false)
    {pre : GDetailedTrace Sig} {st : GStep Sig}
    (hth : st.theory = registry.theory) (hb : normalBlock registry inT pre st = [st]) :
    NormalConstruction inT st := by
  intro g hgT hr t ht
  have hgc := theoryConstruction?_eq_some.mpr ⟨hgT, hr⟩
  rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at ht
  subst ht
  by_contra hl
  simp only [Bool.not_eq_true] at hl
  have hgd := hnd hgT
  have hw : registry.theory.normTerm (.func g (constructionArgs st.valuation g)) ∈
      layerAtoms inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) := by
    rw [layerAtoms_of_onLayer hl]; exact List.mem_singleton_self _
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
    (firstArg_isSome (registry := registry) (hlayer g hgT _ _ hw))
  cases hD : kdRoute registry inT
      (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) pre
      (registry.theory.normTerm (st.valuation ⟨i⟩)) with
  | none =>
      have : normalBlock registry inT pre st = [] := by
        simp [normalBlock, hgc, hl, hgd, hi, hD]
      rw [this] at hb; cases hb
  | some D =>
      have : normalBlock registry inT pre st = D ++ [kdTheoryStep registry g i hgd st.valuation,
          coerceStep registry (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))] := by
        simp [normalBlock, hgc, hl, hgd, hi, hD]
      rw [this] at hb
      have := congrArg List.length hb
      simp at this

/-- A step the elimination keeps is a normal construction. -/
theorem normalConstruction_of_kept {pre : GDetailedTrace Sig} {st : GStep Sig}
    (hth : st.theory = registry.theory) (hb : normalBlock registry hn.inT pre st = [st]) :
    NormalConstruction hn.inT st :=
  normalConstruction_of_kept_of hn.layer hn.not_destructor hth hb

/-- **Every step of the elimination's result is a normal construction.** -/
theorem normalEliminate_criterion {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    normalConstructionCriterion hn.inT (normalEliminate registry hn.inT dt) := by
  intro st' hst'
  obtain ⟨pre, st, hp, hm⟩ := GDetailedTrace.mem_rewrite hst'
  have hth : st.theory = registry.theory := by
    obtain ⟨_, hs⟩ := htr
    exact hs.step_theory st (hp.subset (by simp))
  rcases normalBlock_cases (registry := registry)
      hn.inT pre st with hb | ⟨g, -, -, hgd, i, -, hcase⟩
  · rw [hb, List.mem_singleton] at hm
    subst hm
    exact normalConstruction_of_kept hn hth hb
  · rcases hcase with ⟨-, hb⟩ | ⟨D, hD, hb⟩
    · rw [hb] at hm; cases hm
    · rw [hb] at hm
      intro g' _ hr'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | rfl | rfl
      · obtain ⟨g'', i', hg', σ', rfl⟩ := kdRouteRev_steps registry hn.inT _ _ _ _ hD st' hm
        exact absurd hr' kdTheoryStep_not_construction
      · exact absurd hr' kdTheoryStep_not_construction
      · exact absurd hr' coerce_not_construction

end Eliminate

/-! ## The forbidden pattern `kuOffLayer` -/

section Pattern

variable (inT : Sig.FunSym → Bool)

variable {inT} in
theorem theoryConstructionRule_spec {r : GLawfulProtocolRule Sig}
    (h : theoryConstructionRule inT r = true) :
    ∃ g, inT g = true ∧ r.rule = AttackerRules.kuApplyRule Sig g := by
  unfold theoryConstructionRule at h
  split at h
  · rename_i g _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨g, h⟩
  · cases h

/-- A pattern `offLayerPattern` accepts is valued off the layer, under a test `sorted` of terms
valued as fresh names or public constants. -/
theorem offLayerPattern_sound_of {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {inT : Sig.FunSym → Bool} (hroots : registry.theory.OffLayerRoots inT) {tv : Sig.TermValuation}
    {sorted : Sig.GTermPattern → Bool}
    (hsorted : ∀ p, sorted p = true → (registry.theory.normTerm (p.eval tv)).IsFresh ∨
      (registry.theory.normTerm (p.eval tv)).IsConst)
    {p : Sig.GTermPattern} (h : offLayerPattern inT registry.theory sorted p = true) :
    onLayer inT (registry.theory.normTerm (p.eval tv)) = false := by
  simp only [offLayerPattern, Bool.or_eq_true] at h
  rcases h with h | h
  · cases hN : registry.theory.normTerm (p.eval tv) with
    | metaVar e => exact e.elim
    | fresh _ => rfl
    | const _ => rfl
    | func f args =>
        have := hsorted p h
        rw [hN] at this
        simp [GTerm.IsFresh, GTerm.IsConst] at this
  · cases p with
    | func f as =>
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
        exact (hroots f h.1 h.2 _).1
    | fresh _ | const _ => simpa using h
    | metaVar _ => simp at h

/-- **The forbidden pattern `kuOffLayer`**: a context that names a step of the construction rule
of a symbol of the theory and logs at its slot the `KU` of a term off the theory's layer
(`offLayerPattern`), read after the context's definitions, or of a term that one of its
equations equates with such a term.  A construction logs the `KU` of the term it concludes, which
is on the layer on every trace the criterion keeps. -/
def kuOffLayerOf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {inT : Sig.FunSym → Bool} (hroots : registry.theory.OffLayerRoots inT)
    (Pre : GDetailedTrace Sig → Prop) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalConstructionCriterion inT dt :=
  ForbiddenPattern.ofLoggedResolved "kuOffLayer" (theoryConstructionRule inT)
    (offLayerPattern inT registry.theory)
    fun h st hst tv _ _ hsorted hrule hbad hlog => by
      obtain ⟨g, hg, hr⟩ := theoryConstructionRule_spec hrule
      have hon := h.2 st hst g hg hr _ ((construction_mem_conclusion hr).mpr rfl)
      rw [construction_mem_label hr, GAction.KU.injEq] at hlog
      rw [← hlog, offLayerPattern_sound_of hroots hsorted hbad] at hon
      cases hon

/-- A pattern `offLayerPattern` accepts is valued off the layer, under a test `sorted` of terms
valued as fresh names or public constants. -/
theorem offLayerPattern_sound {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hn : NormalConstruction.Requirements registry) {tv : Sig.TermValuation}
    {sorted : Sig.GTermPattern → Bool}
    (hsorted : ∀ p, sorted p = true → (registry.theory.normTerm (p.eval tv)).IsFresh ∨
      (registry.theory.normTerm (p.eval tv)).IsConst)
    {p : Sig.GTermPattern} (h : offLayerPattern hn.inT registry.theory sorted p = true) :
    onLayer hn.inT (registry.theory.normTerm (p.eval tv)) = false :=
  offLayerPattern_sound_of hn.roots hsorted h

/-- **The forbidden pattern `kuOffLayer`**: a context that names a step of the construction rule
of a symbol of the theory and logs at its slot the `KU` of a term off the theory's layer
(`offLayerPattern`), read after the context's definitions, or of a term that one of its
equations equates with such a term.  A construction logs the `KU` of the term it concludes, which
is on the layer on every trace the criterion keeps. -/
def kuOffLayer {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hn : NormalConstruction.Requirements registry)
    (Pre : GDetailedTrace Sig → Prop) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalConstructionCriterion hn.inT dt :=
  ForbiddenPattern.ofLoggedResolved "kuOffLayer" (theoryConstructionRule hn.inT)
    (offLayerPattern hn.inT registry.theory)
    fun h st hst tv _ _ hsorted hrule hbad hlog => by
      obtain ⟨g, hg, hr⟩ := theoryConstructionRule_spec hrule
      have hon := h.2 st hst g hg hr _ ((construction_mem_conclusion hr).mpr rfl)
      rw [construction_mem_label hr, GAction.KU.injEq] at hlog
      rw [← hlog, offLayerPattern_sound hn hsorted hbad] at hon
      cases hon


end Pattern

/-! ## The package -/

/-- **The normal-construction criterion as a redundancy criterion**, for the theory symbols of a
registry that passes its requirements, as the first criterion: its elimination has nothing
earlier to keep.  Its forbidden pattern is `kuOffLayer`. -/
def normalConstruction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hn : NormalConstruction.Requirements registry) :
    RedundancyStep registry (fun _ => True) where
  criterion := normalConstructionCriterion hn.inT
  eliminate := RedundancyStep.Pass.exists
    { eliminate := normalEliminate registry hn.inT
      valid _ hv _ := normalEliminate_valid hn hv
      establishes _ hv _ := normalEliminate_criterion hn hv.1
      preserves _ _ _ := trivial
      labels dt _ _ := kuFreeLabels_normalEliminate hn dt }
  patterns := [kuOffLayer hn _]

/-! ## How it composes with pairing -/

section Compose

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **Pairing's elimination keeps the criterion**: it inserts `coerce`s, projections and
constructions of transparent heads, and a transparent head is argument-wise, so its construction
concludes an application of itself. -/
theorem normalConstructionCriterion_pairingEliminate (inT : Sig.FunSym → Bool)
    (heads : List (TransparentHead registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (h : normalConstructionCriterion inT dt) :
    normalConstructionCriterion inT (pairingEliminate registry heads dt) := by
  refine StepLocal.rewrite h fun pre st hp st' hst' => ?_
  by_cases hk : transparentCoerce registry heads st = true
  · right
    simp only [pairingBlock, hk, ↓reduceIte] at hst'
    simp only [transparentCoerce, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hth : st.theory = registry.theory := by
      obtain ⟨_, hs⟩ := htr
      exact hs.step_theory st (hp.subset (by simp))
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    cases derivedStep_of_mem registry heads _ hnorm st' hst' with
    | coerce v _ _ => intro g _ hr; exact absurd hr coerce_not_construction
    | proj h _ i hi whole =>
        intro g _ hr
        have hc := congrArg GProtocolRule.conclusions hr
        simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some, (h.ok'.2.2.2.2.2 i hi).2.2.1, AttackerRules.kuApplyRule,
          List.cons.injEq, and_true] at hc
        cases hc
    | construct h _ whole =>
        intro g hgT hr t ht
        have hhr : (constructStep registry h whole).lawfulRule.rule =
            AttackerRules.kuApplyRule Sig h.f := h.ok'.2.2.2.2.1
        obtain rfl : g = h.f := kuApplyRule_inj (hr.symm.trans hhr)
        rw [construction_mem_conclusion hhr, GFact.KU.injEq] at ht
        subst ht
        simp only [constructStep]
        rw [registry.theory.argwise_sound _ h.ok'.2.1]
        exact hgT
  · left
    simp only [pairingBlock, Bool.not_eq_true] at hk hst'
    simpa [hk] using hst'

/-- **Eager splitting is sound on the traces normal construction and pairing keep**: a
construction at a symbol of the theory concludes no transparent application, which is off the
theory's layer (a transparent head is argument-wise, a theory symbol is not), and the carrier
brings no argument-wise head to the root of another construction (`GTheory.OffLayerRoots`), so it
concludes an application of its own head (`transparentSplit_of`). -/
theorem transparentSplit_normal (hn : NormalConstruction.Requirements registry)
    {heads : List (TransparentHead registry)} {NR : GDetailedTrace Sig → Prop}
    (hpair : ∀ dt, NR dt → pairingCriterion registry heads dt)
    (hnc : ∀ dt, NR dt → normalConstructionCriterion hn.inT dt)
    {h : TransparentHead registry} (hh : h ∈ heads) :
    Refutation.Checker.TransparentSplit registry NR h.f h.arity := by
  obtain ⟨axioms, ps, thys, hs⟩ := hn.split
  refine transparentSplit_of registry heads ⟨axioms, ps, thys, [], hs⟩ hn.payload hpair hh ?_
  intro dt hv hN st hst g hg hr args _ hc
  have hth : st.theory = registry.theory := by
    obtain ⟨_, hs⟩ := hv.1
    exact hs.step_theory st hst
  cases hgT : hn.inT g with
  | false =>
      rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hc
      exact (hn.roots g hg hgT _).2 h.f h.ok'.2.1 args hc.symm
  | true =>
      have hon := hnc dt hN st hst g hgT hr _ hc
      have : registry.theory.argwise h.f = false := hn.not_argwise hon
      rw [h.ok'.2.1] at this
      cases this

end Compose

end Tamalean.Metatheory
