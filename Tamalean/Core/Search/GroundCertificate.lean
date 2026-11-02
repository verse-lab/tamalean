module

public import Tamalean.Core.Search.Completeness
public import Tamalean.Core.Theory.GroundLayerSound

/-!
# The theory certificate of a ground layer

A model with `builtins: signing`, or with equations of its own whose right-hand side is a public
constant, has a **ground layer** as its carrier: the equations `verify(sign(m, k), m, pk(k)) =
true` on top of a base without them (`RTheory.withGround`, as the frontend builds it,
`emitGroundModel`).  The completeness statements ask the carrier for the theory certificate
(`TheoryCertificate`, `ModelScope.theory`).  This file gives it for a ground layer over a base
that is argument-wise at every constructor and has no table of variants and no group, which is
the base of every model with ground equations and no equational builtin
(`TheoryCertificate.of_ground`).  The statements then hold of such a model, the search running on
the model with the equations, where the gaps of the layer hold (`GroundGaps`).

The certificate's facts, on a ground layer:

* **proved**: no reduction of an equational theory has a case, and the group conflict closes no
  leaf (the base has no table of variants and no group, and the layer adds none);
* **proved outside the heads of the ground equations** (the narrowed facts): normalization
  commutes with every constructor that heads no ground equation
  (`GTheory.withGround_normTerm_func`), and the argument-wise gate admits every constructor that
  is neither such a head nor the head of a right-hand side (`GTheory.withGround_argwise`); at those
  heads they are gaps;
* **gaps** (`GroundGaps`, each field marked `TODO (completeness gap):`): both rewrites keep the
  invariant; the search's moves supply data that pass the shape tests; equated patterns have one
  value, for patterns that avoid the heads of the ground equations and for the others; and the
  carrier's flag selects the code for a structural carrier.

Four of the gaps are false as stated on every model with a ground equation: the flag, the gate
and the commutation at the heads, and one value for equated patterns with a head.  Each stands for its
readers, which must be proved again modulo the theory; the field goes when they are.  Until then
the statements say nothing of a model with ground equations.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm Normalization

variable {Sig : GProtocolSignature}

/-! ## The narrowed facts -/

section Narrowed

variable (B : RTheory Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
  (hB : B.AlienSubterm) (hG : G.DisjointFrom B)

/-- **Normalization over a ground layer commutes with every symbol that heads no ground equation**,
where the base is argument-wise at it: the layer normalizes such an application as the base does
(`groundTop_of_none`), and the base, at an argument-wise symbol, keeps the head over the normal
forms of the arguments.  So over a base argument-wise at every constructor, it commutes with every
constructor but the heads of the ground equations (`verify`), right-hand sides (`true`) included. -/
theorem _root_.Tamalean.Core.GTheory.withGround_normTerm_func {f : Sig.FunSym}
    (hop : B.isOpaque f = true) (hf : G.hasRule f = false) (args : List Sig.GTerm) :
    (GTheory.ofRTheory (RTheory.withGround B G hB hG)).normTerm (.func f args) =
      .func f (args.map (GTheory.ofRTheory (RTheory.withGround B G hB hG)).normTerm) := by
  show norm (groundTop B G) (.func f args) = .func f (args.map (norm (groundTop B G)))
  rw [norm_func, groundTop_of_none B G (G.hasRule_eq_false.mp hf)]
  exact B.top_eq_of_opaque hop (canon_b_of_norm B G hB hG args)

/-- **The argument-wise gate of a ground layer admits every symbol that is neither the head of a
ground equation nor the head of a right-hand side**, where the base's gate admits it
(`groundOpaque`). -/
theorem _root_.Tamalean.Core.GTheory.withGround_argwise {f : Sig.FunSym}
    (hop : B.isOpaque f = true) (hf : (G.hasRule f || G.isRhsHead f) = false) :
    (GTheory.ofRTheory (RTheory.withGround B G hB hG)).argwise f = true := by
  simp only [Bool.or_eq_false_iff] at hf
  show groundOpaque B G f = true
  simp [groundOpaque, hop, hf.1, hf.2]

end Narrowed

/-! ## The gaps -/

/-- **What a ground layer does not give of the theory certificate yet**, over the registry
`registry` whose carrier is a ground layer with the ground equations `G`: each field is a fact
the completeness proofs read, or the part of one at the heads of the ground equations, and each
is a gap, discharged by the change its docstring names.  The heads are of two kinds: the heads of
the equations (`G.hasRule`: `verify`), and the heads of their right-hand sides (`G.isRhsHead`:
`true`). -/
structure GroundGaps (registry : GRuleRegistry Sig) (G : GroundRules Sig.toGTermSignature) :
    Prop where
  /-- TODO (completeness gap): **both rewrites keep the invariant**, the substitution of a
  definition and the rewriting of a term (`InvariantFacts.rewrites`).  Over a structural carrier the
  proof reads that two patterns equal as open terms have one value (`Invariant.rewrites`); over a
  ground layer `verify(sign(?m, ?k), ?m, pk(?k))` and `true` are equal as open terms and have two
  values, so the proof does not carry, and whether the invariant survives a rewriting is open.  No
  model is known where it fails.  Discharged by the change that states the invariant's solutions
  modulo the theory, where a rewriting keeps them by the congruence of normalization. -/
  rewrites : (Invariant.conjunction registry).Rewrites registry
  /-- TODO (completeness gap): **the search's moves supply data that pass the shape tests**, where
  the context passes them (`SearchFacts.dataPass`).  Over a structural carrier the rewriting takes
  no move; over a ground layer it can (`verify` is no argument-wise symbol, so the search lists its
  applications as redexes), and its target is the normalizer's output.  Likely true: a ground
  right-hand side is a nullary application of a symbol without an equation, and the base is
  structural.  No model is known where it fails.  Discharged by the change that proves the search's
  moves off structural carriers keep the shape tests, from that law of the normalizer's output. -/
  dataPass : ∀ {test : Sig.GTerm → Bool} {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}, Passes (.concrete test) ctx →
    Passes ShapeTest.scope ctx → m ∈ acceptedMoves registry D ctx memo next →
    m.1.dataPasses (.concrete test) = true
  /-- TODO (completeness gap): **two patterns the check equates have one value, where they avoid
  the heads of the ground equations** after the definitions (`TermFacts.equatedValues`, narrowed).
  Over such patterns the layer normalizes as its base does (`norm_g_eq_norm_b`), and the base is
  structural, so the proof over a structural carrier carries (`eval_eq_of_openEq`).  True by that
  argument; no model is known where it fails.  Discharged by the change that proves the narrowed
  facts of every ground layer over a structural carrier. -/
  equatedAvoiding : ∀ {ctx : Ctx Sig} {a b : Sig.GTermPattern}, Passes ShapeTest.scope ctx →
    a.passes ShapeTest.scope = true → b.passes ShapeTest.scope = true →
    (patAvoids G.hasRule (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) a) &&
      patAvoids G.hasRule (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) b)) = true →
    equated registry (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a b =
      true → ∀ θ,
    (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a).eval θ =
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b).eval θ
  /-- TODO (completeness gap): **two patterns the check equates have one value, where one of them
  has a head of a ground equation** after the definitions (`TermFacts.equatedValues`, the rest).
  False on every model with a ground equation: the check equates `verify(sign(?m, ?k), ?m, pk(?k))` with `true`, as
  open terms, and their values differ; the signing model of `Tamalean/Test/Search/Completeness.lean`
  reaches such a pair, its rule `Accept` logging `verify(s, m, pk(k))`.  What its readers need is
  one value modulo the theory, which holds for every carrier (`openEq_sound`): the resolution by
  the definitions is a solution of the leaf's equations, and the trace read off a leaf realizes it.
  Discharged, and the field deleted, by the changes that state the invariant's solutions modulo the
  theory and that prove the read-off trace realizes the leaf modulo the theory. -/
  equatedRuleHeads : ∀ {ctx : Ctx Sig} {a b : Sig.GTermPattern}, Passes ShapeTest.scope ctx →
    a.passes ShapeTest.scope = true → b.passes ShapeTest.scope = true →
    (patAvoids G.hasRule (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) a) &&
      patAvoids G.hasRule (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) b)) = false →
    equated registry (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a b =
      true → ∀ θ,
    (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a).eval θ =
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b).eval θ
  /-- TODO (completeness gap): **normalization commutes with the heads of the ground equations**
  (`TermFacts.constructorsNormal`, at the heads; elsewhere it does,
  `GTheory.withGround_normTerm_func`).  False on every model with a ground equation: `verify(sign(a, k), a, pk(k))`
  normalizes to `true`.  Its readers drop the normalizer from the built trace's values: the replay
  of the read-off trace, the formulas of the built trace and the saturation's matches.  Discharged,
  and the field deleted, by the changes that prove the read-off trace realizes the leaf modulo the
  theory and that the check is exact for the built trace modulo the theory. -/
  constructorsNormal : ∀ f, G.hasRule f = true → Sig.isDestructor f = false →
    ∀ args : List Sig.GTerm,
      registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm)
  /-- TODO (completeness gap): **the argument-wise gate admits the heads of the ground equations and
  of their right-hand sides** (`TermFacts.argwise`, at the heads; elsewhere it does,
  `GTheory.withGround_argwise`).  False on every model with a ground equation: the gate leaves out `verify` and
  `true` (`groundOpaque`).  Its readers descend through a head: the split of a `KU`, the criteria
  the built trace meets, the walk behind a `KD` of a variable, and the moves of an equation, of a
  sort condition and of a fresh name two nodes take.  Discharged, and the field deleted, by the
  change that gives every equation, sort condition and normal-form condition at a head of a ground
  equation a move (with the tables of variants and the sort closer at those heads), and by the
  change that proves the read-off trace realizes the leaf modulo the theory. -/
  argwise : ∀ f, (G.hasRule f || G.isRhsHead f) = true → Sig.isDestructor f = false →
    registry.theory.argwise f = true
  /-- TODO (completeness gap): **the carrier's flag selects the search's code for a structural
  carrier** (`TermFacts.syntactic`).  False on every model with a ground equation: its normalizer is not the
  identity on constructors (`GTheory.constructorStructural` is `false`), and no narrower flag is
  complete, since a guard `A(true)` matches an observation `A(verify(?s, ?m, pk(?k)))` under some
  solutions.  Its readers: the universals of the built trace (`evalT_guarded`), the instance a leaf
  lacks (`saturationMove?_isSome_of_uninstantiated`) and the move of a fresh name two nodes take
  (`hasMove_of_freshTwice`).  Discharged, and the field deleted, by the change that proves those
  readers for the search's code off structural carriers (saturation modulo the theory, fresh names
  after the definitions), with the exactness of the check for the built trace. -/
  syntactic : registry.theory.constructorStructural = true

/-- **A ground layer gives the theory certificate from its gaps** (`GroundGaps`): for a registry
whose carrier is a ground layer with the equations `G` over a base `B` that is argument-wise at
every constructor (`hop`, which the frontend proves of its bases) and has no table of variants
(`hv`) and no group (`hg`), as the frontend builds every model with ground equations and no
equational builtin.  No reduction of an equational theory has a case and the group conflict closes
no leaf, the layer keeping the base's tables and groups; normalization commutes with a constructor
and the gate admits it, outside the heads of the ground equations (`GTheory.withGround_normTerm_func`,
`GTheory.withGround_argwise`); everything else is a gap. -/
theorem TheoryCertificate.of_ground {registry : GRuleRegistry Sig}
    {B : RTheory Sig.toGTermSignature} {G : GroundRules Sig.toGTermSignature}
    {hB : B.AlienSubterm} {hG : G.DisjointFrom B}
    (hT : registry.theory = GTheory.ofRTheory (RTheory.withGround B G hB hG))
    (hop : ∀ f, Sig.isDestructor f = false → B.isOpaque f = true)
    (hv : B.variants = []) (hg : B.groups = []) (gaps : GroundGaps registry G) :
    TheoryCertificate registry := by
  have hv' : registry.theory.variants = [] := by rw [hT]; exact hv
  have hg' : registry.theory.groups = [] := by rw [hT]; exact hg
  refine ⟨⟨.of_nil hv' hg', gaps.rewrites⟩,
    ⟨gaps.dataPass, fun _ => by simp [groupConflict, hg']⟩,
    ⟨fun hsh ha hb h θ => ?_, fun f hf args => ?_, fun f hf => ?_, gaps.syntactic⟩⟩
  · cases hav : (patAvoids G.hasRule (resolveN (ctxDefs registry.theory _)
        ((ctxDefs registry.theory _).length + 1) _) &&
      patAvoids G.hasRule (resolveN (ctxDefs registry.theory _)
        ((ctxDefs registry.theory _).length + 1) _))
    · exact gaps.equatedRuleHeads hsh ha hb hav h θ
    · exact gaps.equatedAvoiding hsh ha hb hav h θ
  · cases hr : G.hasRule f
    · rw [hT]
      exact GTheory.withGround_normTerm_func B G hB hG (hop f hf) hr args
    · exact gaps.constructorsNormal f hr hf args
  · cases hh : (G.hasRule f || G.isRhsHead f)
    · rw [hT]
      exact GTheory.withGround_argwise B G hB hG (hop f hf) hh
    · exact gaps.argwise f hh hf

end Tamalean.Core.Refutation.Search
