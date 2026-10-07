import Tamalean.Core.FullAttacker.Swap
import Tamalean.Core.FullAttacker.Registry
import Tamalean.Core.NonRedundant.DeconstructionFirst
import Tamalean.Core.Theory.DestructorLayerSound
import Tamalean.Core.Theory.GroundLayerSound

/-!
# What the bridge to the full attacker needs of a model

The bridge turns a trace of the full registry, whose attacker also applies destructors, into one
of the registry.  It replaces each destructor construction by steps of the registry's attacker, and
for that it needs to know three things of the model, collected in
`DestructorConstructions.Requirements` and decided once per model:

* **what the normalizer does** (`GTheory.DestructorNormal`): at a destructor applied to normal
  arguments, it either leaves the application alone (a stuck term, swapped with a stand-in that
  `pub` builds), or the arguments match the left-hand side of one of the model's destructor
  equations and the normal form is the instance of its right-hand side; at a constructor, it is
  the identity but for the model's ground equations (`GTheory.GroundNormal`, such as
  `verify(sign(m, k), m, pk(k)) = true`), whose heads the destructor equations do not mention.  The
  carriers the frontend builds for a model without an equational builtin have it, with ground
  equations (`GTheory.destructorNormal_withGround`) or without
  (`GTheory.destructorNormal_ofRTheoryCS`);
* **where the attacker's knowledge comes from**: the attacker's rules the only ones concluding
  knowledge (`DeconstructionFirst.ruleOkB`), `coerce` among them, fresh names from `fr` only.  So a
  `KU` of an application without its `KD` was built by the construction at its head, whose
  arguments the attacker knows, or by a ground equation's construction, which concludes a constant
  (`DestructorConstructions.ku_args_of_not_kd`);
* **that the deconstruction rules reach every equation's result** (`topWalkB`): from the top of each
  destructor equation `d(p₁, …, pₙ) = y`, the walk down the argument containing `y` finds, at every
  level the attacker did not build himself, a deconstruction rule of the registry
  (`DeconstructionFirst.walkClosed`).  Tamarin's deconstruction rules are exactly those
  (`AttackerRules.kdRulesOf`).

Besides, `pub` is a rule (it builds the stand-ins), the rules are constructor-only, and so are the
side conditions' patterns (so that a step fired at swapped values keeps them).

**The walk** (`DestructorConstructions.walk`) is the simulation of a destructor construction that
reduces: from the arguments, which the attacker knows by construction, it descends the equation;
at the first level whose term the attacker has received (its `KD` is there) it fires the covering
deconstruction rule and `coerce`, and where he built the term himself it descends into its
arguments, which he then knows.  The decisions read the simulated state, not the original trace.
-/

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

/-! ## Patterns that avoid some symbols -/

section Avoid

variable {TSig : GTermSignature}

mutual

/-- No application in the pattern is headed by one of the symbols `bad`. -/
def GTermPattern.avoidsHeads (bad : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete _ => true
  | .func f ps => !bad f && GTermPattern.avoidsHeadsList bad ps

def GTermPattern.avoidsHeadsList (bad : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => GTermPattern.avoidsHeads bad p && GTermPattern.avoidsHeadsList bad ps

end

@[simp] theorem GTermPattern.avoidsHeadsList_eq (bad : TSig.FunSym → Bool)
    (ps : List (GTermPattern TSig)) :
    GTermPattern.avoidsHeadsList bad ps = ps.all (GTermPattern.avoidsHeads bad) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [GTermPattern.avoidsHeadsList, ih]

theorem GTermPattern.avoidsHeads_func {bad : TSig.FunSym → Bool} {f : TSig.FunSym}
    {ps : List (GTermPattern TSig)} (h : (GTermPattern.func f ps).avoidsHeads bad = true) :
    bad f = false ∧ ∀ p ∈ ps, p.avoidsHeads bad = true := by
  rw [show (GTermPattern.func f ps).avoidsHeads bad =
      (!bad f && GTermPattern.avoidsHeadsList bad ps) from rfl, GTermPattern.avoidsHeadsList_eq,
    Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨by simpa using h.1, h.2⟩

/-- Avoiding nothing. -/
theorem GTermPattern.avoidsHeads_false :
    ∀ p : GTermPattern TSig, p.avoidsHeads (fun _ => false) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | concrete _ => rfl
  | func f ps ih =>
      rw [show (GTermPattern.func f ps).avoidsHeads (fun _ => false) =
          (!false && GTermPattern.avoidsHeadsList (fun _ => false) ps) from rfl,
        GTermPattern.avoidsHeadsList_eq]
      simpa using ih

/-- The ground layer's discipline (`patAvoids`) avoids the heads. -/
theorem GTermPattern.avoidsHeads_of_patAvoids {heads : TSig.FunSym → Bool} :
    ∀ p : GTermPattern TSig, patAvoids heads p = true → p.avoidsHeads heads = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | concrete _ => intro _; rfl
  | func f ps ih =>
      intro h
      rw [show patAvoids heads (.func f ps) = (!heads f && patAvoidsList heads ps) from rfl,
        Bool.and_eq_true, patAvoidsList_iff] at h
      rw [show (GTermPattern.func f ps).avoidsHeads heads =
          (!heads f && GTermPattern.avoidsHeadsList heads ps) from rfl,
        GTermPattern.avoidsHeadsList_eq, Bool.and_eq_true, List.all_eq_true]
      exact ⟨h.1, fun p hp => ih p hp (h.2 p hp)⟩

end Avoid

/-- The symbol heads one of the ground equations `G`. -/
def groundHead (G : List (GRewriteRule Sig.toGTermSignature)) (f : Sig.FunSym) : Bool :=
  G.any fun r => decide (r.head = f)

theorem groundHead_eq_false {G : List (GRewriteRule Sig.toGTermSignature)} {f : Sig.FunSym}
    (h : groundHead G f = false) : ∀ r ∈ G, r.head ≠ f := by
  intro r hr hrf
  have : groundHead G f = true := List.any_eq_true.mpr ⟨r, hr, by simp [hrf]⟩
  rw [h] at this
  cases this

/-! ## The normalizer read through the model's equations -/

/-- **The normalizer, read through the model's equations**: at a destructor applied to normal
arguments it either leaves the application alone (a stuck term), or the arguments are an
instance of the left-hand side of an equation of `D` for that destructor, and the normal form is
the instance of its right-hand side; and at constructors its only equations are some ground
equations (`GTheory.GroundNormal`), whose heads the argument patterns of `D` do not apply. -/
structure GTheory.DestructorNormal (T : GTheory Sig) (D : DestructorRules Sig.toGTermSignature) :
    Prop where
  dest : ∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
    (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func d args) = .func d args ∨
        ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
          args = r.args.map (·.eval σ) ∧ T.normTerm (.func d args) = r.rhs.eval σ
  ground : ∃ G : List (GRewriteRule Sig.toGTermSignature), T.GroundNormal G ∧
    ∀ r ∈ D.rules, ∀ p ∈ r.args, p.avoidsHeads (groundHead G) = true

/-- **The destructor layer at a destructor head**, on arguments canonical for the base: the
application itself, or the instance of an equation's right-hand side whose left-hand side the
arguments match. -/
theorem destrTop_cases (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    {d : Sig.FunSym} (hop : R.isOpaque d = true) {args : List Sig.GTerm}
    (hcanon : ∀ a ∈ args, Canon R.top a) :
    destrTop R D d args = .func d args ∨
      ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
        args = r.args.map (·.eval σ) ∧ destrTop R D d args = r.rhs.eval σ := by
  cases hr : D.ruleFor d with
  | none =>
      left
      rw [destrTop_of_none R D hr, top_opaque_id R hop hcanon]
  | some r =>
      obtain ⟨hrm, hhead⟩ := D.ruleFor_some hr
      cases hm : dmatchList r.args args [] with
      | none =>
          left
          rw [destrTop_of_nomatch R D hr hm, top_opaque_id R hop hcanon]
      | some σ =>
          right
          exact ⟨r, hrm, hhead, DBind.toVal σ,
            (dmatchList_sound hm σ (DBind.Extends.refl σ)).symm, destrTop_of_match R D hr hm⟩

/-- **The carrier the frontend builds for a model without an equational builtin or ground
equations** reads its destructor equations, and has no equation at constructors. -/
theorem GTheory.destructorNormal_ofRTheoryCS (D : DestructorRules Sig.toGTermSignature)
    (hc : (RTheory.ofAC (AC.ACSpec.empty Sig.toGTermSignature)).Composable)
    (hd : D.DisjointFrom (RTheory.ofAC (AC.ACSpec.empty Sig.toGTermSignature))) (hop) :
    (GTheory.ofRTheoryCS (RTheory.withDestructors (RTheory.ofAC (AC.ACSpec.empty _)) D hc hd)
      hop).DestructorNormal D where
  dest d _ args hargs := by
    have hn : ∀ t, (GTheory.ofRTheoryCS (RTheory.withDestructors
        (RTheory.ofAC (AC.ACSpec.empty _)) D hc hd) hop).normTerm t =
        norm (destrTop (RTheory.ofAC (AC.ACSpec.empty _)) D) t := fun _ => rfl
    simp only [hn] at hargs ⊢
    have hmap : args.map (norm (destrTop (RTheory.ofAC (AC.ACSpec.empty _)) D)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    rw [norm_func, hmap]
    exact destrTop_cases _ D rfl fun a ha =>
      canon_c_to_r _ D (hargs a ha ▸ canon_norm (destrTop_topCanon _ D hc hd) a)
  ground := ⟨[], GTheory.groundNormal_of_structural (GTheory.ofRTheoryCS_structural _ hop),
    fun _ _ p _ => by
      have h0 : groundHead ([] : List (GRewriteRule Sig.toGTermSignature)) = fun _ => false :=
        funext fun _ => rfl
      rw [h0]
      exact GTermPattern.avoidsHeads_false p⟩

/-- **The carrier the frontend builds for a model with ground equations and no equational
builtin** reads its destructor equations, and its only equations at constructors are the ground
ones: the ground layer (`RTheory.withGround`) over the destructor layer over a base to which every
symbol is opaque (the empty theory). -/
theorem GTheory.destructorNormal_withGround (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (G : GroundRules Sig.toGTermSignature) (hB : (RTheory.withDestructors R D hc hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors R D hc hd))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hop : ∀ f, R.isOpaque f = true) :
    (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).DestructorNormal
      D := by
  set B := RTheory.withDestructors R D hc hd with hBdef
  set T := GTheory.ofRTheory (RTheory.withGround B G hB hG) with hT
  have hshape' : ∀ r ∈ G.rules, r.groundShapeB = true := List.all_eq_true.mp hshape
  -- on normal arguments, normalization is the combined constructor, on `B`-canonical arguments
  have hnorm : ∀ f (args : List Sig.GTerm), (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func f args) = groundTop B G f args := by
    intro f args hargs
    have hmap : args.map (norm (groundTop B G)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    show norm (groundTop B G) (.func f args) = _
    rw [norm_func, hmap]
  have hcanon : ∀ (args : List Sig.GTerm), (∀ a ∈ args, T.normTerm a = a) →
      ∀ a ∈ args, Canon B.top a := fun args hargs a ha =>
    canon_g_to_b B G hG ((hargs a ha : norm (groundTop B G) a = a) ▸
      canon_norm (groundTop_topCanon B G hB hG) a)
  -- a symbol with a ground equation is no destructor
  have hGd : ∀ d, Sig.isDestructor d = true → G.ruleFor d = none := by
    intro d hd'
    cases h : G.ruleFor d with
    | none => rfl
    | some r =>
        obtain ⟨hr, rfl⟩ := G.ruleFor_some h
        rw [GRewriteRule.groundShape_head (hshape' r hr)] at hd'
        cases hd'
  -- a constructor has no destructor equation
  have hDc : ∀ f, Sig.isDestructor f = false → D.ruleFor f = none := by
    intro f hf
    cases h : D.ruleFor f with
    | none => rfl
    | some r =>
        obtain ⟨hr, rfl⟩ := D.ruleFor_some h
        rw [(List.all_eq_true.mp hDd) r hr] at hf
        cases hf
  have hBop : ∀ f, Sig.isDestructor f = false → B.isOpaque f = true := by
    intro f hf
    show destrOpaque R D f = true
    simp [destrOpaque, hop f, hDc f hf]
  refine ⟨fun d hdes args hargs => ?_, ⟨G.rules, ?_, fun r hr p hp => ?_⟩⟩
  · rw [hnorm d args hargs, groundTop_of_none B G (hGd d hdes)]
    exact destrTop_cases R D (hop d) fun a ha => canon_c_to_r R D (hcanon args hargs a ha)
  · refine ⟨fun n => rfl, fun c => rfl, hshape', fun f hf args hargs => ?_, fun r hr σ hσ => ?_⟩
    · rw [hnorm f args hargs]
      cases hrf : G.ruleFor f with
      | none =>
          left
          rw [groundTop_of_none B G hrf]
          exact B.top_eq_of_opaque (hBop f hf) (hcanon args hargs)
      | some r =>
          obtain ⟨hrm, hhead⟩ := G.ruleFor_some hrf
          cases hm : dmatchList r.args args [] with
          | none =>
              left
              rw [groundTop_of_nomatch B G hrf hm]
              exact B.top_eq_of_opaque (hBop f hf) (hcanon args hargs)
          | some σ =>
              right
              refine ⟨r, hrm, hhead, DBind.toVal σ,
                (dmatchList_sound hm σ (DBind.Extends.refl σ)).symm, ?_⟩
              rw [groundTop_of_match B G hrf hm]
              exact GRewriteRule.publicGround_eval_indep (G.rhs_ground r hrm) _ _
    · rw [hnorm r.head _ (fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact hσ p hp)]
      obtain ⟨σ', hm, -, -⟩ := dmatchList_complete r.args σ [] (fun _ _ h => by cases h)
      rw [groundTop_of_match B G (G.ruleFor_of_mem hr) hm]
      exact GRewriteRule.publicGround_eval_indep (G.rhs_ground r hr) _ _
  · -- the destructor equations avoid the ground heads
    have hmem : ((GTermPattern.func r.head r.args : GTermPattern _), r.rhs) ∈ B.equations := by
      rw [withDestructors_equations]
      exact List.mem_append_right _ (D.mem_equations hr)
    have havoid := (hG.equations_avoid _ hmem).1
    rw [show patAvoids G.hasRule (.func r.head r.args) =
        (!G.hasRule r.head && patAvoidsList G.hasRule r.args) from rfl, Bool.and_eq_true,
      patAvoidsList_iff] at havoid
    have hheads : G.hasRule = groundHead G.rules := by
      funext f
      apply Bool.eq_iff_iff.mpr
      rw [GroundRules.hasRule_iff]
      simp only [groundHead, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨r', hr'⟩
        obtain ⟨hm, rfl⟩ := G.ruleFor_some hr'
        exact ⟨r', hm, rfl⟩
      · rintro ⟨r', hm, rfl⟩
        exact ⟨r', G.ruleFor_of_mem hm⟩
    rw [← hheads]
    exact GTermPattern.avoidsHeads_of_patAvoids p (havoid.2 p hp)

namespace DestructorConstructions

open DeconstructionFirst

/-! ## The requirements -/

/-- **The walk from the top of a destructor equation `d(p₁, …, pₙ) = y` is closed**: its argument
patterns are constructor-only, and the walk down the argument containing `y` finds a covering
deconstruction rule of `rules` wherever the attacker may have received the term
(`DeconstructionFirst.walkClosed`, from the application `d(p₁, …, pₙ)` with no keys). -/
def topWalkB (rules : List (GLawfulProtocolRule Sig)) (r : GRewriteRule Sig.toGTermSignature) :
    Bool :=
  r.args.all GTermPattern.constructorOnly &&
    walkClosed rules r.rhs (walkFuel + 1) (.func r.head r.args) []

/-- The side conditions of the rule have constructor-only patterns. -/
def sideConditionsConstructorOnly (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.sideConditions.all (·.pattern.constructorOnly)

/-- **What the bridge to the full attacker needs of a registry's rules**, for its destructor
equations `D`: fresh names from `fr` only (`freshPayloadCheck`); `coerce` and `pub`; only the
attacker's rules conclude knowledge, every rule reading `KD` is a closed destruction
(`DeconstructionFirst.ruleOkB`); every rule constructor-only (the registry's flag), and so the side
conditions' patterns; and a closed walk from the top of every equation (`topWalkB`). -/
def okB (registry : GRuleRegistry Sig) (D : DestructorRules Sig.toGTermSignature) : Bool :=
  registry.freshPayloadCheck && decide (AttackerRules.coerce Sig ∈ registry.rules) &&
    decide (AttackerRules.pub Sig ∈ registry.rules) && registry.rules.all (ruleOkB registry.rules) &&
    registry.constructorOnly && registry.rules.all sideConditionsConstructorOnly &&
    D.rules.all (topWalkB registry.rules)

/-- **A registry's evidence that the bridge to its full attacker applies**: its destructor
equations, the decided check (`okB`), and what its normalizer does (`GTheory.DestructorNormal`;
for a generated model without an equational builtin, `GTheory.destructorNormal_ofRTheoryCS`, or
`GTheory.destructorNormal_withGround` when it has ground equations). -/
structure Requirements (registry : GRuleRegistry Sig) : Type where
  destructors : DestructorRules Sig.toGTermSignature
  ok : okB registry destructors = true
  normal : registry.theory.DestructorNormal destructors

namespace Requirements

variable {registry : GRuleRegistry Sig} (hr : Requirements registry)
include hr

private theorem parts : registry.freshPayloadCheck = true ∧
    AttackerRules.coerce Sig ∈ registry.rules ∧ AttackerRules.pub Sig ∈ registry.rules ∧
    (∀ lr ∈ registry.rules, ruleOkB registry.rules lr = true) ∧ registry.constructorOnly = true ∧
    (∀ lr ∈ registry.rules, sideConditionsConstructorOnly lr = true) ∧
    ∀ r ∈ hr.destructors.rules, topWalkB registry.rules r = true := by
  have h := hr.ok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem freshPayload : registry.freshPayloadCheck = true := hr.parts.1

theorem coerce_mem : AttackerRules.coerce Sig ∈ registry.rules := hr.parts.2.1

theorem pub_mem : AttackerRules.pub Sig ∈ registry.rules := hr.parts.2.2.1

theorem ruleOk {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) :
    ruleOkB registry.rules lr = true :=
  hr.parts.2.2.2.1 lr h

theorem constructorOnly : registry.ConstructorOnly :=
  GRuleRegistry.constructorOnly_of_flag hr.parts.2.2.2.2.1

theorem rule_constructorOnly {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) :
    lr.rule.constructorOnly = true :=
  hr.constructorOnly lr h

theorem sideCondition_constructorOnly {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ lr.rule.sideConditions) :
    c.pattern.constructorOnly = true :=
  List.all_eq_true.mp (hr.parts.2.2.2.2.2.1 lr h) c hc

theorem topWalk {r : GRewriteRule Sig.toGTermSignature} (h : r ∈ hr.destructors.rules) :
    (∀ p ∈ r.args, p.constructorOnly = true) ∧
      walkClosed registry.rules r.rhs (walkFuel + 1) (.func r.head r.args) [] = true := by
  have := hr.parts.2.2.2.2.2.2 r h
  simp only [topWalkB, Bool.and_eq_true, List.all_eq_true] at this
  exact this

/-- The concrete terms of every rule are constructor-only. -/
theorem concretes_constructorOnly {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) :
    ∀ t ∈ lr.rule.concretes, t.constructorOnly = true :=
  GProtocolRule.concretes_constructorOnly (hr.rule_constructorOnly h)
    (fun _ hc => hr.sideCondition_constructorOnly h hc)

end Requirements

/-! ## Where the knowledge of an application comes from -/

variable {registry : GRuleRegistry Sig} {G : List (GRewriteRule Sig.toGTermSignature)}

/-- **The `KU` of an application without its `KD`, and without a ground equation at its head, came
from the construction at its head**, so the attacker knows every argument, on a reachable state of
a registry meeting the requirements.  `coerce` would need the `KD`, which is persistent; `pub` and
`gen_fresh` conclude atoms; a ground equation's construction concludes the application itself or
a constant. -/
theorem ku_args_of_not_kd (hr : Requirements registry) (hc : registry.theory.GroundNormal G)
    {pre : GDetailedTrace Sig} {s : GState Sig} (hpre : GSteps registry initialState pre s)
    {f : Sig.FunSym} {bs : List Sig.GTerm} (hku : GFact.KU (.func f bs) ∈ s.persistent)
    (hkd : GFact.KD (.func f bs) ∉ s.persistent) :
    ∀ b ∈ bs, GFact.KU b ∈ s.persistent := by
  obtain ⟨st, hst, hcj⟩ := concluded_of_mem hpre (GState.mem_def.mpr (.inr hku))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
  obtain ⟨s₁, s₂, htake, htrans⟩ := hpre.decompose hj
  have hth := htrans.theory_eq
  have hc' : (pre[j]'hj).theory.GroundNormal G := hth ▸ hc
  -- a persistent premise of the step at `j` is in `s`
  have early : ∀ F ∈ (pre[j]'hj).premise, F.isPersistent = true → F ∈ s.persistent :=
    fun F hF hp => by
      obtain ⟨m, hm, -, hcm, -, -⟩ := fact_origin htake (htrans.premise_avail F hF)
      exact hpre.concluded_mem (List.getElem_mem hm) hcm hp
  rcases ku_classified (hr.ruleOk htrans.rule_mem) (concludesKU_of_mem hcj) with
    hco | hpub | hgf | ⟨g, hg, hrule⟩
  · -- `coerce`: its `KD` premise is persistent, so it is in `s`
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.coerce Sig).rule := by rw [hco]
    have hcj' := hcj
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU', GFact.KU.injEq] at hcj'
    have hkdp : GFact.KD (.func f bs) ∈ (pre[j]'hj).premise := by
      rw [hcj', GStep.premise, hcr]
      simp [AttackerRules.coerce, evalT_KD']
    exact hkd (early _ hkdp rfl)
  · -- `pub` concludes a public name
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.pub Sig).rule := by rw [hpub]
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    have hside := htrans.side (.isConst AttackerRules.x) (by rw [hcr]; simp [AttackerRules.pub])
    simp only [GTermCondition.evalT] at hside
    rw [GFact.KU.injEq] at hcj
    rw [← hcj] at hside
    exact hside
  · -- `gen_fresh` concludes a fresh name
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.genFresh Sig).rule := by rw [hgf]
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    have hfr : GFact.Fr (.func f bs) ∈ (pre[j]'hj).premise := by
      rw [GStep.premise, hcr]
      rw [GFact.KU.injEq] at hcj
      simp [AttackerRules.genFresh, GFactPattern.evalT, (pre[j]'hj).theory.normFact_eq,
        GFactPattern.eval, GFact.mapTerms, hcj]
    exact reachable_Fr_isFresh registry hr.freshPayload htake (htrans.premise_avail _ hfr)
  · -- `ku_g`: the arguments are its premises, or it concluded a ground equation's constant
    have hcr : (pre[j]'hj).lawfulRule.rule = AttackerRules.kuApplyRule Sig g := hrule
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    rw [GFact.KU.injEq, GTermPattern.eval_func, GTheory.GroundNormal.normTerm_func] at hcj
    rcases hc'.ctor g hg _ (GTheory.GroundNormal.normal_map _) with h | ⟨r, hr', -, σ, -, h⟩
    · rw [h, GTerm.func.injEq] at hcj
      obtain ⟨rfl, hargs⟩ := hcj
      intro b hb
      rw [hargs, List.map_map, List.mem_map] at hb
      obtain ⟨q, hq, rfl⟩ := hb
      have hpq : GFactPattern.KU q ∈ (pre[j]'hj).lawfulRule.rule.premises := by
        rw [hcr]
        simp only [AttackerRules.kuApplyRule]
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      have hprem : GFact.KU ((pre[j]'hj).theory.normTerm (q.eval (pre[j]'hj).valuation)) ∈
          (pre[j]'hj).premise :=
        GStep.mem_premise.mpr ⟨_, hpq, evalT_KU' q⟩
      simpa [Function.comp_def] using early _ hprem rfl
    · rw [h] at hcj
      have := (GRewriteRule.groundShape_eval_func (hc'.shape r hr') hcj.symm).1
      intro b hb
      rw [this] at hb
      cases hb

/-! ## Firing a step without linear facts -/

/-- **A step without linear premises or conclusions fires where its persistent premises are**,
and adds its conclusions. -/
theorem fire_persistent {t : GState Sig} {st : GStep Sig} (hmem : st.lawfulRule ∈ registry.rules)
    (htheory : st.theory = registry.theory) (hside : st.sideConditionsHold)
    (hl : filterLinear st.premise = 0) (hpers : filterPersistent st.premise ⊆ t.persistent)
    (hcl : filterLinear st.conclusion = 0) :
    GTransition registry t st ⟨t.linear, t.persistent ∪ filterPersistent st.conclusion⟩ :=
  GTransition.mk' st t hmem htheory hside hpers (by cases t; simp [hl]) (by simp [hcl])

theorem mem_filterPersistent {fs : Multiset (GFact Sig)} {f : GFact Sig} :
    f ∈ filterPersistent fs ↔ f ∈ fs ∧ f.isPersistent = true := by
  simp [filterPersistent]

theorem filterLinear_eq_zero {fs : Multiset (GFact Sig)}
    (h : ∀ f ∈ fs, f.isPersistent = true) : filterLinear fs = 0 :=
  Multiset.filter_eq_nil.mpr fun f hf => by simp [h f hf]

/-- Steps that log only `KU` add nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_eq_nil_of_ku :
    ∀ {blk : GDetailedTrace Sig}, (∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true) →
      blk.kuFreeLabels = []
  | [], _ => rfl
  | st :: blk, h => by
      rw [show st :: blk = [st] ++ blk from rfl, GDetailedTrace.kuFreeLabels_append,
        GDetailedTrace.kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
        kuFreeLabels_eq_nil_of_ku (fun st' hst' => h st' (List.mem_cons_of_mem _ hst')),
        List.nil_append]

/-! ## The walk down an equation -/

/-- A closed walk from a term that is not the result starts at an application. -/
theorem walkClosed_func {rules : List (GLawfulProtocolRule Sig)} {ρ p : Sig.GTermPattern}
    {n : Nat} {keys : List Sig.GTermPattern} (h : walkClosed rules ρ n p keys = true)
    (hne : p ≠ ρ) : ∃ f cs, p = .func f cs := by
  cases n with
  | zero => simp [walkClosed] at h
  | succ n =>
      obtain ⟨f, cs, -, -, hp, -⟩ := walkClosed_succ h hne
      exact ⟨f, cs, hp⟩

variable {L : List Sig.GTerm} {N : Nat}

/-- **The walk down an equation, read off the simulated state** (the simulation of a destructor
construction that reduces).  At the application `f(c₁, …, cₙ)` with the keys `keys`, all of whose
arguments and keys the attacker knows (swapped, in the run `s` of the registry), whose argument
patterns apply no ground equation's head, and from which the walk to the result `ρ` is closed: some
steps of the registry's attacker, without linear facts and logging only `KU`, lead to a state with
the `KU` of the swapped result.  At the argument `q` on the path, the result is known, or the
attacker received `q` (its `KD` is there) and the covering deconstruction rule fires, followed by
`coerce`, or he built `q`, and the walk descends into its arguments, which he then knows
(`ku_args_of_not_kd`). -/
theorem walk (hr : Requirements registry) (hc : registry.theory.GroundNormal G)
    (hL : registry.theory.StuckList L) (hb : GroundBounded G N)
    (hfixR : ∀ lr ∈ registry.rules, ∀ t ∈ lr.rule.concretes,
      GTerm.swapStuck L N (registry.theory.normTerm t) = registry.theory.normTerm t)
    {pre : GDetailedTrace Sig} {s : GState Sig} (hpre : GSteps registry initialState pre s)
    (σ : Sig.TermValuation) (ρ : Sig.GTermPattern) :
    ∀ (n : Nat) (f : Sig.FunSym) (cs keys : List Sig.GTermPattern),
      walkClosed registry.rules ρ n (.func f cs) keys = true →
      GTermPattern.func f cs ≠ ρ →
      (∀ c ∈ cs, c.constructorOnly = true) →
      (∀ c ∈ cs, c.avoidsHeads (groundHead G) = true) →
      (∀ c ∈ cs, GFact.KU (GTerm.swapStuck L N (registry.theory.normTerm (c.eval σ))) ∈
        s.persistent) →
      (∀ k ∈ keys, GFact.KU (GTerm.swapStuck L N (registry.theory.normTerm (k.eval σ))) ∈
        s.persistent) →
      ∃ blk s', GSteps registry s blk s' ∧ s'.linear = s.linear ∧
        s.persistent ⊆ s'.persistent ∧
        GFact.KU (GTerm.swapStuck L N (registry.theory.normTerm (ρ.eval σ))) ∈ s'.persistent ∧
        ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true := by
  set T := registry.theory with hT
  set β := GTerm.swapStuck L N with hβ
  let R := hL.renaming hc N hb
  intro n
  induction n with
  | zero => intro f cs keys hw; simp [walkClosed] at hw
  | succ n ih =>
    intro f cs keys hw hne hco hav hcs hkeys
    -- the result is already known: no step
    have done : GFact.KU (β (T.normTerm (ρ.eval σ))) ∈ s.persistent →
        ∃ blk s', GSteps registry s blk s' ∧ s'.linear = s.linear ∧
          s.persistent ⊆ s'.persistent ∧
          GFact.KU (β (T.normTerm (ρ.eval σ))) ∈ s'.persistent ∧
          ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true :=
      fun h => ⟨[], s, .refl s, rfl, fun _ hf => hf, h, by simp⟩
    obtain ⟨f', cs', i, q, hp, -, hq, hw⟩ := walkClosed_succ hw hne
    simp only [GTermPattern.func.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hqcs : q ∈ cs := List.mem_of_getElem? hq
    have hkeys' : ∀ k ∈ keys ++ cs.eraseIdx i,
        GFact.KU (β (T.normTerm (k.eval σ))) ∈ s.persistent := by
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hkeys k hk
      · exact hcs k (List.mem_of_mem_eraseIdx hk)
    rcases hw with hqρ | hρk | ⟨hcov, hw⟩
    · subst hqρ
      exact done (hcs _ hqcs)
    · exact done (hkeys' ρ (List.contains_iff_mem.mp hρk))
    · by_cases hqρ : q = ρ
      · subst hqρ
        exact done (hcs _ hqcs)
      obtain ⟨lr, hlr⟩ := Option.isSome_iff_exists.mp hcov
      obtain ⟨hmem, hcv⟩ := coverRule?_spec hlr
      obtain ⟨hact, hsc, hcc, hprem⟩ := covers_spec hcv
      have hlrco := hr.rule_constructorOnly hmem
      simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hlrco
      by_cases hkd : GFact.KD (β (T.normTerm (q.eval σ))) ∈ s.persistent
      · -- the attacker received `q`: the covering rule, then `coerce`
        let v : Sig.TermValuation := fun x => β (T.normTerm (σ x))
        let st₁ : GStep Sig := ⟨lr, v, T⟩
        have hpat : ∀ P ∈ lr.rule.premises, P.evalT T v = (P.evalT T σ).mapTerms β :=
          fun P hP => GFactPattern.evalT_rename R P (hlrco.1.1 P hP)
            (fun t ht => hfixR lr hmem t (GProtocolRule.mem_concretes_premise hP ht)) σ
        have hprem₁ : ∀ F ∈ st₁.premise, F.isPersistent = true ∧ F ∈ s.persistent := by
          intro F hF
          obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hF
          show (P.evalT T v).isPersistent = true ∧ P.evalT T v ∈ s.persistent
          rw [hpat P hP]
          rcases hprem P hP with rfl | ⟨k, hk, rfl⟩
          · simp only [evalT_KD', GFact.mapTerms, GFact.KD_isPersistent, true_and]
            exact hkd
          · simp only [evalT_KU', GFact.mapTerms, GFact.KU_isPersistent, true_and]
            exact hkeys' k hk
        have hconc₁ : st₁.conclusion = {GFact.KD (β (T.normTerm (ρ.eval σ)))} := by
          have hKD : GFactPattern.KD ρ ∈ lr.rule.conclusions := by
            rw [hcc]; exact List.mem_singleton_self _
          have hρco : ρ.constructorOnly = true := by simpa using hlrco.2 _ hKD
          show (↑(lr.rule.conclusions.map (·.evalT T v)) : Multiset (GFact Sig)) = _
          have hv : T.normTerm (ρ.eval v) = β (T.normTerm (ρ.eval σ)) :=
            GTermPattern.normTerm_eval_rename R ρ hρco
              (fun t ht => hfixR lr hmem t (GProtocolRule.mem_concretes_conclusion hKD ht)) σ
          rw [hcc]
          simp only [List.map_cons, List.map_nil, evalT_KD']
          rw [hv]
          rfl
        have ht₁ := fire_persistent (registry := registry) (t := s) (st := st₁) hmem rfl
          (by intro c hc; simp [st₁, hsc] at hc)
          (filterLinear_eq_zero fun F hF => (hprem₁ F hF).1)
          (fun F hF => (hprem₁ F (mem_filterPersistent.mp hF).1).2)
          (by rw [hconc₁]; exact filterLinear_eq_zero (by simp))
        set s₁ : GState Sig := ⟨s.linear, s.persistent ∪ filterPersistent st₁.conclusion⟩
        have hkd₁ : GFact.KD (β (T.normTerm (ρ.eval σ))) ∈ s₁.persistent :=
          Finset.mem_union_right _ (mem_filterPersistent.mpr ⟨by rw [hconc₁]; simp, rfl⟩)
        -- `coerce` at the swapped result
        have hnorm : T.normTerm (β (T.normTerm (ρ.eval σ))) = β (T.normTerm (ρ.eval σ)) :=
          GTerm.swapStuck_normal hc hL hb _ (T.normTerm_idempotent _)
        let st₂ : GStep Sig :=
          ⟨AttackerRules.coerce Sig, fun _ => β (T.normTerm (ρ.eval σ)), T⟩
        have hprem₂ : st₂.premise = {GFact.KD (β (T.normTerm (ρ.eval σ)))} := by
          simp [st₂, GStep.premise, AttackerRules.coerce, evalT_KD', hnorm]
        have hconc₂ : st₂.conclusion = {GFact.KU (β (T.normTerm (ρ.eval σ)))} := by
          simp [st₂, GStep.conclusion, AttackerRules.coerce, evalT_KU', hnorm]
        have ht₂ := fire_persistent (registry := registry) (t := s₁) (st := st₂) hr.coerce_mem rfl
          (by intro c hc; simp [st₂, AttackerRules.coerce] at hc)
          (by rw [hprem₂]; exact filterLinear_eq_zero (by simp))
          (by
            rw [hprem₂]
            intro F hF
            rw [mem_filterPersistent, Multiset.mem_singleton] at hF
            rw [hF.1]
            exact hkd₁)
          (by rw [hconc₂]; exact filterLinear_eq_zero (by simp))
        refine ⟨[st₁, st₂], _, ((GSteps.single ht₁).append (GSteps.single ht₂)), rfl,
          fun F hF => Finset.mem_union_left _ (Finset.mem_union_left _ hF),
          Finset.mem_union_right _ (mem_filterPersistent.mpr ⟨by rw [hconc₂]; simp, rfl⟩), ?_⟩
        intro st hst a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl
        · obtain ⟨A, hA, -⟩ := GStep.mem_label.mp ha
          simp [st₁, hact] at hA
        · obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
          simp only [st₂, AttackerRules.coerce, List.mem_singleton] at hA
          subst hA
          rw [evalT_actKU']
          rfl
      · -- the attacker built `q`: descend into its arguments
        obtain ⟨g, cs'', rfl⟩ := walkClosed_func hw hqρ
        have hqco := hco _ hqcs
        rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hqco
        have hg : Sig.isDestructor g = false := by simpa using hqco.1
        obtain ⟨hgG, hav''⟩ := GTermPattern.avoidsHeads_func (hav _ hqcs)
        have hform : β (T.normTerm ((GTermPattern.func g cs'').eval σ)) =
            .func g (cs''.map fun c => β (T.normTerm (c.eval σ))) := by
          rw [GTermPattern.eval_func, hc.argwise hg (groundHead_eq_false hgG), hβ,
            GTerm.swapStuck_ctor hg, List.map_map, List.map_map]
          rfl
        have hku := hcs _ hqcs
        rw [hform] at hku hkd
        have hargs := ku_args_of_not_kd hr hc hpre hku hkd
        exact ih g cs'' (keys ++ cs.eraseIdx i) hw hqρ hqco.2 hav''
          (fun c hc' => hargs _ (List.mem_map.mpr ⟨c, hc', rfl⟩)) hkeys'

end DestructorConstructions

end Tamalean.Core
