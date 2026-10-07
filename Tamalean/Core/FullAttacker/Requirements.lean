import Tamalean.Core.FullAttacker.Theories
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
  the identity but for the model's ground equations (such as `verify(sign(m, k), m, pk(k)) =
  true`) and the equations of its builtin theory (`GTheory.SwapLaw`), whose symbols and heads the
  destructor equations do not mention.  The carriers the frontend builds have it: without an
  equational builtin (`GTheory.destructorNormal_ofRTheoryCS`), with ground equations
  (`GTheory.destructorNormal_withGround`), with a builtin whose symbols are unions, multiset
  union (`GTheory.destructorNormal_withDestructors_theory`), and with both
  (`GTheory.destructorNormal_withGround_theory`);
* **where the attacker's knowledge comes from** (`DestructorConstructions.KUOrigin`): when he knows
  an application of an argument-wise constructor he has not received (no `KD`), he knows its
  arguments, or deconstruction steps give him its `KD`.  Without cancellation the first always
  holds: only the attacker's knowledge rules conclude `KU`, `coerce` among them, fresh names come
  from `fr` only, and so the `KU` was built by the construction at the head
  (`DestructorConstructions.KUOrigin.of_roots`); a ground equation's construction concludes a
  constant, and a union's a union.  Over xor or Diffie-Hellman a construction may cancel, and the
  second case replays the cancelling constructions as deconstructions
  (`DestructorConstructions.KUOrigin.of_normalConstruction`);
* **that the deconstruction rules reach every equation's result** (`topWalkB`): from the top of each
  destructor equation `d(p₁, …, pₙ) = y`, whose argument patterns apply argument-wise symbols only,
  the walk down the argument containing `y` finds, at every level the attacker did not build
  himself, a deconstruction rule of the registry (`DeconstructionFirst.walkClosed`).  Tamarin's
  deconstruction rules are exactly those (`AttackerRules.kdRulesOf`).

Besides, `pub` is a rule (it builds the stand-ins), the rules are constructor-only, and so are the
side conditions' patterns (so that a step fired at swapped values keeps them).

**The walk** (`DestructorConstructions.walk`) is the simulation of a destructor construction that
reduces: from the arguments, which the attacker knows by construction, it descends the equation;
at the first level whose term the attacker has received (its `KD` is there, possibly after the
deconstruction steps of `KUOrigin`) it fires the covering deconstruction rule and `coerce`, and
where he built the term himself it descends into its arguments, which he then knows.  The
decisions read the simulated state, not the original trace.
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

theorem GTermPattern.avoidsHeads_func_eq (bad : TSig.FunSym → Bool) (f : TSig.FunSym)
    (ps : List (GTermPattern TSig)) :
    (GTermPattern.func f ps).avoidsHeads bad = (!bad f && ps.all (GTermPattern.avoidsHeads bad)) := by
  rw [show (GTermPattern.func f ps).avoidsHeads bad =
      (!bad f && GTermPattern.avoidsHeadsList bad ps) from rfl, GTermPattern.avoidsHeadsList_eq]

theorem GTermPattern.avoidsHeads_func {bad : TSig.FunSym → Bool} {f : TSig.FunSym}
    {ps : List (GTermPattern TSig)} (h : (GTermPattern.func f ps).avoidsHeads bad = true) :
    bad f = false ∧ ∀ p ∈ ps, p.avoidsHeads bad = true := by
  rw [GTermPattern.avoidsHeads_func_eq, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨by simpa using h.1, h.2⟩

/-- Avoiding nothing. -/
theorem GTermPattern.avoidsHeads_false :
    ∀ p : GTermPattern TSig, p.avoidsHeads (fun _ => false) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | concrete _ => rfl
  | func f ps ih =>
      rw [GTermPattern.avoidsHeads_func_eq]
      simpa using ih

/-- Avoiding two sets of symbols. -/
theorem GTermPattern.avoidsHeads_or {a b : TSig.FunSym → Bool} :
    ∀ p : GTermPattern TSig, p.avoidsHeads a = true → p.avoidsHeads b = true →
      p.avoidsHeads (fun f => a f || b f) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | concrete _ => intros; rfl
  | func f ps ih =>
      intro ha hb
      obtain ⟨ha1, ha2⟩ := GTermPattern.avoidsHeads_func ha
      obtain ⟨hb1, hb2⟩ := GTermPattern.avoidsHeads_func hb
      rw [GTermPattern.avoidsHeads_func_eq, Bool.and_eq_true, List.all_eq_true]
      exact ⟨by simp [ha1, hb1], fun p hp => ih p hp (ha2 p hp) (hb2 p hp)⟩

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
      rw [GTermPattern.avoidsHeads_func_eq, Bool.and_eq_true, List.all_eq_true]
      exact ⟨h.1, fun p hp => ih p hp (h.2 p hp)⟩

/-- A constructor pattern of the destructor layer applies no symbol of the theory below. -/
theorem GTermPattern.avoidsHeads_of_patConstructor {isOp hasRule : TSig.FunSym → Bool} :
    ∀ p : GTermPattern TSig, patConstructor isOp hasRule p = true →
      p.avoidsHeads (fun f => !isOp f) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | concrete _ => intro _; rfl
  | func f ps ih =>
      intro h
      rw [show patConstructor isOp hasRule (.func f ps) =
          (isOp f && !hasRule f && patConstructorList isOp hasRule ps) from rfl,
        Bool.and_eq_true, Bool.and_eq_true, patConstructorList_iff] at h
      rw [GTermPattern.avoidsHeads_func_eq, Bool.and_eq_true, List.all_eq_true]
      exact ⟨by simp [h.1.1], fun p hp => ih p hp (h.2 p hp)⟩

/-- A constructor pattern of the ground layer avoids the theory's symbols and the ground heads. -/
theorem patAvoids_of_patConstructor {isOp hasRule heads : TSig.FunSym → Bool}
    (hh : ∀ f, heads f = true → isOp f = false ∨ hasRule f = true) :
    ∀ p : GTermPattern TSig, patConstructor isOp hasRule p = true → patAvoids heads p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | concrete t =>
      intro h
      cases t with
      | fresh _ | const _ => rfl
      | func _ _ => simp [patConstructor] at h
  | func f ps ih =>
      intro h
      rw [show patConstructor isOp hasRule (.func f ps) =
          (isOp f && !hasRule f && patConstructorList isOp hasRule ps) from rfl,
        Bool.and_eq_true, Bool.and_eq_true, patConstructorList_iff] at h
      rw [show patAvoids heads (.func f ps) = (!heads f && patAvoidsList heads ps) from rfl,
        Bool.and_eq_true, patAvoidsList_iff]
      refine ⟨?_, fun p hp => ih p hp (h.2 p hp)⟩
      cases hf : heads f with
      | false => rfl
      | true =>
          rcases hh f hf with h' | h'
          · rw [h'] at h; simp at h
          · rw [h'] at h; simp at h

end Avoid

theorem GroundRules.hasRule_eq_groundHead (G : GroundRules Sig.toGTermSignature) :
    G.hasRule = groundHead G.rules := by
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

/-! ## The normalizer read through the model's equations -/

/-- **The theory does not cancel**: normalizing an application of a symbol of the theory yields an
application of a symbol of the theory, or no application at all.  Multiset union does not cancel;
xor and Diffie-Hellman do. -/
def GTheory.TheoryRoots (T : GTheory Sig) (Th : Sig.FunSym → Bool) : Prop :=
  ∀ f, Th f = true → ∀ (args : List Sig.GTerm) g bs,
    T.normTerm (.func f args) = .func g bs → Th g = true

/-- **The normalizer, read through the model's equations**: at a destructor applied to normal
arguments it either leaves the application alone (a stuck term), or the arguments are an
instance of the left-hand side of an equation of `D` for that destructor, and the normal form is
the instance of its right-hand side; and at constructors its only equations are some ground
equations and those of a theory (`GTheory.SwapLaw`). -/
structure GTheory.DestructorNormal (T : GTheory Sig) (D : DestructorRules Sig.toGTermSignature) :
    Prop where
  dest : ∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
    (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func d args) = .func d args ∨
        ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
          args = r.args.map (·.eval σ) ∧ T.normTerm (.func d args) = r.rhs.eval σ
  ground : ∃ (Th : Sig.FunSym → Bool) (G : List (GRewriteRule Sig.toGTermSignature)),
    T.SwapLaw Th G

/-- **The carrier's theory does not cancel**: it meets the swap's law with a theory that yields no
application outside itself (`GTheory.TheoryRoots`), whose symbols are not argument-wise.  Then the
`KU` of an argument-wise application comes from its own construction
(`DestructorConstructions.KUOrigin.of_roots`). -/
def GTheory.NoCancel (T : GTheory Sig) : Prop :=
  ∃ (Th : Sig.FunSym → Bool) (G : List (GRewriteRule Sig.toGTermSignature)),
    T.SwapLaw Th G ∧ T.TheoryRoots Th ∧ ∀ f, Th f = true → T.argwise f = false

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
  ground := ⟨fun _ => false, [],
    GTheory.swapLaw_of_structural (GTheory.ofRTheoryCS_structural _ hop)
      (fun f args h a ha => isNormalized_of_subterm (destrTop_topCanon _ D hc hd)
        (.func ha (.refl _)) h)⟩

/-- **The carrier the frontend builds for a model without an equational builtin or ground
equations has no theory to cancel.** -/
theorem GTheory.noCancel_ofRTheoryCS (D : DestructorRules Sig.toGTermSignature)
    (hc : (RTheory.ofAC (AC.ACSpec.empty Sig.toGTermSignature)).Composable)
    (hd : D.DisjointFrom (RTheory.ofAC (AC.ACSpec.empty Sig.toGTermSignature))) (hop) :
    (GTheory.ofRTheoryCS (RTheory.withDestructors (RTheory.ofAC (AC.ACSpec.empty _)) D hc hd)
      hop).NoCancel :=
  ⟨fun _ => false, [],
    GTheory.swapLaw_of_structural (GTheory.ofRTheoryCS_structural _ hop)
      (fun f args h a ha => isNormalized_of_subterm (destrTop_topCanon _ D hc hd)
        (.func ha (.refl _)) h),
    by simp [GTheory.TheoryRoots], by simp⟩

/-! ### Carriers with a theory: the theory's law -/

/-- **The theory's law at a carrier built from a rewrite theory with unions**: at each union
symbol normalization commutes with maps that commute with it (`RTheory.UnionAt.swap_theory`),
and yields a union, so the theory does not cancel (`RTheory.UnionAt.roots`). -/
theorem RTheory.swapLaw_theory_of_unionAt (R : RTheory Sig.toGTermSignature)
    {Th : Sig.FunSym → Bool} (hU : ∀ f, Th f = true → R.UnionAt f) :
    (∀ f, Th f = true → ∀ β : Sig.GTerm → Sig.GTerm,
      (∀ g, Th g = true → ∀ args, β (.func g args) = .func g (args.map β)) →
      ∀ args : List Sig.GTerm, (∀ a ∈ args, (GTheory.ofRTheory R).normTerm a = a) →
        (GTheory.ofRTheory R).normTerm (β ((GTheory.ofRTheory R).normTerm (.func f args))) =
          (GTheory.ofRTheory R).normTerm (.func f (args.map β))) ∧
    (∀ f, Th f = true → ∀ (args : List Sig.GTerm) g bs,
      (GTheory.ofRTheory R).normTerm (.func f args) = .func g bs → Th g = true) :=
  ⟨fun f hf β hβ args hargs => (hU f hf).swap_theory (hβ f hf) args hargs,
    fun f hf args g bs hn => by
      have := (hU f hf).roots args hn
      subst this
      exact hf⟩

/-- **The swap's law of the carrier the frontend builds for a model with ground equations** (the
ground layer `RTheory.withGround` over the destructor layer over a base), given the base theory's
law at the carrier (`htheory`): it reads its destructor equations, and its equations at
constructors are its ground ones and the base's theory. -/
theorem GTheory.swapLaw_withGround (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (G : GroundRules Sig.toGTermSignature) (hB : (RTheory.withDestructors R D hc hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors R D hc hd))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (htheory : ∀ f, (!R.isOpaque f) = true → ∀ β : Sig.GTerm → Sig.GTerm,
      (∀ g, (!R.isOpaque g) = true → ∀ args, β (.func g args) = .func g (args.map β)) →
      ∀ args : List Sig.GTerm, (∀ a ∈ args,
        (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).normTerm
          a = a) →
        (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).normTerm
            (β ((GTheory.ofRTheory
              (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).normTerm
                (.func f args))) =
          (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).normTerm
            (.func f (args.map β))) :
    let T := GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)
    (∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
      (∀ a ∈ args, T.normTerm a = a) →
        T.normTerm (.func d args) = .func d args ∨
          ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
            args = r.args.map (·.eval σ) ∧ T.normTerm (.func d args) = r.rhs.eval σ) ∧
    T.SwapLaw (fun f => !R.isOpaque f) G.rules := by
  intro T
  set B := RTheory.withDestructors R D hc hd with hBdef
  set Rc := RTheory.withGround B G hB hG with hRc
  set Th : Sig.FunSym → Bool := fun f => !R.isOpaque f with hTh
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
  have hBop : ∀ f, Sig.isDestructor f = false → Th f = false → B.isOpaque f = true := by
    intro f hf hth
    show destrOpaque R D f = true
    have : R.isOpaque f = true := by simpa [hTh] using hth
    simp [destrOpaque, this, hDc f hf]
  have hThG : ∀ r ∈ G.rules, Th r.head = false := by
    intro r hr
    have := hG.head_opaque r hr
    show (!R.isOpaque r.head) = false
    have h2 : destrOpaque R D r.head = true := this
    simp only [destrOpaque, Bool.and_eq_true] at h2
    simp [h2.1]
  refine ⟨fun d hdes args hargs => ?_, ?_⟩
  · rw [hnorm d args hargs, groundTop_of_none B G (hGd d hdes)]
    exact destrTop_cases R D (hRd d hdes) fun a ha => canon_c_to_r R D (hcanon args hargs a ha)
  · refine ⟨fun n => rfl, fun c => rfl,
      fun f args h a ha => isNormalized_of_subterm (groundTop_topCanon B G hB hG)
        (.func ha (.refl _)) h,
      fun r hr => ⟨hshape' r hr, hThG r hr, fun p hp => ?_⟩,
      fun f hf => by
        cases h : Sig.isDestructor f with
        | false => rfl
        | true => have := hRd f h; simp [hTh, this] at hf,
      fun f hf hth args hargs => ?_, fun r hr σ hσ => ?_, htheory⟩
    · -- the ground equations' argument patterns are constructor patterns of the ground layer
      have hcons := (patConstructorList_iff.mp (hG.args_constructor r hr)) p hp
      refine patAvoids_of_patConstructor (fun f hf => ?_) p hcons
      simp only [Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · left
        show destrOpaque R D f = false
        have : R.isOpaque f = false := by simpa [hTh] using hf
        simp [destrOpaque, this]
      · right
        rw [GroundRules.hasRule_eq_groundHead]
        exact hf
    · rw [hnorm f args hargs]
      cases hrf : G.ruleFor f with
      | none =>
          left
          rw [groundTop_of_none B G hrf]
          exact B.top_eq_of_opaque (hBop f hf hth) (hcanon args hargs)
      | some r =>
          obtain ⟨hrm, hhead⟩ := G.ruleFor_some hrf
          cases hm : dmatchList r.args args [] with
          | none =>
              left
              rw [groundTop_of_nomatch B G hrf hm]
              exact B.top_eq_of_opaque (hBop f hf hth) (hcanon args hargs)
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

/-- **The laws of the carrier the frontend builds for a model with ground equations** (the ground
layer `RTheory.withGround` over the destructor layer over a base): it reads its destructor
equations, and its equations at constructors are its ground ones and the base's theory, every
symbol of which is a union (as in the multiset theory, or none at all, as in the empty one); a
union does not cancel, and is not argument-wise. -/
theorem GTheory.laws_withGround_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (G : GroundRules Sig.toGTermSignature) (hB : (RTheory.withDestructors R D hc hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors R D hc hd))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    let T := GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)
    (∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
      (∀ a ∈ args, T.normTerm a = a) →
        T.normTerm (.func d args) = .func d args ∨
          ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
            args = r.args.map (·.eval σ) ∧ T.normTerm (.func d args) = r.rhs.eval σ) ∧
    T.SwapLaw (fun f => !R.isOpaque f) G.rules ∧ T.TheoryRoots (fun f => !R.isOpaque f) ∧
      ∀ f, (!R.isOpaque f) = true → T.argwise f = false := by
  intro T
  set B := RTheory.withDestructors R D hc hd with hBdef
  set Rc := RTheory.withGround B G hB hG with hRc
  -- the theory's symbols are unions of the combined theory
  have hUc : ∀ f, (!R.isOpaque f) = true → Rc.UnionAt f := fun f hf =>
    RTheory.withGround_unionAt B G hB hG
      (RTheory.withDestructors_unionAt R D hc hd (hU f (by simpa using hf)))
  obtain ⟨htheory, hroots⟩ := RTheory.swapLaw_theory_of_unionAt Rc hUc
  obtain ⟨hdest, hlaw⟩ :=
    GTheory.swapLaw_withGround R D hc hd G hB hG hDd hshape hRd htheory
  refine ⟨hdest, hlaw, hroots, fun f hf => ?_⟩
  -- a symbol of the theory is not argument-wise
  have h1 : R.isOpaque f = false := by simpa using hf
  show groundOpaque B G f = false
  simp [groundOpaque, hBdef, RTheory.withDestructors, destrOpaque, h1]

/-- **The carrier the frontend builds for a model with ground equations** reads its destructor
equations, and its equations at constructors are its ground ones and the base's theory, every
symbol of which is a union (`GTheory.laws_withGround_theory`). -/
theorem GTheory.destructorNormal_withGround_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (G : GroundRules Sig.toGTermSignature) (hB : (RTheory.withDestructors R D hc hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors R D hc hd))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).DestructorNormal
      D :=
  have h := GTheory.laws_withGround_theory R D hc hd G hB hG hDd hshape hRd hU
  ⟨h.1, _, _, h.2.1⟩

/-- **…and its theory does not cancel.** -/
theorem GTheory.noCancel_withGround_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (G : GroundRules Sig.toGTermSignature) (hB : (RTheory.withDestructors R D hc hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors R D hc hd))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).NoCancel :=
  have h := GTheory.laws_withGround_theory R D hc hd G hB hG hDd hshape hRd hU
  ⟨_, _, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **The carrier the frontend builds for a model with ground equations and no equational
builtin**: the base is the empty theory. -/
theorem GTheory.destructorNormal_withGround (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (G : GroundRules Sig.toGTermSignature) (hB : (RTheory.withDestructors R D hc hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors R D hc hd))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hop : ∀ f, R.isOpaque f = true) :
    (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).DestructorNormal
      D :=
  GTheory.destructorNormal_withGround_theory R D hc hd G hB hG hDd hshape (fun f _ => hop f)
    (fun f hf => by rw [hop f] at hf; cases hf)

/-- …with no theory to cancel. -/
theorem GTheory.noCancel_withGround (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (G : GroundRules Sig.toGTermSignature) (hB : (RTheory.withDestructors R D hc hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors R D hc hd))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true)
    (hop : ∀ f, R.isOpaque f = true) :
    (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G hB hG)).NoCancel :=
  GTheory.noCancel_withGround_theory R D hc hd G hB hG hDd hshape (fun f _ => hop f)
    (fun f hf => by rw [hop f] at hf; cases hf)

/-- **The laws of the carrier the frontend builds for a model with an equational builtin whose
every symbol is a union** (multiset), and no ground equations: the destructor layer over the
base. -/
theorem GTheory.laws_withDestructors_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    let T := GTheory.ofRTheory (RTheory.withDestructors R D hc hd)
    (∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
      (∀ a ∈ args, T.normTerm a = a) →
        T.normTerm (.func d args) = .func d args ∨
          ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
            args = r.args.map (·.eval σ) ∧ T.normTerm (.func d args) = r.rhs.eval σ) ∧
    T.SwapLaw (fun f => !R.isOpaque f) [] ∧ T.TheoryRoots (fun f => !R.isOpaque f) ∧
      ∀ f, (!R.isOpaque f) = true → T.argwise f = false := by
  intro T
  set B := RTheory.withDestructors R D hc hd with hBdef
  set Th : Sig.FunSym → Bool := fun f => !R.isOpaque f with hTh
  have hnorm : ∀ f (args : List Sig.GTerm), (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func f args) = destrTop R D f args := by
    intro f args hargs
    have hmap : args.map (norm (destrTop R D)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    show norm (destrTop R D) (.func f args) = _
    rw [norm_func, hmap]
  have hcanon : ∀ (args : List Sig.GTerm), (∀ a ∈ args, T.normTerm a = a) →
      ∀ a ∈ args, Canon R.top a := fun args hargs a ha =>
    canon_c_to_r R D ((hargs a ha : norm (destrTop R D) a = a) ▸
      canon_norm (destrTop_topCanon R D hc hd) a)
  have hDc : ∀ f, Sig.isDestructor f = false → D.ruleFor f = none := by
    intro f hf
    cases h : D.ruleFor f with
    | none => rfl
    | some r =>
        obtain ⟨hr, rfl⟩ := D.ruleFor_some h
        rw [(List.all_eq_true.mp hDd) r hr] at hf
        cases hf
  have hUc : ∀ f, Th f = true → B.UnionAt f := fun f hf =>
    RTheory.withDestructors_unionAt R D hc hd (hU f (by simpa [hTh] using hf))
  obtain ⟨htheory, hroots⟩ := RTheory.swapLaw_theory_of_unionAt B hUc
  refine ⟨fun d hdes args hargs => ?_, ?_, hroots, fun f hf => ?_⟩
  · rw [hnorm d args hargs]
    exact destrTop_cases R D (hRd d hdes) (hcanon args hargs)
  · refine ⟨fun n => rfl, fun c => rfl,
      fun f args h a ha => isNormalized_of_subterm (destrTop_topCanon R D hc hd)
        (.func ha (.refl _)) h,
      by simp,
      fun f hf => by
        cases h : Sig.isDestructor f with
        | false => rfl
        | true => have := hRd f h; simp [hTh, this] at hf,
      fun f hf hth args hargs => .inl ?_, by simp, htheory⟩
    rw [hnorm f args hargs, destrTop_of_none R D (hDc f hf)]
    exact top_opaque_id R (by simpa [hTh] using hth) (hcanon args hargs)
  · have h1 : R.isOpaque f = false := by simpa [hTh] using hf
    show destrOpaque R D f = false
    simp [destrOpaque, h1]

/-- **The carrier the frontend builds for a model over multiset union** reads its destructor
equations, and its only equations at constructors are the union's
(`GTheory.laws_withDestructors_theory`). -/
theorem GTheory.destructorNormal_withDestructors_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).DestructorNormal D :=
  have h := GTheory.laws_withDestructors_theory R D hc hd hDd hRd hU
  ⟨h.1, _, _, h.2.1⟩

/-- **…and the union does not cancel.** -/
theorem GTheory.noCancel_withDestructors_theory (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hU : ∀ f, R.isOpaque f = false → R.UnionAt f) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).NoCancel :=
  have h := GTheory.laws_withDestructors_theory R D hc hd hDd hRd hU
  ⟨_, _, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ### Carriers with a theory that cancels -/

/-- **The destructor layer over a base reads its destructor equations**, when the base is opaque
at every destructor: at a destructor applied to normal arguments, the normal form is the
application itself or the instance of an equation's right-hand side whose left-hand side the
arguments match. -/
theorem GTheory.dest_withDestructors (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true) :
    ∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
      (∀ a ∈ args, (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm a = a) →
        (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func d args) =
            .func d args ∨
          ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation, args = r.args.map (·.eval σ) ∧
            (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func d args) =
              r.rhs.eval σ := by
  intro d hdes args hargs
  have hn : ∀ t, (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm t =
      norm (destrTop R D) t := fun _ => rfl
  simp only [hn] at hargs ⊢
  have hmap : args.map (norm (destrTop R D)) = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  rw [norm_func, hmap]
  exact destrTop_cases R D (hRd d hdes) fun a ha =>
    canon_c_to_r R D (hargs a ha ▸ canon_norm (destrTop_topCanon R D hc hd) a)

/-- **The carrier the frontend builds for a model over a builtin theory and no ground equations**
(the destructor layer over the theory) reads its destructor equations; with the theory's law for
the swap, it meets `GTheory.DestructorNormal`.  Used for xor, whose constructions cancel, so that
`GTheory.destructorNormal_withDestructors_theory` does not apply. -/
theorem GTheory.destructorNormal_withDestructors (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hRd : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true)
    (hlaw : ∃ (Th : Sig.FunSym → Bool) (G : List (GRewriteRule Sig.toGTermSignature)),
      (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).SwapLaw Th G) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).DestructorNormal D :=
  ⟨GTheory.dest_withDestructors R D hc hd hRd, hlaw⟩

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

/-- **Only the attacker's knowledge rules conclude `KU`**: a rule that concludes `KU` is `coerce`,
`pub`, `gen_fresh` or a construction rule.  The part of deconstruction before construction's rule
check (`DeconstructionFirst.ruleOkB`) the bridge reads; it says nothing of the rules that read
`KD`, so the theory deconstructions `d_xor`, `d_exp` pass. -/
def kuRuleOkB (lr : GLawfulProtocolRule Sig) : Bool :=
  !concludesKU lr.rule || decide (lr = AttackerRules.coerce Sig) ||
    decide (lr = AttackerRules.pub Sig) || decide (lr = AttackerRules.genFresh Sig) ||
    isConstruction lr

/-- **The destructor equation's argument patterns apply argument-wise symbols only** (the
carrier's gate `GTheory.argwise`): the walk descends through them. -/
def argsArgwiseB (registry : GRuleRegistry Sig) (r : GRewriteRule Sig.toGTermSignature) : Bool :=
  r.args.all (·.avoidsHeads fun f => !registry.theory.argwise f)

/-- **What the bridge to the full attacker needs of a registry's rules**, for its destructor
equations `D`: fresh names from `fr` only (`freshPayloadCheck`); `coerce` and `pub`; only the
attacker's knowledge rules conclude `KU` (`kuRuleOkB`); every rule constructor-only (the
registry's flag), and so the side conditions' patterns; a closed walk from the top of every
equation (`topWalkB`), through argument-wise symbols (`argsArgwiseB`). -/
def okB (registry : GRuleRegistry Sig) (D : DestructorRules Sig.toGTermSignature) : Bool :=
  registry.freshPayloadCheck && decide (AttackerRules.coerce Sig ∈ registry.rules) &&
    decide (AttackerRules.pub Sig ∈ registry.rules) && registry.rules.all kuRuleOkB &&
    registry.constructorOnly && registry.rules.all sideConditionsConstructorOnly &&
    D.rules.all (topWalkB registry.rules) && D.rules.all (argsArgwiseB registry)

/-- **Where the `KU` of an argument-wise application comes from**, on a reachable state: when the
attacker knows `f(b₁, …, bₙ)` for an argument-wise constructor `f` and has not received it (no
`KD`), either he knows every argument, or steps of his deconstruction rules, without linear facts
and logging only `KU`, give him its `KD`.  A theory that does not cancel gives the first
(`KUOrigin.of_roots`); a theory whose constructions cancel, such as xor or Diffie-Hellman, the
second, by replaying the cancelling constructions as deconstructions
(`KUOrigin.of_normalConstruction`, `Origin.lean`).  The walk of the simulation rests on it. -/
def KUOrigin (registry : GRuleRegistry Sig) : Prop :=
  ∀ {pre : GDetailedTrace Sig} {s : GState Sig}, GSteps registry initialState pre s →
    ∀ (f : Sig.FunSym) (bs : List Sig.GTerm), Sig.isDestructor f = false →
      registry.theory.argwise f = true →
      GFact.KU (.func f bs) ∈ s.persistent → GFact.KD (.func f bs) ∉ s.persistent →
      (∀ b ∈ bs, GFact.KU b ∈ s.persistent) ∨
        ∃ blk s', GSteps registry s blk s' ∧ s'.linear = s.linear ∧
          s.persistent ⊆ s'.persistent ∧ GFact.KD (.func f bs) ∈ s'.persistent ∧
          ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true

/-- **A registry's evidence that the bridge to its full attacker applies**: its destructor
equations, the decided check (`okB`), what its normalizer does (`GTheory.DestructorNormal`), and
where the attacker's knowledge comes from (`KUOrigin`, under the check).  For a generated model:
`GTheory.destructorNormal_ofRTheoryCS` and `KUOrigin.of_roots` with
`GTheory.noCancel_ofRTheoryCS` without an equational builtin, the `…_withGround` and
`…_theory` lemmas with ground equations and over multiset union, and
`KUOrigin.of_normalConstruction` over xor or Diffie-Hellman. -/
structure Requirements (registry : GRuleRegistry Sig) : Type where
  destructors : DestructorRules Sig.toGTermSignature
  ok : okB registry destructors = true
  normal : registry.theory.DestructorNormal destructors
  origin : okB registry destructors = true → KUOrigin registry

namespace Requirements

variable {registry : GRuleRegistry Sig} (hr : Requirements registry)
include hr

private theorem parts : registry.freshPayloadCheck = true ∧
    AttackerRules.coerce Sig ∈ registry.rules ∧ AttackerRules.pub Sig ∈ registry.rules ∧
    (∀ lr ∈ registry.rules, kuRuleOkB lr = true) ∧ registry.constructorOnly = true ∧
    (∀ lr ∈ registry.rules, sideConditionsConstructorOnly lr = true) ∧
    (∀ r ∈ hr.destructors.rules, topWalkB registry.rules r = true) ∧
    ∀ r ∈ hr.destructors.rules, argsArgwiseB registry r = true := by
  have h := hr.ok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem freshPayload : registry.freshPayloadCheck = true := hr.parts.1

theorem coerce_mem : AttackerRules.coerce Sig ∈ registry.rules := hr.parts.2.1

theorem pub_mem : AttackerRules.pub Sig ∈ registry.rules := hr.parts.2.2.1

theorem kuRuleOk {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) :
    kuRuleOkB lr = true :=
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
  have := hr.parts.2.2.2.2.2.2.1 r h
  simp only [topWalkB, Bool.and_eq_true, List.all_eq_true] at this
  exact this

theorem argsArgwise {r : GRewriteRule Sig.toGTermSignature} (h : r ∈ hr.destructors.rules) :
    ∀ p ∈ r.args, p.avoidsHeads (fun f => !registry.theory.argwise f) = true := by
  have := hr.parts.2.2.2.2.2.2.2 r h
  simpa only [argsArgwiseB, List.all_eq_true] using this

/-- The concrete terms of every rule are constructor-only. -/
theorem concretes_constructorOnly {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) :
    ∀ t ∈ lr.rule.concretes, t.constructorOnly = true :=
  GProtocolRule.concretes_constructorOnly (hr.rule_constructorOnly h)
    (fun _ hc => hr.sideCondition_constructorOnly h hc)

/-- Where the attacker's knowledge comes from. -/
theorem kuOrigin : KUOrigin registry := hr.origin hr.ok

end Requirements

/-! ## Where the knowledge of an application comes from, without cancellation -/

/-- **The rules that conclude `KU`**: `coerce`, `pub`, `gen_fresh` and the construction rules. -/
theorem ku_classified' {lr : GLawfulProtocolRule Sig} (hok : kuRuleOkB lr = true)
    (hku : concludesKU lr.rule = true) :
    lr = AttackerRules.coerce Sig ∨ lr = AttackerRules.pub Sig ∨
      lr = AttackerRules.genFresh Sig ∨
      ∃ f, Sig.isDestructor f = false ∧ lr.rule = AttackerRules.kuApplyRule Sig f := by
  simp only [kuRuleOkB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  rcases hok with (((h | h) | h) | h) | h
  · rw [h] at hku; cases hku
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · simp only [isConstruction, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨f, -, hf, he⟩ := h
    exact .inr (.inr (.inr ⟨f, hf, he⟩))

variable {registry : GRuleRegistry Sig}

/-- **Without cancellation, the `KU` of an argument-wise application without its `KD` came from
the construction at its head**, so the attacker knows every argument.  `coerce` would need the
`KD`, which is persistent; `pub` and `gen_fresh` conclude atoms; a ground equation's construction
concludes the application itself or a constant; a construction at a symbol of the theory
concludes an application of the theory, whose symbols are not argument-wise. -/
theorem KUOrigin.of_roots {D : DestructorRules Sig.toGTermSignature}
    (hok : okB registry D = true) (hnc : registry.theory.NoCancel) : KUOrigin registry := by
  obtain ⟨Th, G, hc, hroots, hTh⟩ := hnc
  have hparts := hok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hparts
  have hfresh : registry.freshPayloadCheck = true := hparts.1.1.1.1.1.1.1
  have hkuok : ∀ lr ∈ registry.rules, kuRuleOkB lr = true := hparts.1.1.1.1.2
  intro pre s hpre f bs _ hfa hku hkd
  left
  obtain ⟨st, hst, hcj⟩ := concluded_of_mem hpre (GState.mem_def.mpr (.inr hku))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
  obtain ⟨s₁, s₂, htake, htrans⟩ := hpre.decompose hj
  have hth := htrans.theory_eq
  have hc' : (pre[j]'hj).theory.SwapLaw Th G := hth ▸ hc
  -- a persistent premise of the step at `j` is in `s`
  have early : ∀ F ∈ (pre[j]'hj).premise, F.isPersistent = true → F ∈ s.persistent :=
    fun F hF hp => by
      obtain ⟨m, hm, -, hcm, -, -⟩ := fact_origin htake (htrans.premise_avail F hF)
      exact hpre.concluded_mem (List.getElem_mem hm) hcm hp
  rcases ku_classified' (hkuok _ htrans.rule_mem) (concludesKU_of_mem hcj) with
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
    exact reachable_Fr_isFresh registry hfresh htake (htrans.premise_avail _ hfr)
  · -- `ku_g`: the arguments are its premises, or it concluded a ground equation's constant
    have hcr : (pre[j]'hj).lawfulRule.rule = AttackerRules.kuApplyRule Sig g := hrule
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    rw [GFact.KU.injEq, GTermPattern.eval_func, GTheory.normTerm_func_normalize] at hcj
    cases hThg : Th g with
    | true =>
        exfalso
        have hThf := (hth ▸ hroots : (pre[j]'hj).theory.TheoryRoots Th) g hThg _ f bs hcj.symm
        rw [hTh f hThf] at hfa
        cases hfa
    | false =>
    rcases hc'.ctor g hg hThg _ ((pre[j]'hj).theory.normal_map _) with h | ⟨r, hr', -, σ, -, h⟩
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
      have := (GRewriteRule.groundShape_eval_func (hc'.shape r hr').1 hcj.symm).1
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

/-- **At an argument-wise constructor, a renaming goes down through the application**, at normal
arguments. -/
theorem _root_.Tamalean.Core.NormalRenaming.ren_argwise {T : GTheory Sig} (R : NormalRenaming T) {g : Sig.FunSym}
    (hg : Sig.isDestructor g = false) (hw : T.argwise g = true) {xs : List Sig.GTerm}
    (hxs : ∀ x ∈ xs, T.normTerm x = x) : R.ren (.func g xs) = .func g (xs.map R.ren) := by
  have hfunc := R.func g hg xs hxs
  have hn : T.normTerm (.func g xs) = .func g xs := by
    rw [T.argwise_sound g hw]
    congr 1
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left hxs
  rw [hn] at hfunc
  rw [← hfunc, T.argwise_sound g hw, List.map_map]
  congr 1
  exact List.map_congr_left fun x hx => R.normal x (hxs x hx)

variable {Th : Sig.FunSym → Bool} {G : List (GRewriteRule Sig.toGTermSignature)}
  {L : List Sig.GTerm} {N : Nat}

/-- **The covering deconstruction rule and `coerce`**: at a state with the `KD` of the renamed
received term and the `KU` of the renamed keys, they give the `KU` of the renamed result. -/
theorem fire_cover (hr : Requirements registry) (hc : registry.theory.SwapLaw Th G)
    (hL : registry.theory.StuckList L) (hb : GroundBounded G N)
    (hfixR : ∀ lr ∈ registry.rules, ∀ t ∈ lr.rule.concretes,
      GTerm.swapNorm registry.theory L N (registry.theory.normTerm t) = registry.theory.normTerm t)
    {σ : Sig.TermValuation} {ρ q : Sig.GTermPattern} {keys : List Sig.GTermPattern}
    {lr : GLawfulProtocolRule Sig} (hmem : lr ∈ registry.rules)
    (hcv : covers lr.rule q keys ρ = true) {t : GState Sig}
    (hkd : GFact.KD (GTerm.swapNorm registry.theory L N (registry.theory.normTerm (q.eval σ))) ∈
      t.persistent)
    (hkeys : ∀ k ∈ keys, GFact.KU (GTerm.swapNorm registry.theory L N
      (registry.theory.normTerm (k.eval σ))) ∈ t.persistent) :
    ∃ blk t', GSteps registry t blk t' ∧ t'.linear = t.linear ∧
      t.persistent ⊆ t'.persistent ∧
      GFact.KU (GTerm.swapNorm registry.theory L N (registry.theory.normTerm (ρ.eval σ))) ∈
        t'.persistent ∧
      ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true := by
  set T := registry.theory with hT
  set β := GTerm.swapNorm T L N with hβ
  let R := hc.renaming hL N hb
  obtain ⟨hact, hsc, hcc, hprem⟩ := covers_spec hcv
  have hlrco := hr.rule_constructorOnly hmem
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hlrco
  let v : Sig.TermValuation := fun x => β (T.normTerm (σ x))
  let st₁ : GStep Sig := ⟨lr, v, T⟩
  have hpat : ∀ P ∈ lr.rule.premises, P.evalT T v = (P.evalT T σ).mapTerms β :=
    fun P hP => GFactPattern.evalT_rename R P (hlrco.1.1 P hP)
      (fun t ht => hfixR lr hmem t (GProtocolRule.mem_concretes_premise hP ht)) σ
  have hprem₁ : ∀ F ∈ st₁.premise, F.isPersistent = true ∧ F ∈ t.persistent := by
    intro F hF
    obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hF
    show (P.evalT T v).isPersistent = true ∧ P.evalT T v ∈ t.persistent
    rw [hpat P hP]
    rcases hprem P hP with rfl | ⟨k, hk, rfl⟩
    · simp only [evalT_KD', GFact.mapTerms, GFact.KD_isPersistent, true_and]
      exact hkd
    · simp only [evalT_KU', GFact.mapTerms, GFact.KU_isPersistent, true_and]
      exact hkeys k hk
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
  have ht₁ := fire_persistent (registry := registry) (t := t) (st := st₁) hmem rfl
    (by intro c hc; simp [st₁, hsc] at hc)
    (filterLinear_eq_zero fun F hF => (hprem₁ F hF).1)
    (fun F hF => (hprem₁ F (mem_filterPersistent.mp hF).1).2)
    (by rw [hconc₁]; exact filterLinear_eq_zero (by simp))
  set t₁ : GState Sig := ⟨t.linear, t.persistent ∪ filterPersistent st₁.conclusion⟩
  have hkd₁ : GFact.KD (β (T.normTerm (ρ.eval σ))) ∈ t₁.persistent :=
    Finset.mem_union_right _ (mem_filterPersistent.mpr ⟨by rw [hconc₁]; simp, rfl⟩)
  -- `coerce` at the renamed result
  have hnorm : T.normTerm (β (T.normTerm (ρ.eval σ))) = β (T.normTerm (ρ.eval σ)) :=
    R.normal _ (T.normTerm_idempotent _)
  let st₂ : GStep Sig := ⟨AttackerRules.coerce Sig, fun _ => β (T.normTerm (ρ.eval σ)), T⟩
  have hprem₂ : st₂.premise = {GFact.KD (β (T.normTerm (ρ.eval σ)))} := by
    simp [st₂, GStep.premise, AttackerRules.coerce, evalT_KD', hnorm]
  have hconc₂ : st₂.conclusion = {GFact.KU (β (T.normTerm (ρ.eval σ)))} := by
    simp [st₂, GStep.conclusion, AttackerRules.coerce, evalT_KU', hnorm]
  have ht₂ := fire_persistent (registry := registry) (t := t₁) (st := st₂) hr.coerce_mem rfl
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

/-- **The walk down an equation, read off the simulated state** (the simulation of a destructor
construction that reduces).  At the application `f(c₁, …, cₙ)` with the keys `keys`, all of whose
arguments and keys the attacker knows (renamed, in the run `s` of the registry), whose argument
patterns apply argument-wise symbols only, and from which the walk to the result `ρ` is closed:
some steps of the registry's attacker, without linear facts and logging only `KU`, lead to a state
with the `KU` of the renamed result.  At the argument `q` on the path, the result is known; or the
attacker received `q` (its `KD` is there) and the covering deconstruction rule fires, followed by
`coerce`; or he built `q`, and where his knowledge of it comes from (`KUOrigin`) either gives its
arguments, into which the walk descends, or deconstruction steps that give its `KD`, and the
covering rule fires after them. -/
theorem walk (hr : Requirements registry) (hc : registry.theory.SwapLaw Th G)
    (hL : registry.theory.StuckList L) (hb : GroundBounded G N)
    (hfixR : ∀ lr ∈ registry.rules, ∀ t ∈ lr.rule.concretes,
      GTerm.swapNorm registry.theory L N (registry.theory.normTerm t) = registry.theory.normTerm t)
    {pre : GDetailedTrace Sig} {s : GState Sig} (hpre : GSteps registry initialState pre s)
    (σ : Sig.TermValuation) (ρ : Sig.GTermPattern) :
    ∀ (n : Nat) (f : Sig.FunSym) (cs keys : List Sig.GTermPattern),
      walkClosed registry.rules ρ n (.func f cs) keys = true →
      GTermPattern.func f cs ≠ ρ →
      (∀ c ∈ cs, c.constructorOnly = true) →
      (∀ c ∈ cs, c.avoidsHeads (fun f => !registry.theory.argwise f) = true) →
      (∀ c ∈ cs, GFact.KU (GTerm.swapNorm registry.theory L N
        (registry.theory.normTerm (c.eval σ))) ∈ s.persistent) →
      (∀ k ∈ keys, GFact.KU (GTerm.swapNorm registry.theory L N
        (registry.theory.normTerm (k.eval σ))) ∈ s.persistent) →
      ∃ blk s', GSteps registry s blk s' ∧ s'.linear = s.linear ∧
        s.persistent ⊆ s'.persistent ∧
        GFact.KU (GTerm.swapNorm registry.theory L N (registry.theory.normTerm (ρ.eval σ))) ∈
          s'.persistent ∧
        ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true := by
  set T := registry.theory with hT
  set β := GTerm.swapNorm T L N with hβ
  let R := hc.renaming hL N hb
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
      by_cases hkd : GFact.KD (β (T.normTerm (q.eval σ))) ∈ s.persistent
      · -- the attacker received `q`: the covering rule, then `coerce`
        exact fire_cover hr hc hL hb hfixR hmem hcv hkd hkeys'
      · -- the attacker built `q`
        obtain ⟨g, cs'', rfl⟩ := walkClosed_func hw hqρ
        have hqco := hco _ hqcs
        rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hqco
        have hg : Sig.isDestructor g = false := by simpa using hqco.1
        obtain ⟨hgw, hav''⟩ := GTermPattern.avoidsHeads_func (hav _ hqcs)
        have hgw' : T.argwise g = true := by simpa using hgw
        have hctor : ∀ xs : List Sig.GTerm, (∀ x ∈ xs, T.normTerm x = x) →
            β (.func g xs) = .func g (xs.map β) :=
          fun xs hxs => R.ren_argwise hg hgw' hxs
        have hform : β (T.normTerm ((GTermPattern.func g cs'').eval σ)) =
            .func g (cs''.map fun c => β (T.normTerm (c.eval σ))) := by
          rw [GTermPattern.eval_func, T.argwise_sound g hgw', hctor _ (T.normal_map _),
            List.map_map, List.map_map]
          rfl
        have hku := hcs _ hqcs
        rw [hform] at hku hkd
        rcases hr.kuOrigin hpre g _ hg hgw' hku hkd with hargs | ⟨blk, s', hsteps, hlin, hsub, hkd', hlab⟩
        · -- he knows its arguments: the walk descends
          exact ih g cs'' (keys ++ cs.eraseIdx i) hw hqρ hqco.2 hav''
            (fun c hc' => hargs _ (List.mem_map.mpr ⟨c, hc', rfl⟩)) hkeys'
        · -- deconstruction steps give its `KD`: the covering rule fires after them
          rw [← hform] at hkd'
          obtain ⟨blk₂, s'', hsteps₂, hlin₂, hsub₂, hku₂, hlab₂⟩ :=
            fire_cover hr hc hL hb hfixR hmem hcv hkd' (fun k hk => hsub (hkeys' k hk))
          refine ⟨blk ++ blk₂, s'', hsteps.append hsteps₂, hlin₂.trans hlin,
            fun _ hf => hsub₂ (hsub hf), hku₂, ?_⟩
          intro st hst a ha
          rcases List.mem_append.mp hst with hst | hst
          · exact hlab st hst a ha
          · exact hlab₂ st hst a ha

end DestructorConstructions

end Tamalean.Core
