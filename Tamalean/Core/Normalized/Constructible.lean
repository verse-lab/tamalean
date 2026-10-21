import Tamalean.Core.Normalized.WellFormed
import Tamalean.Core.Theory.RootHeads

/-!
# Reachable terms are constructible, under a structural normalizer or a ground layer

Two redundancy criteria rebuild what the attacker knows.  Fresh names replaces a `coerce` of a
term without a fresh name by the construction of the term from public names, and deconstruction
before construction moves a destruction onto a component the attacker built.  Both used to ask for
a structural normalizer (`GTheory.ConstructorStructural`), which every ground equation breaks:
`verify(sign(m, k), m, pk(k)) = true` normalizes an application of the constructor `verify` to
`true`.  They read less of the normalizer than that, and this file states what:

* **The gate** (`GTheory.argwiseAt`): the symbols at which normalization is known to be
  argument-wise.  These are the carrier's own gate (`GTheory.argwise`) and, under a structural
  normalizer, every constructor.
* **The metavariables a pattern keeps** (`GTermPattern.argwiseMetas`): those at a position below
  gated symbols only.  Normalizing an instance of the pattern keeps the value of each of them as a
  subterm (`GTermPattern.argwiseMetas_subterm`).  So a check on a rule's patterns says where
  normalization erases no name.
* **The construction laws** (`GTheory.ConstructionLaws`): normalizing a destructor-free,
  well-formed term gives a destructor-free, well-formed term, and one without a fresh name when
  the term has none.  A structural normalizer has them (`GTheory.ConstructionLaws.of_structural`).
  So has a ground layer over a theory that is argument-wise at every constructor
  (`RTheory.withGround_constructionLaws`): a ground head normalizes to itself or to its
  right-hand side, which is a public constant or a nullary constructor.
* **Reachable terms are constructible** (`reachable_constructible`): every term of every
  reachable state is destructor-free and well-formed.  It holds for a carrier with the
  construction laws and a constructor-only registry whose rules take every metavariable of a
  conclusion from a position of a premise that the premise keeps, or from a side condition
  (`GProtocolRule.argwiseGrounded`).

That last check is Tamarin's own well-formedness condition on reducible function symbols in a
rule's premises (`multRestrictedReport'` in `Theory/Tools/Wellformedness.hs`).  Tamarin replaces
every premise subterm with a reducible head by a fresh variable, and asks that the variables of
the conclusions stay bound.  The check is needed: with `[In(verify(x, y, z))] --> [Out(y)]`, the
attacker sends `true`, the rule takes `y` to be the stuck destructor application `fst('c')`, and no
construction rule builds `fst('c')` (`Test/Redundancy/GroundCriteria.lean`).
-/

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## The gate -/

namespace GTheory

/-- **The symbols at which the carrier's normalizer is known to be argument-wise**: every
constructor when the normalizer is structural, and those of its gate (`GTheory.argwise`).  The
flag comes first: the kernel evaluates it at once, and the gate of a carrier built from a rewrite
theory only by evaluating the theory's opacity. -/
def argwiseAt (T : GTheory Sig) (f : Sig.FunSym) : Bool :=
  (T.constructorStructural && !Sig.isDestructor f) || T.argwise f

/-- At a gated symbol, normalization is argument-wise. -/
theorem argwiseAt_sound (T : GTheory Sig) {f : Sig.FunSym} (h : T.argwiseAt f = true)
    (args : List Sig.GTerm) :
    T.normTerm (.func f args) = .func f (args.map T.normTerm) := by
  simp only [argwiseAt, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨hs, hd⟩ | h
  · exact (T.constructorStructural_sound hs).2.2 f hd args
  · exact T.argwise_sound f h args

/-- Under a structural normalizer every constructor is gated. -/
theorem argwiseAt_of_structural (T : GTheory Sig) (h : T.constructorStructural = true)
    {f : Sig.FunSym} (hf : Sig.isDestructor f = false) : T.argwiseAt f = true := by
  simp [argwiseAt, h, hf]

/-- **A carrier that brings no argument-wise head to the root brings no gated head there**:
normalizing an application of a constructor `g` yields an application of a gated symbol `f` only
for `f = g`.  Under a structural normalizer the application keeps its head anyway. -/
theorem KeepsArgwiseRoots.atGate {T : GTheory Sig} (h : T.KeepsArgwiseRoots) {g : Sig.FunSym}
    (hg : Sig.isDestructor g = false) {f : Sig.FunSym} (hf : T.argwiseAt f = true)
    {vs bs : List Sig.GTerm} (heq : T.normTerm (.func g vs) = .func f bs) : g = f := by
  simp only [argwiseAt, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hf
  rcases hf with ⟨hs, -⟩ | hf
  · rw [(T.constructorStructural_sound hs).2.2 g hg vs] at heq
    injection heq
  · exact h g hg f hf vs bs heq

end GTheory

/-! ## The metavariables a pattern keeps -/

namespace GTermPattern

mutual

/-- **The metavariables of the pattern below gated symbols only**: a metavariable at the root,
and those of the arguments of an application of a gated symbol. -/
def argwiseMetas (argwise : TSig.FunSym → Bool) : GTermPattern TSig → List TermMetaId
  | .metaVar m => [m]
  | .fresh _ | .const _ => []
  | .func f args => if argwise f then argwiseMetasList argwise args else []

/-- `argwiseMetas` of each pattern of the list, one after the other. -/
def argwiseMetasList (argwise : TSig.FunSym → Bool) : List (GTermPattern TSig) → List TermMetaId
  | [] => []
  | p :: ps => argwiseMetas argwise p ++ argwiseMetasList argwise ps

end

@[simp] theorem argwiseMetasList_eq (argwise : TSig.FunSym → Bool) (ps : List (GTermPattern TSig)) :
    argwiseMetasList argwise ps = ps.flatMap (argwiseMetas argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [argwiseMetasList, ih]

theorem argwiseMetas_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).argwiseMetas argwise =
      if argwise f then args.flatMap (argwiseMetas argwise) else [] := by
  rw [show (GTermPattern.func f args).argwiseMetas argwise =
      if argwise f then argwiseMetasList argwise args else [] from rfl, argwiseMetasList_eq]

/-- **Normalizing an instance keeps the value of a metavariable below gated symbols**: it is a
subterm of the normal form. -/
theorem argwiseMetas_subterm (T : GTheory Sig) (tv : Sig.TermValuation) {m : TermMetaId} :
    ∀ p : Sig.GTermPattern, m ∈ p.argwiseMetas T.argwiseAt →
      (T.normTerm (tv m)).IsSubterm (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' =>
      intro hm
      simp only [argwiseMetas, List.mem_singleton] at hm
      subst hm
      exact .refl _
  | fresh _ | const _ => intro hm; simp [argwiseMetas] at hm
  | func f args ih =>
      intro hm
      rw [argwiseMetas_func] at hm
      split at hm
      · rename_i hf
        obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
        rw [GTermPattern.eval_func, T.argwiseAt_sound hf, List.map_map]
        exact .func (List.mem_map.mpr ⟨q, hq, rfl⟩) (ih q hq hmq)
      · simp at hm

/-- A metavariable the pattern keeps is one of its metavariables. -/
theorem mem_metas_of_mem_argwiseMetas {argwise : TSig.FunSym → Bool} {m : TermMetaId} :
    ∀ p : GTermPattern TSig, m ∈ p.argwiseMetas argwise → m ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' => intro hm; simpa [argwiseMetas] using hm
  | fresh _ | const _ => intro hm; simp [argwiseMetas] at hm
  | func f args ih =>
      intro hm
      rw [argwiseMetas_func] at hm
      split at hm
      · obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
        simp only [GTermPattern.metas_func, List.mem_flatMap]
        exact ⟨q, hq, ih q hq hmq⟩
      · simp at hm

/-- **A constructor-only pattern keeps all its metavariables** at a gate that admits every
constructor (a structural normalizer's). -/
theorem argwiseMetas_eq_metas {argwise : TSig.FunSym → Bool}
    (h : ∀ f, TSig.isDestructor f = false → argwise f = true) :
    ∀ p : GTermPattern TSig, p.constructorOnly = true → p.argwiseMetas argwise = p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro hco
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [argwiseMetas_func, h f (by simpa using hco.1), GTermPattern.metas_func]
      simp only [↓reduceIte]
      have key : ∀ qs : List (GTermPattern TSig), (∀ q ∈ qs, q ∈ args) →
          qs.flatMap (argwiseMetas argwise) = qs.flatMap GTermPattern.metas := by
        intro qs
        induction qs with
        | nil => intro _; rfl
        | cons q qs ihq =>
            intro hsub
            simp only [List.flatMap_cons]
            rw [ih q (hsub q (List.mem_cons_self ..)) (hco.2 q (hsub q (List.mem_cons_self ..))),
              ihq fun x hx => hsub x (List.mem_cons_of_mem _ hx)]
      exact key args fun _ h => h

end GTermPattern

/-! ## The construction laws -/

namespace GTheory

/-- **The construction laws of a carrier**: normalizing a destructor-free, well-formed term gives a
destructor-free, well-formed term, and one without a fresh name when the term has none.  With
them, every term of a reachable state is one the attacker's construction rules build, applied to
the declared number of arguments (`reachable_constructible`), and a pattern without a fresh name
has none in an instance at public names. -/
structure ConstructionLaws (T : GTheory Sig) : Prop where
  /-- normalizing a destructor-free, well-formed term gives one -/
  constructible : ∀ t : Sig.GTerm, t.constructorOnly = true → t.wellFormed = true →
    (T.normTerm t).constructorOnly = true ∧ (T.normTerm t).wellFormed = true
  /-- normalizing a destructor-free term without a fresh name gives one without a fresh name -/
  freshFree : ∀ t : Sig.GTerm, t.constructorOnly = true → t.freshFree = true →
    (T.normTerm t).freshFree = true

/-- **A structural normalizer has the construction laws**: it is the identity on destructor-free
terms. -/
theorem ConstructionLaws.of_structural (T : GTheory Sig) (h : T.constructorStructural = true) :
    T.ConstructionLaws where
  constructible t hco hwf := by
    rw [T.normTerm_id_of_constructorStructural h t hco]
    exact ⟨hco, hwf⟩
  freshFree t hco hff := by
    rw [T.normTerm_id_of_constructorStructural h t hco]
    exact hff

end GTheory

/-! ## The construction laws of a ground layer -/

namespace GroundRules

/-- **Every right-hand side is a public constant, or a nullary constructor declared nullary**
(Tamarin's `true`): decidable. -/
def rhsConstructorB (G : GroundRules Sig.toGTermSignature) : Bool :=
  G.rules.all fun r => match r.rhs with
    | .const _ => true
    | .func c [] => !Sig.isDestructor c && decide (Sig.funArity c = 0)
    | _ => false

theorem rhsConstructorB_spec {G : GroundRules Sig.toGTermSignature} (h : G.rhsConstructorB = true)
    {r : GRewriteRule Sig.toGTermSignature} (hr : r ∈ G.rules) :
    (r.rhs.eval (fun _ => .const "")).constructorOnly = true ∧
      (r.rhs.eval (fun _ => .const "")).wellFormed = true ∧
      (r.rhs.eval (fun _ => .const "")).freshFree = true := by
  have hrr := List.all_eq_true.mp h r hr
  split at hrr
  · rename_i c hc
    rw [hc]
    exact ⟨rfl, rfl, rfl⟩
  · rename_i c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrr
    rw [hc]
    refine ⟨?_, ?_, rfl⟩
    · simp [GTermPattern.eval_func, hrr.1]
    · simp [GTermPattern.eval_func, GTerm.wellFormed_func, hrr.2]
  · cases hrr

end GroundRules

section Ground

variable (B : RTheory Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
  (hB : B.AlienSubterm) (hG : G.DisjointFrom B)

/-- **At a symbol the base keeps, the ground layer keeps it too or gives a ground right-hand
side**: on canonical arguments, `B.top` is the identity at a `B`-opaque head. -/
theorem groundTop_opaque_cases {f : Sig.FunSym} (hf : B.isOpaque f = true) {cs : List Sig.GTerm}
    (hcs : ∀ c ∈ cs, Canon B.top c) :
    groundTop B G f cs = .func f cs ∨
      ∃ r ∈ G.rules, groundTop B G f cs = r.rhs.eval (fun _ => .const "") := by
  cases hr : G.ruleFor f with
  | none =>
      left
      rw [groundTop_of_none B G hr]
      exact B.top_eq_of_opaque hf hcs
  | some r =>
      cases hm : dmatchList r.args cs [] with
      | none =>
          left
          rw [groundTop_of_nomatch B G hr hm]
          exact B.top_eq_of_opaque hf hcs
      | some σ =>
          right
          exact ⟨r, (G.ruleFor_some hr).1, groundTop_of_match B G hr hm⟩

include hB hG in
/-- **A ground layer over a theory that is argument-wise at every constructor has the
construction laws**, when its right-hand sides are public constants or nullary constructors: a
constructor application normalizes to the application of its normalized arguments, or to a ground
right-hand side. -/
theorem RTheory.withGround_constructionLaws
    (hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false → B.isOpaque f = true)
    (hrhs : G.rhsConstructorB = true) :
    (GTheory.ofRTheory (RTheory.withGround B G hB hG)).ConstructionLaws := by
  -- the normal form of a constructor application, from its arguments' normal forms
  have shape : ∀ (f : Sig.FunSym) (args : List Sig.GTerm), Sig.isDestructor f = false →
      norm (groundTop B G) (.func f args) = .func f (args.map (norm (groundTop B G))) ∨
        ∃ r ∈ G.rules, norm (groundTop B G) (.func f args) = r.rhs.eval (fun _ => .const "") := by
    intro f args hf
    rw [norm_func]
    exact groundTop_opaque_cases B G (hop f hf) (canon_b_of_norm B G hB hG args)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · change t.constructorOnly = true → t.wellFormed = true →
      (norm (groundTop B G) t).constructorOnly = true ∧ (norm (groundTop B G) t).wellFormed = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro hco hwf; exact ⟨hco, hwf⟩
    | func f args ih =>
        intro hco hwf
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rcases shape f args hf with h | ⟨r, hr, h⟩
        · rw [h, GTerm.constructorOnly_func, GTerm.wellFormed_func, List.length_map, hwf.1]
          simp only [hf, Bool.not_false, Bool.true_and, beq_self_eq_true, List.all_eq_true,
            List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          exact ⟨fun a ha => (ih a ha (hco.2 a ha) (hwf.2 a ha)).1,
            fun a ha => (ih a ha (hco.2 a ha) (hwf.2 a ha)).2⟩
        · rw [h]
          obtain ⟨h1, h2, -⟩ := GroundRules.rhsConstructorB_spec hrhs hr
          exact ⟨h1, h2⟩
  · change t.constructorOnly = true → t.freshFree = true →
      (norm (groundTop B G) t).freshFree = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro _ hff; exact hff
    | func f args ih =>
        intro hco hff
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.freshFree_func, List.all_eq_true] at hff
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rcases shape f args hf with h | ⟨r, hr, h⟩
        · rw [h, GTerm.freshFree_func, List.all_eq_true]
          intro b hb
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
          exact ih a ha (hco.2 a ha) (hff a ha)
        · rw [h]
          exact (GroundRules.rhsConstructorB_spec hrhs hr).2.2

end Ground

/-! ## Reachable terms are constructible -/

namespace GProtocolRule

/-- The metavariables the rule's premises keep, below gated symbols only. -/
def argwisePremiseMetas (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) : List TermMetaId :=
  r.premises.flatMap fun P => P.termArgs.flatMap (GTermPattern.argwiseMetas argwise)

/-- **Every metavariable of a conclusion comes from a position of a premise that the premise
keeps, or from a side condition**: a premise position below gated symbols only, or a `~`/`$` side
condition.  Tamarin's well-formedness check on reducible function symbols in premises, for the
symbols outside the gate. -/
def argwiseGrounded (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Bool :=
  (r.conclusions.flatMap GFactPattern.metas).all fun m =>
    decide (m ∈ r.argwisePremiseMetas argwise ∨ m ∈ r.pinnedMetas)

theorem argwiseGrounded_apply {argwise : Sig.FunSym → Bool} {r : GProtocolRule Sig}
    (h : r.argwiseGrounded argwise = true) {C : GFactPattern Sig} (hC : C ∈ r.conclusions)
    {m : TermMetaId} (hm : m ∈ C.metas) :
    (∃ P ∈ r.premises, ∃ p ∈ P.termArgs, m ∈ p.argwiseMetas argwise) ∨ m ∈ r.pinnedMetas := by
  have := of_decide_eq_true (List.all_eq_true.mp h m (List.mem_flatMap.mpr ⟨C, hC, hm⟩))
  rcases this with h1 | h1
  · left
    obtain ⟨P, hP, hmP⟩ := List.mem_flatMap.mp h1
    obtain ⟨p, hp, hmp⟩ := List.mem_flatMap.mp hmP
    exact ⟨P, hP, p, hp, hmp⟩
  · exact .inr h1

end GProtocolRule

/-- **Every rule of the registry takes the metavariables of its conclusions from positions its
premises keep** (`GProtocolRule.argwiseGrounded`, at the carrier's gate). -/
def GRuleRegistry.argwiseGroundedB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.argwiseGrounded registry.theory.argwiseAt

/-- A term the attacker's construction rules build: destructor-free and well-formed. -/
abbrev GTerm.Constructible (t : GTerm TSig) : Prop := t.constructorOnly = true ∧ t.wellFormed = true

theorem GTerm.Constructible.of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t)
    (h : t.Constructible) : u.Constructible :=
  ⟨GTerm.DestructorFree.of_subterm hsub h.1, GTerm.wellFormed_of_subterm hsub h.2⟩

/-- Every term of every fact of the state is constructible. -/
def GState.Constructible (s : GState Sig) : Prop := ∀ f ∈ s, ∀ t ∈ f.terms, t.Constructible

section Invariant

variable {registry : GRuleRegistry Sig} (hlaws : registry.theory.ConstructionLaws)
  (hco : registry.ConstructorOnly) (horig : registry.argwiseGroundedB = true)
include hlaws hco horig

/-- **A step concludes constructible facts from constructible premises.**  A metavariable of a
conclusion is valued, once normalized, by a subterm of a premise's term or an atom, and the laws
keep the instance's normal form constructible. -/
theorem GTransition.conclusion_constructible {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hs : s.Constructible) :
    ∀ f ∈ st.conclusion, ∀ t ∈ f.terms, t.Constructible := by
  have hT := h.theory_eq
  have hmem := h.rule_mem
  have hrco := hco st.lawfulRule hmem
  have hor : st.lawfulRule.rule.argwiseGrounded registry.theory.argwiseAt = true :=
    List.all_eq_true.mp horig _ hmem
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hrco
  have hwfr := GProtocolRule.wellFormed_of_valid st.lawfulRule.valid
  simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwfr
  intro f hf t ht
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  rw [GFactPattern.terms_evalT, List.mem_map] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  have hqco : q.constructorOnly = true := by
    have := hrco.2 C hC
    rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at this
    exact this q hq
  have hqwf : q.wellFormed = true := C.wellFormed_eq_termArgs (hwfr.1.2 C hC) q hq
  -- the normalized value of each metavariable of `q` is constructible
  have hval : ∀ m ∈ q.metas, (st.theory.normTerm (st.valuation m)).Constructible := by
    intro m hm
    have hmC : m ∈ C.metas := by
      rw [GFactPattern.metas_eq_termArgs]
      exact List.mem_flatMap.mpr ⟨q, hq, hm⟩
    rcases GProtocolRule.argwiseGrounded_apply hor hC hmC with ⟨P, hP, p, hp, hmp⟩ | hpin
    · have hprem : P.evalT st.theory st.valuation ∈ st.premise := GStep.mem_premise.mpr ⟨P, hP, rfl⟩
      have hterm : st.theory.normTerm (p.eval st.valuation) ∈ (P.evalT st.theory st.valuation).terms := by
        rw [GFactPattern.terms_evalT]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      have hsub := GTermPattern.argwiseMetas_subterm st.theory st.valuation p (hT ▸ hmp)
      exact (hs _ (h.premise_mem hprem) _ hterm).of_subterm hsub
    · rcases GProtocolRule.mem_pinnedMetas hpin with hc | hc
      · exact ⟨GTerm.DestructorFree.of_isFresh (h.side _ hc), GTerm.wellFormed_of_isFresh (h.side _ hc)⟩
      · exact ⟨GTerm.DestructorFree.of_isConst (h.side _ hc), GTerm.wellFormed_of_isConst (h.side _ hc)⟩
  rw [GTermPattern.evalT_normalize_valuation, hT]
  rw [hT] at hval
  exact hlaws.constructible _
    (GTermPattern.destructorFree_eval q hqco fun m hm => (hval m hm).1)
    (GTermPattern.wellFormed_eval q hqwf fun m hm => (hval m hm).2)

/-- **The invariant is preserved by every transition.** -/
theorem GTransition.constructible {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hs : s.Constructible) : s'.Constructible := by
  have hconcl := h.conclusion_constructible hlaws hco horig hs
  cases h with
  | mk st frame hmem htheory hside hpers =>
    intro f hf
    rcases GState.mem_def.mp hf with hlin | hper
    · rcases Multiset.mem_add.mp hlin with h1 | h2
      · exact hs f (GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1))))
      · exact hconcl f (Multiset.mem_filter.mp h2).1
    · rcases Finset.mem_union.mp hper with h1 | h2
      · exact hs f (GState.mem_def.mpr (Or.inr h1))
      · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
        exact hconcl f h2.1

/-- **The invariant is preserved by every run.** -/
theorem GSteps.constructible {s₀ s : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s₀ dt s) (h₀ : s₀.Constructible) : s.Constructible := by
  induction h with
  | refl => exact h₀
  | ext _ hlast ih => exact hlast.constructible hlaws hco horig ih

/-- **Every term of every reachable state is constructible**: destructor-free and well-formed,
for a carrier with the construction laws and a constructor-only registry whose rules take the
metavariables of their conclusions from positions their premises keep. -/
theorem reachable_constructible {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.Constructible :=
  hpre.constructible hlaws hco horig (fun f hf => by simp at hf)

end Invariant

/-- **The state before a step of a trace**: the prefix before it reaches a state from which the
step makes a transition. -/
theorem GSteps.step_of_prefix {registry : GRuleRegistry Sig} {dt pre : GDetailedTrace Sig}
    {st : GStep Sig} {s₀ s : GState Sig} (h : GSteps registry s₀ dt s) (hp : pre ++ [st] <+: dt) :
    ∃ s₁ s₂, GSteps registry s₀ pre s₁ ∧ GTransition registry s₁ st s₂ := by
  obtain ⟨rest, rfl⟩ := hp
  have hi : pre.length < (pre ++ [st] ++ rest).length := by simp
  obtain ⟨s₁, s₂, h₁, h₂⟩ := h.decompose hi
  refine ⟨s₁, s₂, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₂

end Tamalean.Core
