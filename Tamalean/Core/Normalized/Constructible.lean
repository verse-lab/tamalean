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
* **The subterms a pattern keeps** (`GTermPattern.argwiseSubterms`): the pattern, and those below
  gated symbols only.  Normalizing an instance keeps the normal form of each as a subterm
  (`GTermPattern.argwiseSubterms_subterm`).
* **The construction laws** (`GTheory.ConstructionLaws`): normalizing a destructor-free,
  well-formed term gives a destructor-free, well-formed term, and one without a fresh name when
  the term has none.  A structural normalizer has them (`GTheory.ConstructionLaws.of_structural`).
  So has a ground layer over a theory that is argument-wise at every constructor
  (`RTheory.withGround_constructionLaws`): a ground head normalizes to itself or to its
  right-hand side, which is a public constant or a nullary constructor.
* **Reachable terms are constructible** (`reachable_constructible`): every term of every
  reachable state is destructor-free and well-formed.  It holds for a carrier with the
  construction laws and a constructor-only registry whose rules have every metavariable of a
  conclusion in a subterm of the conclusion that a premise keeps, or from a side condition
  (`GProtocolRule.argwiseGrounded`).  A conclusion that repeats a kept premise subterm whole
  takes its value from the premise's term, which is reachable, so constructible.

That last check is Tamarin's own well-formedness condition on reducible function symbols in a
rule's premises (`multRestrictedReport'` in `Theory/Tools/Wellformedness.hs`).  Tamarin replaces
every premise subterm with a reducible head by a fresh variable, and that subterm by the same
variable wherever a conclusion repeats it whole, and asks that the variables of the conclusions
stay bound: it accepts `[!Pk(A, 'g'^e)] --> [Out('g'^e)]`.  The check is needed: with
`[In(verify(x, y, z))] --> [Out(y)]`, the attacker sends `true`, the rule takes `y` to be the
stuck destructor application `fst('c')`, and no construction rule builds `fst('c')`
(`Test/Redundancy/GroundCriteria.lean`).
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

/-! ## The subterms a pattern keeps -/

namespace GTermPattern

mutual

/-- **The subterms of the pattern below gated symbols only**: the pattern itself, and those of the
arguments of an application of a gated symbol.  Tamarin's abstraction of a premise
(`abstractTerm` in `multRestrictedReport'`) keeps them: it descends through the symbols it knows
to be irreducible, and replaces each subterm with another head by a variable. -/
def argwiseSubterms (argwise : TSig.FunSym → Bool) :
    GTermPattern TSig → List (GTermPattern TSig)
  | .metaVar m => [.metaVar m]
  | .fresh n => [.fresh n]
  | .const c => [.const c]
  | .func f args => .func f args :: if argwise f then argwiseSubtermsList argwise args else []

/-- `argwiseSubterms` of each pattern of the list, one after the other. -/
def argwiseSubtermsList (argwise : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => argwiseSubterms argwise p ++ argwiseSubtermsList argwise ps

end

@[simp] theorem argwiseSubtermsList_eq (argwise : TSig.FunSym → Bool)
    (ps : List (GTermPattern TSig)) :
    argwiseSubtermsList argwise ps = ps.flatMap (argwiseSubterms argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [argwiseSubtermsList, ih]

theorem argwiseSubterms_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).argwiseSubterms argwise =
      .func f args :: if argwise f then args.flatMap (argwiseSubterms argwise) else [] := by
  rw [show (GTermPattern.func f args).argwiseSubterms argwise =
      .func f args :: if argwise f then argwiseSubtermsList argwise args else [] from rfl,
    argwiseSubtermsList_eq]

/-- **Normalizing an instance keeps the normal form of a subterm below gated symbols**: it is a
subterm of the instance's normal form. -/
theorem argwiseSubterms_subterm (T : GTheory Sig) (tv : Sig.TermValuation)
    {q : Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, q ∈ p.argwiseSubterms T.argwiseAt →
      (T.normTerm (q.eval tv)).IsSubterm (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro hq
      simp only [argwiseSubterms, List.mem_singleton] at hq
      subst hq
      exact .refl _
  | func f args ih =>
      intro hq
      rw [argwiseSubterms_func, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact .refl _
      split at hq
      · rename_i hf
        obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
        rw [GTermPattern.eval_func, T.argwiseAt_sound hf, List.map_map]
        exact (ih a ha hqa).trans (.func (List.mem_map.mpr ⟨a, ha, rfl⟩) (.refl _))
      · simp at hq

mutual

/-- **Every metavariable of the pattern lies in a subterm that `keep` admits**: the pattern is
admitted, or it is an atom, or an application whose arguments are covered.  Tamarin's
replacement in a conclusion (`replaceAbstracted` in `multRestrictedReport'`): it replaces a
subterm equal to an abstracted premise subterm by that subterm's variable, and descends through
every other application. -/
def coveredBy (keep : GTermPattern TSig → Bool) : GTermPattern TSig → Bool
  | .metaVar m => keep (.metaVar m)
  | .fresh _ | .const _ => true
  | .func f args => keep (.func f args) || coveredByList keep args

/-- `coveredBy` of every pattern of the list. -/
def coveredByList (keep : GTermPattern TSig → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => coveredBy keep p && coveredByList keep ps

end

@[simp] theorem coveredByList_eq (keep : GTermPattern TSig → Bool)
    (ps : List (GTermPattern TSig)) : coveredByList keep ps = ps.all (coveredBy keep) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [coveredByList, ih]

theorem coveredBy_func (keep : GTermPattern TSig → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).coveredBy keep =
      (keep (.func f args) || args.all (coveredBy keep)) := by
  rw [show (GTermPattern.func f args).coveredBy keep =
      (keep (.func f args) || coveredByList keep args) from rfl, coveredByList_eq]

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

/-- The subterms the rule's premises keep, below gated symbols only: what Tamarin's abstraction
of the premises leaves. -/
def argwisePremiseSubterms (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) :
    List Sig.GTermPattern :=
  r.premises.flatMap fun P => P.termArgs.flatMap (GTermPattern.argwiseSubterms argwise)

/-- A subterm the rule's premises keep, or a metavariable of a `~`/`$` side condition. -/
def argwiseKept (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) (q : Sig.GTermPattern) :
    Bool :=
  decide (q ∈ r.argwisePremiseSubterms argwise) || decide (q ∈ r.pinnedMetas.map .metaVar)

/-- **Every metavariable of a conclusion lies in a subterm of the conclusion that a premise keeps,
or comes from a side condition**: a subterm equal to one a premise has below gated symbols only,
or a `~`/`$` side condition.  Tamarin's well-formedness check on reducible function symbols in
premises, for the symbols outside the gate: it replaces every premise subterm with a reducible
head by a variable, and that subterm by the same variable wherever a conclusion repeats it whole
(`[!Pk(A, 'g'^e)] --> [Out('g'^e)]`). -/
def argwiseGrounded (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Bool :=
  r.conclusions.all fun C => C.termArgs.all (GTermPattern.coveredBy (r.argwiseKept argwise))

theorem argwiseKept_cases {argwise : Sig.FunSym → Bool} {r : GProtocolRule Sig}
    {q : Sig.GTermPattern} (h : r.argwiseKept argwise q = true) :
    (∃ P ∈ r.premises, ∃ p ∈ P.termArgs, q ∈ p.argwiseSubterms argwise) ∨
      ∃ m, q = .metaVar m ∧ m ∈ r.pinnedMetas := by
  rw [argwiseKept, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · left
    obtain ⟨P, hP, hqP⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hqP
    exact ⟨P, hP, p, hp, hqp⟩
  · right
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨m, rfl, hm⟩

end GProtocolRule

/-- **Every rule of the registry has the metavariables of its conclusions in subterms its premises
keep** (`GProtocolRule.argwiseGrounded`, at the carrier's gate). -/
def GRuleRegistry.argwiseGroundedB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.argwiseGrounded registry.theory.argwiseAt

/-- A term the attacker's construction rules build: destructor-free and well-formed. -/
abbrev GTerm.Constructible (t : GTerm TSig) : Prop := t.constructorOnly = true ∧ t.wellFormed = true

theorem GTerm.Constructible.of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t)
    (h : t.Constructible) : u.Constructible :=
  ⟨GTerm.DestructorFree.of_subterm hsub h.1, GTerm.wellFormed_of_subterm hsub h.2⟩

/-- **A destructor-free, well-formed pattern covered by subterms with constructible normal forms
has a constructible normal form**, under a carrier with the construction laws.  Normalizing an
application normalizes its arguments first (`GTheory.normFunc_congr`), and the laws keep the
normal form of a constructor applied to constructible terms constructible. -/
theorem GTermPattern.coveredBy_constructible {T : GTheory Sig} (hlaws : T.ConstructionLaws)
    (tv : Sig.TermValuation) {keep : Sig.GTermPattern → Bool}
    (hkeep : ∀ q, keep q = true → (T.normTerm (q.eval tv)).Constructible) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → p.wellFormed = true →
      p.coveredBy keep = true → (T.normTerm (p.eval tv)).Constructible := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _ _ hc; exact hkeep _ hc
  | fresh n => intro _ _ _; exact hlaws.constructible (.fresh n) rfl rfl
  | const c => intro _ _ _; exact hlaws.constructible (.const c) rfl rfl
  | func f args ih =>
      intro hco hwf hc
      rw [GTermPattern.coveredBy_func, Bool.or_eq_true, List.all_eq_true] at hc
      rcases hc with hc | hc
      · exact hkeep _ hc
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
      have hargs : ∀ a ∈ args, (T.normTerm (a.eval tv)).Constructible :=
        fun a ha => ih a ha (hco.2 a ha) (hwf.2 a ha) (hc a ha)
      -- the instance normalizes as the application to its arguments' normal forms
      have hcongr : T.normTerm ((GTermPattern.func f args).eval tv) =
          T.normTerm (.func f (args.map fun a => T.normTerm (a.eval tv))) := by
        rw [GTermPattern.eval_func]
        refine T.normFunc_congr f _ _ ?_
        simp only [List.map_map]
        exact List.map_congr_left fun a _ => (T.normTerm_idempotent _).symm
      rw [hcongr]
      refine hlaws.constructible _ ?_ ?_
      · rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
        refine ⟨hco.1, fun b hb => ?_⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact (hargs a ha).1
      · rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, List.length_map, hwf.1]
        refine ⟨beq_self_eq_true _, fun b hb => ?_⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact (hargs a ha).2

/-- Every term of every fact of the state is constructible. -/
def GState.Constructible (s : GState Sig) : Prop := ∀ f ∈ s, ∀ t ∈ f.terms, t.Constructible

section Invariant

variable {registry : GRuleRegistry Sig} (hlaws : registry.theory.ConstructionLaws)
  (hco : registry.ConstructorOnly) (horig : registry.argwiseGroundedB = true)
include hlaws hco horig

/-- **A step concludes constructible facts from constructible premises.**  A subterm of a
conclusion that a premise keeps normalizes to a subterm of the premise's term, a metavariable of a
side condition is valued by an atom, and the laws keep the instance's normal form constructible
(`GTermPattern.coveredBy_constructible`). -/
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
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hor C hC) q hq
  have hlaws' : st.theory.ConstructionLaws := hT ▸ hlaws
  refine GTermPattern.coveredBy_constructible hlaws' st.valuation (fun p hp => ?_) q hqco hqwf hcov
  -- the normal form of each subterm the rule keeps is constructible
  rcases GProtocolRule.argwiseKept_cases hp with ⟨P, hP, p', hp', hpp⟩ | ⟨m, rfl, hpin⟩
  · have hprem : P.evalT st.theory st.valuation ∈ st.premise := GStep.mem_premise.mpr ⟨P, hP, rfl⟩
    have hterm : st.theory.normTerm (p'.eval st.valuation) ∈
        (P.evalT st.theory st.valuation).terms := by
      rw [GFactPattern.terms_evalT]
      exact List.mem_map.mpr ⟨p', hp', rfl⟩
    have hsub := GTermPattern.argwiseSubterms_subterm st.theory st.valuation p' (hT ▸ hpp)
    exact (hs _ (h.premise_mem hprem) _ hterm).of_subterm hsub
  · show (st.theory.normTerm (st.valuation m)).Constructible
    rcases GProtocolRule.mem_pinnedMetas hpin with hc | hc
    · exact ⟨GTerm.DestructorFree.of_isFresh (h.side _ hc), GTerm.wellFormed_of_isFresh (h.side _ hc)⟩
    · exact ⟨GTerm.DestructorFree.of_isConst (h.side _ hc), GTerm.wellFormed_of_isConst (h.side _ hc)⟩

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
for a carrier with the construction laws and a constructor-only registry whose rules have the
metavariables of their conclusions in subterms their premises keep. -/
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
