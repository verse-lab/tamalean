module

public import Tamalean.Core.Proof.Checker.RedundancyOneElementOut
import Tamalean.Core.Proof.Invariants.KnowledgeAtom
import Tamalean.Core.Proof.Sources.Deduction

/-!
# Union elements: the redundancy criterion of a union

In Tamarin's constraint solving the attacker's knowledge of a multiset union is knowledge of its
elements.  A `KU` action of a union is never solved by a rule instance in trace mode (`openGoals`,
`Theory/Constraint/Solver/Goals.hs`: "handled by `insertAction`"; the construction rule `c_union`
"is never applied in trace mode", `Theory/Tools/IntruderRules.hs`).  Instead `insertAction`
(`Theory/Constraint/Solver/Reduction.hs`) adds, for a `KU` action of `m₁ ++ … ++ mₙ` at a node,
the `KU` action of every argument `mₖ` of the flattened union at an earlier node (`requiresKU`),
and does so again when a substitution changes the term (`substGoals`).  Nothing else is asked of
a union: `illegalCoerce` (`solveChain`, `Goals.hs`) rules out a `coerce` of a pair, an inverse or
a product, and has no clause for a union.

So Tamarin's condition is, on a ground trace: **a step that logs `KU` of a union comes after
steps that log the `KU` of each of its elements**, the arguments of the flattened union, none of
them a union.  `tamarin-prover` 1.10.0 confirms it (`Tamalean/Test/Redundancy/UnionElements.lean`
has the verdicts): the elements of a known union are known before it, a known union of three
elements needs no known union of two, and no trace coerces a received union before its elements
are known.

This file states it as a redundancy criterion for a union symbol `u` of the model's carrier
(`GTheory.UnionCarrier`), on top of pairing, the merges and one element out
(`UnionElements.belowOne`, `RedundancyOneElementOut.lean`):

* **The criterion** (`ElementsFirst u`): every step that logs `KU t` for an application `t` of
  `u` comes after steps that log `KU e` for each element `e` of `t` (`unionElements`: `AC.bag`,
  the flattened arguments of a normal form).
* **The redundancy elimination** (`unionEliminate`).  The attacker's construction rule at `u`
  reads `KU` of two terms whose elements are the union's, and those were logged with their own
  elements before them; so only a `coerce` of a union can log it before its elements
  (`elementsFirst_of_coerce`).  The first pass (`unionInsert`) replaces each `coerce` of a union
  by a derivation that makes its elements known first (`unionDeriveKU`): the union deconstruction
  takes each element out of the union itself, one at a time (`takeOutStep`, as Tamarin's chain
  step at a union does), and the element is derived the same way; then the union is coerced.  A
  transparent application met on the way (a pair) is projected, derived from its components and
  rebuilt, as pairing's elimination does, so no pair is coerced, and no union deconstruction
  concludes a union, so one element out still holds (`oneElementOut_unionInsert`).  The
  derivation concludes what the `coerce` concluded from facts it had, and logs only `KU` actions.
  It may derive a fact the trace also derives elsewhere, so the merges' eliminations run again
  after it; they drop a step only when an earlier step concluded what it derives, which that step
  also logged, so they keep the criterion (`elementsFirst_mergeEliminate`).
* **Fresh names on top** (`unionFreshStep`): Tamarin applies its forbidden-`KD` condition under
  every builtin.  Fresh names' check reads the union element by element
  (`FreshNames.Requirements.union`), so `d_union` passes its closure.  Its elimination comes after
  union elements' and keeps them (`elementsFirst_freshEliminate`) and one element out
  (`oneElementOut_freshEliminate`): it puts in constructions only, removes steps that log nothing,
  and keeps every `coerce` of a term with a fresh name.  The merges run again after it.
* **The checker's evidence** (`Builtin.unionEvidence`): eager splitting of a logged `KU` of a
  union into the `KU` of its elements (`checkKuUnionReduction`), with the criterion itself as its
  certificate, next to the eager splitting of pairs and the merges.  There is no forbidden
  pattern: Tamarin has none for a union.

What the criteria of a union ask of a model is `UnionElements.Requirements`, decided once per
model: the default attacker's shape with the union deconstruction, the construction rule at `u`
and `coerce`, the carrier's law for `u`, and that only `coerce`, `iequality` and the union
deconstruction read `KD` of a union.  Deconstruction before construction is not among the
criteria yet: `d_union` reads a union whose arguments are not the parts the attacker built it
from, so a `KD` after its `KU` cannot be rebased down the equation (`LIMITATIONS.md`, §8).

The attacker's construction rule at a union is binary, as Tamarin's `c_union` is.  A union of
three elements is therefore built from a union of two, whose `KU` is logged on the way, where
Tamarin's solver, which never applies `c_union`, sees none (`LIMITATIONS.md`, §3).

The criterion is decidable on a concrete trace (`elementsFirst_iff_take`).
-/

public section

namespace Tamalean.Core

open Tamalean.Core.KnowledgeInvariant Tamalean.Core.StandardRegistry
  Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Logged before -/

/-- Every step `st` of `l` has, for each term `e` it needs (`need st e`), the action `KU e` logged
by a step before it. -/
def KUBefore (need : GStep Sig → Sig.GTerm → Prop) (l : GDetailedTrace Sig) : Prop :=
  ∀ pre st post, l = pre ++ st :: post → ∀ e, need st e → ∃ a ∈ pre, GAction.KU e ∈ a.label

namespace KUBefore

variable {need : GStep Sig → Sig.GTerm → Prop} {l l' : GDetailedTrace Sig}

theorem nil : KUBefore need [] := by
  intro pre st post h
  simp at h

theorem of_append_left (h : KUBefore need (l ++ l')) : KUBefore need l :=
  fun pre st post heq e he => h pre st (post ++ l') (by rw [heq]; simp) e he

theorem append (h : KUBefore need l) (h' : KUBefore need l') : KUBefore need (l ++ l') := by
  intro pre st post heq e he
  rcases List.append_eq_append_iff.mp heq with ⟨m, hpre, hm⟩ | ⟨m, hl, hm⟩
  · obtain ⟨a, ha, hlab⟩ := h' m st post hm e he
    exact ⟨a, by rw [hpre]; exact List.mem_append_right _ ha, hlab⟩
  · cases m with
    | nil =>
        obtain ⟨a, ha, -⟩ := h' [] st post (by simpa using hm.symm) e he
        cases ha
    | cons st' m =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hm
        exact h pre st m hl e he

/-- A step is added at the end, when what it needs is logged before it. -/
theorem snoc (h : KUBefore need l) {st : GStep Sig}
    (hst : ∀ e, need st e → ∃ a ∈ l, GAction.KU e ∈ a.label) : KUBefore need (l ++ [st]) := by
  intro pre st' post heq e he
  rcases List.eq_nil_or_concat' post with rfl | ⟨post', x, rfl⟩
  · obtain ⟨rfl, hst'⟩ := List.append_inj' heq rfl
    obtain rfl : st = st' := by simpa using hst'
    exact hst e he
  · have heq' : l ++ [st] = (pre ++ st' :: post') ++ [x] := by simpa using heq
    exact h pre st' post' (List.append_inj' heq' rfl).1 e he

/-- A step that needs nothing. -/
theorem singleton {st : GStep Sig} (h : ∀ e, ¬ need st e) : KUBefore need [st] := by
  simpa using (nil (need := need)).snoc (st := st) fun e he => absurd he (h e)

/-- The same with positions: what the step at `j` needs is logged at a position before `j`. -/
theorem iff_index : KUBefore need l ↔ ∀ (j : Nat) (hj : j < l.length) (e : Sig.GTerm),
    need (l[j]'hj) e → ∃ k, ∃ hk : k < l.length, k < j ∧ GAction.KU e ∈ (l[k]'hk).label := by
  constructor
  · intro h j hj e he
    have heq : l = l.take j ++ l[j] :: l.drop (j + 1) := by simp
    obtain ⟨a, ha, hlab⟩ := h _ _ _ heq e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    have hkj : k < j := by simp at hk; omega
    exact ⟨k, by omega, hkj, by rwa [List.getElem_take] at hlab⟩
  · intro h pre st post heq e he
    subst heq
    have hj : pre.length < (pre ++ st :: post).length := by simp
    obtain ⟨k, hk, hkj, hlab⟩ := h pre.length hj e (by simpa using he)
    rw [List.getElem_append_left hkj] at hlab
    exact ⟨_, List.getElem_mem hkj, hlab⟩

end KUBefore

/-- What a step that logs `KU` of a union needs: the union's elements. -/
def unionNeed (u : Sig.FunSym) (st : GStep Sig) (e : Sig.GTerm) : Prop :=
  ∃ t, GAction.KU t ∈ st.label ∧ e ∈ unionElements u t

/-- What a `coerce` of a union needs: the union's elements. -/
def coerceNeed (u : Sig.FunSym) (st : GStep Sig) (e : Sig.GTerm) : Prop :=
  st.lawfulRule = AttackerRules.coerce Sig ∧ e ∈ unionElements u (coerceTerm st)

/-- The criterion, read from the front of the trace. -/
theorem elementsFirst_iff {u : Sig.FunSym} {l : GDetailedTrace Sig} :
    ElementsFirst u l ↔ KUBefore (unionNeed u) l := by
  rw [KUBefore.iff_index]
  exact ⟨fun h j hj e ⟨t, hlab, he⟩ => h j hj t hlab e he,
    fun h j hj t hlab e he => h j hj e ⟨t, hlab, he⟩⟩

/-- The elements a step that logs `a` needs: those of the union, for the `KU` of a union. -/
@[expose] def actionElements (u : Sig.FunSym) : GAction Sig → List Sig.GTerm
  | .KU t => unionElements u t
  | _ => []

/-- **The criterion, in a form decided by evaluation**: at every position, each element of a
union the step logs is logged by one of the steps before it. -/
theorem elementsFirst_iff_take {u : Sig.FunSym} {dt : GDetailedTrace Sig} :
    ElementsFirst u dt ↔ ∀ (j : Nat) (hj : j < dt.length), ∀ a ∈ (dt[j]'hj).label,
      ∀ e ∈ actionElements u a, ∃ b ∈ dt.take j, GAction.KU e ∈ b.label := by
  constructor
  · intro h j hj a ha e he
    cases a with
    | KU t =>
        obtain ⟨k, hk, hkj, hlab⟩ := h j hj t ha e he
        refine ⟨dt[k], List.mem_iff_getElem.mpr ⟨k, ?_, ?_⟩, hlab⟩
        · rw [List.length_take]; omega
        · rw [List.getElem_take]
    | Fresh _ => cases he
    | K _ => cases he
    | ProtoAction _ _ => cases he
  · intro h j hj t hlab e he
    obtain ⟨b, hb, hlab'⟩ := h j hj (.KU t) hlab e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    have hkj : k < j := by simp at hk; omega
    exact ⟨k, by omega, hkj, by rwa [List.getElem_take] at hlab'⟩

instance (u : Sig.FunSym) (dt : GDetailedTrace Sig) : Decidable (ElementsFirst u dt) :=
  decidable_of_iff _ elementsFirst_iff_take.symm

/-! ## The derivation of a `KU` from its `KD`, elements first -/

/-- An application of the union symbol to two arguments, read off `isUnion`. -/
theorem eq_union_of_isUnion {u f : Sig.FunSym} {args : List Sig.GTerm}
    (h : isUnion u (.func f args) = true) : ∃ b e, u = f ∧ args = [b, e] := by
  obtain ⟨b, e, heq⟩ := isUnion_iff.mp h
  injection heq with hf hargs
  exact ⟨b, e, hf.symm, hargs⟩

/-- **Induction over a term and the elements of its unions**: to prove `P` of every term, prove
it of a term from `P` of its arguments and, for a union, of its elements. -/
theorem GTerm.bagInduction (u : Sig.FunSym) {P : Sig.GTerm → Prop}
    (step : ∀ t, (∀ f args, t = .func f args → ∀ a ∈ args, P a) →
      (Spine.IsApp u t → ∀ x ∈ AC.bag u t, P x) → P t) :
    ∀ t, P t := by
  suffices key : ∀ t, P t ∧ ∀ x ∈ AC.bag u t, P x from fun t => (key t).1
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      have hp : P (.fresh n) :=
        step _ (fun _ _ h => by cases h) fun h => absurd h (Spine.not_expApp_fresh n)
      refine ⟨hp, fun x hx => ?_⟩
      rw [AC.bag_of_not_app u (Spine.not_expApp_fresh n), List.mem_singleton] at hx
      exact hx ▸ hp
  | const c =>
      have hp : P (.const c) :=
        step _ (fun _ _ h => by cases h) fun h => absurd h (Spine.not_expApp_const c)
      refine ⟨hp, fun x hx => ?_⟩
      rw [AC.bag_of_not_app u (Spine.not_expApp_const c), List.mem_singleton] at hx
      exact hx ▸ hp
  | func f args ih =>
      have hel : Spine.IsApp u (.func f args) → ∀ x ∈ AC.bag u (.func f args), P x := by
        rintro ⟨b, e, heq⟩ x hx
        injection heq with hf hargs
        subst hargs
        rw [hf, bag_union, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (ih b (by simp)).2 x hx
        · exact (ih x (by simp)).1
      have hp : P (.func f args) := step _ (fun f' args' heq a ha => by
          injection heq with _ hargs
          subst hargs
          exact (ih a ha).1) hel
      refine ⟨hp, fun x hx => ?_⟩
      by_cases happ : Spine.IsApp u (.func f args)
      · exact hel happ x hx
      · rw [AC.bag_of_not_app u happ, List.mem_singleton] at hx
        exact hx ▸ hp

section Derive

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry)) (u : Sig.FunSym)
  (hu : Sig.isDestructor u = false) (har : Sig.funArity u = 2)

mutual
/-- **The derivation of `KU t` from `KD t` that makes the elements of a union known before it**
and coerces no transparent application: a transparent application is projected, its components
are derived, and it is rebuilt (as `deriveKU` does); each element of a union is taken out of the
union itself, one at a time (`takeOutStep`), and derived, and then the union is coerced; any
other term is coerced.  The last step logs `KU t`. -/
@[expose] def unionDeriveKU : Sig.GTerm → GDetailedTrace Sig
  | .func f args =>
      match headFor registry heads f args.length with
      | some h => unionDeriveArgs h args 0 args ++ [constructStep registry h args]
      | none =>
          (if isUnion u (.func f args) then unionDeriveElems (.func f args) args else []) ++
            [coerceStep registry (.func f args)]
  | t => [coerceStep registry t]

/-- For the components `as` of `f(whole)`, the first of them the `i`-th: project it, and derive
its `KU`. -/
@[expose] def unionDeriveArgs (h : TransparentHead registry) (whole : List Sig.GTerm) :
    Nat → List Sig.GTerm → GDetailedTrace Sig
  | _, [] => []
  | i, a :: as =>
      projStep registry h i whole :: (unionDeriveKU a ++ unionDeriveArgs h whole (i + 1) as)

/-- For the two parts `[b, e]` of a union on the spine of the union `whole`: the elements of `b`,
then `e`, each taken out of `whole` and derived. -/
@[expose] def unionDeriveElems (whole : Sig.GTerm) : List Sig.GTerm → GDetailedTrace Sig
  | [b, e] =>
      (match b with
        | .func g bs =>
            if isUnion u (.func g bs) then unionDeriveElems whole bs
            else takeOutStep registry u hu har whole (.func g bs) :: unionDeriveKU (.func g bs)
        | b => takeOutStep registry u hu har whole b :: unionDeriveKU b) ++
        (takeOutStep registry u hu har whole e :: unionDeriveKU e)
  | _ => []
end

/-- The kinds of steps a derivation emits: those of a pairing derivation (`DerivedStep`: a
`coerce` of a normalized term that is no transparent application, a projection and a construction
of a transparent head), and a union deconstruction that takes an element of a union in normal
form out of it. -/
def UnionDerivedStep (st : GStep Sig) : Prop :=
  DerivedStep registry heads st ∨ ∃ w e, registry.theory.normTerm w = w ∧ Spine.IsApp u w ∧
    e ∈ AC.bag u w ∧ st = takeOutStep registry u hu har w e

namespace UnionDerivedStep

variable {registry heads u hu har}

theorem label_isKU {st : GStep Sig} (hd : UnionDerivedStep registry heads u hu har st) :
    ∀ a ∈ st.label, a.isKU = true := by
  rcases hd with hd | ⟨w, e, -, -, -, rfl⟩
  · exact hd.label_isKU
  · intro a ha
    rw [takeOutStep_label] at ha
    cases ha

theorem noLinearPremise {st : GStep Sig} (hd : UnionDerivedStep registry heads u hu har st) :
    filterLinear st.premise = 0 := by
  rcases hd with hd | ⟨w, e, -, -, -, rfl⟩
  · exact hd.noLinearPremise
  · exact takeOutStep_noLinearPremise w e

/-- A union deconstruction is no `coerce`: it concludes a `KD` fact. -/
theorem kdUnionStep_ne_coerce (x y : Sig.GTerm) :
    (AttackerRules.kdUnionStep registry u hu har x y).lawfulRule ≠ AttackerRules.coerce Sig := by
  intro heq
  have := congrArg (·.rule.conclusions) heq
  simp [AttackerRules.kdUnionStep, AttackerRules.kdUnion, AttackerRules.kdUnionRule,
    AttackerRules.coerce] at this

/-- A derived step coerces no transparent application. -/
theorem good {st : GStep Sig} (hd : UnionDerivedStep registry heads u hu har st) :
    NoTransparentCoerce registry heads st := by
  rcases hd with hd | ⟨w, e, -, -, -, rfl⟩
  · exact hd.good
  · exact fun hc => absurd hc (kdUnionStep_ne_coerce _ _)

/-- A derived step that is a `coerce` is the `coerce` of a normalized term. -/
theorem coerce_cases {st : GStep Sig} (hd : UnionDerivedStep registry heads u hu har st)
    (hc : st.lawfulRule = AttackerRules.coerce Sig) :
    ∃ v, registry.theory.normTerm v = v ∧ st = coerceStep registry v := by
  rcases hd with hd | ⟨w, e, -, -, -, rfl⟩
  · cases hd with
    | coerce v hv _ => exact ⟨v, hv, rfl⟩
    | proj h _ i hi whole =>
        simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some] at hc
        exact absurd hc (h.proj_ne_coerce hi)
    | construct h _ whole => exact absurd hc h.construct_ne_coerce
  · exact absurd hc (kdUnionStep_ne_coerce _ _)

end UnionDerivedStep

/-! ### The derivation, case by case -/

/-- At an application of a transparent head: project and derive each component, and rebuild. -/
theorem unionDeriveKU_head {f : Sig.FunSym} {args : List Sig.GTerm} {h : TransparentHead registry}
    (hs : headFor registry heads f args.length = some h) :
    unionDeriveKU registry heads u hu har (.func f args) =
      unionDeriveArgs registry heads u hu har h args 0 args ++ [constructStep registry h args] := by
  simp [unionDeriveKU, hs]

/-- The elements of a union on the spine of `whole`, in order, each taken out of `whole` and
derived. -/
theorem unionDeriveElems_eq (whole : Sig.GTerm) :
    ∀ b e : Sig.GTerm, unionDeriveElems registry heads u hu har whole [b, e] =
      (AC.bag u (.func u [b, e])).flatMap fun x =>
        takeOutStep registry u hu har whole x :: unionDeriveKU registry heads u hu har x := by
  intro b
  induction b using GTerm.inductionOn with
  | fresh n =>
      intro e
      rw [bag_union, AC.bag_of_not_app u (Spine.not_expApp_fresh n)]
      simp [unionDeriveElems]
  | const c =>
      intro e
      rw [bag_union, AC.bag_of_not_app u (Spine.not_expApp_const c)]
      simp [unionDeriveElems]
  | func g bs ih =>
      intro e
      by_cases hb : isUnion u (.func g bs) = true
      · obtain ⟨b₁, b₂, rfl, rfl⟩ := eq_union_of_isUnion hb
        have h₁ := ih b₁ (by simp) b₂
        rw [bag_union, List.flatMap_append, ← h₁]
        simp [unionDeriveElems, hb]
      · have hna : ¬ Spine.IsApp u (.func g bs) := fun h => hb (isUnion_iff.mpr h)
        rw [bag_union, AC.bag_of_not_app u hna]
        simp only [Bool.not_eq_true] at hb
        simp [unionDeriveElems, hb]

/-- At a union: take each element out of the union and derive it, then coerce the union. -/
theorem unionDeriveKU_union {b e : Sig.GTerm} (hs : headFor registry heads u 2 = none) :
    unionDeriveKU registry heads u hu har (.func u [b, e]) =
      ((AC.bag u (.func u [b, e])).flatMap fun x =>
        takeOutStep registry u hu har (.func u [b, e]) x ::
          unionDeriveKU registry heads u hu har x) ++
        [coerceStep registry (.func u [b, e])] := by
  rw [← unionDeriveElems_eq]
  simp [unionDeriveKU, hs, isUnion]

/-- At any other application: coerce it. -/
theorem unionDeriveKU_other {f : Sig.FunSym} {args : List Sig.GTerm}
    (hs : headFor registry heads f args.length = none)
    (hun : isUnion u (.func f args) = false) :
    unionDeriveKU registry heads u hu har (.func f args) =
      [coerceStep registry (.func f args)] := by
  simp [unionDeriveKU, hs, hun]

end Derive

/-! ## What a derivation does -/

section Derivation

variable {registry : GRuleRegistry Sig} {heads : List (TransparentHead registry)} {u : Sig.FunSym}
  (req : UnionElements.Requirements registry heads u)

/-- A `coerce` has no linear premise. -/
theorem coerceStep_noLinearPremise (v : Sig.GTerm) :
    filterLinear (coerceStep registry v).premise = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro f hf
  rw [GStep.premise] at hf
  simp only [coerceStep, AttackerRules.coerce, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_singleton] at hf
  subst hf
  simp [evalT_KD]

/-- The term a `coerce` step of the registry's theory coerces is the term it was built from,
normalized. -/
theorem coerceTerm_coerceStep (v : Sig.GTerm) :
    coerceTerm (coerceStep registry v) = registry.theory.normTerm v := rfl

/-- `coerce v` logs `KU v`, for a normalized `v`. -/
theorem coerceStep_label {v : Sig.GTerm} (hv : registry.theory.normTerm v = v) :
    GAction.KU v ∈ (coerceStep registry v).label := by
  rw [GStep.label]
  simp [coerceStep, AttackerRules.coerce, AttackerRules.x, evalT_actKU, hv]

/-- `ku_f(args)` logs `KU f(args)`, for normalized arguments of the head's arity. -/
theorem constructStep_label (h : TransparentHead registry) {args : List Sig.GTerm}
    (hlen : args.length = h.arity)
    (hn : registry.theory.normTerm (.func h.f args) = .func h.f args) :
    GAction.KU (.func h.f args) ∈ (constructStep registry h args).label := by
  obtain ⟨harity, -, -, -, hcr, -⟩ := h.ok'
  have hcr' : (constructStep registry h args).lawfulRule.rule =
      AttackerRules.kuApplyRule Sig h.f := hcr
  rw [GStep.label, hcr']
  simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, evalT_actKU, GTermPattern.eval_func, GAction.KU.injEq]
  have : ((List.range (Sig.funArity h.f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
      (GTermPattern.eval · (argVal args)) = args := by
    rw [harity, ← hlen]
    exact argPats_eval args
  simp only [constructStep] at this ⊢
  rw [this, hn]

/-- **A derived step concludes no union with the union deconstruction**: it takes an element out
of a union, or is no union deconstruction. -/
theorem UnionDerivedStep.concludesUnion {st : GStep Sig}
    (hd : UnionDerivedStep registry heads u req.isConstructor req.binary st) :
    concludesUnion u st = false := by
  rcases hd with hd | ⟨w, e, hw, -, he, rfl⟩
  · exact concludesUnion_of_ne (DerivedStep.rule_ne_kdUnion req hd)
  · exact concludesUnion_takeOutStep req.carrier hw he

/-- **Every step of a derivation is of one of the four kinds.** -/
theorem unionDerivedStep_of_mem :
    ∀ (t : Sig.GTerm), registry.theory.normTerm t = t →
      ∀ st ∈ unionDeriveKU registry heads u req.isConstructor req.binary t,
        UnionDerivedStep registry heads u req.isConstructor req.binary st := by
  refine GTerm.bagInduction u fun t hargs helem => ?_
  intro hn st hst
  cases t with
  | fresh n =>
      simp only [unionDeriveKU, List.mem_singleton] at hst
      subst hst
      exact .inl (.coerce _ hn rfl)
  | const c =>
      simp only [unionDeriveKU, List.mem_singleton] at hst
      subst hst
      exact .inl (.coerce _ hn rfl)
  | func f args =>
      cases hs : headFor registry heads f args.length with
      | some h =>
        rw [unionDeriveKU_head _ _ _ _ _ hs] at hst
        obtain ⟨hh, hf, hlen⟩ := headFor_spec registry heads hs
        subst hf
        have hargsN := args_normalized registry h.ok'.2.1 hn
        -- the components' derivations, one by one
        have key : ∀ (as : List Sig.GTerm) (i : Nat), i + as.length = args.length →
            (∀ a ∈ as, a ∈ args) →
            ∀ st ∈ unionDeriveArgs registry heads u req.isConstructor req.binary h args i as,
              UnionDerivedStep registry heads u req.isConstructor req.binary st := by
          intro as
          induction as with
          | nil => intro _ _ _ st hst; simp [unionDeriveArgs] at hst
          | cons a as iha =>
              intro i hi hsub st hst
              simp only [unionDeriveArgs, List.mem_cons, List.mem_append] at hst
              rcases hst with rfl | hst | hst
              · exact .inl (.proj h hh i (by simp at hi; omega) args)
              · have ha := hsub a (List.mem_cons_self ..)
                exact hargs _ _ rfl a ha (hargsN a ha) st hst
              · exact iha (i + 1) (by simp at hi; omega)
                  (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) st hst
        rcases List.mem_append.mp hst with hst | hst
        · exact key args 0 (by simp) (fun _ h => h) st hst
        · simp only [List.mem_singleton] at hst
          subst hst
          exact .inl (.construct h hh args)
      | none =>
        by_cases hun : isUnion u (.func f args) = true
        · -- a union: each element taken out and derived, and the `coerce`
          obtain ⟨b, e, rfl, rfl⟩ := eq_union_of_isUnion hun
          have happ := isUnion_iff.mp hun
          rw [unionDeriveKU_union _ _ _ _ _ hs] at hst
          rcases List.mem_append.mp hst with hst | hst
          · obtain ⟨x, hx, hst⟩ := List.mem_flatMap.mp hst
            rcases List.mem_cons.mp hst with rfl | hst
            · exact .inr ⟨_, x, hn, happ, hx, rfl⟩
            · exact helem happ x hx (req.carrier.elem _ x hn hx).1 st hst
          · simp only [List.mem_singleton] at hst
            subst hst
            exact .inl (.coerce _ hn (by simpa [transparentTerm] using hs))
        · rw [unionDeriveKU_other _ _ _ _ _ hs (by simpa using hun), List.mem_singleton] at hst
          subst hst
          exact .inl (.coerce _ hn (by simp [transparentTerm, hs]))

/-- A derivation logs only `KU` actions: it adds nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_unionDeriveKU {t : Sig.GTerm} (hn : registry.theory.normTerm t = t) :
    (unionDeriveKU registry heads u req.isConstructor req.binary t).kuFreeLabels = [] :=
  kuFreeLabels_of_isKU fun st hst => (unionDerivedStep_of_mem req t hn st hst).label_isKU

/-! ### The derivation runs -/

/-- `coerce v` runs from a state with `KD v`, for a normalized `v`, and ends with `KU v`. -/
theorem coerceStep_runs (hco : AttackerRules.coerce Sig ∈ registry.rules) {v : Sig.GTerm}
    (hv : registry.theory.normTerm v = v) {s : GState Sig} (hKD : GFact.KD v ∈ s.persistent) :
    ∃ s', GSteps registry s [coerceStep registry v] s' ∧ s.Le s' ∧
      GFact.KU v ∈ s'.persistent := by
  have hcs : (coerceStep registry v).lawfulRule = AttackerRules.coerce Sig := rfl
  obtain ⟨s', htr, hle, hconc⟩ := fire_available registry (st := coerceStep registry v)
    hco rfl rfl (coerceStep_noLinearPremise v)
    (by
      intro f hf
      rw [GStep.premise] at hf
      simp only [coerceStep, AttackerRules.coerce, List.map_cons, List.map_nil,
        Multiset.mem_coe, List.mem_singleton] at hf
      subst hf
      simpa [evalT_KD, AttackerRules.x, hv] using hKD)
  refine ⟨s', GSteps.single htr, hle, hconc _ ?_ (by simp)⟩
  rw [coerce_mem_conclusion hcs]
  simp [coerceTerm, coerceStep, hv]

/-- **The derivation runs** from any state with `KD t`, for a normalized `t`, and ends with
`KU t`. -/
theorem unionDeriveKU_runs :
    ∀ (t : Sig.GTerm), registry.theory.normTerm t = t → ∀ s : GState Sig,
      GFact.KD t ∈ s.persistent →
      ∃ s', GSteps registry s (unionDeriveKU registry heads u req.isConstructor req.binary t) s' ∧
        s.Le s' ∧ GFact.KU t ∈ s'.persistent := by
  refine GTerm.bagInduction u fun t hargs helem => ?_
  intro hn s hKD
  cases t with
  | fresh n => simpa only [unionDeriveKU] using coerceStep_runs req.coerce hn hKD
  | const c => simpa only [unionDeriveKU] using coerceStep_runs req.coerce hn hKD
  | func f args =>
      cases hs : headFor registry heads f args.length with
      | some h =>
        rw [unionDeriveKU_head _ _ _ _ _ hs]
        obtain ⟨hh, hf, hlen⟩ := headFor_spec registry heads hs
        subst hf
        obtain ⟨harity, harg, -, hcm, hcr, hps⟩ := h.ok'
        have hargsN := args_normalized registry harg hn
        -- the components' projections and derivations
        have key : ∀ (as : List Sig.GTerm) (i : Nat), as = args.drop i →
            ∀ s : GState Sig, GFact.KD (.func h.f args) ∈ s.persistent →
              ∃ s', GSteps registry s
                  (unionDeriveArgs registry heads u req.isConstructor req.binary h args i as) s' ∧
                s.Le s' ∧ ∀ a ∈ as, GFact.KU a ∈ s'.persistent := by
          intro as
          induction as with
          | nil =>
              intro i _ s _
              exact ⟨s, by simpa [unionDeriveArgs] using GSteps.refl s, GState.Le.refl s,
                by simp⟩
          | cons a as iha =>
              intro i hdrop s hKDs
              have hi : i < args.length := by
                by_contra hge
                rw [List.drop_eq_nil_of_le (by omega)] at hdrop
                cases hdrop
              rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hdrop
              obtain ⟨rfl, hrest⟩ := hdrop
              have hi' : i < h.arity := hlen ▸ hi
              obtain ⟨hpm, hpp, hpc, _, hpsc⟩ := hps i hi'
              have hpr : (projStep registry h i args).lawfulRule = h.projs[i] := by
                simp [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
              -- project the `i`-th component
              obtain ⟨s₁, g₁, le₁, hc₁⟩ := fire_available registry
                (st := projStep registry h i args) (hpr ▸ hpm) rfl (by rw [hpr]; exact hpsc)
                (DerivedStep.proj h hh i hi' args).noLinearPremise
                (by
                  intro F hF
                  rw [GStep.premise, hpr, hpp] at hF
                  simp only [List.map_cons, List.map_nil, Multiset.mem_coe,
                    List.mem_singleton] at hF
                  subst hF
                  simp only [projStep]
                  rw [evalT_KD, GTermPattern.eval_func, hlen, argPats_eval args, hn]
                  exact hKDs)
              have hKDa : GFact.KD args[i] ∈ s₁.persistent := by
                refine hc₁ _ ?_ (by simp)
                rw [GStep.conclusion, hpr, hpc]
                simp [evalT_KD, projStep, argVal, GTermPattern.eval_metaVar,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hargsN _
                    (List.getElem_mem hi)]
              -- derive its `KU`
              obtain ⟨s₂, g₂, le₂, hKUa⟩ :=
                hargs _ _ rfl _ (List.getElem_mem hi) (hargsN _ (List.getElem_mem hi)) s₁ hKDa
              -- and the others
              obtain ⟨s₃, g₃, le₃, hKUs⟩ := iha (i + 1) hrest s₂
                ((le₁.trans le₂).2 hKDs)
              refine ⟨s₃, ?_, le₁.trans (le₂.trans le₃), ?_⟩
              · have := (GSteps.single g₁).append (g₂.append g₃)
                simpa [unionDeriveArgs] using this
              · intro b hb
                rcases List.mem_cons.mp hb with rfl | hb
                · exact le₃.2 hKUa
                · exact hKUs b hb
        obtain ⟨s₃, g₃, le₃, hKUs⟩ := key args 0 (by simp) s hKD
        -- rebuild the application
        have hcr' : (constructStep registry h args).lawfulRule.rule =
            AttackerRules.kuApplyRule Sig h.f := hcr
        obtain ⟨s₄, g₄, le₄, hc₄⟩ := fire_available registry
          (st := constructStep registry h args) hcm rfl
          (by rw [hcr']; rfl)
          (DerivedStep.construct h hh args).noLinearPremise
          (by
            intro F hF
            rw [GStep.premise, hcr'] at hF
            simp only [AttackerRules.kuApplyRule, Multiset.mem_coe, List.map_map,
              List.mem_map, List.mem_range] at hF
            obtain ⟨k, hk, rfl⟩ := hF
            have hk' : k < args.length := by omega
            simp only [Function.comp_def, evalT_KU, GTermPattern.eval_metaVar, constructStep,
              argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
            rw [hargsN _ (List.getElem_mem hk')]
            exact hKUs _ (List.getElem_mem hk'))
        refine ⟨s₄, g₃.append (GSteps.single g₄), le₃.trans le₄, hc₄ _ ?_ (by simp)⟩
        rw [GStep.conclusion, hcr']
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, evalT_KU, GTermPattern.eval_func, GFact.KU.injEq]
        have : ((List.range (Sig.funArity h.f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
            (GTermPattern.eval · (argVal args)) = args := by
          rw [harity, hlen]
          exact argPats_eval args
        simp only [constructStep] at this ⊢
        rw [this, hn]
      | none =>
        by_cases hun : isUnion u (.func f args) = true
        · -- a union: take each element out of it and derive it, then coerce the union
          obtain ⟨b, e, rfl, rfl⟩ := eq_union_of_isUnion hun
          have happ := isUnion_iff.mp hun
          rw [unionDeriveKU_union _ _ _ _ _ hs]
          have key : ∀ xs : List Sig.GTerm, (∀ x ∈ xs, x ∈ AC.bag u (.func u [b, e])) →
              ∀ s : GState Sig, GFact.KD (.func u [b, e]) ∈ s.persistent →
              ∃ s', GSteps registry s (xs.flatMap fun x =>
                  takeOutStep registry u req.isConstructor req.binary (.func u [b, e]) x ::
                    unionDeriveKU registry heads u req.isConstructor req.binary x) s' ∧
                s.Le s' := by
            intro xs
            induction xs with
            | nil => intro _ s _; exact ⟨s, by simpa using GSteps.refl s, .refl s⟩
            | cons x xs ih =>
                intro hxs s hKDs
                have hx := hxs x (List.mem_cons_self ..)
                obtain ⟨s₁, g₁, le₁, hKDx⟩ :=
                  takeOuts_runs req hn happ [x] (by simpa using hx) s hKDs
                obtain ⟨s₂, g₂, le₂, -⟩ :=
                  helem happ x hx (req.carrier.elem _ x hn hx).1 s₁ (hKDx x (by simp))
                obtain ⟨s₃, g₃, le₃⟩ :=
                  ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) s₂ ((le₁.trans le₂).2 hKDs)
                refine ⟨s₃, ?_, le₁.trans (le₂.trans le₃)⟩
                have := g₁.append (g₂.append g₃)
                simpa [List.flatMap_cons] using this
          obtain ⟨s₁, g₁, le₁⟩ := key _ (fun _ h => h) s hKD
          obtain ⟨s₂, g₂, le₂, hKU⟩ := coerceStep_runs req.coerce hn (le₁.2 hKD)
          exact ⟨s₂, g₁.append g₂, le₁.trans le₂, hKU⟩
        · rw [unionDeriveKU_other _ _ _ _ _ hs (by simpa using hun)]
          exact coerceStep_runs req.coerce hn hKD

/-! ### The derivation makes the elements known first -/

/-- **A derivation makes the elements of every union it coerces known first**, logs `KU t`, and
logs the `KU` of each element of `t`. -/
theorem unionDeriveKU_spec :
    ∀ (t : Sig.GTerm), registry.theory.normTerm t = t →
      KUBefore (coerceNeed u) (unionDeriveKU registry heads u req.isConstructor req.binary t) ∧
      (∃ a ∈ unionDeriveKU registry heads u req.isConstructor req.binary t,
        GAction.KU t ∈ a.label) ∧
      ∀ x ∈ unionElements u t, ∃ a ∈ unionDeriveKU registry heads u req.isConstructor req.binary t,
        GAction.KU x ∈ a.label := by
  -- the `coerce` of a term that is no union needs nothing
  have hleaf : ∀ v : Sig.GTerm, registry.theory.normTerm v = v → isUnion u v = false →
      KUBefore (coerceNeed u) [coerceStep registry v] ∧
        (∃ a ∈ [coerceStep registry v], GAction.KU v ∈ a.label) ∧
        ∀ x ∈ unionElements u v, ∃ a ∈ [coerceStep registry v], GAction.KU x ∈ a.label := by
    intro v hv hun
    have hel : unionElements u v = [] := by simp [unionElements, hun]
    refine ⟨KUBefore.singleton fun e he => ?_, ⟨_, by simp, coerceStep_label hv⟩, ?_⟩
    · have := he.2
      rw [coerceTerm_coerceStep, hv, hel] at this
      cases this
    · intro x hx
      rw [hel] at hx
      cases hx
  refine GTerm.bagInduction u fun t hargs helem => ?_
  intro hn
  cases t with
  | fresh n => simpa only [unionDeriveKU] using hleaf _ hn rfl
  | const c => simpa only [unionDeriveKU] using hleaf _ hn rfl
  | func f args =>
      cases hs : headFor registry heads f args.length with
      | some h =>
        rw [unionDeriveKU_head _ _ _ _ _ hs]
        obtain ⟨hh, hf, hlen⟩ := headFor_spec registry heads hs
        subst hf
        have hargsN := args_normalized registry h.ok'.2.1 hn
        -- a projection is no `coerce`, and the components' derivations are as claimed
        have key : ∀ (as : List Sig.GTerm) (i : Nat), i + as.length = args.length →
            (∀ a ∈ as, a ∈ args) → KUBefore (coerceNeed u)
              (unionDeriveArgs registry heads u req.isConstructor req.binary h args i as) := by
          intro as
          induction as with
          | nil => intro _ _ _; simpa [unionDeriveArgs] using KUBefore.nil
          | cons a as iha =>
              intro i hi hsub
              have hi' : i < h.arity := by simp at hi; omega
              have hproj : KUBefore (coerceNeed u) [projStep registry h i args] :=
                KUBefore.singleton fun e he => by
                  have hc := he.1
                  simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
                    Option.getD_some] at hc
                  exact h.proj_ne_coerce hi' hc
              have ha := hsub a (List.mem_cons_self ..)
              have := hproj.append ((hargs _ _ rfl a ha (hargsN a ha)).1.append
                (iha (i + 1) (by simp at hi; omega) fun b hb => hsub b (List.mem_cons_of_mem _ hb)))
              simpa [unionDeriveArgs] using this
        have hne : isUnion u (.func h.f args) = false := by
          cases hb : isUnion u (.func h.f args) with
          | false => rfl
          | true =>
              obtain ⟨b, e, hfu, -⟩ := eq_union_of_isUnion hb
              exact absurd hfu.symm (req.heads_ne h hh)
        refine ⟨(key args 0 (by simp) fun _ h => h).snoc fun e he =>
            absurd he.1 h.construct_ne_coerce,
          ⟨_, by simp, constructStep_label h hlen.symm hn⟩, ?_⟩
        intro x hx
        simp [unionElements, hne] at hx
      | none =>
        by_cases hun : isUnion u (.func f args) = true
        · -- a union: its elements' derivations log them, before the `coerce`
          obtain ⟨b, e, rfl, rfl⟩ := eq_union_of_isUnion hun
          have happ := isUnion_iff.mp hun
          rw [unionDeriveKU_union _ _ _ _ _ hs]
          have key : ∀ xs : List Sig.GTerm, (∀ x ∈ xs, x ∈ AC.bag u (.func u [b, e])) →
              KUBefore (coerceNeed u) (xs.flatMap fun x =>
                  takeOutStep registry u req.isConstructor req.binary (.func u [b, e]) x ::
                    unionDeriveKU registry heads u req.isConstructor req.binary x) ∧
                ∀ x ∈ xs, ∃ a ∈ (xs.flatMap fun x =>
                  takeOutStep registry u req.isConstructor req.binary (.func u [b, e]) x ::
                    unionDeriveKU registry heads u req.isConstructor req.binary x),
                  GAction.KU x ∈ a.label := by
            intro xs
            induction xs with
            | nil => exact fun _ => ⟨by simpa using KUBefore.nil, by simp⟩
            | cons x xs ih =>
                intro hxs
                have hx := hxs x (List.mem_cons_self ..)
                obtain ⟨hx₁, hx₂, -⟩ := helem happ x hx (req.carrier.elem _ x hn hx).1
                obtain ⟨ih₁, ih₂⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
                have htake : KUBefore (coerceNeed u)
                    [takeOutStep registry u req.isConstructor req.binary (.func u [b, e]) x] :=
                  KUBefore.singleton fun _ hc => UnionDerivedStep.kdUnionStep_ne_coerce _ _ hc.1
                refine ⟨by simpa [List.flatMap_cons] using htake.append (hx₁.append ih₁), ?_⟩
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy
                · obtain ⟨a, ha, hlab⟩ := hx₂
                  exact ⟨a, by simp [List.flatMap_cons, ha], hlab⟩
                · obtain ⟨a, ha, hlab⟩ := ih₂ y hy
                  exact ⟨a, by simp only [List.flatMap_cons, List.mem_append]; exact .inr ha,
                    hlab⟩
          obtain ⟨k₁, k₂⟩ := key _ (fun _ h => h)
          refine ⟨k₁.snoc fun x hx => ?_, ⟨_, by simp, coerceStep_label hn⟩, ?_⟩
          · have := hx.2
            rw [coerceTerm_coerceStep, hn, unionElements_of_isApp happ] at this
            exact k₂ x this
          · intro x hx
            rw [unionElements_of_isApp happ] at hx
            obtain ⟨a, ha, hlab⟩ := k₂ x hx
            exact ⟨a, List.mem_append_left _ ha, hlab⟩
        · rw [unionDeriveKU_other _ _ _ _ _ hs (by simpa using hun)]
          exact hleaf _ hn (by simpa using hun)

end Derivation

/-! ## The insertion pass -/

section Insert

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry)) (u : Sig.FunSym)
  (hu : Sig.isDestructor u = false) (har : Sig.funArity u = 2)

/-- The step is a `coerce` of a union. -/
@[expose] def unionCoerce (st : GStep Sig) : Bool :=
  decide (st.lawfulRule = AttackerRules.coerce Sig) && isUnion u (coerceTerm st)

/-- What the insertion pass puts in the place of a step: the derivation of a coerced union that
makes its elements known first, and any other step itself. -/
@[expose] def unionBlock (st : GStep Sig) : GDetailedTrace Sig :=
  if unionCoerce u st then unionDeriveKU registry heads u hu har (coerceTerm st) else [st]

/-- **The insertion pass**: every `coerce` of a union is replaced by the derivation that makes the
union's elements known first and then coerces it (`unionDeriveKU`). -/
@[expose] def unionInsert (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite fun _ st => unionBlock registry heads u hu har st

/-- **The elimination of the union criterion**: the insertion pass, then the merges of `KU` facts
and of `KD` facts again, which drop what the pass derives a second time. -/
@[expose] def unionEliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  mergeEliminate GFact.isKD (mergeEliminate GFact.isKU (unionInsert registry heads u hu har dt))

end Insert

section InsertSound

variable {registry : GRuleRegistry Sig} {heads : List (TransparentHead registry)} {u : Sig.FunSym}
  (req : UnionElements.Requirements registry heads u)

/-- On a coerced union of a valid run, the derivation replaces the step: it runs from any state
offering what the step starts from, to one offering what the step leads to. -/
theorem unionBlock_spec {s s' t : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hle : s.Le t) :
    ∃ t', GSteps registry t (unionBlock registry heads u req.isConstructor req.binary st) t' ∧
      s'.Le t' := by
  by_cases hk : unionCoerce u st = true
  · simp only [unionBlock, hk, ↓reduceIte]
    simp only [unionCoerce, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hc, -⟩ := hk
    have hth := hst.theory_eq
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    have hKD : GFact.KD (coerceTerm st) ∈ t.persistent := by
      have := hst.premise_avail _ (coerce_mem_premise hc)
      rcases this with h | h
      · -- `KD` is persistent: it is never linear
        cases hst with
        | mk _ frame _ _ _ hpers =>
          exact hle.2 (hpers (by
            simp [filterPersistent, coerce_mem_premise hc]))
      · exact hle.2 h
    obtain ⟨t', g, -, hKU⟩ := unionDeriveKU_runs req _ hnorm t hKD
    refine ⟨t', g, hst.le_of_replacement hle g
      (fun st' hst' => (unionDerivedStep_of_mem req _ hnorm st' hst').noLinearPremise) ?_⟩
    intro f hf
    rw [coerce_mem_conclusion hc] at hf
    subst hf
    exact ⟨rfl, hKU⟩
  · simp only [unionBlock, Bool.not_eq_true] at hk ⊢
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t', g, le⟩ := hst.mono hle
    exact ⟨t', GSteps.single g, le⟩

/-- The block of a step has the step's `kuFreeLabels`. -/
theorem kuFreeLabels_unionBlock {st : GStep Sig} (hth : st.theory = registry.theory) :
    (unionBlock registry heads u req.isConstructor req.binary st).kuFreeLabels =
      GDetailedTrace.kuFreeLabels [st] := by
  by_cases hk : unionCoerce u st = true
  · simp only [unionBlock, hk, ↓reduceIte]
    simp only [unionCoerce, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    rw [kuFreeLabels_unionDeriveKU req hnorm,
      GDetailedTrace.kuFreeLabels_singleton_eq_nil (coerce_label_isKU hk.1)]
  · simp [unionBlock, hk]

/-- The insertion pass keeps the trace's `kuFreeLabels`. -/
theorem kuFreeLabels_unionInsert {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    (unionInsert registry heads u req.isConstructor req.binary dt).kuFreeLabels =
      dt.kuFreeLabels := by
  refine GDetailedTrace.kuFreeLabels_rewrite fun pre st hp => ?_
  have hth : st.theory = registry.theory := by
    obtain ⟨_, hs⟩ := htr
    exact hs.step_theory st (hp.subset (by simp))
  exact kuFreeLabels_unionBlock req hth

/-- The insertion pass keeps a trace a trace of the registry. -/
theorem unionInsert_traces {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    registry.DetailedTraces (unionInsert registry heads u req.isConstructor req.binary dt) :=
  htr.rewrite fun _ _ _ _ _ _ _ hst hle => unionBlock_spec req hst hle

/-- The insertion pass keeps a trace valid. -/
theorem unionInsert_valid {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) :
    registry.ValidTrace (unionInsert registry heads u req.isConstructor req.binary dt) :=
  hv.of_kuFreeLabels (unionInsert_traces req hv.1) (kuFreeLabels_unionInsert req hv.1)

/-- **The insertion pass keeps the pairing criterion**: a derivation coerces no transparent
application. -/
theorem pairingCriterion_unionInsert {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hp : pairingCriterion registry heads dt) :
    pairingCriterion registry heads
      (unionInsert registry heads u req.isConstructor req.binary dt) := by
  refine StepLocal.rewrite hp fun pre st hpre st' hst' => ?_
  by_cases hk : unionCoerce u st = true
  · simp only [unionBlock, hk, ↓reduceIte] at hst'
    have hth : st.theory = registry.theory := by
      obtain ⟨_, hs⟩ := htr
      exact hs.step_theory st (hpre.subset (by simp))
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    exact .inr (unionDerivedStep_of_mem req _ hnorm st' hst').good
  · simp only [unionBlock, Bool.not_eq_true] at hk hst'
    simp only [hk, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hst'
    exact .inl hst'

/-- **The insertion pass keeps one element out**: a derivation takes the elements of a union out
of it one at a time. -/
theorem oneElementOut_unionInsert {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (h : OneElementOut u dt) :
    OneElementOut u (unionInsert registry heads u req.isConstructor req.binary dt) := by
  refine StepLocal.rewrite h fun pre st hpre st' hst' => ?_
  by_cases hk : unionCoerce u st = true
  · simp only [unionBlock, hk, ↓reduceIte] at hst'
    have hth : st.theory = registry.theory := by
      obtain ⟨_, hs⟩ := htr
      exact hs.step_theory st (hpre.subset (by simp))
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    exact .inr (UnionDerivedStep.concludesUnion req (unionDerivedStep_of_mem req _ hnorm st' hst'))
  · simp only [unionBlock, Bool.not_eq_true] at hk hst'
    simp only [hk, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hst'
    exact .inl hst'

/-- **After the insertion pass every `coerce` of a union comes after its elements.** -/
theorem coerceFirst_unionInsert {dt : GDetailedTrace Sig}
    (hth : ∀ st ∈ dt, st.theory = registry.theory) :
    KUBefore (coerceNeed u) (unionInsert registry heads u req.isConstructor req.binary dt) := by
  induction dt using List.reverseRecOn with
  | nil => exact KUBefore.nil
  | append_singleton dt st ih =>
      rw [unionInsert, GDetailedTrace.rewrite_append_singleton]
      refine (ih fun st' hst' => hth st' (List.mem_append_left _ hst')).append ?_
      by_cases hk : unionCoerce u st = true
      · simp only [unionBlock, hk, ↓reduceIte]
        have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
          simp only [coerceTerm, hth st (by simp), registry.theory.normTerm_idempotent]
        exact (unionDeriveKU_spec req _ hnorm).1
      · simp only [unionBlock, Bool.not_eq_true] at hk ⊢
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
        refine KUBefore.singleton fun e he => ?_
        obtain ⟨hc, hel⟩ := he
        simp only [unionCoerce, hc, decide_true, Bool.true_and] at hk
        simp [unionElements, hk] at hel

end InsertSound

/-! ## Only a `coerce` logs a union before its elements -/

section Classification

variable {registry : GRuleRegistry Sig} {heads : List (TransparentHead registry)} {u : Sig.FunSym}
  (req : UnionElements.Requirements registry heads u)

include req

/-- **A trace whose coerced unions come after their elements meets the criterion.**  A step that
logs `KU` of a union is a `coerce`, or the construction at `u`: `pub` logs a public name,
`gen_fresh` a fresh one, and no other construction concludes a union.  The construction read
`KU` of two terms whose elements are the union's; each was logged before, with its elements
before it if it is a union itself. -/
theorem elementsFirst_of_coerce {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hco : ∀ (j : Nat) (hj : j < dt.length), (dt[j]'hj).lawfulRule = AttackerRules.coerce Sig →
      ∀ e ∈ unionElements u (coerceTerm (dt[j]'hj)),
        ∃ k, ∃ hk : k < dt.length, k < j ∧ GAction.KU e ∈ (dt[k]'hk).label) :
    ElementsFirst u dt := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj t hlab e he
  obtain ⟨axioms, ps, thys, unions, hs⟩ := req.facts.split
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨s0, _s1, hpre0, htrans⟩ := hsteps.decompose hj
  have hrule := htrans.rule_mem
  have hconcl := ku_label_conclusion hs hrule hlab
  have hth : (dt[j]'hj).theory = registry.theory := htrans.theory_eq
  have happ : Spine.IsApp u t := by
    by_contra hna
    rw [unionElements_of_not_isApp hna] at he
    cases he
  rcases ku_producer hs hrule hconcl with hc | hp | hg | ⟨g, hnd, hku⟩
  · -- `coerce`: the hypothesis
    have ht : t = coerceTerm (dt[j]'hj) := by
      rwa [coerce_mem_conclusion hc, GFact.KU.injEq] at hconcl
    exact hco j hj hc e (ht ▸ he)
  · -- `pub`: a public name
    have := AttackerRules.pub_concludes_const hj hp hconcl htrans.side
    obtain ⟨a, b, rfl⟩ := happ
    simp [GTerm.IsConst] at this
  · -- `gen_fresh`: a fresh name
    have hFr := AttackerRules.genFresh_consumes_fresh hj hg hconcl
    have hFrs : GFact.Fr t ∈ s0 := htrans.premise_avail _ (Multiset.mem_of_mem_filter hFr)
    have := reachable_Fr_isFresh registry req.facts.payload hpre0 hFrs
    obtain ⟨a, b, rfl⟩ := happ
    simp [GTerm.IsFresh] at this
  · -- a construction: at `u`, of two terms whose elements are the union's
    set vs : List Sig.GTerm :=
      (List.range (Sig.funArity g)).map fun n => (dt[j]'hj).valuation ⟨n⟩ with hvs
    have hT : t = registry.theory.normTerm (.func g vs) := by
      rw [GStep.conclusion, hku] at hconcl
      simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton, evalT_KU, GFact.KU.injEq, GTermPattern.eval_func,
        List.map_map, Function.comp_def, GTermPattern.eval_metaVar] at hconcl
      rw [hconcl, hth]
    obtain rfl : g = u := req.carrier.roots g hnd vs (hT ▸ happ)
    have hvs2 : vs = [(dt[j]'hj).valuation ⟨0⟩, (dt[j]'hj).valuation ⟨1⟩] := by
      rw [hvs, req.binary]
      rfl
    rw [unionElements_of_isApp happ, hT, hvs2] at he
    -- the premise `KU` of a part was concluded, hence logged, earlier
    have hpart : ∀ n < 2, e ∈ AC.bag g
        (registry.theory.normTerm ((dt[j]'hj).valuation ⟨n⟩)) →
        ∃ k, ∃ hk : k < dt.length, k < j ∧ GAction.KU e ∈ (dt[k]'hk).label := by
      intro n hn hmem
      have hprem : GFact.KU (registry.theory.normTerm ((dt[j]'hj).valuation ⟨n⟩)) ∈ s0 := by
        refine htrans.premise_avail _ ?_
        rw [GStep.mem_premise, hku]
        refine ⟨.KU (.metaVar ⟨n⟩), ?_, by simp [hth]⟩
        simp only [AttackerRules.kuApplyRule, List.mem_map, List.mem_range]
        exact ⟨.metaVar ⟨n⟩, ⟨n, by rw [req.binary]; exact hn, rfl⟩, rfl⟩
      obtain ⟨k, hk, hkj, hconc', hrule', -⟩ := fact_origin hpre0 hprem
      have hlog := ku_logged_of_concluded hs hrule' hconc'
      by_cases hx : Spine.IsApp g (registry.theory.normTerm ((dt[j]'hj).valuation ⟨n⟩))
      · obtain ⟨k', hk', hlt, hlab'⟩ := ih k hkj hk _ hlog e
          (by rwa [unionElements_of_isApp hx])
        exact ⟨k', hk', by omega, hlab'⟩
      · rw [AC.bag_of_not_app g hx, List.mem_singleton] at hmem
        exact ⟨k, hk, hkj, hmem ▸ hlog⟩
    rcases (req.carrier.mem_bag _ _ e).mp he with he | he
    · exact hpart 0 (by omega) he
    · exact hpart 1 (by omega) he

/-- **The insertion pass establishes the criterion.** -/
theorem elementsFirst_unionInsert {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ElementsFirst u (unionInsert registry heads u req.isConstructor req.binary dt) := by
  refine elementsFirst_of_coerce req (unionInsert_traces req htr) fun j hj hc e he => ?_
  have hth : ∀ st ∈ dt, st.theory = registry.theory := by
    obtain ⟨_, hs⟩ := htr
    exact hs.step_theory
  exact KUBefore.iff_index.mp (coerceFirst_unionInsert req hth) j hj e ⟨hc, he⟩

/-- **A merge keeps the criterion.**  A step it drops derives a fact an earlier step concluded.
If the dropped step logged `KU e`, that fact is `KU e`, and the earlier step logged it too. -/
theorem elementsFirst_mergeEliminate (P : GFact Sig → Bool) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (h : ElementsFirst u dt) :
    ElementsFirst u (mergeEliminate P dt) := by
  obtain ⟨axioms, ps, thys, unions, hs⟩ := req.facts.split
  have hmem : ∀ st ∈ dt, st.lawfulRule ∈ registry.rules :=
    fun st hst => registry.rule_mem_of_mem htr hst
  rw [elementsFirst_iff] at h ⊢
  -- with the invariant that every `KU` the trace logs, its elimination logs
  suffices key : KUBefore (unionNeed u) (mergeEliminate P dt) ∧ ∀ a ∈ dt, ∀ e,
      GAction.KU e ∈ a.label → ∃ a' ∈ mergeEliminate P dt, GAction.KU e ∈ a'.label from key.1
  clear htr
  induction dt using List.reverseRecOn with
  | nil => exact ⟨KUBefore.nil, fun a ha => by cases ha⟩
  | append_singleton dt st ih =>
      obtain ⟨ih₁, ih₂⟩ :=
        ih h.of_append_left fun st' hst' => hmem st' (List.mem_append_left _ hst')
      rw [mergeEliminate_append_singleton]
      by_cases hr : mergeRedundant P dt st = true
      · -- dropped: what it logged, an earlier step logged
        simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        refine ⟨ih₁, fun a ha e hlab => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact ih₂ a ha e hlab
        · rw [List.mem_singleton] at ha
          subst ha
          obtain ⟨f, -, ⟨-, hall, -⟩, b, hb, hfb⟩ := of_mergeRedundant P hr
          have hc := ku_label_conclusion hs (hmem a (by simp)) hlab
          obtain rfl : GFact.KU e = f := hall _ hc
          exact ih₂ b hb e
            (ku_logged_of_concluded hs (hmem b (List.mem_append_left _ hb)) hfb)
      · -- kept: what it needs was logged before, hence is logged by the elimination
        have hr' : mergeRedundant P dt st = false := by simpa using hr
        simp only [hr', Bool.not_false, ↓reduceIte]
        refine ⟨ih₁.snoc fun e he => ?_, fun a ha e hlab => ?_⟩
        · obtain ⟨a, ha, hlab⟩ := h dt st [] rfl e he
          exact ih₂ a ha e hlab
        · rcases List.mem_append.mp ha with ha | ha
          · obtain ⟨a', ha', hlab'⟩ := ih₂ a ha e hlab
            exact ⟨a', List.mem_append_left _ ha', hlab'⟩
          · exact ⟨a, List.mem_append_right _ ha, hlab⟩

end Classification

/-! ## Fresh names on top of union elements -/

section Fresh

/-- **A rewriting keeps what steps need logged before them**, when each block logs every `KU` its
step logs, and is the step itself or has no step that needs anything. -/
theorem KUBefore.rewrite {need : GStep Sig → Sig.GTerm → Prop}
    {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig} {dt : GDetailedTrace Sig}
    (h : KUBefore need dt)
    (hblock : ∀ pre st, pre ++ [st] <+: dt →
      (∀ e, GAction.KU e ∈ st.label → ∃ b ∈ f pre st, GAction.KU e ∈ b.label) ∧
      (f pre st = [st] ∨ ∀ b ∈ f pre st, ∀ e, ¬ need b e)) :
    KUBefore need (dt.rewrite f) := by
  -- with the invariant that every `KU` the trace logs, its rewriting logs
  suffices key : KUBefore need (dt.rewrite f) ∧ ∀ a ∈ dt, ∀ e,
      GAction.KU e ∈ a.label → ∃ a' ∈ dt.rewrite f, GAction.KU e ∈ a'.label from key.1
  induction dt using List.reverseRecOn with
  | nil => exact ⟨by simpa using KUBefore.nil, fun a ha => by cases ha⟩
  | append_singleton dt st ih =>
      obtain ⟨ih₁, ih₂⟩ := ih h.of_append_left fun pre st' hp =>
        hblock pre st' (hp.trans (List.prefix_append _ _))
      obtain ⟨hlog, hshape⟩ := hblock dt st (List.prefix_refl _)
      rw [GDetailedTrace.rewrite_append_singleton]
      refine ⟨?_, fun a ha e hlab => ?_⟩
      · rcases hshape with heq | hnone
        · rw [heq]
          refine ih₁.snoc fun e he => ?_
          obtain ⟨a, ha, hlab⟩ := h dt st [] rfl e he
          exact ih₂ a ha e hlab
        · exact ih₁.append fun pre b post heq e he =>
            absurd he (hnone b (by rw [heq]; simp) e)
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨a', ha', hlab'⟩ := ih₂ a ha e hlab
          exact ⟨a', List.mem_append_left _ ha', hlab'⟩
        · rw [List.mem_singleton] at ha
          subst ha
          obtain ⟨b, hb, hlab'⟩ := hlog e hlab
          exact ⟨b, List.mem_append_right _ hb, hlab'⟩

variable {registry : GRuleRegistry Sig}

/-- A `coerce` logs the `KU` of the term it coerces… -/
theorem coerce_label_mem {st : GStep Sig} (hc : st.lawfulRule = AttackerRules.coerce Sig) :
    GAction.KU (coerceTerm st) ∈ st.label := by
  rw [GStep.label, hc]
  simp [AttackerRules.coerce, AttackerRules.x, evalT_actKU, coerceTerm]

/-- …and nothing else. -/
theorem eq_coerceTerm_of_label {st : GStep Sig} (hc : st.lawfulRule = AttackerRules.coerce Sig)
    {e : Sig.GTerm} (h : GAction.KU e ∈ st.label) : e = coerceTerm st := by
  rw [GStep.label, hc] at h
  simpa [AttackerRules.coerce, AttackerRules.x, evalT_actKU, coerceTerm] using h

/-- **The construction of a constructible normal form without fresh names logs its `KU`**: its
last step is `pub` or a construction rule, which concludes and logs it. -/
theorem constructKU_logs {t : Sig.GTerm} (hn : registry.theory.normTerm t = t)
    (hff : t.freshFree = true) (hc : t.Constructible) :
    ∃ b ∈ constructKU registry t, GAction.KU t ∈ b.label := by
  cases t with
  | fresh n => simp [GTerm.freshFree] at hff
  | const c =>
      refine ⟨pubStep registry c, by simp [constructKU], ?_⟩
      rw [GStep.label]
      simp [pubStep, AttackerRules.pub, AttackerRules.x, evalT_actKU,
        registry.theory.atomsFixed.2 c]
  | func f args =>
      have hf : Sig.isDestructor f = false := by
        have := hc.1
        rw [GTerm.constructorOnly_func, Bool.and_eq_true] at this
        simpa using this.1
      have hlen : args.length = Sig.funArity f := by
        have := hc.2
        rw [GTerm.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at this
        exact this.1
      refine ⟨kuStep registry f hf args, by rw [constructKU_func registry hf]; simp, ?_⟩
      have hcr : (kuStep registry f hf args).lawfulRule.rule = AttackerRules.kuApplyRule Sig f := rfl
      rw [GStep.label, hcr]
      simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton, evalT_actKU, GTermPattern.eval_func, GAction.KU.injEq]
      have : ((List.range (Sig.funArity f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
          (GTermPattern.eval · (argVal args)) = args := by
        rw [← hlen]
        exact argPats_eval args
      simp only [kuStep] at this ⊢
      rw [this, hn]

/-- A construction step is no union deconstruction. -/
theorem ConstructStep.rule_ne_kdUnion {st : GStep Sig} (hc : ConstructStep registry st)
    (u : Sig.FunSym) : st.lawfulRule.rule ≠ AttackerRules.kdUnionRule Sig u := by
  cases hc with
  | pub c =>
      intro h
      have := congrArg (·.conclusions) h
      simp [pubStep, AttackerRules.pub, AttackerRules.kdUnionRule] at this
  | ku f hf args => exact kuApplyRule_ne_kdUnion f u

/-- **Fresh names' elimination keeps one element out**: it puts in constructions only. -/
theorem oneElementOut_freshEliminate {u : Sig.FunSym} {dt : GDetailedTrace Sig}
    (h : OneElementOut u dt) : OneElementOut u (freshEliminate registry dt) :=
  StepLocal.freshEliminate h fun _ hc => concludesUnion_of_ne (hc.rule_ne_kdUnion u)

variable {heads : List (TransparentHead registry)} {u : Sig.FunSym}
  (req : UnionElements.Requirements registry heads u) (hr : FreshNames.Requirements registry)
include req hr

/-- **Fresh names' elimination keeps the elements of a union known before it**: it puts in only
constructions, which coerce nothing; it removes only steps that log nothing; and its construction
of a coerced term logs the `KU` the `coerce` logged.  So each `coerce` it keeps still comes after
steps that log the elements of the union it coerces, and only a `coerce` can log a union before
its elements (`elementsFirst_of_coerce`). -/
theorem elementsFirst_freshEliminate {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (h : ElementsFirst u dt) : ElementsFirst u (freshEliminate registry dt) := by
  have hco : KUBefore (coerceNeed u) dt := by
    rw [elementsFirst_iff] at h
    intro pre st post heq e he
    exact h pre st post heq e ⟨coerceTerm st, coerce_label_mem he.1, he.2⟩
  have hco' : KUBefore (coerceNeed u) (freshEliminate registry dt) := by
    refine KUBefore.rewrite hco fun pre st hp => ?_
    obtain ⟨_, hs⟩ := htr
    obtain ⟨s₁, s₂, hpre, htrans⟩ := hs.step_of_prefix hp
    by_cases hk : coercesFreshFree st = true
    · -- a coerced term without fresh names: its construction logs what the `coerce` logged
      simp only [freshBlock, hk, ↓reduceIte]
      simp only [coercesFreshFree, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hc, hff⟩ := hk
      have hKD : GFact.KD (coerceTerm st) ∈ s₁ := htrans.premise_avail _ (coerce_mem_premise hc)
      have hcon := hr.reachable hpre _ hKD (coerceTerm st) (by simp [GFact.terms])
      have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
        simp only [coerceTerm, htrans.theory_eq, registry.theory.normTerm_idempotent]
      refine ⟨fun e he => ?_, .inr fun b hb e hne =>
        (constructStep_of_mem registry _ b hb).rule_ne_coerce hne.1⟩
      rw [eq_coerceTerm_of_label hc he]
      exact constructKU_logs hnorm hff hcon
    · simp only [Bool.not_eq_true] at hk
      by_cases ht : touchesFreshFreeKD st = true
      · -- a removed step logs nothing
        simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte]
        have hact := dropped_silent hr htrans.rule_mem hk ht
        refine ⟨fun e he => ?_, .inr fun b hb => by cases hb⟩
        rw [GStep.label, hact] at he
        simp at he
      · simp only [Bool.not_eq_true] at ht
        simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun e he => ⟨st, List.mem_singleton_self _, he⟩, by simp⟩
  refine elementsFirst_of_coerce req (freshEliminate_traces hr htr) fun j hj hc e he => ?_
  exact KUBefore.iff_index.mp hco' j hj e ⟨hc, he⟩

end Fresh

/-! ## The package -/

section Package

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry)) (u : Sig.FunSym)
  (req : UnionElements.Requirements registry heads u)

/-- **The criteria below union elements**: pairing for the transparent heads `heads`, the merges,
and one element out (`oneElementOutStep`). -/
abbrev UnionElements.belowOne : RedundancyCriteria registry :=
  (UnionElements.below registry heads).extend (oneElementOutStep registry heads u req)

/-- **Union elements as a redundancy criterion**, on top of pairing, the merges and one element
out: Tamarin's condition on the `KU` of a union (`insertAction`), with its redundancy elimination.
Its elimination keeps pairing (a derivation coerces no transparent application) and one element
out (a derivation takes the elements of a union out one at a time), and re-establishes the merges,
which it runs last.  It has no forbidden pattern.  (The evidence for eager splitting is the
checker's, `Builtin.unionEvidence`.) -/
@[expose] def unionElementsStep :
    RedundancyStep registry (UnionElements.belowOne registry heads u req).NonRedundant where
  criterion := ElementsFirst u
  eliminate := unionEliminate registry heads u req.isConstructor req.binary
  valid _ hv _ :=
    mergeEliminate_valid _ (fun _ => GFact.isPersistent_of_isKD)
      (mergeEliminate_valid _ (fun _ => GFact.isPersistent_of_isKU) (unionInsert_valid req hv))
  establishes _ hv _ :=
    have hv₁ := unionInsert_valid req hv
    elementsFirst_mergeEliminate req _
      (mergeEliminate_valid _ (fun _ => GFact.isPersistent_of_isKU) hv₁).1
      (elementsFirst_mergeEliminate req _ hv₁.1 (elementsFirst_unionInsert req hv.1))
  preserves _ hv hn :=
    have hs := (mergeEliminate_sublist _ _).trans (mergeEliminate_sublist _ _)
    oneElementOut_iff.mpr
      ⟨StepLocal.sublist
          (pairingCriterion_unionInsert req hv.1 (oneElementOut_iff.mp hn).1) hs,
        (mergeEliminate_mergedBy GFact.isKU _).sublist (mergeEliminate_sublist _ _),
        mergeEliminate_mergedBy GFact.isKD _,
        StepLocal.sublist
          (oneElementOut_unionInsert req hv.1 (oneElementOut_iff.mp hn).2.2.2) hs⟩
  labels _ hv _ :=
    (kuFreeLabels_mergeEliminate _ _).trans
      ((kuFreeLabels_mergeEliminate _ _).trans (kuFreeLabels_unionInsert req hv.1))

variable {registry heads u req} in
/-- The traces union elements keep on top of pairing, the merges and one element out, as
conjunctions. -/
theorem unionElements_iff {dt : GDetailedTrace Sig} :
    ((UnionElements.belowOne registry heads u req).extend
        (unionElementsStep registry heads u req)).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        OneElementOut u dt ∧ ElementsFirst u dt :=
  ⟨fun h => ⟨(oneElementOut_iff.mp h.1).1, (oneElementOut_iff.mp h.1).2.1,
      (oneElementOut_iff.mp h.1).2.2.1, (oneElementOut_iff.mp h.1).2.2.2, h.2⟩,
    fun h => ⟨oneElementOut_iff.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩⟩

/-- **Fresh names on top of union elements** (Tamarin's forbidden-`KD` condition, which Tamarin
applies under every builtin): fresh names' elimination, then the merges again, which drop what the
constructions it puts in derive a second time, with the forbidden pattern `kdFresh`.  Fresh names'
elimination keeps pairing (it puts in no `coerce`), one element out (it puts in constructions
only) and the elements of a union known before it (`elementsFirst_freshEliminate`), and the merges
keep all of them and fresh names. -/
@[expose] def unionFreshStep (hr : FreshNames.Requirements registry) :
    RedundancyStep registry
      ((UnionElements.belowOne registry heads u req).extend
        (unionElementsStep registry heads u req)).NonRedundant
    where
  criterion := freshNamesCriterion
  eliminate dt := mergeEliminate GFact.isKD (mergeEliminate GFact.isKU (freshEliminate registry dt))
  valid _ hv _ :=
    mergeEliminate_valid _ (fun _ => GFact.isPersistent_of_isKD)
      (mergeEliminate_valid _ (fun _ => GFact.isPersistent_of_isKU) (freshEliminate_valid hr hv))
  establishes dt _ _ :=
    StepLocal.sublist (freshEliminate_criterion dt)
      ((mergeEliminate_sublist _ _).trans (mergeEliminate_sublist _ _))
  preserves dt hv hn := by
    have hv₁ := freshEliminate_valid hr hv
    have hv₂ := mergeEliminate_valid GFact.isKU (fun _ => GFact.isPersistent_of_isKU) hv₁
    have hs : List.Sublist
        (mergeEliminate GFact.isKD (mergeEliminate GFact.isKU (freshEliminate registry dt)))
        (freshEliminate registry dt) :=
      (mergeEliminate_sublist _ _).trans (mergeEliminate_sublist _ _)
    obtain ⟨hp, -, -, ho, he⟩ := unionElements_iff.mp hn
    refine unionElements_iff.mpr ⟨?_, ?_, mergeEliminate_mergedBy GFact.isKD _, ?_, ?_⟩
    · exact StepLocal.sublist (pairingCriterion_freshEliminate heads hp) hs
    · exact (mergeEliminate_mergedBy GFact.isKU _).sublist (mergeEliminate_sublist _ _)
    · exact StepLocal.sublist (oneElementOut_freshEliminate ho) hs
    · exact elementsFirst_mergeEliminate req _ hv₂.1
        (elementsFirst_mergeEliminate req _ hv₁.1 (elementsFirst_freshEliminate req hr hv.1 he))
  labels _ hv _ :=
    (kuFreeLabels_mergeEliminate _ _).trans
      ((kuFreeLabels_mergeEliminate _ _).trans (kuFreeLabels_freshEliminate hr hv.1))
  patterns := [kdFresh hr.laws]

/-- **The built-in redundancy criteria of a model over a union**: pairing for the transparent
heads `heads`, the merges of `KU` facts and of `KD` facts (`UnionElements.below`), one element out
and union elements for the union symbol `u`, then fresh names when the registry passes their
requirements (`fresh`), whose check reads the union element by element
(`FreshNames.Requirements.union`).  The frontend declares them for a model over multiset union. -/
@[expose] def Builtin.unionCriteria (fresh : Option (FreshNames.Requirements registry) := none) :
    RedundancyCriteria registry :=
  match fresh with
  | none =>
      (UnionElements.belowOne registry heads u req).extend (unionElementsStep registry heads u req)
  | some hr =>
      ((UnionElements.belowOne registry heads u req).extend
        (unionElementsStep registry heads u req)).extend (unionFreshStep registry heads u req hr)

variable {registry heads u req}

/-- …with fresh names: also no step concludes `KD` of a term without a fresh name. -/
theorem Builtin.nonRedundant_iff_unionFresh {hr : FreshNames.Requirements registry}
    {dt : GDetailedTrace Sig} :
    (Builtin.unionCriteria registry heads u req (some hr)).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        OneElementOut u dt ∧ ElementsFirst u dt ∧ freshNamesCriterion dt :=
  ⟨fun h => ⟨(unionElements_iff.mp h.1).1, (unionElements_iff.mp h.1).2.1,
      (unionElements_iff.mp h.1).2.2.1, (unionElements_iff.mp h.1).2.2.2.1,
      (unionElements_iff.mp h.1).2.2.2.2, h.2⟩,
    fun h => ⟨unionElements_iff.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
      h.2.2.2.2.2⟩⟩

/-- The criteria of a model over a union include pairing and the merges, and union elements. -/
theorem Builtin.unionCriteria_base {fresh : Option (FreshNames.Requirements registry)}
    {dt : GDetailedTrace Sig} (h : (Builtin.unionCriteria registry heads u req fresh).NonRedundant dt) :
    (UnionElements.below registry heads).NonRedundant dt ∧ ElementsFirst u dt := by
  cases fresh with
  | none => exact ⟨h.1.1, h.2⟩
  | some _ => exact ⟨h.1.1.1, h.1.2⟩

/-- The criteria of a model over a union include one element out. -/
theorem Builtin.unionCriteria_oneOut {fresh : Option (FreshNames.Requirements registry)}
    {dt : GDetailedTrace Sig}
    (h : (Builtin.unionCriteria registry heads u req fresh).NonRedundant dt) :
    OneElementOut u dt := by
  cases fresh with
  | none => exact (unionElements_iff.mp h).2.2.2.1
  | some _ => exact (unionElements_iff.mp h.1).2.2.2.1

variable (registry heads u req)

/-- **The checker's evidence for the criteria of a model over a union**, with `MergeFacts`: eager
splitting of every transparent head and of the union into its elements
(`Reduction.kuImplicit`), the chain step that takes one element out of the union
(`Reduction.chainStep`), and the merges (`Reduction.kuUnique`, `Reduction.kdUnique`), and whether
the criteria include fresh names.  Its certificate is `Builtin.unionEvidence_sound`. -/
@[expose, instance_reducible]
def Builtin.unionEvidence (_hm : MergeFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none) :
    Refutation.Checker.ReductionEvidence (Builtin.unionCriteria registry heads u req fresh) where
  transparent := heads.map fun h => (h.f, h.arity)
  kuUnique := true
  kdUnique := true
  freshNames := fresh.isSome
  unions := [u]

/-- **The certificate of `Builtin.unionEvidence`**: on the traces the criteria keep, eager
splitting of a transparent head is sound (`transparentSplit`), the merges hold
(`kuLogged_unique`, `kdConcluded_unique`), the elements of a union are logged before it, and the
union deconstruction concludes an element: those are the criteria (`ElementsFirst`,
`OneElementOut`), with the carrier's law for the union. -/
theorem Builtin.unionEvidence_sound (hm : MergeFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none) :
    @Refutation.Checker.ReductionEvidenceSound Sig registry
      (Builtin.unionCriteria registry heads u req fresh)
      (Builtin.unionEvidence registry heads u req hm fresh) := by
  refine @Refutation.Checker.ReductionEvidenceSound.mk Sig registry _
    (Builtin.unionEvidence registry heads u req hm fresh) (fun p hp => ?_)
    (fun _ _ hv hn _ _ hi hj _ hli hlj =>
      kuLogged_unique hm.ku hv.1 (Builtin.unionCriteria_base hn).1.1.2 hi hj hli hlj)
    (fun _ _ hv hn _ _ hi hj _ hci hcj =>
      kdConcluded_unique hm.kd hv.1 (Builtin.unionCriteria_base hn).1.2 hi hj hci hcj)
    (fun hk => absurd hk Bool.false_ne_true) (fun v hv => ?_) (fun _ hg => nomatch hg)
    (fun _ hg => nomatch hg)
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
    exact (transparentSplit registry heads req.facts hh).weaken fun _ h =>
      ⟨trivial, (Builtin.unionCriteria_base h).1.1.1.2⟩
  · obtain rfl : v = u := List.mem_singleton.mp hv
    refine ⟨req.carrier, fun _ _ hn => (Builtin.unionCriteria_base hn).2,
      fun _ _ hn st hst hrule => ?_⟩
    have h1 : concludesUnion v st = false := Builtin.unionCriteria_oneOut hn st hst
    simp only [concludesUnion, hrule, decide_true, Bool.true_and] at h1
    exact fun happ => absurd (Refutation.Checker.isUnion_iff.mpr happ)
      (by simpa [coerceTerm] using h1)

end Package

end Tamalean.Core
