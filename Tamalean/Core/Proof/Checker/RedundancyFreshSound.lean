module

public import Tamalean.Engine.Proof.Checker.RedundancyFresh
public import Tamalean.Core.Proof.Checker.RedundancyPairingSound
public import Tamalean.Core.Normalized.Constructible

/-!
# Fresh names: the proofs

The fresh-names criterion (`freshNamesCriterion`), what it needs of a registry
(`FreshNames.Requirements`), its redundancy elimination (`freshEliminate`) and the proofs that it
keeps traces valid, establishes the criterion and keeps the labels without `KU` actions and
pairing's criterion, the forbidden pattern `kdFresh`, and the package (`freshNamesStep`).  The code
they are about is in `RedundancyFresh.lean`.
-/

public section

namespace Tamalean.Core

open Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature} {TSig : GTermSignature}

/-! ## Fresh names in terms -/

/-- A public constant has no fresh name. -/
theorem GTerm.freshFree_of_isConst {t : GTerm TSig} (h : t.IsConst) : t.freshFree = true := by
  cases t with
  | const => rfl
  | fresh => exact absurd h id
  | func => exact absurd h id

/-- An instance of a pattern without fresh names at values without fresh names has none. -/
theorem GTermPattern.freshFree_eval {tv : TermValuation TSig} :
    ∀ p : GTermPattern TSig, p.freshFree = true →
      (∀ m ∈ p.metas, (tv m).freshFree = true) → (p.eval tv).freshFree = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact h m (by simp)
  | fresh _ | const _ => intro hc _; exact hc
  | func f args ih =>
      intro hf hm
      rw [GTermPattern.freshFree_func, List.all_eq_true] at hf
      rw [GTermPattern.eval_func, GTerm.freshFree_func, List.all_eq_true]
      intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact ih q hq (hf q hq) fun m hmq =>
        hm m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hmq⟩)

/-! ## The criterion -/

/-- **Every `KD` the step concludes has a fresh name**: Tamarin's forbidden-`KD` condition for
one step. -/
@[expose] def KDHasFreshName (st : GStep Sig) : Prop :=
  ∀ t, GFact.KD t ∈ st.conclusion → t.freshFree = false

/-- **The fresh-names criterion**: no step concludes `KD` of a term without a fresh name. -/
@[expose] def freshNamesCriterion : GDetailedTrace Sig → Prop :=
  StepLocal KDHasFreshName

/-- The criterion reads only the steps' conclusions, so a pass that keeps conclusions keeps
it. -/
theorem freshNamesCriterion_conclusionOnly : ConclusionOnly (freshNamesCriterion (Sig := Sig)) := by
  intro dt dt' hmap h st' hst' t ht
  have hm : (st'.conclusion, st'.label) ∈ dt.map (fun st => (st.conclusion, st.label)) := by
    rw [hmap]
    exact List.mem_map_of_mem hst'
  obtain ⟨st, hst, heq⟩ := List.mem_map.mp hm
  have hc : st.conclusion = st'.conclusion := congrArg Prod.fst heq
  exact h st hst t (hc ▸ ht)

/-! ## What the package needs of the registry -/

namespace FreshNames

/-- The term of a `KD` fact pattern. -/
@[expose] def kdArg? : GFactPattern Sig → Option Sig.GTermPattern
  | .KD p => some p
  | _ => none

/-- The rule neither reads nor concludes `KD`. -/
@[expose] def noKD (r : GProtocolRule Sig) : Bool :=
  (r.premises.filterMap kdArg?).isEmpty && r.conclusions.all fun C => (kdArg? C).isNone

/-- **The closure, for one rule**: it logs nothing, concludes at most one fact, and that fact is
`KD c` for a `c` without fresh names, each of whose metavariables each `KD` premise keeps below
symbols of the gate `argwise` only (`GTermPattern.argwiseMetas`).  An instance with a `KD`
premise without fresh names then concludes a `KD` without fresh names: the premise's normal form
keeps the value of each such metavariable as a subterm. -/
@[expose] def kdClosed (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Bool :=
  r.actions.isEmpty && decide (r.conclusions.length ≤ 1) &&
    r.conclusions.all fun C => match kdArg? C with
      | some c => c.freshFree && (r.premises.filterMap kdArg?).all fun p =>
          c.metas.all (p.argwiseMetas argwise).contains
      | none => false

/-- **What fresh names need of one rule**, at the carrier's gate `argwise`: it is `coerce` (which
the elimination replaces), or it does not touch `KD`, or it is closed (`kdClosed`). -/
@[expose] def ruleOkB (argwise : Sig.FunSym → Bool) (r : GLawfulProtocolRule Sig) : Bool :=
  decide (r = AttackerRules.coerce Sig) || noKD r.rule || kdClosed argwise r.rule

/-- **What building `KU t` from public names needs of a registry's rules**, decided once per
model: variable origination, every metavariable of a conclusion from a premise position the
premise keeps (`GRuleRegistry.argwiseGroundedB`, at the carrier's gate `GTheory.argwiseAt`, and
through the carrier's union `union` if it has one), `pub`, and the construction rule of every
constructor.  With the carrier's construction laws, every term of a reachable state is then one
the construction rules build (`Construction.reachable`). -/
@[expose] def constructOkB (registry : GRuleRegistry Sig) (union : Option Sig.FunSym := none) : Bool :=
  decide registry.Grounded && registry.argwiseGroundedB union &&
    decide (AttackerRules.pub Sig ∈ registry.rules) &&
    Sig.funSymbols.all (fun f => match h : Sig.isDestructor f with
      | false => decide (AttackerRules.kuApply Sig f h ∈ registry.rules)
      | true => true)

/-- **What fresh names need of a registry's rules**, decided once per model: what building `KU t`
from public names needs (`constructOkB`), and every rule `ruleOkB`, at the carrier's gate and
through its union `union` if it has one. -/
@[expose] def okB (registry : GRuleRegistry Sig) (union : Option Sig.FunSym := none) : Bool :=
  constructOkB registry union && registry.rules.all (ruleOkB (registry.theory.keptAt union))

/-- **A registry's evidence that the attacker can build every term of a reachable state without a
fresh name from public names**: the check of its rules (`constructOkB`), decided by the kernel, the
construction laws of its carrier (`GTheory.ConstructionLaws`), and, for a carrier with a union
that the check reads element by element (`union`), the union's law (`GTheory.UnionGate`).  Fresh
names take it with the check of the rules that read `KD` (`Requirements`); under a theory with
normal deduction, whose deconstructions conclude no subterm of their `KD` premise, deconstruction
before construction takes it instead (`DeductionOrder.FreshRequirements`). -/
structure Construction (registry : GRuleRegistry Sig) : Type where
  union : Option Sig.FunSym
  ok : constructOkB registry union = true
  laws : registry.theory.ConstructionLaws
  gate : ∀ u ∈ union, registry.theory.UnionGate u

/-- The evidence for a carrier without a union. -/
abbrev Construction.ofCheck {registry : GRuleRegistry Sig} (ok : constructOkB registry = true)
    (laws : registry.theory.ConstructionLaws) : Construction registry :=
  ⟨none, ok, laws, fun _ h => by simp at h⟩

namespace Construction

variable {registry : GRuleRegistry Sig} (hc : Construction registry)
include hc

private theorem parts : registry.Grounded ∧ registry.argwiseGroundedB hc.union = true ∧
    AttackerRules.pub Sig ∈ registry.rules ∧
    ∀ f ∈ Sig.funSymbols, (match h : Sig.isDestructor f with
      | false => decide (AttackerRules.kuApply Sig f h ∈ registry.rules)
      | true => true) = true := by
  have h := hc.ok
  simp only [constructOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hg, ho⟩, hp⟩, hk⟩ := h
  exact ⟨hg, ho, hp, hk⟩

theorem grounded : registry.Grounded := hc.parts.1

theorem argwiseGrounded : registry.argwiseGroundedB hc.union = true := hc.parts.2.1

theorem pub_mem : AttackerRules.pub Sig ∈ registry.rules := hc.parts.2.2.1

theorem kuApply_mem (f : Sig.FunSym) (hf : Sig.isDestructor f = false) :
    AttackerRules.kuApply Sig f hf ∈ registry.rules := by
  have h := hc.parts.2.2.2 f (Sig.funSymbols_complete f)
  split at h
  · exact of_decide_eq_true h
  · rename_i h'
    rw [hf] at h'
    cases h'

/-- **Every term of a reachable state is one the construction rules build**: destructor-free and
well-formed (`reachable_constructible`). -/
theorem reachable {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) : ∀ F ∈ s, ∀ t ∈ F.terms, t.Constructible :=
  reachable_constructible hc.laws hc.grounded.constructorOnly hc.gate hc.argwiseGrounded hpre

end Construction

/-- **A registry's evidence that it passes the package's requirements**: the check of its rules
(`okB`), decided by the kernel, the construction laws of its carrier (`GTheory.ConstructionLaws`),
which a structural normalizer has (`GTheory.ConstructionLaws.of_structural`), and so have a ground
layer over one (`RTheory.withGround_constructionLaws`) and a carrier over multiset union
(`GTheory.ConstructionLaws.of_union`), and, for a carrier with a union that the check reads
element by element (`union`), the union's law (`GTheory.UnionGate`).  A structure in `Type`
holding the proofs, so that the built-in criteria can take it as an option
(`Builtin.criteria`). -/
structure Requirements (registry : GRuleRegistry Sig) : Type where
  union : Option Sig.FunSym
  ok : okB registry union = true
  laws : registry.theory.ConstructionLaws
  gate : ∀ u ∈ union, registry.theory.UnionGate u

/-- The requirements of a carrier without a union. -/
abbrev Requirements.ofCheck {registry : GRuleRegistry Sig} (ok : okB registry = true)
    (laws : registry.theory.ConstructionLaws) : Requirements registry :=
  ⟨none, ok, laws, fun _ h => by simp at h⟩

/-- The requirements of a carrier whose check reads its union `u` element by element. -/
abbrev Requirements.ofUnion {registry : GRuleRegistry Sig} (u : Sig.FunSym)
    (ok : okB registry (some u) = true) (laws : registry.theory.ConstructionLaws)
    (gate : registry.theory.UnionGate u) : Requirements registry :=
  ⟨some u, ok, laws, fun _ h => by rw [Option.mem_def, Option.some.injEq] at h; exact h ▸ gate⟩

namespace Requirements

variable {registry : GRuleRegistry Sig} (hr : Requirements registry)

/-- What building `KU t` from public names needs, which fresh names' requirements include. -/
def construction : Construction registry :=
  ⟨hr.union, by have h := hr.ok; simp only [okB, Bool.and_eq_true] at h; exact h.1, hr.laws,
    hr.gate⟩

include hr

theorem grounded : registry.Grounded := hr.construction.grounded

theorem argwiseGrounded : registry.argwiseGroundedB hr.union = true :=
  hr.construction.argwiseGrounded

theorem pub_mem : AttackerRules.pub Sig ∈ registry.rules := hr.construction.pub_mem

theorem kuApply_mem (f : Sig.FunSym) (hf : Sig.isDestructor f = false) :
    AttackerRules.kuApply Sig f hf ∈ registry.rules :=
  hr.construction.kuApply_mem f hf

theorem ruleOk {r : GLawfulProtocolRule Sig} (hmem : r ∈ registry.rules) :
    ruleOkB (registry.theory.keptAt hr.union) r = true := by
  have h := hr.ok
  simp only [okB, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 r hmem

/-- **Every term of a reachable state is one the construction rules build**: destructor-free and
well-formed (`reachable_constructible`). -/
theorem reachable {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) : ∀ F ∈ s, ∀ t ∈ F.terms, t.Constructible :=
  hr.construction.reachable hpre

end Requirements

/-- `kdArg?` names the `KD` patterns. -/
theorem kdArg?_eq_some {P : GFactPattern Sig} {p : Sig.GTermPattern} :
    kdArg? P = some p ↔ P = .KD p := by
  cases P <;> simp [kdArg?]

/-- The `KD` facts of terms without fresh names. -/
@[expose] def kdFreshFree : GFact Sig → Bool
  | .KD t => t.freshFree
  | _ => false

theorem kdFreshFree_isPersistent {f : GFact Sig} (h : kdFreshFree f = true) :
    f.isPersistent = true := by
  cases f <;> simp_all [kdFreshFree]

/-- An instance of a fact pattern that is `KD` of a term without fresh names comes from a `KD`
pattern. -/
theorem kdFreshFree_evalT {T : GTheory Sig} {P : GFactPattern Sig} {v : Sig.TermValuation}
    (h : kdFreshFree (P.evalT T v) = true) :
    ∃ p, P = .KD p ∧ (T.normTerm (p.eval v)).freshFree = true := by
  cases P with
  | KD p => exact ⟨p, rfl, by simpa [kdFreshFree] using h⟩
  | In p => simp [kdFreshFree] at h
  | Out p => simp [kdFreshFree] at h
  | Fr p => simp [kdFreshFree] at h
  | KU p => simp [kdFreshFree] at h
  | ProtoFact s ps => simp [kdFreshFree] at h

theorem noKD_spec {r : GProtocolRule Sig} (h : noKD r = true) :
    (∀ P ∈ r.premises, kdArg? P = none) ∧ ∀ C ∈ r.conclusions, kdArg? C = none := by
  simp only [noKD, Bool.and_eq_true, List.isEmpty_iff, List.filterMap_eq_nil_iff,
    List.all_eq_true, Option.isNone_iff_eq_none] at h
  exact h

theorem kdClosed_spec {argwise : Sig.FunSym → Bool} {r : GProtocolRule Sig}
    (h : kdClosed argwise r = true) :
    r.actions = [] ∧ r.conclusions.length ≤ 1 ∧ ∀ C ∈ r.conclusions, ∃ c, C = .KD c ∧
      c.freshFree = true ∧ ∀ P ∈ r.premises, ∀ p, P = .KD p → ∀ m ∈ c.metas,
        m ∈ p.argwiseMetas argwise := by
  simp only [kdClosed, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hact, hlen⟩, hconc⟩ := h
  refine ⟨hact, hlen, fun C hC => ?_⟩
  have hc := hconc C hC
  cases hk : kdArg? C with
  | none => rw [hk] at hc; simp at hc
  | some c =>
      rw [hk] at hc
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filterMap,
        List.contains_iff_mem] at hc
      refine ⟨c, kdArg?_eq_some.mp hk, hc.1, fun P hP p hPp m hm => ?_⟩
      exact hc.2 p ⟨P, hP, by rw [hPp]; rfl⟩ m hm

end FreshNames

open FreshNames

/-! ## The construction of `KU t` from public names -/

section Construct

variable (registry : GRuleRegistry Sig)

/-- `pub c`, as a step. -/
@[expose] def pubStep (c : String) : GStep Sig :=
  ⟨AttackerRules.pub Sig, fun _ => .const c, registry.theory⟩

/-- `ku_f(args)` for a constructor `f`, as a step. -/
@[expose] def kuStep (f : Sig.FunSym) (hf : Sig.isDestructor f = false) (args : List Sig.GTerm) :
    GStep Sig :=
  ⟨AttackerRules.kuApply Sig f hf, argVal args, registry.theory⟩

mutual
/-- **The construction of `KU t` from public names**: `pub` for a constant, and for an
application of a constructor the construction of its arguments, then `ku_f`.  The last step
logs `KU t`.  (A fresh name, or a destructor application, gets no construction: the
elimination never asks for one, since the terms it constructs have no fresh name and are
destructor-free.) -/
@[expose] def constructKU : Sig.GTerm → GDetailedTrace Sig
  | .func f args =>
      match h : Sig.isDestructor f with
      | false => constructArgs args ++ [kuStep registry f h args]
      | true => []
  | .const c => [pubStep registry c]
  | .fresh _ => []
/-- The constructions of the terms `as`, one after the other. -/
@[expose] def constructArgs : List Sig.GTerm → GDetailedTrace Sig
  | [] => []
  | a :: as => constructKU a ++ constructArgs as
end

theorem constructKU_func {f : Sig.FunSym} (hf : Sig.isDestructor f = false)
    (args : List Sig.GTerm) :
    constructKU registry (.func f args) =
      constructArgs registry args ++ [kuStep registry f hf args] := by
  rw [constructKU]
  split
  · rfl
  · rename_i h
    rw [hf] at h
    cases h

/-- The kinds of steps a construction emits: `pub` and the construction rules. -/
inductive ConstructStep : GStep Sig → Prop
  | pub (c : String) : ConstructStep (pubStep registry c)
  | ku (f : Sig.FunSym) (hf : Sig.isDestructor f = false) (args : List Sig.GTerm) :
      ConstructStep (kuStep registry f hf args)

/-- **Every step of a construction is `pub` or a construction rule.** -/
theorem constructStep_of_mem :
    ∀ (t : Sig.GTerm), ∀ st ∈ constructKU registry t, ConstructStep registry st := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro st hst; simp [constructKU] at hst
  | const c =>
      intro st hst
      simp only [constructKU, List.mem_singleton] at hst
      subst hst
      exact .pub c
  | func f args ih =>
      intro st hst
      have key : ∀ as : List Sig.GTerm, (∀ a ∈ as, a ∈ args) →
          ∀ st ∈ constructArgs registry as, ConstructStep registry st := by
        intro as
        induction as with
        | nil => intro _ st hst; simp [constructArgs] at hst
        | cons a as iha =>
            intro hsub st hst
            simp only [constructArgs, List.mem_append] at hst
            rcases hst with hst | hst
            · exact ih a (hsub a (List.mem_cons_self ..)) st hst
            · exact iha (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) st hst
      unfold constructKU at hst
      split at hst
      · rename_i hf
        rcases List.mem_append.mp hst with hst | hst
        · exact key args (fun _ h => h) st hst
        · simp only [List.mem_singleton] at hst
          subst hst
          exact .ku f hf args
      · simp at hst

/-- **The steps of a construction, more precisely**: `pub` of a constant, or the construction
rule `ku_f` at the arguments of an application `f(args)` of the term. -/
theorem constructKU_steps :
    ∀ (t : Sig.GTerm), ∀ st ∈ constructKU registry t,
      (∃ c, st = pubStep registry c) ∨
        ∃ f hf args, st = kuStep registry f hf args ∧ (GTerm.func f args).IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro st hst; simp [constructKU] at hst
  | const c =>
      intro st hst
      simp only [constructKU, List.mem_singleton] at hst
      exact .inl ⟨c, hst⟩
  | func f args ih =>
      intro st hst
      have key : ∀ as : List Sig.GTerm, (∀ a ∈ as, a ∈ args) →
          ∀ st ∈ constructArgs registry as, (∃ c, st = pubStep registry c) ∨
            ∃ g hg bs, st = kuStep registry g hg bs ∧
              (GTerm.func g bs).IsSubterm (.func f args) := by
        intro as
        induction as with
        | nil => intro _ st hst; simp [constructArgs] at hst
        | cons a as iha =>
            intro hsub st hst
            simp only [constructArgs, List.mem_append] at hst
            rcases hst with hst | hst
            · have ha := hsub a (List.mem_cons_self ..)
              rcases ih a ha st hst with h | ⟨g, hg, bs, heq, hs⟩
              · exact .inl h
              · exact .inr ⟨g, hg, bs, heq, .func ha hs⟩
            · exact iha (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) st hst
      unfold constructKU at hst
      split at hst
      · rename_i hf
        rcases List.mem_append.mp hst with hst | hst
        · exact key args (fun _ h => h) st hst
        · simp only [List.mem_singleton] at hst
          exact .inr ⟨f, hf, args, hst, .refl _⟩
      · simp at hst

namespace ConstructStep

variable {registry}

theorem rule_ne_coerce {st : GStep Sig} (hc : ConstructStep registry st) :
    st.lawfulRule ≠ AttackerRules.coerce Sig := by
  cases hc with
  | pub c =>
      intro h
      have := congrArg (·.rule.name) h
      simp [pubStep, AttackerRules.pub, AttackerRules.coerce] at this
  | ku f hf args =>
      intro h
      have := congrArg (·.rule.conclusions) h
      simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule, AttackerRules.coerce,
        List.cons.injEq, and_true] at this
      cases this

theorem label_isKU {st : GStep Sig} (hc : ConstructStep registry st) :
    ∀ a ∈ st.label, a.isKU = true := by
  cases hc with
  | pub c =>
      intro a ha
      rw [GStep.label] at ha
      simp only [pubStep, AttackerRules.pub, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton] at ha
      subst ha
      simp [evalT_actKU, GAction.isKU]
  | ku f hf args =>
      intro a ha
      rw [GStep.label] at ha
      simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule, List.map_cons,
        List.map_nil, Multiset.mem_coe, List.mem_singleton] at ha
      subst ha
      simp [evalT_actKU, GAction.isKU]

theorem noLinearPremise {st : GStep Sig} (hc : ConstructStep registry st) :
    filterLinear st.premise = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro f hf
  cases hc with
  | pub c =>
      rw [GStep.premise] at hf
      simp [pubStep, AttackerRules.pub] at hf
  | ku g hg args =>
      rw [GStep.premise] at hf
      simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule, Multiset.mem_coe,
        List.map_map, List.mem_map] at hf
      obtain ⟨_, _, rfl⟩ := hf
      simp [Function.comp_def, evalT_KU]

/-- A construction step concludes only `KU` facts. -/
theorem conclusion_KU {st : GStep Sig} (hc : ConstructStep registry st) :
    ∀ f ∈ st.conclusion, ∃ t, f = GFact.KU t := by
  intro f hf
  cases hc with
  | pub c =>
      rw [GStep.conclusion] at hf
      simp only [pubStep, AttackerRules.pub, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton] at hf
      subst hf
      simp [evalT_KU]
  | ku g hg args =>
      rw [GStep.conclusion] at hf
      simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule, List.map_cons,
        List.map_nil, Multiset.mem_coe, List.mem_singleton] at hf
      subst hf
      simp [evalT_KU]

theorem kdHasFreshName {st : GStep Sig} (hc : ConstructStep registry st) :
    KDHasFreshName st := by
  intro t ht
  obtain ⟨u, hu⟩ := hc.conclusion_KU _ ht
  cases hu

end ConstructStep

/-- A construction logs only `KU` actions: it adds nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_constructKU (t : Sig.GTerm) :
    (constructKU registry t).kuFreeLabels = [] := by
  have key : ∀ dt : GDetailedTrace Sig, (∀ st ∈ dt, ∀ a ∈ st.label, a.isKU = true) →
      dt.kuFreeLabels = [] := by
    intro dt h
    induction dt with
    | nil => rfl
    | cons st dt ih =>
        rw [show st :: dt = [st] ++ dt from rfl, GDetailedTrace.kuFreeLabels_append,
          GDetailedTrace.kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
          ih fun st' hst' => h st' (List.mem_cons_of_mem _ hst'), List.nil_append]
  exact key _ fun st hst => (constructStep_of_mem registry t st hst).label_isKU

/-- **The construction runs** from any state, for a normal form without fresh names that is
destructor-free and well-formed, in a registry with `pub` and the construction rule of every
constructor, and ends with `KU t`.  Its arguments are normal forms too
(`GTheory.subtermNormal`), so the construction of each of them concludes what the construction
rule of the application reads, and that rule concludes the normal form of the application, which
is `t`. -/
theorem constructKU_runs (hpub : AttackerRules.pub Sig ∈ registry.rules)
    (hku : ∀ f (hf : Sig.isDestructor f = false), AttackerRules.kuApply Sig f hf ∈ registry.rules) :
    ∀ (t : Sig.GTerm), registry.theory.normTerm t = t → t.freshFree = true →
      t.constructorOnly = true → t.wellFormed = true →
      ∀ s : GState Sig, ∃ s', GSteps registry s (constructKU registry t) s' ∧ s.Le s' ∧
        GFact.KU t ∈ s'.persistent := by
  have hconst : ∀ c, registry.theory.normTerm (.const c) = .const c := registry.theory.atomsFixed.2
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _ hf; simp [GTerm.freshFree] at hf
  | const c =>
      intro _ _ _ _ s
      have hside : (pubStep registry c).sideConditionsHold := by
        intro cond hcond
        simp only [pubStep, AttackerRules.pub, List.mem_singleton] at hcond
        subst hcond
        show (registry.theory.normTerm (GTerm.const c)).IsConst
        rw [hconst c]
        trivial
      obtain ⟨s', htr, hle⟩ := GTransition.of_available (registry := registry)
        (st := pubStep registry c) hpub rfl hside (ConstructStep.pub c).noLinearPremise
        (by intro f hf; simp [pubStep, AttackerRules.pub, GStep.premise, filterPersistent] at hf)
      refine ⟨s', GSteps.single htr, hle, htr.concluded_mem ?_ (by simp)⟩
      rw [GStep.conclusion]
      simp [pubStep, AttackerRules.pub, evalT_KU, AttackerRules.x, hconst]
  | func f args ih =>
      intro hnorm hff hco hwf s
      rw [GTerm.freshFree_func, List.all_eq_true] at hff
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
      have hf : Sig.isDestructor f = false := by simpa using hco.1
      -- the arguments of a normal form are normal forms
      have hnormArgs : ∀ a ∈ args, registry.theory.normTerm a = a := fun a ha =>
        registry.theory.subtermNormal _ a hnorm (.func ha (.refl a))
      -- the arguments' constructions
      have key : ∀ as : List Sig.GTerm, (∀ a ∈ as, a ∈ args) → ∀ s : GState Sig,
          ∃ s', GSteps registry s (constructArgs registry as) s' ∧ s.Le s' ∧
            ∀ a ∈ as, GFact.KU a ∈ s'.persistent := by
        intro as
        induction as with
        | nil => intro _ s; exact ⟨s, by simpa [constructArgs] using GSteps.refl s,
            GState.Le.refl s, by simp⟩
        | cons a as iha =>
            intro hsub s
            have ha := hsub a (List.mem_cons_self ..)
            obtain ⟨s₁, g₁, le₁, hKUa⟩ := ih a ha (hnormArgs a ha) (hff a ha) (hco.2 a ha)
              (hwf.2 a ha) s
            obtain ⟨s₂, g₂, le₂, hKUs⟩ :=
              iha (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) s₁
            refine ⟨s₂, by simpa [constructArgs] using g₁.append g₂, le₁.trans le₂, ?_⟩
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact le₂.2 hKUa
            · exact hKUs b hb
      obtain ⟨s₁, g₁, le₁, hKUs⟩ := key args (fun _ h => h) s
      -- `ku_f` on the arguments
      have hcr : (kuStep registry f hf args).lawfulRule.rule = AttackerRules.kuApplyRule Sig f :=
        rfl
      obtain ⟨s₂, g₂, le₂, hc₂⟩ := fire_available registry
        (st := kuStep registry f hf args) (hku f hf) rfl
        (by rw [hcr]; rfl) (ConstructStep.ku f hf args).noLinearPremise
        (by
          intro F hF
          rw [GStep.premise, hcr] at hF
          simp only [AttackerRules.kuApplyRule, Multiset.mem_coe, List.map_map,
            List.mem_map, List.mem_range] at hF
          obtain ⟨k, hk, rfl⟩ := hF
          have hk' : k < args.length := by omega
          simp only [Function.comp_def, evalT_KU, GTermPattern.eval_metaVar, kuStep,
            argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          rw [hnormArgs _ (List.getElem_mem hk')]
          exact hKUs _ (List.getElem_mem hk'))
      refine ⟨s₂, ?_, le₁.trans le₂, hc₂ _ ?_ (by simp)⟩
      · rw [constructKU_func registry hf]
        exact g₁.append (GSteps.single g₂)
      · rw [GStep.conclusion, hcr]
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, evalT_KU, GTermPattern.eval_func, GFact.KU.injEq]
        have hargs : ((List.range (Sig.funArity f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
            (GTermPattern.eval · (argVal args)) = args := by
          rw [← hwf.1]
          exact argPats_eval args
        simp only [kuStep] at hargs ⊢
        rw [hargs]
        exact hnorm.symm

end Construct

/-! ## The redundancy elimination -/

section Eliminate

variable (registry : GRuleRegistry Sig)

/-- The step is a `coerce` of a term without fresh names. -/
@[expose] def coercesFreshFree (st : GStep Sig) : Bool :=
  decide (st.lawfulRule = AttackerRules.coerce Sig) && (coerceTerm st).freshFree

/-- The step reads or concludes `KD` of a term without fresh names. -/
@[expose] def touchesFreshFreeKD (st : GStep Sig) : Bool :=
  st.lawfulRule.rule.premises.any (fun P => kdFreshFree (P.evalT st.theory st.valuation)) ||
    st.lawfulRule.rule.conclusions.any fun C => kdFreshFree (C.evalT st.theory st.valuation)

/-- What the elimination puts in the place of a step: the construction of a coerced term without
fresh names, nothing for any other step that reads or concludes `KD` of a term without fresh
names, and any other step itself. -/
@[expose] def freshBlock (st : GStep Sig) : GDetailedTrace Sig :=
  if coercesFreshFree st then constructKU registry (coerceTerm st)
  else if touchesFreshFreeKD st then [] else [st]

/-- **The fresh-names elimination**: every `coerce` of a term without fresh names becomes its
construction from public names (`constructKU`), and every other step that reads or concludes
`KD` of a term without fresh names is removed. -/
@[expose] def freshEliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite fun _ st => freshBlock registry st

variable {registry}

theorem touchesFreshFreeKD_false_premise {st : GStep Sig} (h : touchesFreshFreeKD st = false) :
    ∀ f ∈ st.premise, kdFreshFree f = false := by
  intro f hf
  obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hf
  simp only [touchesFreshFreeKD, Bool.or_eq_false_iff, List.any_eq_false] at h
  simpa using h.1 P hP

theorem touchesFreshFreeKD_false_conclusion {st : GStep Sig}
    (h : touchesFreshFreeKD st = false) : ∀ f ∈ st.conclusion, kdFreshFree f = false := by
  intro f hf
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  simp only [touchesFreshFreeKD, Bool.or_eq_false_iff, List.any_eq_false] at h
  simpa using h.2 C hC

/-- **A step the elimination removes has a closed rule** (`kdClosed`): it is no `coerce`, and it
reads or concludes `KD` of a term without fresh names, which a rule that does not touch `KD`
cannot. -/
private theorem dropped_closed (hr : Requirements registry) {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules)
    (hnc : coercesFreshFree st = false) (ht : touchesFreshFreeKD st = true) :
    kdClosed (registry.theory.keptAt hr.union) st.lawfulRule.rule = true := by
  simp only [touchesFreshFreeKD, Bool.or_eq_true, List.any_eq_true] at ht
  -- the step is no `coerce`
  have hnco : st.lawfulRule ≠ AttackerRules.coerce Sig := by
    intro hc
    rcases ht with ⟨P, hP, hPf⟩ | ⟨C, hC, hCf⟩
    · rw [hc] at hP
      simp only [AttackerRules.coerce, List.mem_singleton] at hP
      subst hP
      simp only [coercesFreshFree, hc, decide_true, Bool.true_and] at hnc
      simp only [kdFreshFree, evalT_KD, AttackerRules.x, GTermPattern.eval_metaVar] at hPf
      simp only [coerceTerm] at hnc
      rw [hnc] at hPf
      cases hPf
    · rw [hc] at hC
      simp only [AttackerRules.coerce, List.mem_singleton] at hC
      subst hC
      simp [kdFreshFree, evalT_KU] at hCf
  have hok := hr.ruleOk hmem
  simp only [ruleOkB, Bool.or_eq_true, decide_eq_true_eq, hnco, false_or] at hok
  rcases hok with hno | hcl
  · -- a rule that does not touch `KD` has no such premise or conclusion
    exfalso
    obtain ⟨hp, hc⟩ := noKD_spec hno
    rcases ht with ⟨P, hP, hPf⟩ | ⟨C, hC, hCf⟩
    · obtain ⟨p, rfl, -⟩ := kdFreshFree_evalT hPf
      exact absurd (hp _ hP) (by simp [kdArg?])
    · obtain ⟨p, rfl, -⟩ := kdFreshFree_evalT hCf
      exact absurd (hc _ hC) (by simp [kdArg?])
  · exact hcl

/-- **A step the elimination removes logs nothing**: its rule is closed. -/
theorem dropped_silent (hr : Requirements registry) {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules)
    (hnc : coercesFreshFree st = false) (ht : touchesFreshFreeKD st = true) :
    st.lawfulRule.rule.actions = [] :=
  (kdClosed_spec (dropped_closed hr hmem hnc ht)).1

/-- **A step the elimination removes**, fired from a reachable state, logs nothing and concludes
only `KD` of terms without fresh names: its rule is closed (`kdClosed`), and either its
conclusion is such a `KD`, or it has a `KD` premise without fresh names, which keeps every
metavariable of the conclusion.  The premise's term is in a reachable state, so it is
destructor-free (`Requirements.reachable`), and so are the values it keeps; the construction
laws then keep the conclusion's normal form without fresh names. -/
theorem dropped_spec (hr : Requirements registry) {pre : GDetailedTrace Sig} {s s' : GState Sig}
    {st : GStep Sig} (hpre : GSteps registry initialState pre s)
    (hst : GTransition registry s st s')
    (hnc : coercesFreshFree st = false) (ht : touchesFreshFreeKD st = true) :
    st.lawfulRule.rule.actions = [] ∧ ∀ f ∈ st.conclusion, kdFreshFree f = true := by
  have hmem := hst.rule_mem
  have hth := hst.theory_eq
  obtain ⟨hact, hlen, hconc⟩ := kdClosed_spec (dropped_closed hr hmem hnc ht)
  simp only [touchesFreshFreeKD, Bool.or_eq_true, List.any_eq_true] at ht
  refine ⟨hact, fun f hf => ?_⟩
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  rcases ht with ⟨P, hP, hPf⟩ | ⟨C₀, hC₀, hCf⟩
  · -- the closure: a `KD` premise without fresh names keeps the conclusion's metavariables
    obtain ⟨p, rfl, hpff⟩ := kdFreshFree_evalT hPf
    obtain ⟨c, rfl, hcff, hsub⟩ := hconc C hC
    have hco := hr.grounded.ruleConstructorOnly hmem
    simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
    have hcco : c.constructorOnly = true := by simpa using hco.2 _ hC
    -- the premise is in the state, so its term is destructor-free
    have hpc : (st.theory.normTerm (p.eval st.valuation)).Constructible := by
      have hin : GFact.KD (st.theory.normTerm (p.eval st.valuation)) ∈ s :=
        hst.premise_mem (GStep.mem_premise.mpr ⟨.KD p, hP, by rw [evalT_KD]⟩)
      exact hr.reachable hpre _ hin _ (by simp [GFact.terms])
    -- the values the premise keeps are destructor-free and without fresh names
    have hpwf : p.wellFormed = true := by
      have hw := GProtocolRule.wellFormed_of_valid st.lawfulRule.valid
      simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at hw
      exact GFactPattern.wellFormed_eq_termArgs _ (hw.1.1.1 _ hP) p
        (by simp [GFactPattern.termArgs])
    have hgate : ∀ u ∈ hr.union, st.theory.UnionGate u := hth ▸ hr.gate
    have hval : ∀ m ∈ c.metas, (st.theory.normTerm (st.valuation m)).constructorOnly = true ∧
        (st.theory.normTerm (st.valuation m)).freshFree = true := by
      intro m hm
      have hmk : m ∈ p.argwiseMetas (st.theory.keptAt hr.union) := by
        rw [hth]; exact hsub _ hP p rfl m hm
      exact ⟨(GTermPattern.argwiseMetas_transfer st.theory hgate
          (fun hs h => GTerm.Constructible.of_subterm hs h)
          (fun u hu _ _ ha hb => (hgate u hu).constructible_func ha hb) st.valuation p hpwf hmk
          hpc).1,
        GTermPattern.argwiseMetas_transfer st.theory hgate (P := fun t => t.freshFree = true)
          (fun hs h => GTerm.freshFree_of_subterm hs h)
          (fun _ _ _ _ ha hb => by simp [ha, hb]) st.valuation p hpwf hmk hpff⟩
    simp only [kdFreshFree, evalT_KD]
    rw [GTermPattern.evalT_normalize_valuation, hth]
    rw [hth] at hval
    exact hr.laws.freshFree _
      (GTermPattern.destructorFree_eval c hcco fun m hm => (hval m hm).1)
      (GTermPattern.freshFree_eval c hcff fun m hm => (hval m hm).2)
  · -- the one conclusion is the `KD` without fresh names
    have hCC : C = C₀ := by
      match hcs : st.lawfulRule.rule.conclusions, hC, hC₀ with
      | [_], hC, hC₀ =>
          simp only [List.mem_singleton] at hC hC₀
          rw [hC, hC₀]
      | [], hC, _ => simp at hC
      | _ :: _ :: _, _, _ => rw [hcs] at hlen; simp at hlen
    rw [hCC]
    exact hCf

/-! ### Trace surgery up to deconstruction knowledge without fresh names

The elimination drops steps that conclude `KD` of terms without fresh names, so its run offers
less than the original one: every fact, except perhaps such a `KD`.  No remaining step reads
one. -/

/-- `t` offers what `s` offers, except perhaps `KD` facts of terms without fresh names: at least
its linear facts, and every persistent fact of it but those. -/
def LeUpToFreshFreeKD (s t : GState Sig) : Prop :=
  s.linear ≤ t.linear ∧ ∀ f ∈ s.persistent, f ∈ t.persistent ∨ kdFreshFree f = true

theorem LeUpToFreshFreeKD.refl (s : GState Sig) : LeUpToFreshFreeKD s s :=
  ⟨le_rfl, fun _ h => .inl h⟩

/-- **A step that reads no such `KD` fires in a state offering what its own offers up to such
`KD`s**, and leads to a state that does the same. -/
theorem GTransition.mono_upToFreshFreeKD {s s' t : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hle : LeUpToFreshFreeKD s t)
    (hp : ∀ f ∈ st.premise, kdFreshFree f = false) :
    ∃ t', GTransition registry t st t' ∧ LeUpToFreshFreeKD s' t' := by
  cases h with
  | mk _ frame hmem htheory hside hpers =>
    obtain ⟨hl, hpt⟩ := hle
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hl
    refine ⟨⟨frame.linear + u + filterLinear st.conclusion,
      t.persistent ∪ filterPersistent st.conclusion⟩, ?_, ?_⟩
    · refine GTransition.mk' st ⟨frame.linear + u, t.persistent⟩ hmem htheory hside ?_ ?_ rfl
      · intro f hf
        rcases hpt f (hpers hf) with h | h
        · exact h
        · exfalso
          simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
          rw [hp f hf.1] at h
          cases h
      · cases t
        simp only at hu ⊢
        rw [hu, Multiset.add_assoc, Multiset.add_comm (filterLinear _) u, ← Multiset.add_assoc]
    · refine ⟨Multiset.le_iff_exists_add.2 ⟨u, ?_⟩, fun f hf => ?_⟩
      · simp only
        rw [Multiset.add_assoc, Multiset.add_comm u, ← Multiset.add_assoc]
      · simp only [Finset.mem_union] at hf ⊢
        rcases hf with hf | hf
        · rcases hpt f hf with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · exact .inl (.inr hf)

/-- **A step whose conclusions are persistent, and present after a block or such `KD`s, is
simulated by the block**: by nothing when it concludes only such `KD`s, by a construction when
it is a `coerce`. -/
theorem GTransition.upToFreshFreeKD_of_concluded {s s' t t' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hle : LeUpToFreshFreeKD s t) (htt : t.Le t')
    (hc : ∀ f ∈ st.conclusion, f.isPersistent = true ∧
      (f ∈ t'.persistent ∨ kdFreshFree f = true)) :
    LeUpToFreshFreeKD s' t' := by
  cases h with
  | mk _ frame _ _ _ _ =>
    have hlin : filterLinear st.conclusion = 0 :=
      Multiset.filter_eq_nil.mpr fun f hf => by simp [(hc f hf).1]
    obtain ⟨hl, hpt⟩ := hle
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hl
    obtain ⟨hl', hpt'⟩ := htt
    obtain ⟨w, hw⟩ := Multiset.le_iff_exists_add.1 hl'
    refine ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.premise + u + w, ?_⟩, fun f hf => ?_⟩
    · simp only [hlin, Multiset.add_zero]
      rw [hw, hu]
      simp only [Multiset.add_assoc]
    · simp only [Finset.mem_union] at hf
      rcases hf with hf | hf
      · rcases hpt f hf with h | h
        · exact .inl (hpt' h)
        · exact .inr h
      · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        exact (hc f hf.1).2

/-- **The block of a step simulates it**, from a reachable state, up to `KD` facts without
fresh names. -/
theorem freshBlock_spec (hr : Requirements registry) {pre : GDetailedTrace Sig}
    {s s' t : GState Sig} {st : GStep Sig}
    (hpre : GSteps registry initialState pre s) (hst : GTransition registry s st s')
    (hle : LeUpToFreshFreeKD s t) :
    ∃ t', GSteps registry t (freshBlock registry st) t' ∧ LeUpToFreshFreeKD s' t' := by
  have hth := hst.theory_eq
  by_cases hk : coercesFreshFree st = true
  · -- a coerced term without fresh names: construct it
    simp only [freshBlock, hk, ↓reduceIte]
    simp only [coercesFreshFree, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hc, hff⟩ := hk
    have hKD : GFact.KD (coerceTerm st) ∈ s := hst.premise_avail _ (coerce_mem_premise hc)
    -- the coerced term is in a reachable state: destructor-free and well-formed
    obtain ⟨hco, hwf⟩ := hr.reachable hpre _ hKD (coerceTerm st) (by simp [GFact.terms])
    -- and a normal form
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    obtain ⟨t', g, le, hKU⟩ := constructKU_runs registry hr.pub_mem hr.kuApply_mem _ hnorm hff hco hwf t
    refine ⟨t', g, hst.upToFreshFreeKD_of_concluded hle le fun f hf => ?_⟩
    rw [coerce_mem_conclusion hc] at hf
    subst hf
    exact ⟨rfl, .inl hKU⟩
  · simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · -- a removed step: it concludes only `KD`s without fresh names
      simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨-, hconc⟩ := dropped_spec hr hpre hst hk ht
      exact ⟨t, .refl t, hst.upToFreshFreeKD_of_concluded hle (GState.Le.refl t) fun f hf =>
        ⟨kdFreshFree_isPersistent (hconc f hf), .inr (hconc f hf)⟩⟩
    · -- a kept step: it reads no `KD` without fresh names
      simp only [Bool.not_eq_true] at ht
      simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨t', g, le⟩ := hst.mono_upToFreshFreeKD hle (touchesFreshFreeKD_false_premise ht)
      exact ⟨t', GSteps.single g, le⟩

/-- The elimination keeps a trace a trace of the registry. -/
theorem freshEliminate_traces (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) : registry.DetailedTraces (freshEliminate registry dt) :=
  let ⟨_, hs⟩ := htr
  let ⟨t, ht, _⟩ := GSteps.rewrite LeUpToFreshFreeKD
    (fun _ _ _ _ _ _ hpre hst hle => freshBlock_spec hr hpre hst hle) hs
    (LeUpToFreshFreeKD.refl _)
  ⟨t, ht⟩

/-- A step of a trace of the registry fires one of its rules, in its theory. -/
private theorem step_facts {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {st : GStep Sig} (hst : st ∈ dt) :
    st.lawfulRule ∈ registry.rules ∧ st.theory = registry.theory := by
  obtain ⟨_, hs⟩ := htr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
  obtain ⟨_, _, _, htrans⟩ := hs.decompose hi
  exact ⟨htrans.rule_mem, htrans.theory_eq⟩

/-- The block of a step of a trace has the step's `kuFreeLabels`. -/
theorem kuFreeLabels_freshBlock (hr : Requirements registry) {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules) :
    (freshBlock registry st).kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  by_cases hk : coercesFreshFree st = true
  · simp only [freshBlock, hk, ↓reduceIte]
    simp only [coercesFreshFree, Bool.and_eq_true, decide_eq_true_eq] at hk
    rw [kuFreeLabels_constructKU,
      GDetailedTrace.kuFreeLabels_singleton_eq_nil (coerce_label_isKU hk.1)]
  · simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte,
        GDetailedTrace.kuFreeLabels_nil]
      have hact := dropped_silent hr hmem hk ht
      refine (GDetailedTrace.kuFreeLabels_singleton_eq_nil fun a ha => ?_).symm
      rw [GStep.label, hact] at ha
      simp at ha
    · simp only [Bool.not_eq_true] at ht
      simp [freshBlock, hk, ht]

/-- The elimination keeps the trace's `kuFreeLabels`. -/
theorem kuFreeLabels_freshEliminate (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    (freshEliminate registry dt).kuFreeLabels = dt.kuFreeLabels := by
  refine GDetailedTrace.kuFreeLabels_rewrite fun pre st hp => ?_
  have hst : st ∈ dt := hp.subset (by simp)
  exact kuFreeLabels_freshBlock hr (step_facts htr hst).1

/-- **The elimination keeps a trace valid.** -/
theorem freshEliminate_valid (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) : registry.ValidTrace (freshEliminate registry dt) :=
  hv.of_kuFreeLabels (freshEliminate_traces hr hv.1) (kuFreeLabels_freshEliminate hr hv.1)

/-- **Every step of the elimination's result meets the criterion**: a kept step concludes no
`KD` without fresh names, and a construction concludes only `KU`. -/
theorem freshEliminate_criterion (dt : GDetailedTrace Sig) :
    freshNamesCriterion (freshEliminate registry dt) := by
  intro st' hst'
  obtain ⟨pre, st, _, hm⟩ := GDetailedTrace.mem_rewrite hst'
  by_cases hk : coercesFreshFree st = true
  · simp only [freshBlock, hk, ↓reduceIte] at hm
    exact (constructStep_of_mem registry _ st' hm).kdHasFreshName
  · simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · simp [freshBlock, hk, ht] at hm
    · simp only [Bool.not_eq_true] at ht
      simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hm
      subst hm
      intro u hu
      have := touchesFreshFreeKD_false_conclusion ht _ hu
      simpa [kdFreshFree] using this

/-- **The elimination keeps every step-local criterion that holds on `pub` and the construction
rules**: it emits its input steps and construction steps only. -/
theorem StepLocal.freshEliminate {Good : GStep Sig → Prop} {dt : GDetailedTrace Sig}
    (h : StepLocal Good dt) (hnew : ∀ st, ConstructStep registry st → Good st) :
    StepLocal Good (freshEliminate registry dt) := by
  refine StepLocal.rewrite h fun pre st _ st' hst' => ?_
  by_cases hk : coercesFreshFree st = true
  · simp only [freshBlock, hk, ↓reduceIte] at hst'
    exact .inr (hnew _ (constructStep_of_mem registry _ st' hst'))
  · simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · simp [freshBlock, hk, ht] at hst'
    · simp only [Bool.not_eq_true] at ht
      simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hst'
      exact .inl hst'

/-- **The elimination keeps every step-local criterion that holds on `pub` and on the
construction of a normal, well-formed application**, on a trace of a registry that passes the
requirements: it emits its input steps, and the constructions of terms in reachable states, which
are normal forms (`coerceTerm`), destructor-free and well-formed (`Requirements.reachable`), as
their subterms are. -/
theorem stepLocal_freshEliminate_of_normal (hr : Requirements registry) {Good : GStep Sig → Prop}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (h : StepLocal Good dt)
    (hpub : ∀ c, Good (pubStep registry c))
    (hku : ∀ f hf args, registry.theory.normTerm (.func f args) = .func f args →
      args.length = Sig.funArity f → Good (kuStep registry f hf args)) :
    StepLocal Good (freshEliminate registry dt) := by
  obtain ⟨_, hs⟩ := htr
  refine StepLocal.rewrite h fun pre st hp st' hst' => ?_
  by_cases hk : coercesFreshFree st = true
  · right
    simp only [freshBlock, hk, ↓reduceIte] at hst'
    simp only [coercesFreshFree, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨s₁, s₂, hpre, htrans⟩ := hs.step_of_prefix hp
    have hth := htrans.theory_eq
    have hKD : GFact.KD (coerceTerm st) ∈ s₁ := htrans.premise_avail _ (coerce_mem_premise hk.1)
    obtain ⟨-, hwf⟩ := hr.reachable hpre _ hKD (coerceTerm st) (by simp [GFact.terms])
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    rcases constructKU_steps registry _ st' hst' with ⟨c, rfl⟩ | ⟨f, hf, args, rfl, hsub⟩
    · exact hpub c
    · refine hku f hf args (registry.theory.subtermNormal _ _ hnorm hsub) ?_
      have := GTerm.wellFormed_of_subterm hsub hwf
      rw [GTerm.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
  · left
    simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · simp [freshBlock, hk, ht] at hst'
    · simp only [Bool.not_eq_true] at ht
      simpa [freshBlock, hk, ht] using hst'

/-- **The elimination keeps the pairing criterion**: it inserts no `coerce`. -/
theorem pairingCriterion_freshEliminate (heads : List (TransparentHead registry))
    {dt : GDetailedTrace Sig} (h : pairingCriterion registry heads dt) :
    pairingCriterion registry heads (freshEliminate registry dt) :=
  StepLocal.freshEliminate h fun _ hc hco => absurd hco hc.rule_ne_coerce

end Eliminate

/-! ## The forbidden pattern `kdFresh` -/

section Pattern

variable {registry : GRuleRegistry Sig}

/-- **Tamarin's forbidden `KD`** (`hasForbiddenKD`, `Theory/Constraint/Solver/Contradictions.hs`):
a context that places `KD t` in a state, or records it as the conclusion of a step, for a `t` no
instance of which has a fresh name, is realized by no trace the criterion keeps: a `t` whose open
normal form after the context's definitions applies no destructor and has no fresh name and
public-sorted variables only.  A step concludes the fact, which the criterion forbids: the value
of `t` has the normal form of the value of its open normal form, by the carrier's open-comparison
law (`GTheory.freshSubstStable`); a public-sorted variable is valued as a public constant; and the
normal form of a destructor-free instance without a fresh name has none either (the carrier's
construction laws, `laws`). -/
@[expose] def kdFresh (laws : registry.theory.ConstructionLaws) {Pre : GDetailedTrace Sig → Prop} :
    ForbiddenPattern registry (fun dt => Pre dt ∧ freshNamesCriterion dt) :=
  ForbiddenPattern.ofFactResolved "kdFresh" (kdFreshShape registry.theory)
    fun {dt} hn tv res isPub hres hpub F hbad st hst hF => by
      cases F with
      | KD p =>
          rw [evalT_KD] at hF
          have hfresh := hn.2 _ hst _ hF
          -- the value of `p` has the normal form of the value of its open normal form, which has
          -- no fresh name: a destructor-free instance without fresh names, which the
          -- construction laws keep without them
          have hff : (registry.theory.normTerm (p.eval tv)).freshFree = true := by
            simp only [kdFreshShape, Bool.and_eq_true, List.all_eq_true] at hbad
            obtain ⟨⟨hq, hco⟩, hm⟩ := hbad
            have hb : (res p).freshBelow (res p).freshCeil = true :=
              GTermPattern.freshBelow_of_freshCeil_le _ (Nat.le_refl _)
            have hstab := registry.theory.freshSubstStable
              (fun n => if (res p).freshCeil ≤ n then tv ⟨n - (res p).freshCeil⟩ else .fresh n)
              _ _ (registry.theory.normTerm_idempotent ((res p).encodeMetas (res p).freshCeil))
            rw [GTermPattern.encodeMetas_substFresh _ tv _ hb,
              ← GTermPattern.decodeMetas_eval] at hstab
            rw [← hres p, ← hstab, GTermPattern.evalT_normalize_valuation]
            exact laws.freshFree _
              (GTermPattern.destructorFree_eval _ hco fun m hmq =>
                GTerm.DestructorFree.of_isConst (hpub m (hm m hmq)))
              (GTermPattern.freshFree_eval _ hq fun m hmq =>
                GTerm.freshFree_of_isConst (hpub m (hm m hmq)))
          rw [hff] at hfresh
          cases hfresh
      | In _ | Out _ | Fr _ | KU _ | ProtoFact _ _ => simp [kdFreshShape] at hbad

end Pattern

/-! ## The package -/

section Package

variable (registry : GRuleRegistry Sig)

/-- **Fresh names as a redundancy criterion**, on top of earlier criteria `Pre` that its
elimination keeps (`hpre`): Tamarin's forbidden-`KD` condition, its redundancy elimination, and
the forbidden pattern `kdFresh`. -/
@[expose] def freshNamesStep (hr : Requirements registry) (Pre : GDetailedTrace Sig → Prop)
    (hpre : ∀ dt, registry.ValidTrace dt → Pre dt → Pre (freshEliminate registry dt)) :
    RedundancyStep registry Pre where
  criterion := freshNamesCriterion
  eliminate := freshEliminate registry
  valid _ hv _ := freshEliminate_valid hr hv
  establishes dt _ _ := freshEliminate_criterion dt
  preserves := hpre
  labels _ hv _ := kuFreeLabels_freshEliminate hr hv.1
  patterns := [kdFresh hr.laws]

end Package

end Tamalean.Core
