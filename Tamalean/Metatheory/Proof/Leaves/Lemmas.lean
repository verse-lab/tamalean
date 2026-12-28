module

public import Tamalean.Metatheory.Proof.Leaves.Realize
import Tamalean.Metatheory.Proof.Leaves.Attr
import Tamalean.Metatheory.Proof.Leaves.Theory
import Tamalean.Metatheory.Proof.Leaves.ACOp
public import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import Tamalean.Metatheory.Normalized.DestructorFreeSound
import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Normalized.Origination

/-!
# The translation lemmas of the leaf tactics

What a realized leaf says (`Realize.lean`), as facts `grind` can use.  Each lemma states a fact
about traces over the predicates a realized leaf's hypotheses use, carries an explicit pattern,
and belongs to the attribute `tamalean_leaf` only; the leaf tactics call
`grind only [tamalean_leaf]`.

* **Steps**: a step fires one rule (`ruleAt_unique`); its premises are in the state before it
  and its conclusions in the state after it (`premAt_inState`, `concAt_inState`).  Rules are
  records `grind` cannot tell apart; the prelude states the name of every rule a leaf mentions
  (`r.name = "…"`), so that two rules with different names are seen to differ.  That the step
  is an instance of its rule (`StepInst`: its premises, actions and conclusions are the rule's
  under one valuation, `ruleAt_stepInst`) is proved here for a leaf finished by hand, and is not
  in the lemma set.
* **Edges**: an edge is an ordering of its two time points, which a realized leaf states as it
  stands, and the provider assignment's word that one conclusion supplies one premise
  (`EdgeAt`).  Two edges into one premise come from one conclusion (`edgeAt_source_unique`, in
  the lemma set); two out of one linear conclusion go to one premise (`edgeAt_target_unique`, for
  a provider assignment of the trace, which the prelude states as `hπ`; not in the lemma set,
  whose leaves the search has already merged so).
* **Sorts**: a fresh name is no constant and no application, a public name no fresh name and no
  application (`isFresh_func`, …), and no term is both a fresh name and a public one
  (`isFresh_isConst`, for a term whose head the leaf does not give, such as a variable a rule
  sorts fresh and the rule `pub` public).
* **Symbols**: a model's symbol is a declaration with a proof, so two symbols differ where their
  declarations' names or arities do (`Subtype.mk.injEq`, `Decl.mk.injEq`).
* **Time points**: orderings and equations of time points are `Nat` facts as they stand; an
  adjacency (no step strictly between two slots, `Constraint.adjacent`) is arithmetic
  (`adjacent_le`, which the prelude applies: `grind` instantiates no hypothesis over every
  time point by itself).  A last position (`Constraint.last`) is `#L + 1 = dt.length`, and a
  node's or an observed action's time point is a position of the trace (`nodeAt_lt`,
  `actionAtIdx_lt`), so a step after the last position is arithmetic too.
* **Fresh names**: two steps that consume one `Fr t`, or log one built-in `Fresh t`, are one step
  (`linPrem_fr_unique`, `fresh_act_unique`); the first needs `registry.frFromFresh`, which the
  prelude states when the registry passes the decidable check.
* **The redundancy criteria**, on a leaf over the traces they keep: a `KU` is logged once, a
  `KD` concluded once, and a `KD` is concluded before the `KU` of the same message (`ku_unique`,
  `kd_unique`, `kd_before_ku`), each from the certificate of the criteria's evidence, which the
  prelude states when the evidence enables it.
* **The theory**: an application of a symbol of the theory to two atoms never normalizes to an
  application of a symbol foreign to it (`alien_head2_lin`, the carrier's alien-head law, read
  through `alienHead`), and an application of any symbol to two atoms normalizes to a fresh name
  only if it is one of them (`norm2_fresh`, the carrier's weak freshness law), with the carrier's
  flags (`T.alienOpaque f`) stated by the prelude; normalization is idempotent
  (`norm_idem`).  Constructor injectivity and distinctness need no lemma: the realization keeps
  constructor trees at the symbols the carrier normalizes argument-wise, and `grind` knows
  `GTerm`'s constructors.
* **The occurs check**: a term is larger than its arguments (`size_arg1`, `size_arg2_1`,
  `size_arg2_2`), so `x = f(…x…)` is a contradiction in `grind`'s linear arithmetic on `sizeOf`.
  Stated on `GTerm.func`, so only where the realization keeps a constructor tree, which is
  where the occurs check is sound.

Contradictions that need the equations of a theory (two normal forms equal, or distinct, by the
algebra of Diffie–Hellman, such as `(g^x)^y` against `(g^y)^x`) are not among them: beyond these
laws, `grind` sees `T.normTerm` as an uninterpreted function.  A theory states them in a lemma
set of its own, which a model hands to the leaf tactics with a `LeafTheory` instance
(`Theory.lean`; the Diffie–Hellman group's is `Metatheory/Theories/DHGroup/Leaves.lean`), and an AC symbol
goes to `grind`'s AC module through its normal form (`ACOp.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Leaf
open Tamalean.Engine Tamalean.Engine.Refutation

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Steps -/

/-- A step fires one rule. -/
theorem ruleAt_unique {dt : GDetailedTrace Sig} {r r' : GLawfulProtocolRule Sig} {i : Nat}
    (h : RuleAt dt r i) (h' : RuleAt dt r' i) : r = r' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

grind_pattern [tamalean_leaf] ruleAt_unique => RuleAt dt r i, RuleAt dt r' i

/-- A premise of a step is in the state before it. -/
theorem premAt_inState {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {f : GFact Sig} {i : Nat} (h : PremAt dt f i) :
    InState registry dt f i := by
  obtain ⟨hi, hf⟩ := h
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s₁, _, hpre, ht⟩ := hsteps.decompose hi
  exact ⟨s₁, hpre, ht.premise_mem hf⟩

/-- A conclusion of a step is in the state after it. -/
theorem concAt_inState {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {f : GFact Sig} {i : Nat} (h : ConcAt dt f i) :
    InState registry dt f (i + 1) := by
  obtain ⟨hi, hf⟩ := h
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s₁, s₂, hpre, ht⟩ := hsteps.decompose hi
  refine ⟨s₂, ?_, ht.conclusion_mem hf⟩
  rw [List.take_succ_eq_append_getElem hi]
  exact hpre.ext ht

grind_pattern [tamalean_leaf] premAt_inState => registry.DetailedTraces dt, PremAt dt f i
grind_pattern [tamalean_leaf] concAt_inState => registry.DetailedTraces dt, ConcAt dt f i

/-- **The step at `i` is an instance of the rule `r`** under the valuation `ρ` of normal forms:
its premises, actions and conclusions are the rule's, read under `ρ`. -/
structure StepInst (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    (r : GLawfulProtocolRule Sig) (i : Nat) (ρ : Sig.TermValuation) : Prop where
  normal : NormalVal registry.theory ρ
  prem : ∀ f, PremAt dt f i ↔ f ∈ r.rule.premises.map (realFact registry.theory ρ)
  act : ∀ a, dt.actionAtIdx a i ↔ a ∈ r.rule.actions.map (realAction registry.theory ρ)
  conc : ∀ f, ConcAt dt f i ↔ f ∈ r.rule.conclusions.map (realFact registry.theory ρ)

/-- A step that fires `r` is an instance of `r`.  Not in the lemma set (its conclusion is an
existential over the rule's literal lists, which `grind` does not unfold); for a leaf finished by
hand. -/
theorem ruleAt_stepInst {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {r : GLawfulProtocolRule Sig} {i : Nat}
    (h : RuleAt dt r i) : ∃ ρ, StepInst registry dt r i ρ := by
  obtain ⟨hi, rfl⟩ := h
  have hT := registry.step_theory htr hi
  let st := dt[i]'hi
  have hF : ∀ Fs : List (GFactPattern Sig),
      Fs.map (realFact registry.theory (nvOf registry.theory st.valuation)) =
        Fs.map (·.evalT st.theory st.valuation) :=
    fun Fs => List.map_congr_left fun F _ => by rw [realFact_eq, hT]
  have hA : ∀ As : List (GActionPattern Sig.toGActionSignature),
      As.map (realAction registry.theory (nvOf registry.theory st.valuation)) =
        As.map (·.evalT st.theory st.valuation) :=
    fun As => List.map_congr_left fun A _ => by rw [realAction_eq, hT]
  refine ⟨nvOf registry.theory st.valuation, nvOf_normal _ _, fun f => ?_, fun a => ?_,
    fun f => ?_⟩
  · rw [hF]
    exact ⟨fun ⟨_, h⟩ => Multiset.mem_coe.mp h, fun h => ⟨hi, Multiset.mem_coe.mpr h⟩⟩
  · rw [hA]
    exact ⟨fun ⟨_, h⟩ => Multiset.mem_coe.mp h, fun h => ⟨hi, Multiset.mem_coe.mpr h⟩⟩
  · rw [hF]
    exact ⟨fun ⟨_, h⟩ => Multiset.mem_coe.mp h, fun h => ⟨hi, Multiset.mem_coe.mpr h⟩⟩

/-! ## Edges -/

/-- **Two edges into one premise come from one conclusion** (Tamarin's DG2₁, for every premise):
the provider assignment is a function. -/
theorem edgeAt_source_unique {dt : GDetailedTrace Sig} {π : Nat → Nat → Option (Nat × Nat)}
    {i k i' k' j l : Nat} (h : EdgeAt dt π i k j l) (h' : EdgeAt dt π i' k' j l) :
    i = i' ∧ k = k' :=
  Providers.provider_unique h.1 h'.1

grind_pattern [tamalean_leaf] edgeAt_source_unique => EdgeAt dt π i k j l, EdgeAt dt π i' k' j l

/-- **Two edges out of one linear conclusion go to one premise** (Tamarin's DG3), for a provider
assignment of the trace. -/
theorem edgeAt_target_unique {dt : GDetailedTrace Sig} {π : Nat → Nat → Option (Nat × Nat)}
    (hπ : Providers dt π) {i k j l j' l' : Nat} {f : GFact Sig}
    (hc : dt.conclusion? i k = some f) (hlin : f.isPersistent = false)
    (h : EdgeAt dt π i k j l) (h' : EdgeAt dt π i k j' l') : j = j' ∧ l = l' := by
  obtain ⟨hπ₁, g, -, hp⟩ := h
  obtain ⟨hπ₂, g', -, hp'⟩ := h'
  exact hπ.linear_supplies_one hc hlin hp hp' hπ₁ hπ₂

/-! ## Sorts -/

section Sorts

variable {TSig : GTermSignature} [Destructors TSig]

/-- An application is no fresh name. -/
theorem isFresh_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    ¬ (GTerm.func f args).IsFresh := id

/-- A public constant is no fresh name. -/
theorem isFresh_const (c : String) : ¬ (GTerm.const (TSig := TSig) (V := Empty) c).IsFresh := id

/-- An application is no public constant. -/
theorem isConst_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    ¬ (GTerm.func f args).IsConst := id

/-- A fresh name is no public constant. -/
theorem isConst_fresh (n : Nat) : ¬ (GTerm.fresh (TSig := TSig) (V := Empty) n).IsConst := id

grind_pattern [tamalean_leaf] isFresh_func => (GTerm.func f args).IsFresh
grind_pattern [tamalean_leaf] isFresh_const => (GTerm.const (TSig := TSig) (V := Empty) c).IsFresh
grind_pattern [tamalean_leaf] isConst_func => (GTerm.func f args).IsConst
grind_pattern [tamalean_leaf] isConst_fresh => (GTerm.fresh (TSig := TSig) (V := Empty) n).IsConst

/-- No term is both a fresh name and a public one: the two sorts of a term whose head the leaf
does not give, as the realization states them (`IsFresh`, `IsConst`, for the sort conditions
and the sorted quantifiers alike). -/
theorem isFresh_isConst {t : GTerm TSig} (hf : t.IsFresh) (hc : t.IsConst) : False :=
  hf.not_const hc

grind_pattern [tamalean_leaf] isFresh_isConst => t.IsFresh, t.IsConst

end Sorts

/-! ## Symbols -/

attribute [tamalean_leaf] Subtype.mk.injEq Decl.mk.injEq

/-! ## Time points -/

/-- No step lies strictly between `a` and `b` (`Constraint.adjacent`):
as arithmetic.  The prelude applies it to every adjacency of a leaf. -/
theorem adjacent_le {a b : Nat} (h : ∀ k, ¬ a < k ∨ ¬ k < b) : b ≤ a + 1 := by
  rcases h (a + 1) with h | h <;> omega

/-- **A node's time point is a position of the trace**, which a leaf with a last position
(`Constraint.last`, `#L + 1 = dt.length`) compares it with. -/
theorem nodeAt_lt {T : GTheory Sig} {dt : GDetailedTrace Sig} {r : GLawfulProtocolRule Sig}
    {vals : List (TermMetaId × Sig.GTerm)} {i : Nat} (h : NodeAt T dt r vals i) :
    i < dt.length :=
  h.1

grind_pattern [tamalean_leaf] nodeAt_lt => NodeAt T dt r vals i

/-- **An observed action's time point is a position of the trace.** -/
theorem actionAtIdx_lt {dt : GDetailedTrace Sig} {a : GAction Sig} {i : Nat}
    (h : dt.actionAtIdx a i) : i < dt.length :=
  h.1

grind_pattern [tamalean_leaf] actionAtIdx_lt => dt.actionAtIdx a i

/-! ## Fresh names -/

/-- Two steps that consume one `Fr t` are one step. -/
theorem linPrem_fr_unique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hff : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTerm} {i j : Nat} (hi : LinPremAt dt (.Fr t) i) (hj : LinPremAt dt (.Fr t) j) :
    i = j := by
  obtain ⟨hi, hci⟩ := hi
  obtain ⟨hj, hcj⟩ := hj
  exact fresh_consumed_unique hff htr hfu hi hj hci hcj

grind_pattern [tamalean_leaf] linPrem_fr_unique =>
  registry.frFromFresh, registry.DetailedTraces dt, LinPremAt dt (GFact.Fr t) i,
    LinPremAt dt (GFact.Fr t) j

/-- Two steps that log one built-in `Fresh t` are one step (trace validity). -/
theorem fresh_act_unique {dt : GDetailedTrace Sig} (hfu : dt.FreshUnique) {t : Sig.GTerm}
    {i j : Nat} (hi : dt.actionAtIdx (.Fresh t) i) (hj : dt.actionAtIdx (.Fresh t) j) : i = j :=
  hfu t i j hi hj

grind_pattern [tamalean_leaf] fresh_act_unique =>
  dt.FreshUnique, dt.actionAtIdx (GAction.Fresh t) i, dt.actionAtIdx (GAction.Fresh t) j

/-! ## What the redundancy criteria give -/

/-- On the traces the criteria keep, a `KU` is logged once (N5↑). -/
theorem ku_unique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR : GDetailedTrace Sig → Prop}
    (hk : KUUnique registry NR) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) (hn : NR dt) {u : Sig.GTerm} {i j : Nat}
    (hi : dt.actionAtIdx (.KU u) i) (hj : dt.actionAtIdx (.KU u) j) : i = j := by
  obtain ⟨hi, hui⟩ := hi
  obtain ⟨hj, huj⟩ := hj
  exact hk dt ⟨htr, hfu⟩ hn i j hi hj u hui huj

grind_pattern [tamalean_leaf] ku_unique =>
  KUUnique registry NR, registry.DetailedTraces dt, dt.actionAtIdx (GAction.KU u) i,
    dt.actionAtIdx (GAction.KU u) j

/-- On the traces the criteria keep, a `KD` is concluded once (N5↓). -/
theorem kd_unique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR : GDetailedTrace Sig → Prop}
    (hk : KDUnique registry NR) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) (hn : NR dt) {u : Sig.GTerm} {i j : Nat}
    (hi : ConcAt dt (.KD u) i) (hj : ConcAt dt (.KD u) j) : i = j := by
  obtain ⟨hi, hui⟩ := hi
  obtain ⟨hj, huj⟩ := hj
  exact hk dt ⟨htr, hfu⟩ hn i j hi hj u hui huj

grind_pattern [tamalean_leaf] kd_unique =>
  KDUnique registry NR, registry.DetailedTraces dt, ConcAt dt (GFact.KD u) i,
    ConcAt dt (GFact.KD u) j

/-- On the traces the criteria keep, a `KD` is concluded before the `KU` of the same message is
logged (N6). -/
theorem kd_before_ku {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR : GDetailedTrace Sig → Prop}
    {heads : List (Sig.FunSym × Nat)} (hk : KDBeforeKU registry NR heads)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) {u : Sig.GTerm} {i j : Nat}
    (hi : ConcAt dt (.KD u) i) (hj : dt.actionAtIdx (.KU u) j) : i < j := by
  obtain ⟨hi, hui⟩ := hi
  obtain ⟨hj, huj⟩ := hj
  exact (hk dt ⟨htr, hfu⟩ hn i j hi hj u hui huj).1

grind_pattern [tamalean_leaf] kd_before_ku =>
  KDBeforeKU registry NR heads, registry.DetailedTraces dt, ConcAt dt (GFact.KD u) i,
    dt.actionAtIdx (GAction.KU u) j

/-! ## The carrier's laws, for terms over atoms -/

/-- A fresh name or a public constant. -/
def AtomT {TSig : GTermSignature} (t : GTerm TSig) : Prop := t.IsFresh ∨ t.IsConst

theorem atomT_of_fresh {TSig : GTermSignature} {t : GTerm TSig} (h : t.IsFresh) : AtomT t :=
  .inl h

theorem atomT_const {TSig : GTermSignature} (c : String) : AtomT (GTerm.const (TSig := TSig) (V := Empty) c) :=
  .inr trivial

grind_pattern [tamalean_leaf] atomT_of_fresh => AtomT t
grind_pattern [tamalean_leaf] atomT_const => AtomT (GTerm.const (TSig := TSig) (V := Empty) c)

/-- **The alien-head law over atoms**: a symbol of the theory applied to two atoms does not
normalize to an application of a symbol foreign to the theory (`GTheory.alienOpaque_sound`,
with the atoms the carrier fixes, `GTheory.atomsFixed`).  The argument of the closer
`sortedClash`, as a lemma.  Not in the lemma set: `grind` gets it as `alien_head2_lin`, about one
term. -/
theorem alien_head2 {T : GTheory Sig} {f g : Sig.FunSym} {a b : Sig.GTerm} {bs : List Sig.GTerm}
    (hf : T.alienOpaque f = false) (hg : T.alienOpaque g = true)
    (ha : AtomT a) (hb : AtomT b) (h : T.normTerm (.func f [a, b]) = .func g bs) : False := by
  obtain ⟨x, hx, hsub⟩ := T.alienOpaque_sound f [a, b] (by simp [hf]) g bs h (by simp [hg])
  have hatoms := T.atomsFixed
  have key : ∀ x : Sig.GTerm, AtomT x → ¬ (GTerm.func g bs).IsSubterm (T.normTerm x) := by
    intro x hx hs
    rcases x with e | n | c | _
    · exact e.elim
    · rw [hatoms.1] at hs; cases hs
    · rw [hatoms.2] at hs; cases hs
    · rcases hx with hx | hx <;> exact hx.elim
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  exacts [key _ ha hsub, key _ hb hsub]

/-- Whether a term is an application of a symbol foreign to the theory (`GTheory.alienOpaque`). -/
def alienHead (T : GTheory Sig) : Sig.GTerm → Bool
  | .func g _ => T.alienOpaque g
  | _ => false

theorem alienHead_func (T : GTheory Sig) (g : Sig.FunSym) (bs : List Sig.GTerm) :
    alienHead T (.func g bs) = T.alienOpaque g := rfl

/-- **The alien-head law over atoms, about one term**: `alien_head2` as a fact about
`T.normTerm (.func f [a, b])` alone, which `alienHead_func` reads off a constructor application
in its class.  As a `grind` lemma, `alien_head2` needs two patterns, `T.normTerm (.func f [a, b])`
and `.func g bs`, which match every pair of a realized application and a constructor
application, equal or not: on the larger Diffie–Hellman leaves that made most of `grind`'s
instances, a number quadratic in the leaf.  This one has one pattern. -/
theorem alien_head2_lin {T : GTheory Sig} {f : Sig.FunSym} {a b : Sig.GTerm}
    (hf : T.alienOpaque f = false) (ha : AtomT a) (hb : AtomT b) :
    alienHead T (T.normTerm (.func f [a, b])) = false := by
  generalize ht : T.normTerm (.func f [a, b]) = t
  match t, ht with
  | .func g bs, ht =>
      cases hg : T.alienOpaque g
      · simp [alienHead, hg]
      · exact (alien_head2 hf hg ha hb ht).elim
  | .fresh _, _ => rfl
  | .const _, _ => rfl

grind_pattern [tamalean_leaf] alienHead_func => alienHead T (GTerm.func g bs)
grind_pattern [tamalean_leaf] alien_head2_lin => T.normTerm (GTerm.func f [a, b])

/-- **The weak freshness law over atoms**: an application of any symbol to two atoms normalizes
to a fresh name only if it is one of the two atoms (`GTheory.normFreshOccurs`, every carrier's
law, with the atoms the carrier fixes, `GTheory.atomsFixed`).  So `'g'^~y` is no fresh name, in
every theory: the argument of `openSortClash`, the half of the closer `atomDistinctClash` about
sort conditions, as a lemma. -/
theorem norm2_fresh {T : GTheory Sig} {f : Sig.FunSym} {a b : Sig.GTerm}
    (ha : AtomT a) (hb : AtomT b) (h : (T.normTerm (.func f [a, b])).IsFresh) :
    T.normTerm (.func f [a, b]) = a ∨ T.normTerm (.func f [a, b]) = b := by
  have hatoms := T.atomsFixed
  have key : ∀ (n : Nat) (x : Sig.GTerm), AtomT x →
      (GTerm.fresh n).IsSubterm (T.normTerm x) → GTerm.fresh n = x := by
    intro n x hx hs
    rcases x with e | m | c | _
    · exact e.elim
    · rw [hatoms.1] at hs; cases hs; rfl
    · rw [hatoms.2] at hs; cases hs
    · rcases hx with hx | hx <;> exact hx.elim
  generalize ht : T.normTerm (.func f [a, b]) = t at h ⊢
  rcases t with e | n | c | _
  · exact e.elim
  · obtain ⟨x, hx, hsub⟩ := T.normFreshOccurs f [a, b] n ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl (key n _ ha hsub)
    · exact .inr (key n _ hb hsub)
  · exact h.elim
  · exact h.elim

grind_pattern [tamalean_leaf] norm2_fresh => (T.normTerm (GTerm.func f [a, b])).IsFresh

/-- **An application at a symbol the carrier normalizes argument-wise** is the application to
the normal forms of its arguments (`GTheory.argwise_sound`), with the flag the prelude states on a
leaf of a group conflict (`Leaf.argwiseFacts`): a theory's lemma on the degrees of a product reads
the normal forms of its factors, and the realization keeps such a factor as a constructor tree.
Unary, binary and ternary, as the leaves have them. -/
theorem norm_argwise1 {T : GTheory Sig} {f : Sig.FunSym} (hf : T.argwise f = true)
    (a : Sig.GTerm) : T.normTerm (.func f [a]) = .func f [T.normTerm a] :=
  T.argwise_sound f hf [a]

theorem norm_argwise2 {T : GTheory Sig} {f : Sig.FunSym} (hf : T.argwise f = true)
    (a b : Sig.GTerm) : T.normTerm (.func f [a, b]) = .func f [T.normTerm a, T.normTerm b] :=
  T.argwise_sound f hf [a, b]

theorem norm_argwise3 {T : GTheory Sig} {f : Sig.FunSym} (hf : T.argwise f = true)
    (a b c : Sig.GTerm) :
    T.normTerm (.func f [a, b, c]) = .func f [T.normTerm a, T.normTerm b, T.normTerm c] :=
  T.argwise_sound f hf [a, b, c]

grind_pattern [tamalean_leaf] norm_argwise1 => T.argwise f, T.normTerm (GTerm.func f [a])
grind_pattern [tamalean_leaf] norm_argwise2 => T.argwise f, T.normTerm (GTerm.func f [a, b])
grind_pattern [tamalean_leaf] norm_argwise3 => T.argwise f, T.normTerm (GTerm.func f [a, b, c])

/-- Normalization is idempotent: a normal form that an equation of the leaf puts under
`T.normTerm` is itself. -/
theorem norm_idem {T : GTheory Sig} (t : Sig.GTerm) : T.normTerm (T.normTerm t) = T.normTerm t :=
  T.normTerm_idempotent t

grind_pattern [tamalean_leaf] norm_idem => T.normTerm (T.normTerm t)

/-! ## The occurs check, as arithmetic on sizes -/

section Sizes

variable {TSig : GTermSignature} [Destructors TSig]

theorem size_arg1 (f : TSig.FunSym) (a : GTerm TSig) : sizeOf a < sizeOf (GTerm.func f [a]) := by
  simp; omega

theorem size_arg2_1 (f : TSig.FunSym) (a b : GTerm TSig) :
    sizeOf a < sizeOf (GTerm.func f [a, b]) := by
  simp; omega

theorem size_arg2_2 (f : TSig.FunSym) (a b : GTerm TSig) :
    sizeOf b < sizeOf (GTerm.func f [a, b]) := by
  simp; omega

grind_pattern [tamalean_leaf] size_arg1 => GTerm.func f [a]
grind_pattern [tamalean_leaf] size_arg2_1 => GTerm.func f [a, b]
grind_pattern [tamalean_leaf] size_arg2_2 => GTerm.func f [a, b]

end Sizes

end Tamalean.Metatheory.Refutation.Leaf
