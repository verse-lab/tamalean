module

public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyForbidden
public import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
public import Tamalean.Metatheory.Proof.Checker.RedundancySlices
public import Tamalean.Engine.Theory.NormalFormShapes

/-!
# A subset of Tamarin's normal-form tests, and the criteria over any theory modulo two closures

A model over a theory gets the built-in criteria (`Builtin.criteria`) with normal deduction by a
subset of Tamarin's normal-form tests (`deduction`), once two closures of the known terms that the
criteria's eliminations take from a theory are proved (`ClosureGap` and `OrderGap`), besides fresh
names' check of the rules and the carrier's construction laws.  With them, a bridgeable formula
holds on every trace exactly when it holds on the traces the criteria keep
(`Requirements.holds_iff`).

**The tests** (`deduction`) read nothing of the theory but its carrier, its symbols and the
pairs `notFollows` at which a symbol does not follow another:

* **a normal application** (`normalApp`) is its own normal form up to the arrangement of the
  arguments of an associative-commutative symbol (`GTheory.acCanon`): Tamarin's normal-form
  condition N1 on constructions;
* **an admitted deconstruction** (`admits`) reads `KD` of a term on the layer, not at the second
  argument of a commutative symbol, and concludes an application that is not normal;
* **a deconstruction at the first argument of `h` reads what one at the first argument of `g`
  concluded only where `h` follows `g`**: for instance, two in a row at an associative symbol are
  one, with the product (or sum) of their keys (the pairs of deconstructions, Tamarin's
  `forbiddenEdge`).

The forbidden patterns run one test (`patterns`): no deconstruction at a theory symbol reads
`KD` of a term off the layer, such as a fresh name or `pk(~k)`.

**Tamarin's other conditions** come from the other built-in criteria, or are not there yet.
Pairing gives N2, the merges N5, and deconstruction before construction with fresh names N6 and
the forbidden-`KD` condition; its ordering also closes Tamarin's forbidden chains (N6′,
`hasForbiddenChain`).  Forbidden exponentiation (N7) keeps every trace here, and nothing bounds
chains of deconstructions at a user's equations (N12).

**The cores.**  The closure is proved for a normal application and for one with an argument an
admitted deconstruction may read as `KD` (`closureGap_of_core`), whatever the theory; its core
(`ClosureCore`) is the rest.  Likewise the closure of deconstruction before construction is proved
where the deconstruction may be taken as it is (`orderGap_of_core`), and `OrderCore` is the rest.
A theory proves its cores, as a closure at each symbol stated once for normal deduction and for
what the first pass keeps (`Mode`, `Mode.plain`, `Mode.kept`), from what it reads of the registry
at its own symbols (`Local`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests -/

section Tests

variable (T : GTheory Sig) (inT : Sig.FunSym → Bool)

export Tamalean.Engine.Theories.NormalForm (normalApp argsAt admits)

/-- **Normal deduction over a theory**: of Tamarin's normal-form tests, N1 on constructions and
the pairs `notFollows` at which a symbol does not follow another. -/
def deduction (notFollows : List (Sig.FunSym × Sig.FunSym)) : TheoryDeduction Sig where
  inT := inT
  normalApp := normalApp T
  admits := admits T inT
  notFollows := notFollows

end Tests

section Laws

variable {T : GTheory Sig} {inT : Sig.FunSym → Bool}

/-- A normal application at a theory symbol concludes a term on the layer: the canonical
arrangement keeps the root (`ACCanonical.head`). -/
theorem onLayer_of_normalApp {g : Sig.FunSym} {args : List Sig.GTerm} (hg : inT g = true)
    (h : normalApp T g args = true) : onLayer inT (T.normTerm (.func g args)) = true := by
  simp only [normalApp, decide_eq_true_eq] at h
  obtain ⟨bs, hbs⟩ := T.acCanon_law.head g args
  rw [h, hbs]
  simpa [onLayer] using hg

/-- An application that is its own normal form is normal: a normal form is its own canonical
arrangement (`ACCanonical.normal`). -/
theorem normalApp_of_normal {g : Sig.FunSym} {args : List Sig.GTerm}
    (h : T.normTerm (.func g args) = .func g args) : normalApp T g args = true := by
  have hc := T.acCanon_law.normal (.func g args)
  rw [h] at hc
  simp only [normalApp, decide_eq_true_eq]
  rw [h, hc]

/-- No deconstruction is admitted at the second argument of a commutative symbol. -/
theorem admits_one_comm {g : Sig.FunSym} (hg : g ∈ T.commutative) (t : Sig.GTerm)
    (keys : List Sig.GTerm) : admits T inT g 1 t keys = false := by
  simp [admits, hg]

/-- No deconstruction is admitted of a term off the layer. -/
theorem admits_of_offLayer {g : Sig.FunSym} {i : Nat} {t : Sig.GTerm}
    (h : onLayer inT t = false) (keys : List Sig.GTerm) : admits T inT g i t keys = false := by
  simp [admits, h]

end Laws

/-- **The tests on the patterns of a context**: no deconstruction at a theory symbol reads `KD`
of a term off the layer (`offLayerPattern`, normal construction's test: a term the context sorts,
an application of a constructor outside the theory, such as `pk(~k)`). -/
def patterns (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hn : NormalConstruction.Requirements registry) (nf : List (Sig.FunSym × Sig.FunSym)) :
    NormalDeduction.PatternTests registry (deduction registry.theory hn.inT nf) where
  never := constFalse₂
  unadmitted := Tamalean.Engine.Theories.NormalForm.unadmitted registry.theory hn.inT
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound h := absurd h Bool.false_ne_true
  unadmitted_sound hs h keys := admits_of_offLayer (offLayerPattern_sound hn hs h) keys
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-! ## The gaps -/

section Gaps

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : TheoryDeduction Sig)

/-- **`ClosureGap`, the closure of normal deduction**: from a run that meets the criterion and derives
nothing twice, in which the normal arguments of an application of a theory symbol are known,
a block of steps that keep the criterion makes the application's normal form known
(`TheoryClosure`). -/
def ClosureGap : Prop := Nonempty (TheoryClosure registry D)

/-- **`OrderGap`, the closure of deconstruction before construction**: for an admitted deconstruction
at a theory symbol whose keys the run has as `KU` and whose `KD` premise it knows, but not its
conclusion, a block of steps that keep the criteria makes the conclusion known as `KU`
(`DeductionOrder.OrderClosure`, with blocks that may have steps some step may not follow, and no
forbidden step). -/
def OrderGap (heads : List (TransparentHead registry)) : Prop :=
  ∃ block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig,
    ∀ {fresh : Bool} {acc : GDetailedTrace Sig} {t : GState Sig} {st : GStep Sig}
      {g : Sig.FunSym} {i : Nat}, (fresh = true → DeductionOrder.FreshFacts registry D) →
      GSteps registry initialState acc t → DeductionOrder.Kept registry D heads fresh acc →
      DerivedOnce acc →
      st.theory = registry.theory → D.inT g = true → i < Sig.funArity g →
      st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i → AdmittedDeconstruction D st →
      (∀ k < Sig.funArity g, k ≠ i →
        GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) →
      Known t (registry.theory.normTerm (st.valuation ⟨i⟩)) →
      ¬ Known t (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) →
      ∃ t', DeductionOrder.GrowsBy registry D heads true fresh acc t (block fresh acc st) t' ∧
        GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
          t'.persistent

variable {registry D}

/-- The closure of `ClosureGap`. -/
def theoryClosure (h : ClosureGap registry D) : TheoryClosure registry D :=
  ⟨h.elim fun c => c.exists_block⟩

/-- The closure of `OrderGap`. -/
def orderClosure {heads : List (TransparentHead registry)}
    (h : OrderGap registry D heads) : DeductionOrder.OrderClosure registry D heads where
  unfollowed := true
  exists_block := ⟨Classical.choose h, by
    intro fresh acc t st g i hF hacc hk honce hth hg hi hrule hadm hkeys hprem hnk
    refine Classical.choose_spec h hF hacc hk honce hth hg hi hrule hadm hkeys ?_ hnk
    rcases hprem with ⟨h₁, -⟩ | ⟨-, -, h₂⟩ | ⟨-, h₃, -⟩
    · exact .inl h₁
    · exact h₂
    · cases h₃⟩

end Gaps

/-! ### `ClosureGap`, reduced to its core

Two cases of the closure are proved, for any tests: a normal application (`coerce` the arguments,
then the construction) and an application with an argument the run has as `KD` that an admitted
deconstruction may read (`UsableKD`: `coerce` the arguments, then the deconstruction).  What is
left is the core (`ClosureCore`): an application that is not normal and has no such argument
(`closureGap_of_core`). -/

section Core

open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff)

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : TheoryDeduction Sig)

/-- **The argument at position `i` may be read as `KD`**: a step of `acc` concluded `KD` of it,
the deconstruction at `i` is admitted, and, at the first position, no step of `acc` that it may
not follow concluded it. -/
def UsableKD (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) (i : Nat) :
    Prop :=
  i < Sig.funArity g ∧ kdConcludedIn acc (argVal args ⟨i⟩) = true ∧
    D.admits g i (registry.theory.normTerm (argVal args ⟨i⟩))
      (((List.range (Sig.funArity g)).erase i).map fun k =>
        registry.theory.normTerm (argVal args ⟨k⟩)) = true ∧
    (i = 0 → ∀ p ∈ D.notFollows, p.2 = g → ∀ a ∈ acc,
      a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
        GFact.KD (registry.theory.normTerm (argVal args ⟨0⟩)) ∉ a.conclusion)

/-- **The core of `ClosureGap`**: the closure for an application that is not normal and has no argument
an admitted deconstruction may read as `KD`.  (The block depends on the run alone, which
determines the state it ends in.) -/
def ClosureCore : Prop :=
  ∀ (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm),
    ∃ blk : GDetailedTrace Sig, ∀ {t : GState Sig}, GSteps registry initialState acc t →
      normalDeduction D acc → DerivedOnce acc → D.inT g = true →
      args.length = Sig.funArity g →
      (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
      ¬ Known t (registry.theory.normTerm (.func g args)) →
      D.normalApp g args = false → (∀ i, ¬ UsableKD registry D acc g args i) →
      ∃ t', Extends registry D acc t blk t' ∧
        Known t' (registry.theory.normTerm (.func g args))

variable {registry D}

/-- **`coerce` a list of known terms where needed**: every later run is extended to one with `KU`
of each. -/
theorem coerceAll_extends (hco : AttackerRules.coerce Sig ∈ registry.rules)
    {acc : GDetailedTrace Sig} {t : GState Sig} (hacc : GSteps registry initialState acc t) :
    ∀ (vs : List Sig.GTerm), (∀ v ∈ vs, Known t v) → ∀ {cur : GDetailedTrace Sig}
      {t₁ : GState Sig}, normalDeduction D cur → t.persistent ⊆ t₁.persistent →
      ∃ t', Extends registry D cur t₁ (vs.flatMap (coerceTo registry acc)) t' ∧
        ∀ v ∈ vs, GFact.KU v ∈ t'.persistent
  | [], _, _, t₁, hcur, _ => ⟨t₁, Extends.refl hcur t₁, fun _ h => absurd h List.not_mem_nil⟩
  | v :: vs, hk, _, _, hcur, hsub => by
      obtain ⟨t₂, h₁, hv⟩ := coerceTo_extends (D := D) hco hacc (hk v (by simp)) hcur hsub
      obtain ⟨t₃, h₂, hvs⟩ := coerceAll_extends hco hacc vs (fun w hw => hk w (by simp [hw]))
        h₁.criterion (fun _ h => h₁.le.2 (hsub h))
      refine ⟨t₃, by simpa only [List.flatMap_cons] using h₁.trans h₂, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h₂.le.2 hv
      · exact hvs w hw

/-- The value of a list of arguments at a position below its length. -/
theorem argVal_lt {args : List Sig.GTerm} {k : Nat} (hk : k < args.length) :
    argVal args ⟨k⟩ = args[k] := by
  simp [argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

variable (registry D)

/-- **The second argument of a commutative symbol may be read as `KD`**: the application of
`g` to the arguments swapped has a usable first argument. -/
def SwapUsable (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) : Prop :=
  g ∈ registry.theory.commutative ∧ ∃ a b, args = [a, b] ∧ UsableKD registry D acc g [b, a] 0

/-- **The core of `ClosureGap` without the swapped case, at the symbols of `P`**: as `ClosureCore`,
where no argument may be read as `KD` even after swapping the arguments of a commutative
symbol. -/
def ClosureCoreSwapAt (P : Sig.FunSym → Prop) : Prop :=
  ∀ (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm), P g →
    ∃ blk : GDetailedTrace Sig, ∀ {t : GState Sig}, GSteps registry initialState acc t →
      normalDeduction D acc → DerivedOnce acc → D.inT g = true →
      args.length = Sig.funArity g →
      (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
      ¬ Known t (registry.theory.normTerm (.func g args)) →
      D.normalApp g args = false → (∀ i, ¬ UsableKD registry D acc g args i) →
      ¬ SwapUsable registry D acc g args →
      ∃ t', Extends registry D acc t blk t' ∧
        Known t' (registry.theory.normTerm (.func g args))

/-- **The core of `ClosureGap` without the swapped case**, at every symbol. -/
abbrev ClosureCoreSwap : Prop := ClosureCoreSwapAt registry D fun _ => True

variable {registry D}

/-! #### Runs are deterministic, so a block is chosen state by state -/

/-- The state after a transition. -/
theorem transition_eq_next {s t : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st t) :
    t = ⟨s.linear - filterLinear st.premise + filterLinear st.conclusion,
      s.persistent ∪ filterPersistent st.conclusion⟩ := by
  cases h
  simp only [Multiset.add_sub_cancel_right]

/-- **Runs are deterministic**: a run from a state ends in one state. -/
theorem steps_functional {s : GState Sig} :
    ∀ {dt : GDetailedTrace Sig} {t t' : GState Sig},
      GSteps registry s dt t → GSteps registry s dt t' → t = t' := by
  intro dt
  induction dt using List.reverseRecOn with
  | nil => intro t t' h h'; rw [h.nil_inv, h'.nil_inv]
  | append_singleton dt st ih =>
      intro t t' h h'
      obtain ⟨u, hu, hut⟩ := h.snoc_inv
      obtain ⟨u', hu', hut'⟩ := h'.snoc_inv
      obtain rfl := ih hu hu'
      rw [transition_eq_next hut, transition_eq_next hut']

/-- A run split in two: its first part runs to some state, from which the second runs. -/
theorem steps_split {s : GState Sig} (dt₁ : GDetailedTrace Sig) :
    ∀ {dt₂ : GDetailedTrace Sig} {u : GState Sig}, GSteps registry s (dt₁ ++ dt₂) u →
      ∃ m, GSteps registry s dt₁ m ∧ GSteps registry m dt₂ u := by
  intro dt₂
  induction dt₂ using List.reverseRecOn with
  | nil => intro u h; exact ⟨u, by simpa using h, .refl u⟩
  | append_singleton dt₂ st ih =>
      intro u h
      rw [← List.append_assoc] at h
      obtain ⟨v, hv, hvu⟩ := h.snoc_inv
      obtain ⟨m, hm, hmv⟩ := ih hv
      exact ⟨m, hm, .ext hmv hvu⟩

variable (registry D) in
/-- **A block extends the run `acc`, which ends in `t`, to one that knows `g(args)↓`.** -/
def Closes (acc : GDetailedTrace Sig) (t : GState Sig) (g : Sig.FunSym)
    (args : List Sig.GTerm) : Prop :=
  ∃ blk t', Extends registry D acc t blk t' ∧
    Known t' (registry.theory.normTerm (.func g args))

/-- **A block for each state the run ends in, under hypotheses `H` on it, is a block for the
run.** -/
theorem exists_block_of {acc : GDetailedTrace Sig} {g : Sig.FunSym} {args : List Sig.GTerm}
    {H : GState Sig → Prop}
    (h : ∀ t, GSteps registry initialState acc t → H t → Closes registry D acc t g args) :
    ∃ blk, ∀ t, GSteps registry initialState acc t → H t →
      ∃ t', Extends registry D acc t blk t' ∧
        Known t' (registry.theory.normTerm (.func g args)) := by
  by_cases hex : ∃ t, GSteps registry initialState acc t ∧ H t
  · obtain ⟨t, ht, hH⟩ := hex
    obtain ⟨blk, t', he, hk⟩ := h t ht hH
    refine ⟨blk, fun t₁ ht₁ _ => ?_⟩
    obtain rfl := steps_functional ht ht₁
    exact ⟨t', he, hk⟩
  · exact ⟨[], fun t ht hH => absurd ⟨t, ht, hH⟩ hex⟩

/-- A known application closes with no block. -/
theorem closes_of_known {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym}
    {args : List Sig.GTerm} (hnd : normalDeduction D acc)
    (h : Known t (registry.theory.normTerm (.func g args))) : Closes registry D acc t g args :=
  ⟨[], t, Extends.refl hnd t, h⟩

/-- A `coerce` is no deconstruction at a theory symbol: a block of `coerce`s after the run adds
none whose `KD` a later deconstruction may not read. -/
private theorem not_kdTheory_of_coerceTo {cur : GDetailedTrace Sig} {vs : List Sig.GTerm}
    {x : GStep Sig} {g : Sig.FunSym} {i : Nat} (hx : x ∈ vs.flatMap (coerceTo registry cur))
    (hr : x.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i) : False := by
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hx
  unfold coerceTo at hv
  split at hv
  · cases hv
  · rw [List.mem_singleton] at hv
    subst hv
    exact coerce_ne_kdTheoryRule hr

section Cases

variable (hn : NormalConstruction.Requirements registry) (hD : D.inT = hn.inT)
  {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm}
  (hacc : GSteps registry initialState acc t) (hnd : normalDeduction D acc) (hg : D.inT g = true)
  (hlen : args.length = Sig.funArity g)
  (hargs : ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
include hn hD hacc hnd hg hlen hargs

/-- **A normal application closes**: a `coerce` of each argument, then the construction. -/
theorem closes_of_normal (hN : D.normalApp g args = true) : Closes registry D acc t g args := by
  have hgd := hn.not_destructor (hD ▸ hg)
  have hnorm : ∀ v ∈ args, registry.theory.normTerm v = v := fun v hv => (hargs v hv).1
  obtain ⟨t₁, h₁, hKU⟩ := coerceAll_extends (D := D) hn.coerce_mem hacc args
    (fun v hv => (hargs v hv).2) hnd (fun _ h => h)
  obtain ⟨_, _, _, hs⟩ := hn.split
  obtain ⟨t₂, h₂, hres⟩ := Extends.construction (D := D) (kuApply_mem_of_split hs hgd)
    h₁.criterion hlen (t := t₁) (fun a ha => by rw [hnorm a ha]; exact hKU a ha)
    (fun _ => by
      rw [show args.map registry.theory.normTerm = args from
        (List.map_congr_left hnorm).trans (List.map_id args)]
      exact hN)
  exact ⟨_, t₂, h₁.trans h₂, .inl hres⟩

/-- **An application with an argument an admitted deconstruction may read is derived as `KD`**:
a `coerce` of each argument, then the deconstruction, the block's one deconstruction at a theory
symbol. -/
theorem usable_block {i : Nat} (hU : UsableKD registry D acc g args i) :
    ∃ blk t', Extends registry D acc t blk t' ∧
      GFact.KD (registry.theory.normTerm (.func g args)) ∈ t'.persistent ∧
      ∀ st ∈ blk, ∀ g' i', st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g' i' → g' = g := by
  have hgT : hn.inT g = true := hD ▸ hg
  have hgd := hn.not_destructor hgT
  have hnorm : ∀ v ∈ args, registry.theory.normTerm v = v := fun v hv => (hargs v hv).1
  obtain ⟨t₁, h₁, hKU⟩ := coerceAll_extends (D := D) hn.coerce_mem hacc args
    (fun v hv => (hargs v hv).2) hnd (fun _ h => h)
  obtain ⟨hi, hkd, hadm, hnf⟩ := hU
  have hiL : i < args.length := hlen ▸ hi
  have hKD : GFact.KD (argVal args ⟨i⟩) ∈ t.persistent := (kd_mem_iff hacc).mpr hkd
  rw [argVal_lt hiL] at hKD
  obtain ⟨t₂, h₂, hres⟩ := Extends.deconstruction (D := D)
    (hn.kdTheory_mem hgT hgd hi) h₁.criterion hlen hi (t := t₁)
    (fun k hk => by
      rw [hnorm _ (List.getElem_mem hk)]
      split
      · subst k; exact h₁.le.2 hKD
      · exact hKU _ (List.getElem_mem hk))
    hadm (fun h0 p hp hpg a ha hr => by
      rcases List.mem_append.mp ha with ha | ha
      · exact hnf h0 p hp hpg a ha hr
      · exact (not_kdTheory_of_coerceTo ha hr).elim)
  refine ⟨_, t₂, h₁.trans h₂, hres, fun st hst g' i' hr => ?_⟩
  rcases List.mem_append.mp hst with hst | hst
  · exact (not_kdTheory_of_coerceTo hst hr).elim
  · rw [List.mem_singleton.mp hst] at hr
    exact (kdTheoryRule_inj hi hr).1.symm

/-- **An application with an argument an admitted deconstruction may read closes**: a `coerce`
of each argument, then the deconstruction. -/
theorem closes_of_usable {i : Nat} (hU : UsableKD registry D acc g args i) :
    Closes registry D acc t g args := by
  obtain ⟨blk, t', he, hk, -⟩ := usable_block hn hD hacc hnd hg hlen hargs hU
  exact ⟨blk, t', he, .inr hk⟩

/-- **The swapped case closes**: the deconstruction at the first argument of the swapped
application, whose normal form is the application's. -/
theorem closes_of_swap (hS : SwapUsable registry D acc g args) :
    Closes registry D acc t g args := by
  have hgT : hn.inT g = true := hD ▸ hg
  have hgd := hn.not_destructor hgT
  obtain ⟨hcomm, a, b, rfl, hi, hkd, hadm, hsing⟩ := hS
  have ha := hargs a (by simp)
  have hb := hargs b (by simp)
  obtain ⟨t₁, h₁, hKU⟩ := coerceAll_extends (D := D) hn.coerce_mem hacc [a, b]
    (fun v hv => (hargs v hv).2) hnd (fun _ h => h)
  have hKDb : GFact.KD b ∈ t.persistent := (kd_mem_iff hacc).mpr hkd
  obtain ⟨t₂, h₂, hres⟩ := Extends.deconstruction (D := D) (args := [b, a])
    (hn.kdTheory_mem hgT hgd hi) h₁.criterion (by simpa using hlen) hi (t := t₁)
    (fun k hk => by
      have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk2 with rfl | rfl
      · simpa [hb.1] using h₁.le.2 hKDb
      · simpa [ha.1] using hKU a (by simp))
    hadm
    (fun h0 p hp hpg x hx hr => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hsing h0 p hp hpg x hx hr
      · exact (not_kdTheory_of_coerceTo hx hr).elim)
  refine ⟨_, t₂, h₁.trans h₂, .inr ?_⟩
  rwa [registry.theory.commutative_sound g hcomm b a] at hres

/-- **The closure from its core**, at one application. -/
theorem closes_of_core (honce : DerivedOnce acc) (hcore : ClosureCore registry D) :
    Closes registry D acc t g args := by
  by_cases hk : Known t (registry.theory.normTerm (.func g args))
  · exact closes_of_known hnd hk
  by_cases hN : D.normalApp g args = true
  · exact closes_of_normal hn hD hacc hnd hg hlen hargs hN
  by_cases hU : ∃ i, UsableKD registry D acc g args i
  · obtain ⟨i, hi⟩ := hU
    exact closes_of_usable hn hD hacc hnd hg hlen hargs hi
  obtain ⟨blk, hb⟩ := hcore acc g args
  obtain ⟨t', he, hk'⟩ := hb hacc hnd honce hg hlen hargs hk (Bool.eq_false_iff.mpr hN)
    (fun i hi => hU ⟨i, hi⟩)
  exact ⟨blk, t', he, hk'⟩

/-- **The closure from its core without the swapped case, at the symbols of `P`**, at one
application at such a symbol. -/
theorem closes_of_coreSwapAt (honce : DerivedOnce acc) {P : Sig.FunSym → Prop}
    (hcore : ClosureCoreSwapAt registry D P) (hP : P g) : Closes registry D acc t g args := by
  by_cases hk : Known t (registry.theory.normTerm (.func g args))
  · exact closes_of_known hnd hk
  by_cases hN : D.normalApp g args = true
  · exact closes_of_normal hn hD hacc hnd hg hlen hargs hN
  by_cases hU : ∃ i, UsableKD registry D acc g args i
  · obtain ⟨i, hi⟩ := hU
    exact closes_of_usable hn hD hacc hnd hg hlen hargs hi
  by_cases hS : SwapUsable registry D acc g args
  · exact closes_of_swap hn hD hacc hnd hg hlen hargs hS
  obtain ⟨blk, hb⟩ := hcore acc g args hP
  obtain ⟨t', he, hk'⟩ := hb hacc hnd honce hg hlen hargs hk (Bool.eq_false_iff.mpr hN)
    (fun i hi => hU ⟨i, hi⟩) hS
  exact ⟨blk, t', he, hk'⟩

end Cases

/-- **`ClosureGap` from its core**: the two proved cases and the core give the closure. -/
theorem closureGap_of_core (hn : NormalConstruction.Requirements registry)
    (hD : D.inT = hn.inT) (hcore : ClosureCore registry D) : ClosureGap registry D := by
  have h : ∀ acc g args, ∃ blk, ∀ t, GSteps registry initialState acc t →
      (normalDeduction D acc ∧ DerivedOnce acc ∧ D.inT g = true ∧
        args.length = Sig.funArity g ∧
        (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) ∧
        ¬ Known t (registry.theory.normTerm (.func g args))) →
      ∃ t', Extends registry D acc t blk t' ∧
        Known t' (registry.theory.normTerm (.func g args)) :=
    fun _ _ _ => exists_block_of fun _ hacc ⟨hnd, honce, hg, hlen, hargs, _⟩ =>
      closes_of_core hn hD hacc hnd hg hlen hargs honce hcore
  refine ⟨⟨fun acc g args => (h acc g args).choose, ?_⟩⟩
  intro acc t g args hacc hnd honce hg hlen hargs hnk
  exact (h acc g args).choose_spec t hacc ⟨hnd, honce, hg, hlen, hargs, hnk⟩

/-- **`ClosureCore` without the swapped case**, which closes as the swapped application. -/
theorem closureCore_of_swap (hn : NormalConstruction.Requirements registry)
    (hD : D.inT = hn.inT) (hcore : ClosureCoreSwap registry D) : ClosureCore registry D := by
  intro acc g args
  obtain ⟨blk, hb⟩ := exists_block_of (registry := registry) (D := D) (acc := acc) (g := g)
    (args := args) (H := fun t => normalDeduction D acc ∧ DerivedOnce acc ∧ D.inT g = true ∧
      args.length = Sig.funArity g ∧
      (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) ∧
      ¬ Known t (registry.theory.normTerm (.func g args)) ∧ D.normalApp g args = false ∧
      ∀ i, ¬ UsableKD registry D acc g args i)
    (fun _ hacc ⟨hnd, honce, hg, hlen, hargs, hnk, hN, hU⟩ => by
      by_cases hS : SwapUsable registry D acc g args
      · exact closes_of_swap hn hD hacc hnd hg hlen hargs hS
      · obtain ⟨blk, hb⟩ := hcore acc g args trivial
        obtain ⟨t', he, hk⟩ := hb hacc hnd honce hg hlen hargs hnk hN hU hS
        exact ⟨blk, t', he, hk⟩)
  exact ⟨blk, fun hacc hnd honce hg hlen hargs hnk hN hU =>
    hb _ hacc ⟨hnd, honce, hg, hlen, hargs, hnk, hN, hU⟩⟩

end Core

/-! ### `OrderGap`, reduced to its core

`OrderGap` is proved, for any tests, where the step may be taken as it is (`OrderUsable`): the run
concluded `KD` of its premise, no step it may not follow concluded it (at the first position),
and, with fresh names, what it concludes has one.  The block is
the deconstruction, then the derivation of `KU` from `KD` (`DeductionOrder.kuFromKD`).  What is
left is the core (`OrderCore`, `orderGap_of_core`). -/

section OrderCore

open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff kuConcludedIn ku_mem_iff)

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : TheoryDeduction Sig)
  (heads : List (TransparentHead registry))

/-- **The deconstruction `st` at `g` and `i` may be taken as it is** after `acc`. -/
def OrderUsable (fresh : Bool) (acc : GDetailedTrace Sig) (st : GStep Sig) (g : Sig.FunSym)
    (i : Nat) : Prop :=
  kdConcludedIn acc (registry.theory.normTerm (st.valuation ⟨i⟩)) = true ∧
    (i = 0 → ∀ p ∈ D.notFollows, p.2 = g → ∀ a ∈ acc,
      a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
        GFact.KD (registry.theory.normTerm (st.valuation ⟨0⟩)) ∉ a.conclusion) ∧
    (fresh = true →
      (registry.theory.normTerm (.func g (constructionArgs st.valuation g))).freshFree = false)

/-- **The core of `OrderGap`**: its closure for a deconstruction that may not be taken as it is.  (The
block depends on the run alone, which determines the state it ends in.) -/
def OrderCore : Prop :=
  ∀ (fresh : Bool) (acc : GDetailedTrace Sig) (st : GStep Sig),
    ∃ blk : GDetailedTrace Sig, ∀ {t : GState Sig} {g : Sig.FunSym} {i : Nat},
      (fresh = true → DeductionOrder.FreshFacts registry D) →
      GSteps registry initialState acc t → DeductionOrder.Kept registry D heads fresh acc →
      DerivedOnce acc → st.theory = registry.theory → D.inT g = true → i < Sig.funArity g →
      st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i → AdmittedDeconstruction D st →
      (∀ k < Sig.funArity g, k ≠ i →
        GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) →
      Known t (registry.theory.normTerm (st.valuation ⟨i⟩)) →
      ¬ Known t (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) →
      ¬ OrderUsable registry D fresh acc st g i →
      ∃ t', DeductionOrder.GrowsBy registry D heads true fresh acc t blk t' ∧
        GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
          t'.persistent

/-- The normalized arguments of a step at `g`. -/
def stepArgs (st : GStep Sig) (g : Sig.FunSym) : List Sig.GTerm :=
  (constructionArgs st.valuation g).map registry.theory.normTerm

variable {registry D heads}

/-- The blocks of the proved case and of the core. -/
noncomputable def orderCoreBlock (hcore : OrderCore registry D heads) (fresh : Bool)
    (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  open Classical in
  if h : ∃ gi : Sig.FunSym × Nat, Sig.isDestructor gi.1 = false ∧ gi.2 < Sig.funArity gi.1 ∧
      st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig gi.1 gi.2 ∧
      OrderUsable registry D fresh acc st gi.1 gi.2 then
    [deconstructionStep registry h.choose.1 h.choose.2 h.choose_spec.1
        (stepArgs registry st h.choose.1)] ++
      DeductionOrder.kuFromKD registry heads fresh
        (acc ++ [deconstructionStep registry h.choose.1 h.choose.2 h.choose_spec.1
          (stepArgs registry st h.choose.1)])
        (registry.theory.normTerm (.func h.choose.1 (stepArgs registry st h.choose.1)))
  else (hcore fresh acc st).choose

/-- **`OrderGap` from its core**: the proved case and the core give the closure. -/
theorem orderGap_of_core (hn : NormalConstruction.Requirements registry) (hD : D.inT = hn.inT)
    (hs : NotFollowsOk D)
    (hcomm : ∀ g ∈ registry.theory.commutative, D.inT g = true →
      ∀ t keys, D.admits g 1 t keys = false)
    (hcore : OrderCore registry D heads) : OrderGap registry D heads := by
  refine ⟨orderCoreBlock hcore, ?_⟩
  intro fresh acc t st g i hF hacc hk honce hth hg hi hrule hadm hkeys hprem hnk
  have hidem := registry.theory.normTerm_idempotent
  have hna : ∀ g, D.inT g = true → registry.theory.argwise g = false :=
    fun g h => hn.not_argwise (hD ▸ h)
  -- the deconstruction itself, at any pair that is the step's
  have key : ∀ (g' : Sig.FunSym) (i' : Nat) (hgd' : Sig.isDestructor g' = false),
      i' < Sig.funArity g' → st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g' i' →
      OrderUsable registry D fresh acc st g' i' →
      ∃ t', DeductionOrder.GrowsBy registry D heads true fresh acc t
        ([deconstructionStep registry g' i' hgd' (stepArgs registry st g')] ++
          DeductionOrder.kuFromKD registry heads fresh
            (acc ++ [deconstructionStep registry g' i' hgd' (stepArgs registry st g')])
            (registry.theory.normTerm (.func g' (stepArgs registry st g')))) t' ∧
        GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
          t'.persistent := by
    intro g' i' hgd' hi' hrule' hU
    obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi' (hrule'.symm.trans hrule)
    obtain ⟨hkd, hsing, hfr⟩ := hU
    have hlen : (stepArgs registry st g').length = Sig.funArity g' := by
      simp [stepArgs, constructionArgs]
    have hval : ∀ k < Sig.funArity g', argVal (stepArgs registry st g') ⟨k⟩ =
        registry.theory.normTerm (st.valuation ⟨k⟩) := fun k hk => by
      rw [argVal_lt (hlen ▸ hk)]
      simp [stepArgs, constructionArgs]
    have hnorm : registry.theory.normTerm (.func g' (stepArgs registry st g')) =
        registry.theory.normTerm (.func g' (constructionArgs st.valuation g')) :=
      registry.theory.normFunc_congr g' _ _
        (by simp [stepArgs, List.map_map, Function.comp_def, hidem])
    have hKD : GFact.KD (registry.theory.normTerm (st.valuation ⟨i'⟩)) ∈ t.persistent :=
      (kd_mem_iff hacc).mpr hkd
    have ha := hadm g' i' hg hi' hrule
    rw [hth] at ha
    -- the step
    obtain ⟨t₁, he, hres⟩ := Extends.deconstruction (D := D)
      (hn.kdTheory_mem (hD ▸ hg) hgd' hi') hk.deduction hlen hi' (t := t)
      (fun k hk' => by
        have hk'' : k < Sig.funArity g' := hlen ▸ hk'
        rw [← argVal_lt hk', hval k hk'', hidem]
        split
        · subst k; exact hKD
        · exact hkeys k hk'' (by assumption))
      (by
        have hks : ((List.range (Sig.funArity g')).erase i').map
            (fun k => registry.theory.normTerm (argVal (stepArgs registry st g') ⟨k⟩)) =
            ((List.range (Sig.funArity g')).erase i').map
              (fun k => registry.theory.normTerm (st.valuation ⟨k⟩)) :=
          List.map_congr_left fun k hk => by
            rw [hval k (List.mem_range.mp (List.mem_of_mem_erase hk)), hidem]
        rw [hks, hval i' hi', hidem]
        exact ha)
      (fun h0 p hp hpg a ha' hra => by
        subst h0
        rw [hval 0 hi', hidem]
        exact hsing rfl p hp hpg a ha' hra)
    have hconc : ∀ u, GFact.KD u ∈ (deconstructionStep registry g' i' hgd'
        (stepArgs registry st g')).conclusion →
        u = registry.theory.normTerm (.func g' (constructionArgs st.valuation g')) := by
      intro u hu
      rw [deconstruction_mem_conclusion
        (st := deconstructionStep registry g' i' hgd' (stepArgs registry st g')) (g := g')
        (i := i') rfl] at hu
      simp only [GFact.KD.injEq] at hu
      rw [hu]
      change registry.theory.normTerm (.func g' (constructionArgs (argVal _) g')) = _
      rw [constructionArgs_argVal hlen, hnorm]
    have g₁ := DeductionOrder.GrowsBy.of_extends_single hk he
      (fun h => absurd (congrArg GLawfulProtocolRule.rule h).symm coerce_ne_kdTheoryRule)
      (fun f hf heq => by
        obtain ⟨rfl, h1⟩ := kdTheoryRule_inj hi' heq
        subst h1
        rw [hcomm g' hf hg] at ha
        cases ha)
      (fun u hu => by
        rw [hconc u hu]
        cases hku : kuConcludedIn acc
            (registry.theory.normTerm (.func g' (constructionArgs st.valuation g')))
        · rfl
        · exact absurd (.inl ((ku_mem_iff hacc).mpr hku)) hnk)
      (fun hf u hu => by rw [hconc u hu]; exact hfr hf)
    obtain ⟨t₂, g₂, hKU⟩ := DeductionOrder.kuFromKD_spec hs hna hn.coerce_mem hF _ _ t₁
      (g₁.steps hacc) g₁.kept (hidem _) hres
    refine ⟨t₂, g₁.trans (g₂.toBy true), ?_⟩
    rwa [hnorm] at hKU
  unfold orderCoreBlock
  by_cases hU : OrderUsable registry D fresh acc st g i
  · have hex : ∃ gi : Sig.FunSym × Nat, Sig.isDestructor gi.1 = false ∧
        gi.2 < Sig.funArity gi.1 ∧ st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig gi.1 gi.2 ∧
        OrderUsable registry D fresh acc st gi.1 gi.2 :=
      ⟨(g, i), hn.not_destructor (hD ▸ hg), hi, hrule, hU⟩
    rw [dite_eq_left hex]
    exact key _ _ hex.choose_spec.1 hex.choose_spec.2.1 hex.choose_spec.2.2.1
      hex.choose_spec.2.2.2
  · have hex : ¬ ∃ gi : Sig.FunSym × Nat, Sig.isDestructor gi.1 = false ∧
        gi.2 < Sig.funArity gi.1 ∧ st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig gi.1 gi.2 ∧
        OrderUsable registry D fresh acc st gi.1 gi.2 := by
      rintro ⟨⟨g', i'⟩, -, hi', hrule', hU'⟩
      obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi' (hrule'.symm.trans hrule)
      exact hU hU'
    rw [dite_eq_right hex]
    exact (hcore fresh acc st).choose_spec hF hacc hk honce hth hg hi hrule hadm hkeys hprem hnk
      hU

end OrderCore

/-! ## What the closures read of a registry -/

/-- **What a theory's closures read of a registry**: its symbols `inT`, the registry's shape, and
normal construction's check at `inT` (`okB`).  Of the model's other symbols it says only that no
attacker rule takes a union apart (`split`); what else the closures read of those comes from the
run's tests (`TheoryDeduction.LandsOff`). -/
structure Local (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (nf : List (Sig.FunSym × Sig.FunSym)) : Type where
  inT : Sig.FunSym → Bool
  split : ∃ axioms ps thys, KnowledgeInvariant.ProtocolSplit registry axioms ps thys
  ok : NormalConstruction.okB registry inT = true

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {nf : List (Sig.FunSym × Sig.FunSym)} (C : Local registry nf)

/-- The theory's tests. -/
abbrev tests : TheoryDeduction Sig := deduction registry.theory C.inT nf

include C in
theorem payload : registry.freshPayloadCheck = true := (NormalConstruction.okB_parts C.ok).2.1

/-- **The theory's tests admit the deconstruction at the first argument** of an application that
is not normal, where that argument is on the layer. -/
theorem admits_of_onLayer {g : Sig.FunSym} {c : Sig.GTerm} {r : List Sig.GTerm}
    (hon : onLayer C.inT c = true) (hN : C.tests.normalApp g (c :: r) = false) :
    C.tests.admits g 0 c r = true := by
  have hN' : normalApp registry.theory g (c :: r) = false := by simpa [deduction] using hN
  simp [deduction, admits, argsAt, hon, hN']

/-- A normal application at a symbol of the theory lands on its layer. -/
theorem normalOnLayer : C.tests.NormalOnLayer registry.theory :=
  fun _ _ hg _ _ h => onLayer_of_normalApp hg h

/-- **Tests with the theory's constructions**: they have its symbols, with its test of normal
applications; what they admit may differ. -/
structure SameConstructions (D : TheoryDeduction Sig) : Prop where
  inT : ∀ g, C.inT g = true → D.inT g = true
  normalApp : ∀ g, C.inT g = true → D.normalApp g = normalApp registry.theory g

/-- The theory's tests have its constructions. -/
theorem sameConstructions_tests : C.SameConstructions C.tests :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

variable {C} in
/-- An application that is its own normal form is normal for tests with the theory's
constructions. -/
theorem SameConstructions.normalApp_of_normal {D : TheoryDeduction Sig}
    (hD : C.SameConstructions D) {g : Sig.FunSym} {args : List Sig.GTerm}
    (hg : C.inT g = true)
    (h : registry.theory.normTerm (.func g args) = .func g args) : D.normalApp g args = true := by
  rw [hD.normalApp g hg]
  exact NormalForm.normalApp_of_normal h

end Local

/-! ## The requirements -/

/-- **What the criteria need of a registry, but the gaps**: normal construction's requirements
(`normal`, which the frontend emits for every model over a theory with criteria), and the checks the kernel decides: every rule that reads `KD` is one the elimination
covers (`readers`), the pairs that do not follow are of theory symbols with an argument
(`notFollows`), the
commutative criterion's requirements (`commutative`), and its symbols are theory symbols
(`commutativeTheory`). -/
structure Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (nf : List (Sig.FunSym × Sig.FunSym)) : Type where
  normal : NormalConstruction.Requirements registry
  readers : registry.rules.all (NormalDeduction.readerOkB registry normal.inT) = true
  notFollows : nf.all (fun p => (normal.inT p.1 && decide (0 < Sig.funArity p.1)) &&
    (normal.inT p.2 && decide (0 < Sig.funArity p.2))) = true
  commutative : CommutativeDeconstruction.Requirements registry
  commutativeTheory : registry.theory.commutative.all normal.inT = true

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {nf : List (Sig.FunSym × Sig.FunSym)} (C : Requirements registry nf)
  (heads : List (TransparentHead registry))

/-- The tests over the registry's carrier. -/
abbrev tests : TheoryDeduction Sig := deduction registry.theory C.normal.inT nf

/-- What the closures read of the registry. -/
def toLocal : Local registry nf := ⟨C.normal.inT, C.normal.split, C.normal.ok⟩

/-- The theory's tests land off its layer outside its symbols. -/
theorem landsOff : C.tests.LandsOff registry.theory C.tests :=
  .self C.normal.roots.offLayer

/-- The pairs that do not follow are of theory symbols with an argument. -/
theorem notFollowsOk : NotFollowsOk C.tests := fun p hp => by
  have h := List.all_eq_true.mp C.notFollows p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **Normal deduction's requirements**, with the closure `tc`.  A normal application at an
associative-commutative theory symbol is its own normal form up to the arrangement of its
arguments, by the test (`irreducibleACAt`). -/
def requirements (tc : TheoryClosure registry C.tests) : NormalDeduction.Requirements registry where
  deduction := C.tests
  split := C.normal.split
  ok := C.normal.ok
  layer := C.normal.layer
  roots := C.normal.roots
  readers := C.readers
  notFollows := C.notFollows
  onLayer := C.toLocal.normalOnLayer
  closure := tc
  commutative _ hg _ t keys := admits_one_comm hg t keys
  patterns := patterns registry C.normal nf
  rewrites := constTrue
  rewrites_sound _ _ _ _ _ _ _ ha heq := by
    simp only [tests, deduction, admits, argsAt, Bool.and_eq_true, Bool.not_eq_true'] at ha
    rw [normalApp_of_normal heq] at ha
    cases ha.2
  irreducibleACAt := registry.theory.commutative.filter C.normal.inT
  irreducibleACAt_sound _ hg := ⟨(List.mem_filter.mp hg).2, fun _ _ _ hn => by
    simpa [tests, deduction, normalApp] using hn⟩

/-- **Deconstruction before construction's requirements**, with the closures `tc` and `oc`. -/
def order (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads) :
    DeductionOrder.Requirements registry heads where
  deduction := C.requirements tc
  commutative := C.commutative
  commutativeTheory := C.commutativeTheory
  closure := oc

/-- **Fresh names' requirements**, with their evidence `laws`. -/
def fresh (laws : FreshNames.Construction registry) :
    DeductionOrder.FreshRequirements registry C.tests where
  construction := laws
  canonical _ _ _ h := normalApp_of_normal h

/-- **The built-in criteria**, with the closures `tc`, `oc` and the laws. -/
def criteriaWith (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads)
    (laws : FreshNames.Construction registry) : RedundancyCriteria registry :=
  Builtin.criteria registry heads (C.order heads tc oc) (C.fresh laws)

/-- **The traces the criteria keep**: normal construction, normal deduction,
pairing, the merges, the commutative criterion, deconstruction before construction with fresh
names, and the product split and forbidden deconstructions, which keep every trace here. -/
def NonRedundant (dt : GDetailedTrace Sig) : Prop :=
  normalConstructionCriterion C.normal.inT dt ∧ normalDeduction C.tests dt ∧
    pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
    CommutativeDeconstruction.criterion registry dt ∧
    DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt ∧
    freshNamesCriterion dt

/-- **The criteria keep the same traces however the gaps are closed.** -/
theorem criteriaWith_nonRedundant (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads) (hoc : oc.forbidden = constFalse)
    (laws : FreshNames.Construction registry) (dt : GDetailedTrace Sig) :
    (C.criteriaWith heads tc oc laws).NonRedundant dt ↔ C.NonRedundant heads dt := by
  refine Builtin.nonRedundant_iff.trans ?_
  unfold NonRedundant
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, -⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, GroupSplit.criterion_nil dt, fun st _ => ?_⟩
    show oc.forbidden st = false
    rw [hoc]
    rfl

/-! ## Soundness, modulo the gaps -/

variable {heads}

/-- **The criteria**, from the gaps. -/
def criteria (h₁ : ClosureGap registry C.tests)
    (h₂ : OrderGap registry C.tests heads) (h₃ : FreshNames.Construction registry) :
    RedundancyCriteria registry :=
  C.criteriaWith heads (theoryClosure h₁) (orderClosure h₂) h₃

/-- **The criteria are a sound optimization, modulo the gaps**: a bridgeable formula holds on
every trace exactly when it holds on the traces the criteria keep. -/
theorem holds_iff (h₁ : ClosureGap registry C.tests) (h₂ : OrderGap registry C.tests heads)
    (h₃ : FreshNames.Construction registry) {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry (C.criteria h₁ h₂ h₃) :=
  RedundancyCriteria.holds_iff _ hb

/-- **A proof over the traces the criteria keep, with any closures, proves the formula over
every trace, modulo the gaps.** -/
theorem holds_of_holdsNonRedundant (h₁ : ClosureGap registry C.tests)
    (h₂ : OrderGap registry C.tests heads) (h₃ : FreshNames.Construction registry)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads) (hoc : oc.forbidden = constFalse)
    (laws : FreshNames.Construction registry)
    (h : φ.HoldsNonRedundant registry (C.criteriaWith heads tc oc laws)) :
    φ.Holds registry := by
  refine (C.holds_iff h₁ h₂ h₃ hb).mpr fun dt hv hn => h dt hv ?_
  rw [C.criteriaWith_nonRedundant heads tc oc hoc laws]
  exact (C.criteriaWith_nonRedundant heads (theoryClosure h₁) (orderClosure h₂) rfl h₃ dt).mp hn

/-- **The criteria are a sound optimization, modulo `ClosureGap`'s core and `OrderGap`.** -/
theorem holds_iff_core (h₁ : ClosureCore registry C.tests) (h₂ : OrderGap registry C.tests heads)
    (h₃ : FreshNames.Construction registry) {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔
      φ.HoldsNonRedundant registry (C.criteria (closureGap_of_core C.normal rfl h₁) h₂ h₃) :=
  C.holds_iff _ h₂ h₃ hb

/-- **The criteria are a sound optimization, modulo the cores of the two gaps**, `ClosureGap`'s without
its swapped case. -/
theorem holds_iff_cores_swap (h₁ : ClosureCoreSwap registry C.tests)
    (h₂ : OrderCore registry C.tests heads) (h₃ : FreshNames.Construction registry)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl (closureCore_of_swap C.normal rfl h₁))
        (orderGap_of_core C.normal rfl
          C.notFollowsOk
          (fun _ hg _ t keys => admits_one_comm hg t keys) h₂) h₃) :=
  C.holds_iff _ _ h₃ hb

/-- **The criteria are a sound optimization, modulo the cores of the two gaps.** -/
theorem holds_iff_cores (h₁ : ClosureCore registry C.tests) (h₂ : OrderCore registry C.tests heads)
    (h₃ : FreshNames.Construction registry) {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl h₁)
        (orderGap_of_core C.normal rfl
          C.notFollowsOk
          (fun _ hg _ t keys => admits_one_comm hg t keys) h₂) h₃) :=
  C.holds_iff _ _ h₃ hb

end Requirements

end Tamalean.Metatheory.Theories.NormalForm
