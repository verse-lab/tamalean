import TamaleanCore.Registry
import TamaleanCore.Rewrite

/-!
# Default attacker rules

The signature-independent Dolev-Yao rules, provided once by the framework and
prepended by every protocol's registry:

* `fr` — freshness generation, `[] --[Fresh(~x)]-> [Fr(~x)]`: Tamarin's Fresh rule, except
  that it logs the built-in action `Fresh(~x)` (a deliberate difference, see `fr`);
* `pub` — the attacker knows all public constants;
* `gen_fresh` — the attacker can generate its own fresh values;
* `irecv` / `isend` — the network is the attacker: sent messages enter the
  attacker's knowledge (`Out → KD`), and the attacker produces all received
  messages (`KU → In`, labelled `K`);
* `coerce` — deconstruction knowledge can be used for construction (`KD → KU`);
* `iequality` — the attacker can check equality between constructed and
  deconstructed knowledge.

The function-dependent capabilities are generic as well:

* **construction** (`kuApply`): the attacker can apply any declared
  *constructor* symbol to known values — instantiated over the signature's
  `funSymbols`, this replaces the classic `ku_pair`/`ku_senc`/`ku_hash` rules
  (destructor symbols are excluded: applying them would create stuck terms,
  see `TamaleanCore.Rewrite`);
* **destruction** (`kdApply`): derived from the protocol's declared
  subterm-convergent axioms — for `head(args) → rhs`, the argument
  containing `rhs` is deconstruction knowledge, the remaining arguments
  construction knowledge.  This replaces the classic
  `kd_fst`/`kd_snd`/`kd_sdec` rules; protocol authors state *axioms*, never
  intruder rules;
* **theory deconstruction** (`kdTheory`): for every symbol `f` of the model's
  *equational builtin* (`exp`, `mult`, `inv` for Diffie-Hellman, `xor`, multiset
  union) and every argument position `i`,
  `[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(x₁,…,xₙ)]`, conclusion normalized as usual.
  This is Tamarin's `d_exp`/`d_xor` family; see `kdTheoryRule` for why it is
  needed and why it is faithful.  A free-algebra model passes no theory symbols
  and gets no such rule.
-/

namespace TamaleanCore

namespace AttackerRules

variable (Sig : GProtocolSignature)

/-- The single shared parameter `?0` of the one-variable attacker rules. -/
abbrev x_id : TermMetaId := ⟨0⟩
abbrev x {Sig : GProtocolSignature} : Sig.GTermPattern := .metaVar x_id

/-- `[] --[Fresh(~x)]-> [Fr(~x)]` — freshness generation.  The `isFresh` side condition is
the sort of Tamarin's `~x`.

**A deliberate difference from Tamarin** (`LIMITATIONS.md`, §3.1).  Tamarin's Fresh rule logs
no action: `mkFreshRuleAC` in `lib/theory/src/Theory/Constraint/Solver/Reduction.hs` builds
its instances as `Rule (ProtoInfo (ProtoRuleACInstInfo FreshRule [] [])) [] [freshFact m] []
[m]`, with no premises, the one conclusion `Fr(m)` and no action.  This rule logs the built-in
action `Fresh(~x)` (`GActionPattern.Fresh`), because refinement proofs, which relate an
implementation's observable traces to the model, need the generation of a name on the trace.
The built-in action is its own constructor, never a protocol action: a model's own `Fresh`
(such as `minimal.spthy`'s, logged by `I_1_send`) is a `ProtoAction`, the property DSL and
the `.spthy` reader read `Fresh(…)` as that protocol action, and the built-in has no surface
spelling there.  No protocol rule can log it (`GProtocolRule.actionsProtocolOnly`).

The difference is safe.  Every step keeps its position and only this rule's label, empty in
Tamarin, gains an action, so every formula that does not mention the built-in action has the
truth value it has in Tamarin.  A formula that mentions it says what Tamarin cannot express:
when a name was generated.  That time is not canonical, since a step with no premises can be
scheduled anywhere before its consumer; only "generated no later than consumed" is robust.

That a name is generated at most once is not part of the rule.  It is trace validity,
`GDetailedTrace.FreshUnique`, stated on this label: two steps logging the same `Fresh(t)` are
one step.  Tamarin states it on rule instances instead — constraint rule DG4
(`enforceNodeUniqueness` in `lib/theory/src/Theory/Constraint/Solver/Simplify.hs`) merges any
two Fresh-rule nodes with the same instance — and the two readings coincide on every registry
that passes `GRuleRegistry.frFromFreshB` (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`),
since there only this rule concludes `Fr` (Tamarin's well-formedness check 3) and only this
rule logs `Fresh`. -/
def fr : GLawfulProtocolRule Sig where
  rule :=
    { name := "fr"
      params := [x_id]
      premises := []
      actions := [.Fresh x]
      conclusions := [.Fr x]
      sideConditions := [.isFresh x] }
  role := .attacker

/-- `[KD x] --[KU x]-> [KU x]` — deconstructed knowledge can be used upwards. -/
def coerce : GLawfulProtocolRule Sig where
  rule :=
    { name := "coerce"
      params := [x_id]
      premises := [.KD x]
      actions := [.KU x]
      conclusions := [.KU x] }
  role := .attacker

/-- `[] --[KU $x]-> [KU $x]` — the attacker knows all public constants. -/
def pub : GLawfulProtocolRule Sig where
  rule :=
    { name := "pub"
      params := [x_id]
      premises := []
      actions := [.KU x]
      conclusions := [.KU x]
      sideConditions := [.isConst x] }
  role := .attacker

/-- `[Fr x] --[KU x]-> [KU x]` — the attacker can generate fresh values. -/
def genFresh : GLawfulProtocolRule Sig where
  rule :=
    { name := "gen_fresh"
      params := [x_id]
      premises := [.Fr x]
      actions := [.KU x]
      conclusions := [.KU x] }
  role := .attacker

/-- `[KU x] --[K x]-> [In x]` — the attacker produces every received message. -/
def isend : GLawfulProtocolRule Sig where
  rule :=
    { name := "isend"
      params := [x_id]
      premises := [.KU x]
      actions := [.K x]
      conclusions := [.In x] }
  role := .attacker

/-- `[Out x] --> [KD x]` — every sent message enters attacker knowledge. -/
def irecv : GLawfulProtocolRule Sig where
  rule :=
    { name := "irecv"
      params := [x_id]
      premises := [.Out x]
      actions := []
      conclusions := [.KD x] }
  role := .attacker

/-- `[KU x, KD x] --> []` — equality check between construction and
deconstruction knowledge. -/
def iequality : GLawfulProtocolRule Sig where
  rule :=
    { name := "iequality"
      params := [x_id]
      premises := [.KU x, .KD x]
      actions := []
      conclusions := [] }
  role := .attacker

/-- Attacker construction for one constructor symbol:
`[KU x₁, …, KU xₙ] --[KU f(x₁,…,xₙ)]-> [KU f(x₁,…,xₙ)]` — the attacker can apply any
function to known values.

The step is labelled with the constructed term, exactly like Tamarin's construction rules
(`c_f`) and like this file's own `coerce`, `pub` and `gen_fresh`.  The label is what a
lemma's `KU(t) @ #j` atom reads.  Without it, `KU(t)` could never hold for a term the
attacker *built*, and a Tamarin `[sources]` lemma of the usual shape
`… ==> (Ex #j. KU(y) @ #j & #j < #i) | …` would be false here while true in Tamarin: an
attacker who constructs its own share `'g'^~a` would leave no `KU` action behind. -/
def kuApplyRule (f : Sig.FunSym) : GProtocolRule Sig :=
  let args : List Sig.GTermPattern :=
    (List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩
  { name := s!"ku_{Sig.funName f}"
    params := (List.range (Sig.funArity f)).map (⟨·⟩)
    premises := args.map .KU
    actions := [.KU (.func f args)]
    conclusions := [.KU (.func f args)]
    sideConditions := [] }

theorem kuApplyRule_valid (f : Sig.FunSym) (hf : Sig.isDestructor f = false) :
    (kuApplyRule Sig f).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- wellScoped: every meta ⟨i⟩ with i < arity f is a declared param
    apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [kuApplyRule, GProtocolRule.metas, GFactPattern.metas_KU,
      GActionPattern.metas_KU, GTermPattern.metas_metaVar, GTermPattern.metas_func, List.flatMap_nil,
      List.append_nil, List.flatMap_cons, List.flatMap_map,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hid ⊢
    grind
  · -- wellFormed: only metaVar args, and the conclusion respects the arity
    simp [kuApplyRule, GProtocolRule.wellFormed, GActionPattern.wellFormed,
      List.all_map, Function.comp_def]
  · -- constructorOnly: f is a constructor and all args are metas
    simp [kuApplyRule, GProtocolRule.constructorOnly, List.all_map,
      Function.comp_def, hf]

/-- The construction rules for every declared constructor symbol. -/
def kuApplyRules : List (GLawfulProtocolRule Sig) :=
  (Sig.funSymbols.filter (fun f => !Sig.isDestructor f)).attach.map fun ⟨f, hf⟩ =>
    { rule := kuApplyRule Sig f
      role := .attacker
      valid := kuApplyRule_valid Sig f (by simpa using (List.mem_filter.mp hf).2) }

/-- Attacker destruction for one rewrite rule `head(args) → rhs`: the
argument containing `rhs` is deconstruction knowledge, the remaining
arguments construction knowledge —
`[KD argᵢ, KU argⱼ (j ≠ i)] --> [KD rhs]`.
Derived from the declared axiom; generalizes `kd_fst`/`kd_snd`/`kd_sdec`.
Note the destructor symbol itself never occurs in the generated step. -/
def kdApplyRule (rule : GRewriteRule Sig.toGTermSignature) : GProtocolRule Sig :=
  { name := s!"kd_{Sig.funName rule.head}"
    params := rule.args.flatMap GTermPattern.metas ++ rule.rhs.metas
    premises := rule.args.map fun a => if rule.rhs.occursIn a then .KD a else .KU a
    actions := []
    conclusions := [.KD rule.rhs]
    sideConditions := [] }

theorem kdApplyRule_valid (rule : GRewriteRule Sig.toGTermSignature)
    (hv : rule.valid = true) :
    (kdApplyRule Sig rule).valid .attacker = true := by
  simp only [GRewriteRule.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨_hdest, _harity⟩, hcons⟩, hwf⟩, hrcons⟩, hrwf⟩, _hsub⟩ := hv
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- wellScoped: params is by construction the list of all used metas
    apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [kdApplyRule, GProtocolRule.metas, List.flatMap_nil, List.append_nil,
      List.flatMap_cons, List.flatMap_map,
      apply_ite GFactPattern.metas, GFactPattern.metas_KD, GFactPattern.metas_KU,
      ite_self, List.mem_append, List.mem_flatMap] at hid ⊢
    grind
  · -- wellFormed: from the rule's well-formedness
    simp [kdApplyRule, GProtocolRule.wellFormed, List.all_map, Function.comp_def,
      apply_ite GFactPattern.wellFormed, ite_self, hwf, hrwf]
  · -- constructorOnly: from the rule's constructor-only arguments and rhs
    simp [kdApplyRule, GProtocolRule.constructorOnly, List.all_map, Function.comp_def,
      apply_ite GFactPattern.constructorOnly, ite_self, hcons, hrcons]

/-- The lawful attacker-destruction step for one declared rewrite rule. -/
def kdApply (lawfulRule : GLawfulRewriteRule Sig.toGTermSignature) :
    GLawfulProtocolRule Sig where
  rule := kdApplyRule Sig lawfulRule.rule
  role := .attacker
  valid := kdApplyRule_valid Sig lawfulRule.rule lawfulRule.valid

/-- The destruction rules for all declared rewrite rules — the destruction
counterpart of `kuApplyRules`.  Note the iteration is over the *axioms*, not
over destructor symbols: a destructor's deduction behaviour is determined
entirely by its axioms (which argument carries the secret, what shape it must
have, what comes out), and one destructor may have several axioms. -/
def kdApplyRules (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  axioms.map (kdApply Sig)

/-- **Theory deconstruction** at one symbol `f` of the model's equational theory and one
argument position `i`:
`[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(x₁,…,xₙ)]`, no action label, conclusion normalized as
every conclusion is.

**Why it is needed.**  Destructors fire only on *deconstruction* (`KD`) knowledge, and
without this rule theory algebra happens only on the construction side (`kuApply`).  Then
a message that surfaces only through a theory cancellation can never be taken apart: from
`KD(<~s,~t> ⊕ ~m)` and `KD(~m)` the attacker can build `KU(<~s,~t>)`, but `fst` needs
`KD(<~s,~t>)`, so it never learns `~s`.  Tamarin's attacker does learn it (it falsifies
`secret_s` of the five-line model in `TamaleanMinimalExample/XorGap.lean`), so without the
rule Tamalean would prove lemmas Tamarin refutes.

**Why it is faithful.**
* *It is what Tamarin does.*  Tamarin's deconstruction rules for its builtin theories are
  the variants of exactly this shape: `d_exp` is `[KD x, KU y] --> [KD x^y]` (position 0 of
  `exp`), taken modulo the DH equations; for xor, `[KD x, KU y] --> [KD x ⊕ y]` (Tamarin's
  `d_xor` variants).  Each of those is the instance of this rule at its symbol and
  position, and a *variant* is nothing but the instance at a particular valuation, which
  the semantics already quantifies over and then normalizes.
* *It adds no knowledge.*  Its premises contain `KU`/`KD` of every argument, and every
  theory symbol is a constructor (`kuApply f` exists), so `KU f(x₁,…,xₙ)` is already
  derivable from them.  The rule only makes the *same* term available as deconstruction
  knowledge, so that destructors can reach what the theory's equations expose.  It
  concludes no `KU`, emits no label, and consumes nothing (all premises are persistent
  attacker facts).  Any symbol or position for which Tamarin has no deconstruction rule
  (the exponent of `exp`, say, or `mult`) is covered by the same argument: the rule can
  only produce `KD` of a term the attacker already constructs, so it changes neither the
  attacker's knowledge nor any label.
* *Free models are unaffected.*  The generator takes the theory's symbol list, which is
  `[]` for a model without an equational builtin (`defaultAttackerRules`' default), and
  then produces no rule at all. -/
def kdTheoryRule (f : Sig.FunSym) (i : Nat) : GProtocolRule Sig :=
  let args : List Sig.GTermPattern :=
    (List.range (Sig.funArity f)).map fun k => .metaVar ⟨k⟩
  { name := s!"d_{Sig.funName f}_{i}"
    params := (List.range (Sig.funArity f)).map (⟨·⟩)
    premises := (List.range (Sig.funArity f)).map fun k =>
      if k = i then .KD (.metaVar ⟨k⟩) else .KU (.metaVar ⟨k⟩)
    actions := []
    conclusions := [.KD (.func f args)]
    sideConditions := [] }

theorem kdTheoryRule_valid (f : Sig.FunSym) (i : Nat) (hf : Sig.isDestructor f = false) :
    (kdTheoryRule Sig f i).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- wellScoped: every meta ⟨k⟩ with k < arity f is a declared param
    apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [kdTheoryRule, GProtocolRule.metas, List.flatMap_map,
      apply_ite GFactPattern.metas, GFactPattern.metas_KD, GFactPattern.metas_KU, ite_self,
      GTermPattern.metas_metaVar, GTermPattern.metas_func, List.flatMap_nil,
      List.append_nil, List.flatMap_cons,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hid ⊢
    grind
  · -- wellFormed: only metaVar args, and the conclusion respects the arity
    simp [kdTheoryRule, GProtocolRule.wellFormed, List.all_map, Function.comp_def,
      apply_ite GFactPattern.wellFormed, ite_self]
  · -- constructorOnly: f is a constructor and all args are metas
    simp [kdTheoryRule, GProtocolRule.constructorOnly, List.all_map,
      Function.comp_def, apply_ite GFactPattern.constructorOnly, ite_self, hf]

/-- The theory-deconstruction rules for the symbols `thys` of the model's equational theory:
one per symbol and argument position (so none for a constant such as `one` or `zero`).
Destructor symbols are skipped, exactly as in `kuApplyRules` — no theory symbol is one. -/
def kdTheoryRules (thys : List Sig.FunSym) : List (GLawfulProtocolRule Sig) :=
  (thys.filter (fun f => !Sig.isDestructor f)).attach.flatMap fun ⟨f, hf⟩ =>
    (List.range (Sig.funArity f)).map fun i =>
      { rule := kdTheoryRule Sig f i
        role := .attacker
        valid := kdTheoryRule_valid Sig f i (by simpa using (List.mem_filter.mp hf).2) }

@[simp] theorem kdTheoryRules_nil : kdTheoryRules Sig [] = [] := rfl

/-- A theory-deconstruction rule is the rule of one listed constructor symbol at one of its
argument positions. -/
theorem mem_kdTheoryRules {thys : List Sig.FunSym} {lr : GLawfulProtocolRule Sig}
    (h : lr ∈ kdTheoryRules Sig thys) :
    ∃ f ∈ thys, Sig.isDestructor f = false ∧ ∃ i < Sig.funArity f,
      lr.rule = kdTheoryRule Sig f i ∧ lr.role = .attacker := by
  rw [kdTheoryRules, List.mem_flatMap] at h
  obtain ⟨⟨f, hf⟩, -, hmem⟩ := h
  rw [List.mem_map] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
  exact ⟨f, hf1, by simpa using hf2, i, List.mem_range.mp hi, rfl, rfl⟩

end AttackerRules

/-- The default attacker: the signature-independent Dolev-Yao steps, the
construction rules for every declared constructor symbol, the destruction
steps derived from the protocol's rewrite rules, and the theory-deconstruction
steps for the symbols `thys` of the model's equational builtin — every protocol
registry prepends these.

`thys` defaults to `[]`: a free-algebra model (no equational builtin) gets no
theory-deconstruction rule, and its list is *exactly* the one without the
parameter (the trailing `kdTheoryRules Sig []` is `[]`).  Every lemma stated over
`defaultAttackerRules Sig axioms` is therefore a lemma about registries *without*
theory rules — that is the "no theory rules" hypothesis, carried by the default. -/
def defaultAttackerRules (Sig : GProtocolSignature)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (thys : List Sig.FunSym := []) :
    List (GLawfulProtocolRule Sig) :=
  [AttackerRules.fr Sig, AttackerRules.coerce Sig, AttackerRules.pub Sig,
   AttackerRules.genFresh Sig, AttackerRules.isend Sig, AttackerRules.irecv Sig,
   AttackerRules.iequality Sig]
    ++ AttackerRules.kuApplyRules Sig
    ++ AttackerRules.kdApplyRules Sig axioms
    ++ AttackerRules.kdTheoryRules Sig thys

/-- Without theory symbols the default attacker is the Dolev-Yao core, construction and
axiom destruction — the list before theory deconstruction existed. -/
theorem defaultAttackerRules_nil (Sig : GProtocolSignature)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    defaultAttackerRules Sig axioms =
      [AttackerRules.fr Sig, AttackerRules.coerce Sig, AttackerRules.pub Sig,
       AttackerRules.genFresh Sig, AttackerRules.isend Sig, AttackerRules.irecv Sig,
       AttackerRules.iequality Sig]
        ++ AttackerRules.kuApplyRules Sig
        ++ AttackerRules.kdApplyRules Sig axioms := by
  simp [defaultAttackerRules]

end TamaleanCore
