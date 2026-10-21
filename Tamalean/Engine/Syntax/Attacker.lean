import Tamalean.Engine.Syntax.Rule
import Tamalean.Engine.Syntax.Rewrite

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
  see `Tamalean.Engine.Syntax.Rewrite`);
* **destruction** (`kdApplyRules`): derived from the protocol's declared
  subterm-convergent axioms exactly as Tamarin derives its deconstruction rules — for
  `head(args) → rhs`, the argument containing `rhs` is deconstruction knowledge, the
  remaining arguments construction knowledge (`kdApply`), and when `rhs` sits deeper in
  that argument, so is every subterm on the way down, with the siblings met on the way as
  construction knowledge (`kdRule`); redundant rules are then dropped, as Tamarin drops
  them.  This replaces the classic `kd_fst`/`kd_snd`/`kd_sdec` rules; protocol authors
  state *axioms*, never intruder rules;
* **theory deconstruction** (`kdTheory`): for every symbol `f` of a model's
  *equational builtin with cancellation* (`exp`, `mult`, `inv` for Diffie-Hellman,
  `xor`) and every argument position `i`,
  `[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(x₁,…,xₙ)]`, conclusion normalized as usual.
  This is Tamarin's `d_exp`/`d_xor` family; see `kdTheoryRule` for why it is needed
  and why it is faithful.  A free-algebra model passes no theory symbols and gets no
  such rule, and neither does a model over multiset union, for which Tamarin has no
  rule of this shape;
* **union deconstruction** (`kdUnion`): for every *union* symbol `f` of the model's
  equational builtin (multiset union, the one such symbol), `[KD f(x, y)] --> [KD x]`.
  This is Tamarin's `d_union`: an associative-commutative symbol without a further
  equation has no cancellation for a theory-deconstruction rule to expose its
  arguments by, so taking a union apart is a rule of its own; see `kdUnionRule`.  A
  model without the multiset builtin passes no union symbol and gets no such rule.
  With the union's construction rule (`ku_f`, Tamarin's `c_union`) these are the
  attacker's rules at a union, as in Tamarin (`multisetIntruderRules`).
-/

namespace Tamalean.Core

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

/-- A construction rule is a lawful attacker rule, for every symbol: a destructor symbol's too,
since attacker rules need not be constructor-only (`GProtocolRule.valid`). -/
theorem kuApplyRule_valid (f : Sig.FunSym) :
    (kuApplyRule Sig f).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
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

/-- The construction rule of a constructor symbol is constructor-only. -/
theorem kuApplyRule_constructorOnly (f : Sig.FunSym) (hf : Sig.isDestructor f = false) :
    (kuApplyRule Sig f).constructorOnly = true := by
  simp [kuApplyRule, GProtocolRule.constructorOnly, List.all_map, Function.comp_def, hf]

/-- The construction rule of `f`, as a rule of the attacker: its rule, the attacker's role.
`kuApplyRules` lists it for every constructor. -/
def kuApplyLawful (f : Sig.FunSym) : GLawfulProtocolRule Sig :=
  { rule := kuApplyRule Sig f, role := .attacker, valid := kuApplyRule_valid Sig f }

/-- The construction rules for every declared constructor symbol.  The destructor symbols get
none: these rules are the attacker of a registry whose every rule is constructor-only. -/
def kuApplyRules : List (GLawfulProtocolRule Sig) :=
  (Sig.funSymbols.filter (fun f => !Sig.isDestructor f)).attach.map fun ⟨f, _⟩ =>
    { rule := kuApplyRule Sig f
      role := .attacker
      valid := kuApplyRule_valid Sig f }

/-- Attacker destruction for one rewrite rule `head(args) → rhs`: the
argument containing `rhs` is deconstruction knowledge, the remaining
arguments construction knowledge —
`[KD argᵢ, KU argⱼ (j ≠ i)] --> [KD rhs]`.
Derived from the declared axiom; generalizes `kd_fst`/`kd_snd`/`kd_sdec`.
Note the destructor symbol itself never occurs in the generated step.
It is the outermost of the axiom's destruction rules; `kdRulesOf` adds the others. -/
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
  obtain ⟨⟨⟨⟨⟨⟨_hdest, _harity⟩, _hcons⟩, hwf⟩, _hrcons⟩, hrwf⟩, _hsub⟩ := hv
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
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

/-- An axiom's outermost destruction rule is constructor-only: the axiom's arguments and
right-hand side are (`GRewriteRule.valid`), and the destructor itself does not occur in it. -/
theorem kdApplyRule_constructorOnly (rule : GRewriteRule Sig.toGTermSignature)
    (hv : rule.valid = true) :
    (kdApplyRule Sig rule).constructorOnly = true := by
  simp only [GRewriteRule.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨_hdest, _harity⟩, hcons⟩, _hwf⟩, hrcons⟩, _hrwf⟩, _hsub⟩ := hv
  simp [kdApplyRule, GProtocolRule.constructorOnly, List.all_map, Function.comp_def,
    apply_ite GFactPattern.constructorOnly, ite_self, hcons, hrcons]

/-- The lawful attacker-destruction step for one declared rewrite rule. -/
def kdApply (lawfulRule : GLawfulRewriteRule Sig.toGTermSignature) :
    GLawfulProtocolRule Sig where
  rule := kdApplyRule Sig lawfulRule.rule
  role := .attacker
  valid := kdApplyRule_valid Sig lawfulRule.rule lawfulRule.valid

/-! ## Tamarin's destruction rules

Tamarin derives the deconstruction rules of an equation in `destructionRules`
(`lib/theory/src/Theory/Tools/IntruderRules.hs`).  For every position of the right-hand side in
the left-hand side it walks from the root towards that position, and at every function
application on the way it emits

    [KD(t), KU(u₁), …, KU(uₙ)] --> [KD(rhs)]

where `t` is the child on the path and the `uᵢ` are the siblings met so far, on this level and
on every level above.  It emits nothing at the node directly above the right-hand side, nothing
when `t` is the right-hand side or the right-hand side is one of the `uᵢ`, and it stops at a
private symbol (Tamalean has none).  So `dec(enc(g(x), k), k) = x` gives Tamarin's `d_0_dec` and
`d_0_0_dec_enc`:

    [KD(enc(g(x), k)), KU(k)] --> [KD(x)]
    [KD(g(x)), KU(k), KU(k)]  --> [KD(x)]

The second is the attacker who builds `enc(g(x), k)` from `g(x)` and `k` and then decrypts it:
from `Out(g(~s))` and `Out(~k)` he learns `~s`, which the first rule alone does not give him.
For an equation whose right-hand side sits directly below the root of the argument carrying
it (`fst(<x, y>) = x`, `sdec(senc(m, k), k) = m`, every builtin's) the second kind does not
arise.

Tamarin then removes every rule another rule makes redundant (`minimizeIntruderRules`,
here `minimizeDestructionRules`).

The outermost rule of an equation with one carrier is `kdApplyRule`, named `kd_f` for the
destructor `f`, whose premises follow the arguments' order where Tamarin puts the `KD` premise
first; the premises are the same set, and for a carrier in first position the same list.  The
other rules are `kdRule`s, named as Tamarin names them with `kd` for its `d`
(`kd_0_0_dec_enc`).  A ground right-hand side gets no rule in Tamarin's trace mode, since the
attacker can build it; `kdRulesOf` keeps `kdApplyRule` for it. -/

mutual

/-- The positions of `sub` in `p`, as Tamarin's `findSubterm` lists them: in pre-order, left
to right, and none below an occurrence. -/
def positions {TSig : GTermSignature} (sub : GTermPattern TSig) :
    GTermPattern TSig → List (List Nat)
  | .metaVar m => if sub = .metaVar m then [[]] else []
  | .fresh n => if sub = .fresh n then [[]] else []
  | .const c => if sub = .const c then [[]] else []
  | .func f args => if sub = .func f args then [[]] else positionsList sub 0 args

/-- `positions` in the arguments `args`, the first of which is argument `i`. -/
def positionsList {TSig : GTermSignature} (sub : GTermPattern TSig) :
    Nat → List (GTermPattern TSig) → List (List Nat)
  | _, [] => []
  | i, a :: as => (positions sub a).map (i :: ·) ++ positionsList sub (i + 1) as

end

/-- One destruction rule of an equation, as data: its name, its `KD` premise and its `KU`
premises.  Its conclusion is `KD` of the equation's right-hand side (`kdRule`). -/
structure Destruction (Sig : GProtocolSignature) where
  name : String
  carrier : Sig.GTermPattern
  keys : List Sig.GTermPattern

/-- `[KD carrier, KU k₁, …, KU kₙ] --> [KD rhs]`, Tamarin's premise order. -/
def kdRule (rhs : Sig.GTermPattern) (d : Destruction Sig) : GProtocolRule Sig :=
  { name := d.name
    params := (d.carrier :: d.keys).flatMap GTermPattern.metas ++ rhs.metas
    premises := .KD d.carrier :: d.keys.map .KU
    actions := []
    conclusions := [.KD rhs]
    sideConditions := [] }

/-- Tamarin's walk (`go` in `destructionRules`) down the position `pos` of `rhs`, at a node
whose arguments are `as`: `uprems` are the siblings met on the levels above.  The rule this
node emits is named as Tamarin names it, with `kd` for its `d`: the argument indices on the
way, innermost first (`pd` holds those above this node), then the symbols passed, this node's
last (`funs`). -/
def destructionWalk (rhs : Sig.GTermPattern) :
    List Sig.GTermPattern → String → String → List Sig.GTermPattern → List Nat →
      List (Destruction Sig)
  | _, _, _, _, [] => []
  | uprems, funs, pd, as, i :: rest =>
      if rest.isEmpty then [] else
      match as[i]? with
      | none => []
      | some t =>
          (if t ≠ rhs ∧ rhs ∉ uprems ++ as.eraseIdx i then
            [{ name := s!"kd_{i}{pd}{funs}", carrier := t, keys := uprems ++ as.eraseIdx i }]
            else []) ++
          match t with
          | .func g bs =>
              destructionWalk rhs (uprems ++ as.eraseIdx i) s!"{funs}_{Sig.funName g}"
                s!"_{i}{pd}" bs rest
          | _ => []

/-- Tamarin's destruction rules for the equation `rule` with a right-hand side that is not
ground, before minimization: the walks down every position of the right-hand side.  The rules
carry Tamarin's names with `kd` for `d` (`kd_0_mc`, `kd_0_0_dec_enc`), which tell the rules of
one equation apart. -/
def destructions (rule : GRewriteRule Sig.toGTermSignature) : List (Destruction Sig) :=
  (positionsList rule.rhs 0 rule.args).flatMap
    (destructionWalk Sig rule.rhs [] s!"_{Sig.funName rule.head}" "" rule.args)

/-- `destructions` without the rules emitted at the root. -/
def deeperDestructions (rule : GRewriteRule Sig.toGTermSignature) : List (Destruction Sig) :=
  (positionsList rule.rhs 0 rule.args).flatMap fun
    | [] => []
    | i :: rest =>
        match rule.args[i]? with
        | some (.func g bs) =>
            destructionWalk Sig rule.rhs (rule.args.eraseIdx i)
              s!"_{Sig.funName rule.head}_{Sig.funName g}" s!"_{i}" bs rest
        | _ => []

/-- Is the equation's outermost destruction rule `kdApplyRule`?  For a right-hand side that is
not ground, exactly when it occurs in one argument and is not that argument: Tamarin emits a
rule at the root for that argument, with the same premises.  A ground right-hand side keeps
`kdApplyRule` too. -/
def kdApplyTop (rule : GRewriteRule Sig.toGTermSignature) : Bool :=
  rule.rhs.metas.isEmpty ||
    match rule.args.filter (rule.rhs.occursIn ·) with
    | [c] => !decide (c = rule.rhs)
    | _ => false

/-- The destruction rules of `rule` that are not `kdApplyRule`, as `kdRule`s: none for a ground
right-hand side; the rules below the root for a right-hand side in one argument; and all of
Tamarin's rules for one in several arguments, which get a rule at the root per argument. -/
def pathDestructions (rule : GRewriteRule Sig.toGTermSignature) : List (Destruction Sig) :=
  if rule.rhs.metas.isEmpty then []
  else
    match rule.args.filter (rule.rhs.occursIn ·) with
    | [_] => deeperDestructions Sig rule
    | _ => destructions Sig rule

/-! ### Positions -/

section Positions

variable {TSig : GTermSignature}

theorem occursInList_of_mem {sub a : GTermPattern TSig} :
    ∀ {as : List (GTermPattern TSig)}, a ∈ as → sub.occursIn a = true →
      GTermPattern.occursInList sub as = true
  | [], h, _ => by simp at h
  | b :: bs, h, ha => by
      rw [GTermPattern.occursInList, Bool.or_eq_true]
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl ha
      · exact .inr (occursInList_of_mem h ha)

/-- A position of `sub` in the arguments `as`, the first numbered `k`, goes through one of
them. -/
theorem mem_positionsList {sub : GTermPattern TSig} :
    ∀ {as : List (GTermPattern TSig)} {k : Nat} {p : List Nat}, p ∈ positionsList sub k as →
      ∃ i rest a, p = i :: rest ∧ k ≤ i ∧ as[i - k]? = some a ∧ rest ∈ positions sub a
  | [], _, _, h => by simp [positionsList] at h
  | a :: as, k, p, h => by
      rw [positionsList, List.mem_append, List.mem_map] at h
      rcases h with ⟨rest, hrest, rfl⟩ | h
      · exact ⟨k, rest, a, rfl, Nat.le_refl k, by simp, hrest⟩
      · obtain ⟨i, rest, b, rfl, hki, hb, hrest⟩ := mem_positionsList h
        refine ⟨i, rest, b, rfl, by omega, ?_, hrest⟩
        rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact hb

/-- `sub` occurs wherever it has a position. -/
theorem occursIn_of_mem_positions {sub : GTermPattern TSig} :
    ∀ (t : GTermPattern TSig) {p : List Nat}, p ∈ positions sub t → sub.occursIn t = true := by
  intro t
  induction t using GTermPattern.inductionOn with
  | metaVar m =>
      intro p h
      rw [positions] at h
      split at h
      · rename_i heq; rw [heq]; simp [GTermPattern.occursIn]
      · simp at h
  | fresh n =>
      intro p h
      rw [positions] at h
      split at h
      · rename_i heq; rw [heq]; simp [GTermPattern.occursIn]
      · simp at h
  | const c =>
      intro p h
      rw [positions] at h
      split at h
      · rename_i heq; rw [heq]; simp [GTermPattern.occursIn]
      · simp at h
  | func f args ih =>
      intro p h
      rw [positions] at h
      rw [show GTermPattern.occursIn sub (.func f args)
            = (decide (sub = .func f args) || GTermPattern.occursInList sub args) from rfl,
        Bool.or_eq_true, decide_eq_true_eq]
      split at h
      · exact .inl ‹_›
      · obtain ⟨i, rest, a, -, -, ha, hrest⟩ := mem_positionsList h
        have hmem : a ∈ args := List.mem_of_getElem? ha
        exact .inr (occursInList_of_mem hmem (ih a hmem hrest))

/-- Below the root of an application, a position runs through its arguments. -/
theorem positions_func {sub : GTermPattern TSig} {f : TSig.FunSym}
    {args : List (GTermPattern TSig)} {p : List Nat} (h : p ∈ positions sub (.func f args))
    (hp : p ≠ []) : p ∈ positionsList sub 0 args := by
  rw [positions] at h
  split at h
  · simp at h; exact absurd h hp
  · exact h

/-- A term's only position in itself is the root. -/
theorem positions_self (sub : GTermPattern TSig) : positions sub sub = [[]] := by
  cases sub <;> simp [positions]

end Positions

/-! ### What the walk emits -/

/-- **Every emitted rule is a deconstruction of the right-hand side out of a subterm of the
equation.**  Its `KD` premise contains the right-hand side, and it and the `KU` premises are
subterms of the left-hand side, so any property of the arguments that passes to arguments
(`hQ`) holds of all of them. -/
theorem destructionWalk_spec {rhs : Sig.GTermPattern} {Q : Sig.GTermPattern → Prop}
    (hQ : ∀ g bs, Q (.func g bs) → ∀ b ∈ bs, Q b) :
    ∀ (pos : List Nat) (uprems : List Sig.GTermPattern) (funs pd : String)
      (as : List Sig.GTermPattern),
      pos ∈ positionsList rhs 0 as → (∀ u ∈ uprems, Q u) → (∀ a ∈ as, Q a) →
      ∀ d ∈ destructionWalk Sig rhs uprems funs pd as pos,
        rhs.occursIn d.carrier = true ∧ Q d.carrier ∧ ∀ k ∈ d.keys, Q k := by
  intro pos
  induction pos with
  | nil => intro _ _ _ _ _ _ _ d hd; simp [destructionWalk] at hd
  | cons i rest ih =>
      intro uprems funs pd as hpos hu ha d hd
      obtain ⟨i', rest', a, hpeq, -, ha', hrest⟩ := mem_positionsList hpos
      obtain ⟨rfl, rfl⟩ := List.cons.inj hpeq
      rw [Nat.sub_zero] at ha'
      have hQa : Q a := ha a (List.mem_of_getElem? ha')
      have hQu : ∀ u ∈ uprems ++ as.eraseIdx i, Q u := by
        intro u hu'
        rcases List.mem_append.mp hu' with h | h
        · exact hu u h
        · exact ha u (List.mem_of_mem_eraseIdx h)
      rw [destructionWalk] at hd
      split at hd
      · simp at hd
      · rename_i hne
        rw [ha'] at hd
        rcases List.mem_append.mp hd with hd | hd
        · split at hd
          · rw [List.mem_singleton] at hd
            subst hd
            exact ⟨occursIn_of_mem_positions a hrest, hQa, hQu⟩
          · simp at hd
        · split at hd
          · rename_i g bs _
            have hrne : rest ≠ [] := by
              intro h; rw [h] at hne; exact hne rfl
            exact ih _ _ _ bs (positions_func hrest hrne) hQu (hQ g bs hQa) d hd
          · simp at hd

/-- `destructionWalk_spec` for every rule `pathDestructions` emits, the arguments' property
given. -/
theorem pathDestructions_spec {rule : GRewriteRule Sig.toGTermSignature}
    {Q : Sig.GTermPattern → Prop} (hQ : ∀ g bs, Q (.func g bs) → ∀ b ∈ bs, Q b)
    (hargs : ∀ a ∈ rule.args, Q a) {d : Destruction Sig}
    (hd : d ∈ pathDestructions Sig rule) :
    rule.rhs.occursIn d.carrier = true ∧ Q d.carrier ∧ ∀ k ∈ d.keys, Q k := by
  rw [pathDestructions] at hd
  split at hd
  · simp at hd
  · split at hd
    · -- below the root
      rw [deeperDestructions, List.mem_flatMap] at hd
      obtain ⟨pos, hpos, hd⟩ := hd
      obtain ⟨i, rest, a, rfl, -, ha, hrest⟩ := mem_positionsList hpos
      rw [Nat.sub_zero] at ha
      simp only [ha] at hd
      split at hd
      · rename_i g bs heq
        cases heq
        have hQa : Q (.func g bs) := hargs _ (List.mem_of_getElem? ha)
        by_cases hr : rest = []
        · subst hr; simp [destructionWalk] at hd
        · exact destructionWalk_spec Sig hQ rest _ _ _ bs (positions_func hrest hr)
            (fun u hu => hargs u (List.mem_of_mem_eraseIdx hu)) (hQ g bs hQa) d hd
      · simp at hd
    · -- every rule
      rw [destructions, List.mem_flatMap] at hd
      obtain ⟨pos, hpos, hd⟩ := hd
      exact destructionWalk_spec Sig hQ pos [] _ _ rule.args hpos (by simp) hargs d hd

/-- What a destruction rule below the root inherits from its axiom: its `KD` premise and its `KU`
premises are well-formed and constructor-only, as the axiom's arguments are. -/
theorem kdRule_parts (rule : GRewriteRule Sig.toGTermSignature) (hv : rule.valid = true)
    {d : Destruction Sig} (hd : d ∈ pathDestructions Sig rule) :
    (d.carrier.wellFormed = true ∧ d.carrier.constructorOnly = true) ∧
      ∀ k ∈ d.keys, k.wellFormed = true ∧ k.constructorOnly = true := by
  simp only [GRewriteRule.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨_hdest, _harity⟩, hcons⟩, hwf⟩, _hrcons⟩, _hrwf⟩, _hsub⟩ := hv
  obtain ⟨-, hc, hkeys⟩ :=
    pathDestructions_spec Sig (Q := fun p => p.wellFormed = true ∧ p.constructorOnly = true)
      (fun g bs h b hb => by
        obtain ⟨hw, hc⟩ := h
        simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq,
          List.all_eq_true] at hw
        simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true,
          List.all_eq_true] at hc
        exact ⟨hw.2 b hb, hc.2 b hb⟩)
      (fun a ha => ⟨List.all_eq_true.mp hwf a ha, List.all_eq_true.mp hcons a ha⟩) hd
  exact ⟨hc, hkeys⟩

theorem kdRule_valid (rule : GRewriteRule Sig.toGTermSignature) (hv : rule.valid = true)
    {d : Destruction Sig} (hd : d ∈ pathDestructions Sig rule) :
    (kdRule Sig rule.rhs d).valid .attacker = true := by
  obtain ⟨⟨hcwf, -⟩, hkeys⟩ := kdRule_parts Sig rule hv hd
  have hrwf : rule.rhs.wellFormed = true := by
    simp only [GRewriteRule.valid, Bool.and_eq_true] at hv
    exact hv.1.2
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · -- wellScoped: `params` lists every metavariable of the premises and the conclusion
    apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [kdRule, GProtocolRule.metas, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_map, GFactPattern.metas_KD, GFactPattern.metas_KU, List.append_nil,
      List.mem_append, List.mem_flatMap] at hid ⊢
    grind
  · simp [kdRule, GProtocolRule.wellFormed, hcwf, hrwf, List.all_map, Function.comp_def]
    exact fun k hk => (hkeys k hk).1

/-- A destruction rule below the root is constructor-only. -/
theorem kdRule_constructorOnly (rule : GRewriteRule Sig.toGTermSignature) (hv : rule.valid = true)
    {d : Destruction Sig} (hd : d ∈ pathDestructions Sig rule) :
    (kdRule Sig rule.rhs d).constructorOnly = true := by
  obtain ⟨⟨-, hccons⟩, hkeys⟩ := kdRule_parts Sig rule hv hd
  have hrcons : rule.rhs.constructorOnly = true := by
    simp only [GRewriteRule.valid, Bool.and_eq_true] at hv
    exact hv.1.1.2
  simp [kdRule, GProtocolRule.constructorOnly, hccons, hrcons, List.all_map,
    Function.comp_def]
  exact fun k hk => (hkeys k hk).2

/-- The destruction rules for one declared axiom: `kdApplyRule` when it is the outermost
(`kdApplyTop`), then the others as `kdRule`s (`pathDestructions`).  With the rhs in a
single carrier and directly below its root, as in every builtin's equation, this is
`[kdApply ax]`. -/
def kdRulesOf (ax : GLawfulRewriteRule Sig.toGTermSignature) : List (GLawfulProtocolRule Sig) :=
  (if kdApplyTop Sig ax.rule then [kdApply Sig ax] else []) ++
    (pathDestructions Sig ax.rule).attach.map fun ⟨d, hd⟩ =>
      { rule := kdRule Sig ax.rule.rhs d
        role := .attacker
        valid := kdRule_valid Sig ax.rule ax.valid hd }

/-! ### Minimization -/

/-- `r'` makes `r` redundant: the same conclusions, and every premise of `r'` a premise of `r`.
The test of Tamarin's `minimizeIntruderRules`, which compares the premises as sets. -/
def subsumes (r' r : GProtocolRule Sig) : Bool :=
  decide (r'.conclusions = r.conclusions) && r'.premises.all (r.premises.contains ·)

/-- Tamarin's `isDoublePremiseRule`: a first premise `KD x` for a variable `x`, a premise
`KU x`, and a ground conclusion (Tamarin also asks that no private symbol occurs; Tamalean has
none).  No rule `kdRulesOf` generates has this shape: a conclusion is ground only for a ground
right-hand side, whose one rule is `kdApplyRule`, and a `KD` premise of that rule contains the
right-hand side, so it is no variable.  The filter completes the minimization as Tamarin
states it. -/
def doublePremise (r : GProtocolRule Sig) : Bool :=
  match r.premises with
  | .KD (.metaVar x) :: prems =>
      r.conclusions.all (·.metas.isEmpty) && prems.contains (.KU (.metaVar x))
  | _ => false

/-- Tamarin's `go` in `minimizeIntruderRules`: a rule is dropped when a rule kept before it or
any rule after it makes it redundant.  Of two rules with the same conclusions and premises, the
later is kept. -/
def minimizeGo : List (GLawfulProtocolRule Sig) → List (GLawfulProtocolRule Sig) →
    List (GLawfulProtocolRule Sig)
  | checked, [] => checked.reverse
  | checked, r :: unchecked =>
      minimizeGo
        (if (checked ++ unchecked).any (fun r' => subsumes Sig r'.rule r.rule) then checked
          else r :: checked)
        unchecked

/-- Tamarin's `minimizeIntruderRules` in trace mode.  It removes a rule when another rule has the
same conclusions and some of its premises, an exact duplicate included, so whatever an instance
of a removed rule concludes, a remaining rule concludes from the same premises.  The attacker
derives the same messages and the traces have the same actions, which is all a lemma reads;
what changes is only which rules a trace's steps may name. -/
def minimizeDestructionRules (rules : List (GLawfulProtocolRule Sig)) :
    List (GLawfulProtocolRule Sig) :=
  (minimizeGo Sig [] rules).filter fun r => !doublePremise Sig r.rule

theorem mem_minimizeGo {lr : GLawfulProtocolRule Sig} :
    ∀ {checked rules : List (GLawfulProtocolRule Sig)}, lr ∈ minimizeGo Sig checked rules →
      lr ∈ checked ∨ lr ∈ rules
  | checked, [], h => by simpa [minimizeGo] using h
  | checked, r :: rules, h => by
      rw [minimizeGo] at h
      rcases mem_minimizeGo h with h | h
      · split at h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_minimizeDestructionRules {rules : List (GLawfulProtocolRule Sig)}
    {lr : GLawfulProtocolRule Sig} (h : lr ∈ minimizeDestructionRules Sig rules) :
    lr ∈ rules := by
  rw [minimizeDestructionRules, List.mem_filter] at h
  simpa using mem_minimizeGo Sig h.1

/-- The destruction rules for all declared rewrite rules — the destruction counterpart of
`kuApplyRules`: Tamarin's rules for every axiom (`kdRulesOf`), minimized as Tamarin minimizes
them.  Note the iteration is over the *axioms*, not over destructor symbols: a destructor's
deduction behaviour is determined entirely by its axioms (which argument carries the secret,
what shape it must have, what comes out), and one destructor may have several axioms.

For axioms whose right-hand side sits directly below the root of its one carrier, and none
making another's rule redundant, this is `axioms.map (kdApply Sig)`: one `kd_f` rule each, in
declaration order. -/
def kdApplyRules (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  minimizeDestructionRules Sig (axioms.flatMap (kdRulesOf Sig))

/-- Every destruction rule is one of an axiom's `kdRulesOf`. -/
theorem mem_kdApplyRules {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {lr : GLawfulProtocolRule Sig} (h : lr ∈ kdApplyRules Sig axioms) :
    ∃ ax ∈ axioms, lr ∈ kdRulesOf Sig ax := by
  have := mem_minimizeDestructionRules Sig h
  rwa [List.mem_flatMap] at this

/-- A rule of `kdRulesOf ax` is `kdApply ax` or the `kdRule` of one of its `pathDestructions`. -/
theorem mem_kdRulesOf {ax : GLawfulRewriteRule Sig.toGTermSignature}
    {lr : GLawfulProtocolRule Sig} (h : lr ∈ kdRulesOf Sig ax) :
    (kdApplyTop Sig ax.rule = true ∧ lr = kdApply Sig ax) ∨
      ∃ d ∈ pathDestructions Sig ax.rule,
        lr.rule = kdRule Sig ax.rule.rhs d ∧ lr.role = .attacker := by
  rw [kdRulesOf, List.mem_append] at h
  rcases h with h | h
  · split at h
    · exact .inl ⟨‹_›, List.mem_singleton.mp h⟩
    · simp at h
  · rw [List.mem_map] at h
    obtain ⟨⟨d, hd⟩, -, rfl⟩ := h
    exact .inr ⟨d, hd, rfl, rfl⟩

/-- A destruction rule concludes `KD` of its axiom's right-hand side, and nothing else. -/
theorem kdRulesOf_conclusions {ax : GLawfulRewriteRule Sig.toGTermSignature}
    {lr : GLawfulProtocolRule Sig} (h : lr ∈ kdRulesOf Sig ax) :
    lr.rule.conclusions = [.KD ax.rule.rhs] := by
  rcases mem_kdRulesOf Sig h with ⟨-, rfl⟩ | ⟨d, -, hr, -⟩
  · rfl
  · rw [hr]; rfl

/-- A destruction rule emits no action. -/
theorem kdRulesOf_actions {ax : GLawfulRewriteRule Sig.toGTermSignature}
    {lr : GLawfulProtocolRule Sig} (h : lr ∈ kdRulesOf Sig ax) : lr.rule.actions = [] := by
  rcases mem_kdRulesOf Sig h with ⟨-, rfl⟩ | ⟨d, -, hr, -⟩
  · rfl
  · rw [hr]; rfl

/-! ### Right-hand sides directly below their carrier's root -/

/-- Once the right-hand side is among the siblings met, the walk emits nothing more. -/
theorem destructionWalk_eq_nil_of_mem {rhs : Sig.GTermPattern} :
    ∀ (pos : List Nat) (uprems : List Sig.GTermPattern) (funs pd : String)
      (as : List Sig.GTermPattern), rhs ∈ uprems →
      destructionWalk Sig rhs uprems funs pd as pos = [] := by
  intro pos
  induction pos with
  | nil => intros; simp [destructionWalk]
  | cons i rest ih =>
      intro uprems funs pd as hmem
      rw [destructionWalk]
      split
      · rfl
      · split
        · rfl
        · rename_i t _
          have hmem' : rhs ∈ uprems ++ as.eraseIdx i := List.mem_append_left _ hmem
          rw [ite_eq_right (fun h => h.2 hmem'), List.nil_append]
          split
          · exact ih _ _ _ _ hmem'
          · rfl

/-- **No rule below the root** for an axiom whose right-hand side is a variable standing
directly in its one carrier `g(c₁, …, cₙ)`: the walk down any other occurrence of it meets
that argument as a sibling.  Every builtin's equation has this shape. -/
theorem pathDestructions_eq_nil_of_flat {rule : GRewriteRule Sig.toGTermSignature}
    {g : Sig.FunSym} {cargs : List Sig.GTermPattern} {y : TermMetaId} {i : Nat}
    (hfilter : rule.args.filter (rule.rhs.occursIn ·) = [.func g cargs])
    (hrhs : rule.rhs = .metaVar y) (hi : cargs[i]? = some (.metaVar y)) :
    pathDestructions Sig rule = [] := by
  have hne : rule.rhs.metas.isEmpty = false := by rw [hrhs]; rfl
  rw [pathDestructions, ite_eq_right (by simp [hne]), hfilter]
  dsimp only
  rw [deeperDestructions, List.flatMap_eq_nil_iff]
  intro pos hpos
  obtain ⟨i₀, rest, a, rfl, -, ha, hrest⟩ := mem_positionsList hpos
  rw [Nat.sub_zero] at ha
  -- the argument the position runs through contains the rhs, so it is the carrier
  have hacar : a = .func g cargs := by
    have hmem : a ∈ rule.args.filter (rule.rhs.occursIn ·) :=
      List.mem_filter.mpr ⟨List.mem_of_getElem? ha, occursIn_of_mem_positions a hrest⟩
    rw [hfilter] at hmem
    exact List.mem_singleton.mp hmem
  subst hacar
  simp only [ha]
  -- one level down: the child on the path is not `y` itself, so `y` is a sibling
  cases rest with
  | nil => simp [destructionWalk]
  | cons j rest' =>
      rw [destructionWalk]
      split
      · rfl
      · rename_i hne'
        have hpos' := positions_func hrest (List.cons_ne_nil j rest')
        obtain ⟨j', rest'', t, hjeq, -, ht, hrest'⟩ := mem_positionsList hpos'
        obtain ⟨rfl, rfl⟩ := List.cons.inj hjeq
        rw [Nat.sub_zero] at ht
        rw [ht]
        dsimp only
        have hty : t ≠ .metaVar y := by
          intro h
          subst h
          rw [← hrhs, positions_self] at hrest'
          simp only [List.mem_singleton] at hrest'
          exact hne' (by simp [hrest'])
        have hij : i ≠ j := by
          intro h; subst h; rw [hi] at ht; exact hty (Option.some.inj ht).symm
        have hy : rule.rhs ∈ rule.args.eraseIdx i₀ ++ cargs.eraseIdx j := by
          refine List.mem_append_right _ ?_
          rw [hrhs, List.mem_eraseIdx_iff_getElem?]
          exact ⟨i, hij, hi⟩
        rw [ite_eq_right (fun h => h.2 hy), List.nil_append]
        split
        · exact destructionWalk_eq_nil_of_mem Sig _ _ _ _ _ hy
        · rfl

/-- **Theory deconstruction** at one symbol `f` of the model's equational theory and one
argument position `i`:
`[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(x₁,…,xₙ)]`, no action label, conclusion normalized as
every conclusion is.

**Why it is needed.**  Destructors fire only on *deconstruction* (`KD`) knowledge, and
without this rule theory algebra happens only on the construction side (`kuApply`).  Then
a message that surfaces only through a theory cancellation can never be taken apart: from
`KD(<~s,~t> ⊕ ~m)` and `KD(~m)` the attacker can build `KU(<~s,~t>)`, but `fst` needs
`KD(<~s,~t>)`, so it never learns `~s`.  Tamarin's attacker does learn it (it falsifies
`secret_s` of the five-line model in `Tamalean/Test/Attacker/XorGap.lean`), so without the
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
  then produces no rule at all.
* *It is not for a union.*  Tamarin's intruder rules for multisets are `d_union` and
  `c_union` alone (`multisetIntruderRules`), and no variant of this rule is among them: a
  union cancels nothing, so at a union the rule would only build `KD` of a larger union.
  The frontend passes the union symbol as a union symbol (`kdUnionRule`), not in this
  list. -/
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

theorem kdTheoryRule_valid (f : Sig.FunSym) (i : Nat) :
    (kdTheoryRule Sig f i).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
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

/-- The theory-deconstruction rule of a constructor symbol is constructor-only. -/
theorem kdTheoryRule_constructorOnly (f : Sig.FunSym) (i : Nat)
    (hf : Sig.isDestructor f = false) : (kdTheoryRule Sig f i).constructorOnly = true := by
  simp [kdTheoryRule, GProtocolRule.constructorOnly, List.all_map,
    Function.comp_def, apply_ite GFactPattern.constructorOnly, ite_self, hf]

/-- The theory-deconstruction rules for the symbols `thys` of the model's equational theory:
one per symbol and argument position (so none for a constant such as `one` or `zero`).
Destructor symbols are skipped, exactly as in `kuApplyRules` — no theory symbol is one. -/
def kdTheoryRules (thys : List Sig.FunSym) : List (GLawfulProtocolRule Sig) :=
  (thys.filter (fun f => !Sig.isDestructor f)).attach.flatMap fun ⟨f, _⟩ =>
    (List.range (Sig.funArity f)).map fun i =>
      { rule := kdTheoryRule Sig f i
        role := .attacker
        valid := kdTheoryRule_valid Sig f i }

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

/-- **Union deconstruction** at a binary symbol `f` that the model's equational theory makes a
*union*: associative and commutative, with no further equation, as multiset union is.
`[KD f(x, y)] --> [KD x]`, no action label, premise and conclusion normalized as every fact is.

**It is Tamarin's `d_union`** (`multisetIntruderRules` in
`lib/theory/src/Theory/Tools/IntruderRules.hs`): `[KD(x ++ y)] --> [KD(x)]`, taken modulo AC.
A step's premise is the normal form of `f(x, y)` at its valuation, and the normalizer of a union
flattens and sorts, so `KD(a ++ b ++ c)` is the premise of the instance at `x := a ++ b`,
`y := c` as much as of the one at `x := b`, `y := a ++ c`.  The one rule so concludes every
non-empty proper sub-multiset of a deconstructed union, as Tamarin's does, and needs no twin for
the second argument (`kdUnionStep_instance`, in
`Tamalean/Core/Normalized/UnionDeconstruction.lean`: every instance of Tamarin's rule modulo the
equations is a step of this one).

**Why it is needed.**  A theory-deconstruction rule (`kdTheoryRule`) only *builds*
deconstruction knowledge at its symbol: `[KD x, KU y] --> [KD f(x, y)]`.  Under xor or
Diffie-Hellman the normal form of its conclusion can be smaller than a premise, and that is how
those theories' deconstruction arises.  A union cancels nothing, so no such rule takes one
apart (a union symbol gets none), and without this rule the attacker who receives `~s ++ 'a'`
never learns `~s`.  Tamarin's attacker does (it falsifies `secret_s` of the four-line model in
`Tamalean/Test/Attacker/UnionGap.lean`), so without this rule Tamalean proves lemmas Tamarin
refutes (that one, in `Tamalean/Test/Attacker/UnionGapBefore.lean`).

**It is for a union only.**  At a symbol with a further equation the rule is not Tamarin's: from
`KD(a ⊕ b)` its attacker does not learn `a`.  The generator takes the union symbols as a list of
their own, which the frontend fills for `builtins: multiset` alone. -/
def kdUnionRule (f : Sig.FunSym) : GProtocolRule Sig :=
  { name := s!"d_{Sig.funName f}"
    params := [⟨0⟩, ⟨1⟩]
    premises := [.KD (.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩])]
    actions := []
    conclusions := [.KD (.metaVar ⟨0⟩)]
    sideConditions := [] }

theorem kdUnionRule_valid (f : Sig.FunSym) (har : Sig.funArity f = 2) :
    (kdUnionRule Sig f).valid .attacker = true := by
  simp [GProtocolRule.valid, GProtocolRule.wellScoped, GProtocolRule.metas, kdUnionRule,
    GProtocolRule.wellFormed, har]

/-- The union-deconstruction rule of a constructor symbol is constructor-only. -/
theorem kdUnionRule_constructorOnly (f : Sig.FunSym) (hf : Sig.isDestructor f = false) :
    (kdUnionRule Sig f).constructorOnly = true := by
  simp [kdUnionRule, GProtocolRule.constructorOnly, hf]

/-- The lawful union-deconstruction rule of a binary constructor `f`.  That `f` is a constructor
(`_hf`) is what makes the rule constructor-only (`kdUnionRule_constructorOnly`); validity needs
the arity alone. -/
def kdUnion (f : Sig.FunSym) (_hf : Sig.isDestructor f = false) (har : Sig.funArity f = 2) :
    GLawfulProtocolRule Sig where
  rule := kdUnionRule Sig f
  role := .attacker
  valid := kdUnionRule_valid Sig f har

/-- A binary constructor: what `kdUnionRules` asks of a union symbol. -/
def binaryConstructor (f : Sig.FunSym) : Bool :=
  !Sig.isDestructor f && Sig.funArity f == 2

theorem binaryConstructor_spec {f : Sig.FunSym} (h : binaryConstructor Sig f = true) :
    Sig.isDestructor f = false ∧ Sig.funArity f = 2 := by
  simpa [binaryConstructor] using h

/-- The union-deconstruction rules for the union symbols `unions` of the model's equational
theory: one per symbol.  A symbol that is a destructor or not binary is skipped: a union is
neither. -/
def kdUnionRules (unions : List Sig.FunSym) : List (GLawfulProtocolRule Sig) :=
  (unions.filter (binaryConstructor Sig)).attach.map fun ⟨f, hf⟩ =>
    kdUnion Sig f (binaryConstructor_spec Sig (List.mem_filter.mp hf).2).1
      (binaryConstructor_spec Sig (List.mem_filter.mp hf).2).2

@[simp] theorem kdUnionRules_nil : kdUnionRules Sig [] = [] := rfl

/-- A union-deconstruction rule is the rule of one listed binary constructor symbol. -/
theorem mem_kdUnionRules {unions : List Sig.FunSym} {lr : GLawfulProtocolRule Sig}
    (h : lr ∈ kdUnionRules Sig unions) :
    ∃ f ∈ unions, Sig.isDestructor f = false ∧ Sig.funArity f = 2 ∧
      lr.rule = kdUnionRule Sig f ∧ lr.role = .attacker := by
  rw [kdUnionRules, List.mem_map] at h
  obtain ⟨⟨f, hf⟩, -, rfl⟩ := h
  obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
  obtain ⟨hnd, har⟩ := binaryConstructor_spec Sig hf2
  exact ⟨f, hf1, hnd, har, rfl, rfl⟩

/-- The union-deconstruction rule of every listed binary constructor is among the rules. -/
theorem kdUnion_mem_kdUnionRules {unions : List Sig.FunSym} {f : Sig.FunSym} (h : f ∈ unions)
    (hf : Sig.isDestructor f = false) (har : Sig.funArity f = 2) :
    kdUnion Sig f hf har ∈ kdUnionRules Sig unions := by
  have hmem : f ∈ unions.filter (binaryConstructor Sig) :=
    List.mem_filter.mpr ⟨h, by simp [binaryConstructor, hf, har]⟩
  rw [kdUnionRules, List.mem_map]
  exact ⟨⟨f, hmem⟩, List.mem_attach _ _, rfl⟩

end AttackerRules

/-- The default attacker: the signature-independent Dolev-Yao steps, the
construction rules for every declared constructor symbol, the destruction
steps derived from the protocol's rewrite rules, the theory-deconstruction
steps for the symbols `thys` of the model's equational builtin, and the
union-deconstruction steps for its union symbols `unions` — every protocol
registry prepends these.

`thys` defaults to `[]`: a free-algebra model (no equational builtin) gets no
theory-deconstruction rule, and neither does a model over multiset union, whose
one builtin symbol is a union symbol; its list is *exactly* the one without the
parameter (the trailing `kdTheoryRules Sig []` is `[]`).  Every lemma stated over
`defaultAttackerRules Sig axioms` is therefore a lemma about registries *without*
theory rules — that is the "no theory rules" hypothesis, carried by the default.

`unions` defaults to `[]` in the same way: only a model over multiset union passes a
symbol, and a lemma stated over `defaultAttackerRules Sig axioms thys` is a lemma about
registries *without* union deconstruction (`defaultAttackerRules_unions_nil`). -/
def defaultAttackerRules (Sig : GProtocolSignature)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (thys : List Sig.FunSym := []) (unions : List Sig.FunSym := []) :
    List (GLawfulProtocolRule Sig) :=
  [AttackerRules.fr Sig, AttackerRules.coerce Sig, AttackerRules.pub Sig,
   AttackerRules.genFresh Sig, AttackerRules.isend Sig, AttackerRules.irecv Sig,
   AttackerRules.iequality Sig]
    ++ AttackerRules.kuApplyRules Sig
    ++ AttackerRules.kdApplyRules Sig axioms
    ++ AttackerRules.kdTheoryRules Sig thys
    ++ AttackerRules.kdUnionRules Sig unions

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

/-- Without union symbols the default attacker ends with the theory-deconstruction rules — the
list before union deconstruction existed. -/
theorem defaultAttackerRules_unions_nil (Sig : GProtocolSignature)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (thys : List Sig.FunSym) :
    defaultAttackerRules Sig axioms thys =
      [AttackerRules.fr Sig, AttackerRules.coerce Sig, AttackerRules.pub Sig,
       AttackerRules.genFresh Sig, AttackerRules.isend Sig, AttackerRules.irecv Sig,
       AttackerRules.iequality Sig]
        ++ AttackerRules.kuApplyRules Sig
        ++ AttackerRules.kdApplyRules Sig axioms
        ++ AttackerRules.kdTheoryRules Sig thys := by
  simp [defaultAttackerRules]

/-! ## The default attacker is constructor-only

Rule validity does not ask an attacker rule to be constructor-only (`GProtocolRule.valid`); the
default attacker is, rule by rule: it constructs at constructor symbols only, and its
deconstruction rules mention the destructors' arguments and right-hand sides, never the
destructors.  So a registry made of it and constructor-only protocol rules passes the registry's
check (`GRuleRegistry.constructorOnly_of_default`). -/

namespace AttackerRules

variable (Sig : GProtocolSignature)

/-- Every destruction rule of a declared axiom is constructor-only. -/
theorem kdRulesOf_constructorOnly (ax : GLawfulRewriteRule Sig.toGTermSignature)
    {lr : GLawfulProtocolRule Sig} (h : lr ∈ kdRulesOf Sig ax) :
    lr.rule.constructorOnly = true := by
  rcases mem_kdRulesOf Sig h with ⟨-, rfl⟩ | ⟨d, hd, hr, -⟩
  · exact kdApplyRule_constructorOnly Sig ax.rule ax.valid
  · rw [hr]; exact kdRule_constructorOnly Sig ax.rule ax.valid hd

/-- **Every rule of the default attacker is constructor-only**, whatever its axioms, theory
symbols and union symbols. -/
theorem defaultAttackerRules_constructorOnly
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (thys unions : List Sig.FunSym) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys unions, lr.rule.constructorOnly = true := by
  intro lr hlr
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
  · rcases hlr with h | h | h | h | h | h | h <;> subst h <;> rfl
  · rw [kuApplyRules, List.mem_map] at hlr
    obtain ⟨⟨f, hf⟩, -, rfl⟩ := hlr
    exact kuApplyRule_constructorOnly Sig f (by simpa using (List.mem_filter.mp hf).2)
  · obtain ⟨ax, -, h⟩ := mem_kdApplyRules Sig hlr
    exact kdRulesOf_constructorOnly Sig ax h
  · obtain ⟨f, -, hf, i, -, hr, -⟩ := mem_kdTheoryRules Sig hlr
    rw [hr]; exact kdTheoryRule_constructorOnly Sig f i hf
  · obtain ⟨f, -, hf, -, hr, -⟩ := mem_kdUnionRules Sig hlr
    rw [hr]; exact kdUnionRule_constructorOnly Sig f hf

/-- **Every rule of the default attacker is the attacker's**, whatever its axioms, theory symbols
and union symbols. -/
theorem defaultAttackerRules_role
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (thys unions : List Sig.FunSym) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys unions, lr.role = .attacker := by
  intro lr hlr
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
  · rcases hlr with h | h | h | h | h | h | h <;> subst h <;> rfl
  · rw [kuApplyRules, List.mem_map] at hlr
    obtain ⟨⟨f, hf⟩, -, rfl⟩ := hlr
    rfl
  · obtain ⟨ax, -, h⟩ := mem_kdApplyRules Sig hlr
    rcases mem_kdRulesOf Sig h with ⟨-, rfl⟩ | ⟨d, -, -, hr⟩
    · rfl
    · exact hr
  · obtain ⟨f, -, -, i, -, -, hr⟩ := mem_kdTheoryRules Sig hlr
    exact hr
  · obtain ⟨f, -, -, -, -, hr⟩ := mem_kdUnionRules Sig hlr
    exact hr

end AttackerRules

end Tamalean.Core
