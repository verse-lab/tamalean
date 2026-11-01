module

public import Tamalean.Core.Normalized.DeconChain
public import Tamalean.Core.NonRedundant.Merges
public import Tamalean.Core.Normalized.Constructible
public import Tamalean.Core.Normalized.FreshnessSound

/-!
# Deconstruction before construction: Tamarin's normal-form condition N6

Tamarin's normal dependency graphs order the attacker's knowledge of one message: a node
concluding `K↓(m)` comes before a node concluding `K↑(m)`, and the `K↑(m)` node is a `coerce` or
the construction of a pair or an inverse (CSF'12, §V-C, condition N6).  Its constraint solver adds
the ordering in its simplifier, before every proof step (`exploitUniqueMsgOrder` in
`lib/theory/src/Theory/Constraint/Solver/Simplify.hs`, "CR-rule *N6*").  A deconstruction of a
message the attacker has already built adds nothing he could not get otherwise, and neither does
a construction of a message he has already received.

Here it is a redundancy criterion, for the terms a predicate `transparent` declares transparent
(the applications of pairing's transparent constructors, which the attacker builds from their
components):

* **the criterion** (`DeconstructionFirst`, on ordered pairs of steps): no step concludes `KD t`
  after a step concluding `KU t`; and a step concluding `KU t` after a step concluding `KD t` is a
  `coerce`, or `t` is transparent.
* **the redundancy elimination** (`DeconstructionFirst.eliminate`), in two passes:
  - `dropKDAfterKU`, a removal with *rebasing*: every step concluding `KD t` for a `KU t`
    concluded before it is dropped, and so is an equality check on such a `KD`.  A destruction
    that reads such a dropped `KD u` is moved onto Tamarin's deconstruction rule one or more
    levels down the path of its equation (`rebaseWalk`), whose `KD` premise the attacker has from
    an earlier step: since `KU u` came first and is no `coerce` (that would need `KD u` earlier),
    it is a construction, whose arguments are known (`KU`), and the walk descends into the
    argument on the path until it finds one known by deconstruction.  The step keeps its
    conclusion and its (empty) label.
  - `coerceKnown`, a map that keeps every conclusion and label: a step concluding `KU t` for a
    `KD t` concluded before it, other than a `coerce` and for a `t` that is not transparent,
    becomes `coerce t`.
* **what it needs of the earlier criteria**: the merges (N5↑, N5↓), so that each `KU` and each
  `KD` fact is concluded once.  Both passes keep the conclusions and labels of the steps they
  keep, in order, so they keep the merges, fresh names and pairing (the new `coerce`s are of terms
  that are not transparent).
* **what it needs of the registry** (`DeconstructionFirst.Requirements`): a check of its rules,
  decided once per model by the kernel (`DeconstructionFirst.okB`), and a law of its carrier.
  The check asks for Tamarin's per-position deconstruction rules, closed under the walk
  (`walkClosed`; `AttackerRules.kdRulesOf` generates them, `destructionWalk`), with every walk
  through symbols at which the carrier is argument-wise (`walkArgwise`); the attacker's rules as
  the only ones concluding knowledge; and no theory-deconstruction rule (`d_exp`, `d_xor`), whose
  `KD` premise does not carry its conclusion.  The law is that no construction concludes an
  application of another argument-wise symbol (`GTheory.KeepsArgwiseRoots`): so the `KU` of such
  an application that came first is the symbol's own construction (`args_known`).  A model
  without an equational builtin passes, with or without ground equations; a model with normal
  deduction has the criterion with another first pass (`RedundancyDeductionOrder.lean`).

The checker's use of the criterion (`Reduction.kdBeforeKu`) lives on the checker's side; what it
needs is proved here as a trace fact (`kdBeforeKu_of_deconstructionFirst`): on a non-redundant
trace, a step concluding `KD u` comes before a step logging `KU u`, which is a `coerce` unless `u`
is transparent.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The criterion -/

/-- **Deconstruction before construction, for an ordered pair of steps** (Tamarin's
normal-form condition N6): the later step `b` concludes no `KD t` for a `KU t` the earlier step
`a` concluded; and when `b` concludes `KU t` for a `KD t` that `a` concluded, `b` is a `coerce`, or
`t` is transparent (an application of a transparent constructor, which the attacker builds from
its components). -/
def DeconstructionFirstPair (transparent : Sig.GTerm → Bool) (a b : GStep Sig) : Prop :=
  (∀ t, GFact.KU t ∈ a.conclusion → GFact.KD t ∉ b.conclusion) ∧
    ∀ t, GFact.KD t ∈ a.conclusion → GFact.KU t ∈ b.conclusion →
      b.lawfulRule = AttackerRules.coerce Sig ∨ transparent t = true

/-- **The criterion of deconstruction before construction** (Tamarin's N6): every step is in
that relation with every later one. -/
def DeconstructionFirst (transparent : Sig.GTerm → Bool) : GDetailedTrace Sig → Prop :=
  PairwiseOrdered (DeconstructionFirstPair transparent)

/-- The term of a `KU` fact. -/
def GFact.kuTerm? : GFact Sig → Option Sig.GTerm
  | .KU t => some t
  | _ => none

/-- The term of a `KD` fact. -/
def GFact.kdTerm? : GFact Sig → Option Sig.GTerm
  | .KD t => some t
  | _ => none

theorem GFact.kuTerm?_eq_some {f : GFact Sig} {t : Sig.GTerm} :
    f.kuTerm? = some t ↔ f = .KU t := by
  cases f <;> simp [GFact.kuTerm?]

theorem GFact.kdTerm?_eq_some {f : GFact Sig} {t : Sig.GTerm} :
    f.kdTerm? = some t ↔ f = .KD t := by
  cases f <;> simp [GFact.kdTerm?]

/-- The criterion for one pair, with its quantifiers bounded by the steps' conclusions. -/
theorem deconstructionFirstPair_iff (transparent : Sig.GTerm → Bool) (a b : GStep Sig) :
    DeconstructionFirstPair transparent a b ↔
      (∀ f ∈ a.conclusion, ∀ g ∈ b.conclusion, f.kuTerm? = none ∨ f.kuTerm? ≠ g.kdTerm?) ∧
      (∀ f ∈ a.conclusion, ∀ g ∈ b.conclusion, f.kdTerm? = none ∨ f.kdTerm? ≠ g.kuTerm? ∨
        b.lawfulRule = AttackerRules.coerce Sig ∨ f.kdTerm?.map transparent = some true) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun f hf g hg => ?_, fun f hf g hg => ?_⟩
    · cases hk : f.kuTerm? with
      | none => exact .inl rfl
      | some t =>
          refine .inr fun heq => ?_
          rw [GFact.kuTerm?_eq_some] at hk
          have hg' := GFact.kdTerm?_eq_some.mp heq.symm
          subst hk hg'
          exact h₁ t hf hg
    · cases hk : f.kdTerm? with
      | none => exact .inl rfl
      | some t =>
          rw [GFact.kdTerm?_eq_some] at hk
          subst hk
          cases hg' : g.kuTerm? with
          | none => exact .inr (.inl (by simp))
          | some u =>
              by_cases htu : t = u
              · subst htu
                rw [GFact.kuTerm?_eq_some] at hg'
                subst hg'
                rcases h₂ t hf hg with h | h
                · exact .inr (.inr (.inl h))
                · exact .inr (.inr (.inr (by simp [h])))
              · exact .inr (.inl (by simp [htu]))
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun t ha hb => ?_, fun t ha hb => ?_⟩
    · rcases h₁ _ ha _ hb with h | h
      · simp [GFact.kuTerm?] at h
      · exact h (by simp [GFact.kuTerm?, GFact.kdTerm?])
    · rcases h₂ _ ha _ hb with h | h | h | h
      · simp [GFact.kdTerm?] at h
      · exact absurd (by simp [GFact.kdTerm?, GFact.kuTerm?]) h
      · exact .inl h
      · exact .inr (by simpa [GFact.kdTerm?] using h)

instance (transparent : Sig.GTerm → Bool) (a b : GStep Sig) :
    Decidable (DeconstructionFirstPair transparent a b) :=
  decidable_of_iff _ (deconstructionFirstPair_iff transparent a b).symm

instance (transparent : Sig.GTerm → Bool) (dt : GDetailedTrace Sig) :
    Decidable (DeconstructionFirst transparent dt) := by
  unfold DeconstructionFirst PairwiseOrdered
  infer_instance

/-! ## What the package needs of the registry -/

namespace DeconstructionFirst

/-- The rule concludes a `KU` fact. -/
def concludesKU (r : GProtocolRule Sig) : Bool := r.conclusions.any fun C => (kuArg? C).isSome

/-- The rule reads a `KD` fact. -/
def readsKD (r : GProtocolRule Sig) : Bool := r.premises.any fun P => (kdArg? P).isSome

/-- **The rule `r` covers the destruction** with `KD` premise `q`, `KU` premises `keys` and
conclusion `KD ρ`: it concludes `KD ρ` from some of those premises, with no action and no side
condition.  Tamarin's minimization of its deconstruction rules (`minimizeIntruderRules`,
`AttackerRules.minimizeDestructionRules`) removes a rule only when another one covers it. -/
def covers (r : GProtocolRule Sig) (q : Sig.GTermPattern) (keys : List Sig.GTermPattern)
    (ρ : Sig.GTermPattern) : Bool :=
  r.actions.isEmpty && r.sideConditions.isEmpty && decide (r.conclusions = [.KD ρ]) &&
    r.premises.all fun P => decide (P = .KD q) || match kuArg? P with
      | some k => keys.contains k
      | none => false

/-- The first rule of `rules` that covers the destruction (`covers`). -/
def coverRule? (rules : List (GLawfulProtocolRule Sig)) (q : Sig.GTermPattern)
    (keys : List Sig.GTermPattern) (ρ : Sig.GTermPattern) : Option (GLawfulProtocolRule Sig) :=
  rules.find? fun lr => covers lr.rule q keys ρ

/-- The bound on the depth of the walk down an equation (`walkClosed`, `rebaseWalk`): deeper than
any equation the frontend accepts. -/
def walkFuel : Nat := 32

/-- **Tamarin's per-position deconstruction rules are closed under the walk** from the `KD`
premise `p` of a deconstruction with `KU` premises `keys` and conclusion `KD ρ`: either `p` is
`ρ`; or the first argument `q` of `p` on the path to `ρ` is `ρ`, or `ρ` is among the `KU` premises
of the rule one level down (Tamarin emits no rule there: the conclusion is known); or a rule of
`rules` covers the rule one level down (the `KD` premise `q`, the `KU` premises `keys` and the
other arguments of `p`), and the walk is closed from there.  Tamarin's `destructionRules`
(`Theory/Tools/IntruderRules.hs`; here `AttackerRules.destructionWalk`) emits exactly those rules
along the path. -/
def walkClosed (rules : List (GLawfulProtocolRule Sig)) (ρ : Sig.GTermPattern) :
    Nat → Sig.GTermPattern → List Sig.GTermPattern → Bool
  | 0, _, _ => false
  | n + 1, p, keys =>
      decide (p = ρ) || match p with
        | .func _ cs =>
            match cs.findIdx? (ρ.occursIn ·) with
            | some i =>
                match cs[i]? with
                | some q =>
                    decide (q = ρ) || (keys ++ cs.eraseIdx i).contains ρ ||
                      ((coverRule? rules q (keys ++ cs.eraseIdx i) ρ).isSome &&
                        walkClosed rules ρ n q (keys ++ cs.eraseIdx i))
                | none => false
            | none => false
        | _ => false

/-- **The walk down a destruction's equation descends through symbols of the gate `argwise`
only** (`walkClosed`, `rebaseWalk`): from the `KD` premise `p`, every application on the path to
the conclusion `ρ`, through the first argument in which `ρ` occurs, has a gated head.  The walk
reads the arguments of an instance of such an application off its normal form. -/
def walkArgwise (argwise : Sig.FunSym → Bool) (ρ : Sig.GTermPattern) :
    Nat → Sig.GTermPattern → Bool
  | 0, _ => true
  | n + 1, p =>
      decide (p = ρ) || match p with
        | .func f cs => argwise f && match cs.findIdx? (ρ.occursIn ·) with
            | some i => match cs[i]? with
                | some q => walkArgwise argwise ρ n q
                | none => true
            | none => true
        | _ => true

/-- **The walk of the rule's destruction descends through gated symbols only**
(`walkArgwise`); a rule that is no destruction passes. -/
def walkArgwiseB (argwise : Sig.FunSym → Bool) (lr : GLawfulProtocolRule Sig) : Bool :=
  match destruction? lr.rule with
  | some (c, _, ρ) => walkArgwise argwise ρ walkFuel c
  | none => true

/-- One of the attacker's construction rules, `ku_f` for a constructor `f`. -/
def isConstruction (lr : GLawfulProtocolRule Sig) : Bool :=
  Sig.funSymbols.any fun f => !Sig.isDestructor f && decide (lr.rule = AttackerRules.kuApplyRule Sig f)

/-- **What the package needs of one rule**: only `coerce`, `pub`, `gen_fresh` and the
construction rules conclude `KU`; a rule concluding `KD` logs nothing and concludes nothing else;
and a rule reading `KD` is `coerce`, the equality check, or a destruction whose walk is closed
(`walkClosed`). -/
def ruleOkB (rules : List (GLawfulProtocolRule Sig)) (lr : GLawfulProtocolRule Sig) : Bool :=
  (!concludesKU lr.rule || decide (lr = AttackerRules.coerce Sig) ||
      decide (lr = AttackerRules.pub Sig) || decide (lr = AttackerRules.genFresh Sig) ||
      isConstruction lr) &&
    (!concludesKD lr.rule || (lr.rule.actions.isEmpty && decide (lr.rule.conclusions.length = 1))) &&
    (!readsKD lr.rule || decide (lr = AttackerRules.coerce Sig) ||
      decide (lr = AttackerRules.iequality Sig) ||
      match destruction? lr.rule with
      | some (c, keys, ρ) => walkClosed rules ρ walkFuel c keys
      | none => false)

/-- **What deconstruction before construction needs of a registry's rules**, decided once per
model: fresh names from the `fr` rule only (`freshPayloadCheck`); rules that derive the knowledge
they log or conclude alone (the merges' requirements); `coerce`; every rule `ruleOkB`; every rule
constructor-only (the registry's flag, `GRuleRegistry.constructorOnly`), so that the `KD` premise
of a destruction is a constructor pattern; and every destruction's walk through symbols of the
carrier's gate only (`walkArgwiseB`, at `GTheory.argwiseAt`). -/
def okB (registry : GRuleRegistry Sig) : Bool :=
  registry.freshPayloadCheck &&
    registry.kuLogDerivesB && registry.kuDerivesB && registry.kdDerivesB &&
    decide (AttackerRules.coerce Sig ∈ registry.rules) && registry.rules.all (ruleOkB registry.rules)
    && registry.constructorOnly && registry.rules.all (walkArgwiseB registry.theory.argwiseAt)

/-- **A registry's evidence that it passes the package's requirements**: the check of its rules
(`okB`), decided by the kernel, and the law of its carrier that no construction concludes an
application of another argument-wise symbol (`GTheory.KeepsArgwiseRoots`), which a structural
normalizer has and so has a ground layer over one.  A structure in `Type` holding the proofs, so
that the built-in criteria can take it as an option. -/
structure Requirements (registry : GRuleRegistry Sig) : Type where
  ok : okB registry = true
  roots : registry.theory.KeepsArgwiseRoots

namespace Requirements

variable {registry : GRuleRegistry Sig} (hr : Requirements registry)
include hr

private theorem parts : registry.freshPayloadCheck = true ∧ registry.kuLogDerivesB = true ∧
    registry.kuDerivesB = true ∧ registry.kdDerivesB = true ∧
    AttackerRules.coerce Sig ∈ registry.rules ∧
    (∀ lr ∈ registry.rules, ruleOkB registry.rules lr = true) ∧
    registry.constructorOnly = true ∧
    ∀ lr ∈ registry.rules, walkArgwiseB registry.theory.argwiseAt lr = true := by
  have h := hr.ok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem freshPayload : registry.freshPayloadCheck = true := hr.parts.1

theorem kuLogDerives : registry.kuLogDerivesB = true := hr.parts.2.1

theorem kuDerives : registry.kuDerivesB = true := hr.parts.2.2.1

theorem kdDerives : registry.kdDerivesB = true := hr.parts.2.2.2.1

theorem coerce_mem : AttackerRules.coerce Sig ∈ registry.rules := hr.parts.2.2.2.2.1

theorem ruleOk {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) :
    ruleOkB registry.rules lr = true :=
  hr.parts.2.2.2.2.2.1 lr h

theorem constructorOnly : registry.ConstructorOnly :=
  GRuleRegistry.constructorOnly_of_flag hr.parts.2.2.2.2.2.2.1

/-- The walk of a destruction of the registry descends through gated symbols only. -/
theorem walkArgwise_of {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules)
    {c : Sig.GTermPattern} {keys : List Sig.GTermPattern} {ρ : Sig.GTermPattern}
    (hd : destruction? lr.rule = some (c, keys, ρ)) :
    walkArgwise registry.theory.argwiseAt ρ walkFuel c = true := by
  have := hr.parts.2.2.2.2.2.2.2 lr h
  simp only [walkArgwiseB, hd] at this
  exact this

end Requirements

/-! ### What the requirements say of one rule -/

section RuleFacts

variable {rules : List (GLawfulProtocolRule Sig)} {lr : GLawfulProtocolRule Sig}

/-- **The rules that conclude `KU`**: `coerce`, `pub`, `gen_fresh` and the construction rules. -/
theorem ku_classified (hok : ruleOkB rules lr = true) (hku : concludesKU lr.rule = true) :
    lr = AttackerRules.coerce Sig ∨ lr = AttackerRules.pub Sig ∨
      lr = AttackerRules.genFresh Sig ∨
      ∃ f, Sig.isDestructor f = false ∧ lr.rule = AttackerRules.kuApplyRule Sig f := by
  simp only [ruleOkB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at hok
  obtain ⟨⟨h, -⟩, -⟩ := hok
  rcases h with (((h | h) | h) | h) | h
  · rw [h] at hku; cases hku
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · simp only [isConstruction, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨f, -, hf, he⟩ := h
    exact .inr (.inr (.inr ⟨f, hf, he⟩))

/-- **A rule that concludes `KD` logs nothing, and concludes nothing else.** -/
theorem kd_silent (hok : ruleOkB rules lr = true) (hkd : concludesKD lr.rule = true) :
    lr.rule.actions = [] ∧ lr.rule.conclusions.length = 1 := by
  simp only [ruleOkB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.isEmpty_iff] at hok
  obtain ⟨⟨-, h⟩, -⟩ := hok
  rcases h with h | h
  · rw [h] at hkd; cases hkd
  · exact h

/-- **A rule that reads `KD`** is `coerce`, the equality check, or a destruction whose walk is
closed. -/
theorem kd_reader (hok : ruleOkB rules lr = true) (hrd : readsKD lr.rule = true) :
    lr = AttackerRules.coerce Sig ∨ lr = AttackerRules.iequality Sig ∨
      ∃ c keys ρ, destruction? lr.rule = some (c, keys, ρ) ∧
        walkClosed rules ρ walkFuel c keys = true := by
  simp only [ruleOkB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at hok
  obtain ⟨-, h⟩ := hok
  rcases h with ((h | h) | h) | h
  · rw [h] at hrd; cases hrd
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ?_)
    split at h
    · rename_i c keys ρ hd
      exact ⟨c, keys, ρ, hd, h⟩
    · cases h

end RuleFacts

/-- **What covering gives**: no action, no side condition, the one conclusion `KD ρ`, and every
premise the `KD q` or a `KU` of one of `keys`. -/
theorem covers_spec {r : GProtocolRule Sig} {q ρ : Sig.GTermPattern}
    {keys : List Sig.GTermPattern} (h : covers r q keys ρ = true) :
    r.actions = [] ∧ r.sideConditions = [] ∧ r.conclusions = [.KD ρ] ∧
      ∀ P ∈ r.premises, P = .KD q ∨ ∃ k ∈ keys, P = .KU k := by
  simp only [covers, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨ha, hs⟩, hc⟩, hp⟩ := h
  refine ⟨ha, hs, hc, fun P hP => ?_⟩
  rcases hp P hP with h | h
  · exact .inl h
  · cases hk : kuArg? P with
    | none => rw [hk] at h; cases h
    | some k =>
        rw [hk] at h
        exact .inr ⟨k, List.contains_iff_mem.mp h, kuArg?_eq_some.mp hk⟩

theorem coverRule?_spec {rules : List (GLawfulProtocolRule Sig)} {q ρ : Sig.GTermPattern}
    {keys : List Sig.GTermPattern} {lr : GLawfulProtocolRule Sig}
    (h : coverRule? rules q keys ρ = some lr) : lr ∈ rules ∧ covers lr.rule q keys ρ = true := by
  unfold coverRule? at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  exact this

/-! ## The redundancy elimination, part one: deconstruction after construction is dropped -/

section Drop

variable (registry : GRuleRegistry Sig)

/-- A step of `pre` concludes `KU u`. -/
def kuConcludedIn (pre : GDetailedTrace Sig) (u : Sig.GTerm) : Bool :=
  pre.any fun a => decide (GFact.KU u ∈ a.conclusion)

/-- A step of `pre` concludes `KD u`. -/
def kdConcludedIn (pre : GDetailedTrace Sig) (u : Sig.GTerm) : Bool :=
  pre.any fun a => decide (GFact.KD u ∈ a.conclusion)

/-- **The elimination drops the `KD u` of `pre`**: a step of `pre` concludes `KU u` before (or
without) any step that concludes `KD u`. -/
def kdDropped : GDetailedTrace Sig → Sig.GTerm → Bool
  | [], _ => false
  | a :: rest, u =>
      !decide (GFact.KD u ∈ a.conclusion) &&
        (decide (GFact.KU u ∈ a.conclusion) || kdDropped rest u)

/-- **The elimination keeps the `KD u` of `pre`**: a step of `pre` concludes it, and it is not
dropped. -/
def kdKept (pre : GDetailedTrace Sig) (u : Sig.GTerm) : Bool :=
  kdConcludedIn pre u && !kdDropped pre u

/-- The step concludes `KD u` for a `KU u` a step of `pre` concluded. -/
def concludesKnownKD (pre : GDetailedTrace Sig) (st : GStep Sig) : Bool :=
  st.lawfulRule.rule.conclusions.any fun C => match kdArg? C with
    | some p => kuConcludedIn pre (st.theory.normTerm (p.eval st.valuation))
    | none => false

/-- The step reads a `KD u` the elimination drops. -/
def readsDroppedKD (pre : GDetailedTrace Sig) (st : GStep Sig) : Bool :=
  st.lawfulRule.rule.premises.any fun P => match kdArg? P with
    | some p => kdDropped pre (st.theory.normTerm (p.eval st.valuation))
    | none => false

/-- **The walk down a destruction's equation** (`walkClosed`), from the `KD` premise `p` with the
`KU` premises `keys`, for the conclusion `KD ρ` at the valuation `v`: the rule that covers the
destruction one level down, once its `KD` premise is one the elimination keeps (or it has none);
otherwise the walk goes one level further down. -/
def rebaseWalk (rules : List (GLawfulProtocolRule Sig)) (pre : GDetailedTrace Sig)
    (T : GTheory Sig) (v : Sig.TermValuation) (ρ : Sig.GTermPattern) :
    Nat → Sig.GTermPattern → List Sig.GTermPattern → Option (GLawfulProtocolRule Sig)
  | 0, _, _ => none
  | n + 1, p, keys =>
      match p with
      | .func _ cs =>
          match cs.findIdx? (ρ.occursIn ·) with
          | some i =>
              match cs[i]? with
              | some q =>
                  match coverRule? rules q (keys ++ cs.eraseIdx i) ρ with
                  | some lr =>
                      if !readsKD lr.rule || kdKept pre (T.normTerm (q.eval v)) then some lr
                      else rebaseWalk rules pre T v ρ n q (keys ++ cs.eraseIdx i)
                  | none => none
              | none => none
          | none => none
      | _ => none

/-- **The rule a destruction is rebased onto**, when its `KD` premise is dropped: the walk from
its `KD` premise. -/
def rebase (pre : GDetailedTrace Sig) (st : GStep Sig) : Option (GLawfulProtocolRule Sig) :=
  match destruction? st.lawfulRule.rule with
  | some (c, keys, ρ) => rebaseWalk registry.rules pre st.theory st.valuation ρ walkFuel c keys
  | none => none

/-- What the first pass puts in the place of a step: nothing for a step that concludes `KD u`
of a known `KU u`, or an equality check on a dropped `KD`; the rebased destruction for a
destruction that reads a dropped `KD`; and the step itself otherwise. -/
def dropBlock (pre : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  if concludesKnownKD pre st then []
  else if readsDroppedKD pre st then
    if decide (st.lawfulRule = AttackerRules.iequality Sig) then []
    else match rebase registry pre st with
      | some lr => [{ st with lawfulRule := lr }]
      | none => [st]
  else [st]

/-- **The first pass of the elimination**: every step that concludes `KD` of a message whose `KU`
an earlier step concluded is dropped, and so is an equality check on it; a destruction reading
such a `KD` is rebased onto a deconstruction rule further down its equation (`rebaseWalk`). -/
def dropKDAfterKU (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite (dropBlock registry)

end Drop


/-! ### Facts of terms, and the terms of facts -/

section Facts

variable {T : GTheory Sig} {v : Sig.TermValuation}

theorem evalT_eq_KD {C : GFactPattern Sig} {u : Sig.GTerm} :
    C.evalT T v = GFact.KD u ↔ ∃ p, C = .KD p ∧ T.normTerm (p.eval v) = u := by
  cases C <;> simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms]

theorem evalT_eq_KU {C : GFactPattern Sig} {u : Sig.GTerm} :
    C.evalT T v = GFact.KU u ↔ ∃ p, C = .KU p ∧ T.normTerm (p.eval v) = u := by
  cases C <;> simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms]

theorem evalT_KD' (p : Sig.GTermPattern) :
    (GFactPattern.KD p).evalT T v = GFact.KD (T.normTerm (p.eval v)) :=
  evalT_eq_KD.mpr ⟨p, rfl, rfl⟩

theorem evalT_KU' (p : Sig.GTermPattern) :
    (GFactPattern.KU p).evalT T v = GFact.KU (T.normTerm (p.eval v)) :=
  evalT_eq_KU.mpr ⟨p, rfl, rfl⟩

theorem evalT_actKU' (p : Sig.GTermPattern) :
    (GActionPattern.KU p).evalT T v = GAction.KU (T.normTerm (p.eval v)) := by
  simp [GActionPattern.evalT, T.normAction_eq, GActionPattern.eval, GAction.mapTerms]

end Facts

theorem mem_conclusion_KD {st : GStep Sig} {u : Sig.GTerm} :
    GFact.KD u ∈ st.conclusion ↔ ∃ p, GFactPattern.KD p ∈ st.lawfulRule.rule.conclusions ∧
      st.theory.normTerm (p.eval st.valuation) = u := by
  rw [GStep.mem_conclusion]
  constructor
  · rintro ⟨C, hC, he⟩
    obtain ⟨p, rfl, hp⟩ := evalT_eq_KD.mp he
    exact ⟨p, hC, hp⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨_, hp, evalT_eq_KD.mpr ⟨p, rfl, he⟩⟩

theorem mem_conclusion_KU {st : GStep Sig} {u : Sig.GTerm} :
    GFact.KU u ∈ st.conclusion ↔ ∃ p, GFactPattern.KU p ∈ st.lawfulRule.rule.conclusions ∧
      st.theory.normTerm (p.eval st.valuation) = u := by
  rw [GStep.mem_conclusion]
  constructor
  · rintro ⟨C, hC, he⟩
    obtain ⟨p, rfl, hp⟩ := evalT_eq_KU.mp he
    exact ⟨p, hC, hp⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨_, hp, evalT_eq_KU.mpr ⟨p, rfl, he⟩⟩

theorem mem_premise_KD {st : GStep Sig} {u : Sig.GTerm} :
    GFact.KD u ∈ st.premise ↔ ∃ p, GFactPattern.KD p ∈ st.lawfulRule.rule.premises ∧
      st.theory.normTerm (p.eval st.valuation) = u := by
  rw [GStep.mem_premise]
  constructor
  · rintro ⟨C, hC, he⟩
    obtain ⟨p, rfl, hp⟩ := evalT_eq_KD.mp he
    exact ⟨p, hC, hp⟩
  · rintro ⟨p, hp, he⟩
    exact ⟨_, hp, evalT_eq_KD.mpr ⟨p, rfl, he⟩⟩

theorem concludesKU_of_mem {st : GStep Sig} {u : Sig.GTerm} (h : GFact.KU u ∈ st.conclusion) :
    concludesKU st.lawfulRule.rule = true := by
  obtain ⟨p, hp, -⟩ := mem_conclusion_KU.mp h
  exact List.any_eq_true.mpr ⟨_, hp, rfl⟩

theorem concludesKD_of_mem {st : GStep Sig} {u : Sig.GTerm} (h : GFact.KD u ∈ st.conclusion) :
    concludesKD st.lawfulRule.rule = true := by
  obtain ⟨p, hp, -⟩ := mem_conclusion_KD.mp h
  exact List.any_eq_true.mpr ⟨_, hp, rfl⟩

theorem readsKD_of_mem {st : GStep Sig} {u : Sig.GTerm} (h : GFact.KD u ∈ st.premise) :
    readsKD st.lawfulRule.rule = true := by
  obtain ⟨p, hp, -⟩ := mem_premise_KD.mp h
  exact List.any_eq_true.mpr ⟨_, hp, rfl⟩

/-- A rule with no `KD` premise reads no `KD`. -/
theorem not_kd_of_readsKD_false {r : GProtocolRule Sig} (h : readsKD r = false) {p : Sig.GTermPattern} :
    GFactPattern.KD p ∉ r.premises := by
  intro hp
  have : readsKD r = true := List.any_eq_true.mpr ⟨_, hp, rfl⟩
  rw [h] at this
  cases this

/-- The one conclusion of a rule whose conclusions are `[C]`. -/
theorem mem_conclusion_of_eq {st : GStep Sig} {C : GFactPattern Sig}
    (h : st.lawfulRule.rule.conclusions = [C]) {f : GFact Sig} :
    f ∈ st.conclusion ↔ f = C.evalT st.theory st.valuation := by
  rw [GStep.mem_conclusion, h]
  simp [eq_comm]

/-! ### The prefix's knowledge -/

section Knowledge

theorem kuConcludedIn_iff {pre : GDetailedTrace Sig} {u : Sig.GTerm} :
    kuConcludedIn pre u = true ↔ ∃ a ∈ pre, GFact.KU u ∈ a.conclusion := by
  simp [kuConcludedIn]

theorem kdConcludedIn_iff {pre : GDetailedTrace Sig} {u : Sig.GTerm} :
    kdConcludedIn pre u = true ↔ ∃ a ∈ pre, GFact.KD u ∈ a.conclusion := by
  simp [kdConcludedIn]

theorem kdDropped_append {u : Sig.GTerm} :
    ∀ {pre : GDetailedTrace Sig} (ys : GDetailedTrace Sig),
      kdDropped pre u = true → kdDropped (pre ++ ys) u = true
  | [], _, h => by simp [kdDropped] at h
  | a :: rest, ys, h => by
      simp only [List.cons_append, kdDropped, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, h.2.imp_right (kdDropped_append ys)⟩

theorem kuConcludedIn_of_kdDropped {u : Sig.GTerm} :
    ∀ {pre : GDetailedTrace Sig}, kdDropped pre u = true → kuConcludedIn pre u = true
  | [], h => by simp [kdDropped] at h
  | a :: rest, h => by
      simp only [kdDropped, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.or_eq_true, decide_eq_true_eq] at h
      rw [kuConcludedIn_iff]
      rcases h.2 with h' | h'
      · exact ⟨a, List.mem_cons_self .., h'⟩
      · obtain ⟨b, hb, hc⟩ := kuConcludedIn_iff.mp (kuConcludedIn_of_kdDropped h')
        exact ⟨b, List.mem_cons_of_mem _ hb, hc⟩

/-- Without a `KD u` in `pre`, the elimination drops `KD u` after `pre ++ ys` exactly when
`pre` concludes `KU u` or it drops it after `ys`. -/
theorem kdDropped_append_of_not_kd {u : Sig.GTerm} :
    ∀ {pre : GDetailedTrace Sig} (ys : GDetailedTrace Sig), kdConcludedIn pre u = false →
      kdDropped (pre ++ ys) u = (kuConcludedIn pre u || kdDropped ys u)
  | [], ys, _ => by simp [kuConcludedIn]
  | a :: rest, ys, h => by
      have h' : GFact.KD u ∉ a.conclusion ∧ kdConcludedIn rest u = false := by
        simp only [kdConcludedIn, List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          at h
        exact ⟨h.1, h.2⟩
      have ih := kdDropped_append_of_not_kd (pre := rest) ys h'.2
      simp only [List.cons_append, kdDropped, decide_eq_false h'.1, Bool.not_false,
        Bool.true_and, ih, kuConcludedIn, List.any_cons, Bool.or_assoc]

/-- **Where a dropped `KD u` is dropped**: a step of `pre` concludes `KU u`, and neither it nor a
step before it concludes `KD u`. -/
theorem kdDropped_index {u : Sig.GTerm} :
    ∀ {pre : GDetailedTrace Sig}, kdDropped pre u = true →
      ∃ j, ∃ hj : j < pre.length, GFact.KU u ∈ (pre[j]'hj).conclusion ∧
        ∀ m (hm : m < pre.length), m ≤ j → GFact.KD u ∉ (pre[m]'hm).conclusion
  | [], h => by simp [kdDropped] at h
  | a :: rest, h => by
      simp only [kdDropped, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨hnd, h⟩ := h
      rcases h with hku | hrest
      · refine ⟨0, by simp, by simpa using hku, fun m hm hm0 => ?_⟩
        obtain rfl : m = 0 := by omega
        simpa using hnd
      · obtain ⟨j, hj, hk, hnot⟩ := kdDropped_index hrest
        refine ⟨j + 1, by simp; omega, by simpa using hk, fun m hm hmj => ?_⟩
        cases m with
        | zero => simpa using hnd
        | succ m =>
            have := hnot m (by simp at hm; omega) (by omega)
            simpa using this

variable {registry : GRuleRegistry Sig}

/-- A fact in a state reached from the initial one was concluded by a step of the run. -/
theorem concluded_of_mem {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) {f : GFact Sig} (hf : f ∈ s) :
    ∃ a ∈ pre, f ∈ a.conclusion := by
  rcases hpre.mem_origin hf with h0 | ⟨j, hj, hc⟩
  · exact absurd h0 (not_mem_initialState f)
  · exact ⟨_, List.getElem_mem hj, hc⟩

theorem ku_mem_iff {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) {u : Sig.GTerm} :
    GFact.KU u ∈ s.persistent ↔ kuConcludedIn pre u = true := by
  rw [kuConcludedIn_iff]
  refine ⟨fun h => concluded_of_mem hpre (GState.mem_def.mpr (.inr h)), ?_⟩
  rintro ⟨a, ha, hc⟩
  exact hpre.concluded_mem ha hc rfl

theorem kd_mem_iff {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) {u : Sig.GTerm} :
    GFact.KD u ∈ s.persistent ↔ kdConcludedIn pre u = true := by
  rw [kdConcludedIn_iff]
  refine ⟨fun h => concluded_of_mem hpre (GState.mem_def.mpr (.inr h)), ?_⟩
  rintro ⟨a, ha, hc⟩
  exact hpre.concluded_mem ha hc rfl

/-- On a trace meeting the merges of `KU` facts, two steps concluding `KU u` are one. -/
theorem ku_unique (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hn : MergedBy GFact.isKU dt) {i j : Nat}
    (hi : i < dt.length) (hj : j < dt.length) {u : Sig.GTerm}
    (h₁ : GFact.KU u ∈ (dt[i]'hi).conclusion) (h₂ : GFact.KU u ∈ (dt[j]'hj).conclusion) : i = j :=
  (kuMerged_iff hr.kuDerives htr).mp hn i j hi hj u h₁ h₂

/-- On a trace meeting the merges of `KD` facts, two steps concluding `KD u` are one. -/
theorem kd_unique (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hn : MergedBy GFact.isKD dt) {i j : Nat}
    (hi : i < dt.length) (hj : j < dt.length) {u : Sig.GTerm}
    (h₁ : GFact.KD u ∈ (dt[i]'hi).conclusion) (h₂ : GFact.KD u ∈ (dt[j]'hj).conclusion) : i = j :=
  kdConcluded_unique hr.kdDerives htr hn hi hj h₁ h₂

end Knowledge

/-! ### Trace surgery with a relation that reads the prefix -/

/-- **The simulation lemma, for a relation that may read the steps passed**: as `GSteps.rewrite`,
with the relation between the two runs' states indexed by the prefix of the original trace. -/
theorem _root_.Tamalean.Core.GSteps.rewrite_withPrefix {registry : GRuleRegistry Sig}
    {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig}
    (Rel : GDetailedTrace Sig → GState Sig → GState Sig → Prop) {s₀ t₀ s : GState Sig}
    {dt : GDetailedTrace Sig}
    (hsim : ∀ pre st s s' t, pre ++ [st] <+: dt → GSteps registry s₀ pre s →
      GTransition registry s st s' → Rel pre s t →
        ∃ t', GSteps registry t (f pre st) t' ∧ Rel (pre ++ [st]) s' t')
    (h : GSteps registry s₀ dt s) (h₀ : Rel [] s₀ t₀) :
    ∃ t, GSteps registry t₀ (dt.rewrite f) t ∧ Rel dt s t := by
  revert hsim
  induction h with
  | refl => exact fun _ => ⟨t₀, .refl t₀, h₀⟩
  | @ext _ _ dt ra hpre hlast ih =>
      intro hsim
      obtain ⟨t₁, g₁, r₁⟩ :=
        ih fun pre st s s' t hp => hsim pre st s s' t (hp.trans (List.prefix_append _ _))
      obtain ⟨t₂, g₂, r₂⟩ := hsim dt ra _ _ _ (List.prefix_refl _) hpre hlast r₁
      exact ⟨t₂, by rw [GDetailedTrace.rewrite_append_singleton]; exact g₁.append g₂, r₂⟩

/-- **The states of the first pass's run** against the original's after the steps `pre`: at
least the linear facts, and every persistent fact but the `KD`s the pass drops. -/
@[no_expose] def DropRel (pre : GDetailedTrace Sig) (s t : GState Sig) : Prop :=
  s.linear ≤ t.linear ∧
    ∀ f ∈ s.persistent, f ∈ t.persistent ∨ ∃ u, f = GFact.KD u ∧ kdDropped pre u = true

theorem DropRel.init : DropRel ([] : GDetailedTrace Sig) initialState initialState :=
  ⟨le_rfl, fun _ h => .inl h⟩

/-! ### How a `KU` came first -/

section Walk

variable {registry : GRuleRegistry Sig}

/-- **How the `KU` of an application came first**: on a prefix meeting the merges of `KU`, whose
`KD` of the same term the elimination does not keep, `KU f(a₁, …, aₙ)` for a symbol `f` of the
carrier's gate was concluded by the construction `ku_f`, whose arguments the prefix therefore
concludes `KU` of.  A `coerce` would have needed an earlier `KD f(…)`, which the elimination
keeps, since the one `KU f(…)` came after it; `pub` and `gen_fresh` conclude atoms; and a
construction at another symbol concludes no application of `f`, since the carrier brings no
gated head to the root (`GTheory.KeepsArgwiseRoots.atGate`). -/
theorem args_known (hr : Requirements registry) {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) (hku : MergedBy GFact.isKU pre)
    {f : Sig.FunSym} {as : List Sig.GTerm} (hf : registry.theory.argwiseAt f = true)
    (hconc : kuConcludedIn pre (.func f as) = true)
    (hkept : kdKept pre (.func f as) = false) :
    ∀ a ∈ as, kuConcludedIn pre a = true := by
  have htr : registry.DetailedTraces pre := ⟨s, hpre⟩
  obtain ⟨j, hj, hcj⟩ : ∃ j, ∃ hj : j < pre.length, GFact.KU (.func f as) ∈ (pre[j]'hj).conclusion := by
    obtain ⟨st, hst, hc⟩ := kuConcludedIn_iff.mp hconc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
    exact ⟨j, hj, hc⟩
  obtain ⟨s₁, s₂, htake, htrans⟩ := hpre.decompose hj
  have hth := htrans.theory_eq
  -- a premise of the step at `j` was concluded by a step before it
  have early : ∀ F ∈ (pre[j]'hj).premise, ∃ m, ∃ hm : m < pre.length, m < j ∧
      F ∈ (pre[m]'hm).conclusion := fun F hF => by
    obtain ⟨m, hm, hmj, hc, -, -⟩ := fact_origin htake (htrans.premise_avail F hF)
    exact ⟨m, hm, hmj, hc⟩
  rcases ku_classified (hr.ruleOk htrans.rule_mem) (concludesKU_of_mem hcj) with
    hco | hpub | hgf | ⟨g, hg, hrule⟩
  · -- `coerce`: its `KD` came before it, and nothing concluded `KU` before that
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.coerce Sig).rule := by rw [hco]
    have hcj' := hcj
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU', GFact.KU.injEq] at hcj'
    have hkd : GFact.KD (.func f as) ∈ (pre[j]'hj).premise := by
      rw [hcj', GStep.premise, hcr]
      simp [AttackerRules.coerce, evalT_KD']
    obtain ⟨m, hm, hmj, hcm⟩ := early _ hkd
    have hkdc : kdConcludedIn pre (.func f as) = true :=
      kdConcludedIn_iff.mpr ⟨_, List.getElem_mem hm, hcm⟩
    have hdrop : kdDropped pre (.func f as) = true := by
      simp only [kdKept, hkdc, Bool.true_and, Bool.not_eq_false'] at hkept
      exact hkept
    obtain ⟨j', hj', hku', hnot⟩ := kdDropped_index hdrop
    have hm' : j' < m := by
      by_contra hle
      exact hnot m hm (by omega) hcm
    have := ku_unique hr htr hku hj' hj hku' hcj
    omega
  · -- `pub` concludes a public name
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.pub Sig).rule := by rw [hpub]
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    have hside := htrans.side
    have hc := hside (.isConst AttackerRules.x) (by rw [hcr]; simp [AttackerRules.pub])
    simp only [GTermCondition.evalT] at hc
    rw [GFact.KU.injEq] at hcj
    rw [← hcj] at hc
    exact hc
  · -- `gen_fresh` concludes a fresh name
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.genFresh Sig).rule := by rw [hgf]
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    have hfr : GFact.Fr (.func f as) ∈ (pre[j]'hj).premise := by
      rw [GStep.premise, hcr]
      rw [GFact.KU.injEq] at hcj
      simp [AttackerRules.genFresh, GFactPattern.evalT, (pre[j]'hj).theory.normFact_eq,
        GFactPattern.eval, GFact.mapTerms, hcj]
    have := reachable_Fr_isFresh registry hr.freshPayload htake (htrans.premise_avail _ hfr)
    exact this
  · -- `ku_g`: the construction of `f` itself, whose arguments came before it
    have hcr : (pre[j]'hj).lawfulRule.rule = AttackerRules.kuApplyRule Sig g := hrule
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    rw [GFact.KU.injEq, GTermPattern.eval_func, hth] at hcj
    obtain rfl : g = f := hr.roots.atGate hg hf hcj.symm
    rw [registry.theory.argwiseAt_sound hf, GTerm.func.injEq] at hcj
    obtain ⟨-, hargs⟩ := hcj
    intro a ha
    rw [hargs, List.map_map, List.mem_map] at ha
    obtain ⟨q, hq, rfl⟩ := ha
    have hpq : GFactPattern.KU q ∈ (pre[j]'hj).lawfulRule.rule.premises := by
      rw [hcr]
      simp only [AttackerRules.kuApplyRule]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    have hprem : GFact.KU ((pre[j]'hj).theory.normTerm (q.eval (pre[j]'hj).valuation)) ∈
        (pre[j]'hj).premise :=
      GStep.mem_premise.mpr ⟨_, hpq, evalT_KU' q⟩
    rw [hth] at hprem
    obtain ⟨m, hm, -, hcm⟩ := early _ hprem
    exact kuConcludedIn_iff.mpr ⟨_, List.getElem_mem hm, by simpa [Function.comp_def] using hcm⟩

/-- **One level of a closed walk**: the `KD` premise is an application, the first argument on the
path to `ρ` is `ρ` or `ρ` is a known premise one level down, or a rule covers the destruction one
level down and the walk is closed from there. -/
theorem walkClosed_succ {rules : List (GLawfulProtocolRule Sig)} {ρ p : Sig.GTermPattern}
    {n : Nat} {keys : List Sig.GTermPattern} (h : walkClosed rules ρ (n + 1) p keys = true)
    (hne : p ≠ ρ) :
    ∃ f cs i q, p = .func f cs ∧ cs.findIdx? (ρ.occursIn ·) = some i ∧ cs[i]? = some q ∧
      (q = ρ ∨ (keys ++ cs.eraseIdx i).contains ρ = true ∨
        ((coverRule? rules q (keys ++ cs.eraseIdx i) ρ).isSome = true ∧
          walkClosed rules ρ n q (keys ++ cs.eraseIdx i) = true)) := by
  simp only [walkClosed, Bool.or_eq_true, decide_eq_true_eq, hne, false_or] at h
  split at h
  · rename_i f cs
    split at h
    · rename_i i hi
      split at h
      · rename_i q hq
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
        refine ⟨f, cs, i, q, rfl, hi, hq, ?_⟩
        rcases h with (h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · simp at h
    · simp at h
  · simp at h

/-- **One level of a walk through gated symbols**: the head of the application is gated, and so
is the walk from the argument on the path. -/
theorem walkArgwise_func {argwise : Sig.FunSym → Bool} {ρ : Sig.GTermPattern} {n : Nat}
    {f : Sig.FunSym} {cs : List Sig.GTermPattern} {i : Nat} {q : Sig.GTermPattern}
    (h : walkArgwise argwise ρ (n + 1) (.func f cs) = true) (hne : GTermPattern.func f cs ≠ ρ)
    (hi : cs.findIdx? (ρ.occursIn ·) = some i) (hq : cs[i]? = some q) :
    argwise f = true ∧ walkArgwise argwise ρ n q = true := by
  simp only [walkArgwise, Bool.or_eq_true, decide_eq_true_eq, hne, false_or, Bool.and_eq_true]
    at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [hi] at h2
  simp only [hq] at h2
  exact h2

/-- `rebaseWalk` returns a rule of the list that covers some destruction with conclusion `KD ρ`. -/
theorem rebaseWalk_some {rules : List (GLawfulProtocolRule Sig)} {pre : GDetailedTrace Sig}
    {T : GTheory Sig} {v : Sig.TermValuation} {ρ : Sig.GTermPattern} :
    ∀ (n : Nat) (p : Sig.GTermPattern) (keys : List Sig.GTermPattern) {lr : GLawfulProtocolRule Sig},
      rebaseWalk rules pre T v ρ n p keys = some lr →
        lr ∈ rules ∧ ∃ q keys', covers lr.rule q keys' ρ = true
  | 0, _, _, _, h => by simp [rebaseWalk] at h
  | n + 1, p, keys, lr, h => by
      unfold rebaseWalk at h
      split at h
      · rename_i cs
        split at h
        · rename_i i _
          split at h
          · rename_i q _
            split at h
            · rename_i lr' hcov
              split at h
              · cases h
                exact ⟨(coverRule?_spec hcov).1, q, _, (coverRule?_spec hcov).2⟩
              · exact rebaseWalk_some n q _ h
            · cases h
          · cases h
        · cases h
      · cases h

/-- **The walk finds a rule that fires** (the closure lemma).  On a prefix meeting the merges of
`KU`, suppose the destruction with `KD` premise `p`, `KU` premises `keys` and conclusion `KD ρ`
at the valuation `v` has a closed walk, the prefix concludes `KU` of the instance of `p` and of
every key, the elimination does not keep `KD` of the instance of `p`, and the prefix does not
conclude `KU` of the instance of `ρ`.  Then the walk returns a deconstruction rule of the
registry with the same conclusion, no action and no side condition, all of whose premises the
first pass's run has. -/
theorem rebaseWalk_spec (hr : Requirements registry) {pre : GDetailedTrace Sig} {s t : GState Sig}
    (hpre : GSteps registry initialState pre s) (hku : MergedBy GFact.isKU pre)
    (hrel : DropRel pre s t) {v : Sig.TermValuation} {ρ : Sig.GTermPattern}
    (hρ : kuConcludedIn pre (registry.theory.normTerm (ρ.eval v)) = false) :
    ∀ (n : Nat) (p : Sig.GTermPattern) (keys : List Sig.GTermPattern),
      walkClosed registry.rules ρ n p keys = true →
      walkArgwise registry.theory.argwiseAt ρ n p = true → p ≠ ρ → p.constructorOnly = true →
      kuConcludedIn pre (registry.theory.normTerm (p.eval v)) = true →
      kdKept pre (registry.theory.normTerm (p.eval v)) = false →
      (∀ k ∈ keys, kuConcludedIn pre (registry.theory.normTerm (k.eval v)) = true) →
      ∃ lr, rebaseWalk registry.rules pre registry.theory v ρ n p keys = some lr ∧
        lr ∈ registry.rules ∧ lr.rule.actions = [] ∧ lr.rule.sideConditions = [] ∧
        lr.rule.conclusions = [.KD ρ] ∧
        ∀ P ∈ lr.rule.premises, (P.evalT registry.theory v).isPersistent = true ∧
          P.evalT registry.theory v ∈ t.persistent := by
  intro n
  induction n with
  | zero => intro p keys hw; simp [walkClosed] at hw
  | succ n ih =>
    intro p keys hw hwa hne hco hconc hkept hkeys
    -- `KU` of a term the prefix concludes is in the first pass's run
    have hkuT : ∀ u, kuConcludedIn pre u = true → GFact.KU u ∈ t.persistent := fun u hu => by
      rcases hrel.2 _ ((ku_mem_iff hpre).mpr hu) with h | ⟨u', h, -⟩
      · exact h
      · cases h
    obtain ⟨f, cs, i, q, rfl, hi, hq, hw⟩ := walkClosed_succ hw hne
    obtain ⟨hgate, hwa⟩ := walkArgwise_func hwa hne hi hq
    have hqcs : q ∈ cs := List.mem_of_getElem? hq
    rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
    -- the arguments of the instance of `p` are known by construction
    have hinst : registry.theory.normTerm ((GTermPattern.func f cs).eval v) =
        .func f (cs.map fun c => registry.theory.normTerm (c.eval v)) := by
      rw [GTermPattern.eval_func, registry.theory.argwiseAt_sound hgate, List.map_map]
      rfl
    rw [hinst] at hconc hkept
    have hargs := args_known hr hpre hku hgate hconc hkept
    have hcs : ∀ c ∈ cs, kuConcludedIn pre (registry.theory.normTerm (c.eval v)) = true :=
      fun c hc => hargs _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hkeys' : ∀ k ∈ keys ++ cs.eraseIdx i,
        kuConcludedIn pre (registry.theory.normTerm (k.eval v)) = true := by
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hkeys k hk
      · exact hcs k (List.mem_of_mem_eraseIdx hk)
    have hqne : q ≠ ρ := by
      intro hqρ
      subst hqρ
      rw [hcs _ hqcs] at hρ
      cases hρ
    rcases hw with hqρ | hρk | ⟨hcov, hw⟩
    · exact absurd hqρ hqne
    · -- the conclusion is among the known premises
      rw [hkeys' _ (List.contains_iff_mem.mp hρk)] at hρ
      cases hρ
    · obtain ⟨lr, hlr⟩ := Option.isSome_iff_exists.mp hcov
      obtain ⟨hmem, hcv⟩ := coverRule?_spec hlr
      obtain ⟨ha, hsc, hcc, hprem⟩ := covers_spec hcv
      have hqco : q.constructorOnly = true := hco.2 q hqcs
      simp only [rebaseWalk, hi, hq, hlr]
      by_cases hfire : (!readsKD lr.rule || kdKept pre (registry.theory.normTerm (q.eval v)))
          = true
      · simp only [hfire, ↓reduceIte]
        refine ⟨lr, rfl, hmem, ha, hsc, hcc, fun P hP => ?_⟩
        rcases hprem P hP with rfl | ⟨k, hk, rfl⟩
        · refine ⟨by rw [evalT_KD']; rfl, ?_⟩
          rw [evalT_KD']
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfire
          rcases hfire with hno | hkp
          · exact absurd hP (not_kd_of_readsKD_false hno)
          · simp only [kdKept, Bool.and_eq_true, Bool.not_eq_true'] at hkp
            rcases hrel.2 _ ((kd_mem_iff hpre).mpr hkp.1) with h | ⟨u, hu, hd⟩
            · exact h
            · rw [GFact.KD.injEq] at hu
              rw [← hu, hkp.2] at hd
              cases hd
        · exact ⟨by rw [evalT_KU']; rfl, by rw [evalT_KU']; exact hkuT _ (hkeys' k hk)⟩
      · have hfire' : (!readsKD lr.rule || kdKept pre (registry.theory.normTerm (q.eval v)))
            = false := by simpa using hfire
        simp only [hfire', Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hfire'
        exact ih q _ hw hwa hqne hqco (hcs q hqcs) hfire'.2 hkeys'

end Walk


/-! ### The first pass keeps a trace a trace -/

section DropRun

variable {registry : GRuleRegistry Sig}

theorem concludesKnownKD_iff {pre : GDetailedTrace Sig} {st : GStep Sig} :
    concludesKnownKD pre st = true ↔
      ∃ u, GFact.KD u ∈ st.conclusion ∧ kuConcludedIn pre u = true := by
  simp only [concludesKnownKD, List.any_eq_true]
  constructor
  · rintro ⟨C, hC, h⟩
    cases hk : kdArg? C with
    | none => rw [hk] at h; cases h
    | some p =>
        rw [hk] at h
        rw [kdArg?_eq_some] at hk
        subst hk
        exact ⟨_, mem_conclusion_KD.mpr ⟨p, hC, rfl⟩, h⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨p, hp, rfl⟩ := mem_conclusion_KD.mp hu
    exact ⟨_, hp, by simpa [kdArg?] using h⟩

theorem readsDroppedKD_iff {pre : GDetailedTrace Sig} {st : GStep Sig} :
    readsDroppedKD pre st = true ↔ ∃ u, GFact.KD u ∈ st.premise ∧ kdDropped pre u = true := by
  simp only [readsDroppedKD, List.any_eq_true]
  constructor
  · rintro ⟨P, hP, h⟩
    cases hk : kdArg? P with
    | none => rw [hk] at h; cases h
    | some p =>
        rw [hk] at h
        rw [kdArg?_eq_some] at hk
        subst hk
        exact ⟨_, mem_premise_KD.mpr ⟨p, hP, rfl⟩, h⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨p, hp, rfl⟩ := mem_premise_KD.mp hu
    exact ⟨_, hp, by simpa [kdArg?] using h⟩

/-- Every step of a block has its step's conclusion and label: the rebased destruction concludes
`KD ρ` and logs nothing, as the destruction does. -/
theorem dropBlock_conclusion_label {pre : GDetailedTrace Sig} {st b : GStep Sig}
    (hb : b ∈ dropBlock registry pre st) :
    b.conclusion = st.conclusion ∧ b.label = st.label ∧
      (b = st ∨ b.lawfulRule ≠ AttackerRules.coerce Sig) := by
  unfold dropBlock at hb
  split at hb
  · simp at hb
  · split at hb
    · split at hb
      · simp at hb
      · split at hb
        · rename_i lr hlr
          rw [List.mem_singleton] at hb
          subst hb
          unfold rebase at hlr
          split at hlr
          · rename_i c keys ρ hd
            obtain ⟨hlrm, q, keys', hcv⟩ := rebaseWalk_some _ _ _ hlr
            obtain ⟨ha, -, hc, -⟩ := covers_spec hcv
            obtain ⟨ha', -, hc', -⟩ := destruction?_spec hd
            refine ⟨?_, ?_, .inr ?_⟩
            · simp only [GStep.conclusion, hc, hc']
            · simp only [GStep.label, ha, ha']
            · intro hco
              have := congrArg (·.rule.conclusions) hco
              simp only [hc, AttackerRules.coerce, List.cons.injEq, and_true] at this
              cases this
          · cases hlr
        · rw [List.mem_singleton] at hb
          subst hb
          exact ⟨rfl, rfl, .inl rfl⟩
    · rw [List.mem_singleton] at hb
      subst hb
      exact ⟨rfl, rfl, .inl rfl⟩

/-- **The block of a step simulates it**, from a reachable state, up to the dropped `KD`s, on a
trace meeting the merges. -/
theorem dropBlock_spec (hr : Requirements registry) {dt pre : GDetailedTrace Sig}
    {st : GStep Sig} {s s' t : GState Sig} (hp : pre ++ [st] <+: dt)
    (hku : MergedBy GFact.isKU dt) (hkd : MergedBy GFact.isKD dt)
    (hpre : GSteps registry initialState pre s) (hst : GTransition registry s st s')
    (hrel : DropRel pre s t) :
    ∃ t', GSteps registry t (dropBlock registry pre st) t' ∧ DropRel (pre ++ [st]) s' t' := by
  have hall : GSteps registry initialState (pre ++ [st]) s' := .ext hpre hst
  have htr : registry.DetailedTraces (pre ++ [st]) := ⟨s', hall⟩
  have hku' : MergedBy GFact.isKU (pre ++ [st]) := hku.sublist hp.sublist
  have hkd' : MergedBy GFact.isKD (pre ++ [st]) := hkd.sublist hp.sublist
  have hkuPre : MergedBy GFact.isKU pre := hku'.sublist (List.sublist_append_left _ _)
  have hmem := hst.rule_mem
  have hth := hst.theory_eq
  have hok := hr.ruleOk hmem
  have hlen : pre.length < (pre ++ [st]).length := by simp
  have hlast : (pre ++ [st])[pre.length]'hlen = st := by simp
  -- the step concludes `u`, so no step of the prefix concludes `KU u` (merges)
  have kuNew : ∀ u, GFact.KU u ∈ st.conclusion → kuConcludedIn pre u = false := by
    intro u hu
    by_contra hc
    obtain ⟨a, ha, hca⟩ := kuConcludedIn_iff.mp (by simpa using hc)
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
    have := ku_unique (i := m) (j := pre.length) hr htr hku' (by simp; omega) hlen
      (by rw [List.getElem_append_left hm]; exact hca) (by rw [hlast]; exact hu)
    omega
  have kdNew : ∀ u, GFact.KD u ∈ st.conclusion → kdConcludedIn pre u = false := by
    intro u hu
    by_contra hc
    obtain ⟨a, ha, hca⟩ := kdConcludedIn_iff.mp (by simpa using hc)
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
    have := kd_unique (i := m) (j := pre.length) hr htr hkd' (by simp; omega) hlen
      (by rw [List.getElem_append_left hm]; exact hca) (by rw [hlast]; exact hu)
    omega
  -- the persistent facts of the original run stay related after the step
  have keep : ∀ f ∈ s.persistent, f ∈ t.persistent ∨
      ∃ u, f = GFact.KD u ∧ kdDropped (pre ++ [st]) u = true := fun f hf => by
    rcases hrel.2 f hf with h | ⟨u, rfl, hd⟩
    · exact .inl h
    · exact .inr ⟨u, rfl, kdDropped_append _ hd⟩
  by_cases h1 : concludesKnownKD pre st = true
  · -- dropped: it concludes `KD u` for a known `KU u`, and nothing else
    obtain ⟨u, hu, hknown⟩ := concludesKnownKD_iff.mp h1
    obtain ⟨hact, hlen1⟩ := kd_silent hok (concludesKD_of_mem hu)
    have honly : ∀ f ∈ st.conclusion, f = GFact.KD u := by
      intro f hf
      match hcs : st.lawfulRule.rule.conclusions, hlen1 with
      | [C], _ =>
          rw [mem_conclusion_of_eq hcs] at hf hu
          rw [hf, hu]
    simp only [dropBlock, h1, ↓reduceIte]
    refine ⟨t, .refl t, ?_⟩
    cases hst with
    | mk _ frame _ _ _ _ =>
      have hlin : filterLinear st.conclusion = 0 :=
        Multiset.filter_eq_nil.mpr fun f hf => by rw [honly f hf]; simp
      obtain ⟨hlw, -⟩ := hrel
      obtain ⟨w, hw⟩ := Multiset.le_iff_exists_add.1 hlw
      refine ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.premise + w, ?_⟩, fun f hf => ?_⟩
      · simp only [hlin, Multiset.add_zero]
        rw [hw, Multiset.add_assoc]
      · simp only [Finset.mem_union] at hf
        rcases hf with hf | hf
        · exact keep f hf
        · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
          rw [honly f hf.1]
          refine .inr ⟨u, rfl, ?_⟩
          rw [kdDropped_append_of_not_kd _ (kdNew u hu), hknown, Bool.true_or]
  · simp only [Bool.not_eq_true] at h1
    -- the step's conclusions are not `KD`s of known `KU`s
    have hnotKnown : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn pre u = false := by
      intro u hu
      by_contra hc
      rw [Bool.not_eq_false] at hc
      rw [concludesKnownKD_iff.mpr ⟨u, hu, hc⟩] at h1
      cases h1
    by_cases h2 : readsDroppedKD pre st = true
    · obtain ⟨u, hu, hdrop⟩ := readsDroppedKD_iff.mp h2
      by_cases h3 : st.lawfulRule = AttackerRules.iequality Sig
      · -- an equality check on a dropped `KD`: it concludes nothing
        simp only [dropBlock, h1, h2, h3, decide_true, ↓reduceIte, Bool.false_eq_true]
        refine ⟨t, .refl t, ?_⟩
        have hconc : st.conclusion = 0 := by
          rw [GStep.conclusion, h3]
          simp [AttackerRules.iequality]
        cases hst with
        | mk _ frame _ _ _ _ =>
          obtain ⟨hlw, -⟩ := hrel
          obtain ⟨w, hw⟩ := Multiset.le_iff_exists_add.1 hlw
          refine ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.premise + w, ?_⟩, fun f hf => ?_⟩
          · simp only [hconc]
            rw [hw, Multiset.add_assoc]
            simp [filterLinear]
          · simp only [Finset.mem_union, hconc] at hf
            rcases hf with hf | hf
            · exact keep f hf
            · simp [filterPersistent] at hf
      · rcases kd_reader hok (readsKD_of_mem hu) with hco | hieq | ⟨c, keys, ρ, hd, hw⟩
        · -- a `coerce` of a dropped `KD u` would derive the known `KU u` again
          exfalso
          have hcr : st.lawfulRule.rule = (AttackerRules.coerce Sig).rule := by rw [hco]
          obtain ⟨p, hp, hpu⟩ := mem_premise_KD.mp hu
          rw [hcr] at hp
          simp only [AttackerRules.coerce, List.mem_singleton, GFactPattern.KD.injEq] at hp
          subst hp
          have hku_st : GFact.KU u ∈ st.conclusion := by
            rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU', ← hpu]
          have hc := kuConcludedIn_of_kdDropped hdrop
          rw [kuNew u hku_st] at hc
          cases hc
        · exact absurd hieq h3
        · -- a destruction: rebase it
          obtain ⟨ha, hsc, hcs, hkdc, hprems, hkeys⟩ := destruction?_spec hd
          have hcu : st.theory.normTerm (c.eval st.valuation) = u := by
            obtain ⟨p, hp, hpu⟩ := mem_premise_KD.mp hu
            rcases hprems _ hp with heq | ⟨k, -, heq⟩
            · rw [GFactPattern.KD.injEq] at heq
              rw [← heq]; exact hpu
            · cases heq
          have hρ : kuConcludedIn pre (registry.theory.normTerm (ρ.eval st.valuation)) = false :=
            hnotKnown _ (by rw [mem_conclusion_of_eq hcs, evalT_KD', hth])
          have hco : st.lawfulRule.rule.constructorOnly = true :=
            hr.constructorOnly st.lawfulRule hmem
          simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
          have hcco : c.constructorOnly = true := by simpa using hco.1.1 _ hkdc
          rw [hth] at hcu
          have hcne : c ≠ ρ := by
            intro hcρ
            subst hcρ
            rw [hcu, kuConcludedIn_of_kdDropped hdrop] at hρ
            cases hρ
          have hkeys' : ∀ k ∈ keys,
              kuConcludedIn pre (registry.theory.normTerm (k.eval st.valuation)) = true := by
            intro k hk
            have hkp : GFact.KU (st.theory.normTerm (k.eval st.valuation)) ∈ st.premise :=
              GStep.mem_premise.mpr ⟨_, hkeys k hk, evalT_KU' k⟩
            rw [hth] at hkp
            obtain ⟨a, ha', hca⟩ := concluded_of_mem hpre (hst.premise_avail _ hkp)
            exact kuConcludedIn_iff.mpr ⟨a, ha', hca⟩
          obtain ⟨lr, hlr, hlrm, hla, hls, hlc, hlp⟩ :=
            rebaseWalk_spec hr hpre hkuPre hrel hρ walkFuel c keys hw (hr.walkArgwise_of hmem hd)
              hcne hcco
              (by rw [hcu]; exact kuConcludedIn_of_kdDropped hdrop)
              (by rw [hcu]; simp [kdKept, hdrop]) hkeys'
          have hreb : rebase registry pre st = some lr := by
            simp only [rebase, hd, hth]
            exact hlr
          simp only [dropBlock, h1, h2, h3, decide_false, ↓reduceIte, hreb, Bool.false_eq_true]
          -- the rebased step fires, with the same conclusion
          let st' : GStep Sig := { st with lawfulRule := lr }
          have hc' : st'.conclusion = st.conclusion := by
            simp only [st', GStep.conclusion, hlc, hcs]
          obtain ⟨t', htr', hle'⟩ := GTransition.of_available (registry := registry) (st := st')
            hlrm hth (fun c hc => by simp only [st', hls] at hc; cases hc)
            (Multiset.filter_eq_nil.mpr fun f hf => by
              obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hf
              have := (hlp P hP).1
              simp only [st', hth] at this ⊢
              simp [this])
            (fun f hf => by
              simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
              obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hf.1
              simpa only [st', hth] using (hlp P hP).2)
          refine ⟨t', GSteps.single htr', ?_⟩
          cases hst with
          | mk _ frame _ _ _ _ =>
            have hlin : filterLinear st.conclusion = 0 :=
              Multiset.filter_eq_nil.mpr fun f hf => by
                rw [mem_conclusion_of_eq hcs] at hf; rw [hf, evalT_KD']; simp
            obtain ⟨hlw, -⟩ := hrel
            obtain ⟨w, hw⟩ := Multiset.le_iff_exists_add.1 hlw
            obtain ⟨hlw', hp'⟩ := hle'
            obtain ⟨w', hw'⟩ := Multiset.le_iff_exists_add.1 hlw'
            refine ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.premise + w + w', ?_⟩,
              fun f hf => ?_⟩
            · simp only [hlin, Multiset.add_zero]
              rw [hw', hw]
              simp only [Multiset.add_assoc]
            · simp only [Finset.mem_union] at hf
              rcases hf with hf | hf
              · rcases keep f hf with h | h
                · exact .inl (hp' h)
                · exact .inr h
              · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
                refine .inl (htr'.concluded_mem (by rw [hc']; exact hf.1) hf.2)
    · -- kept: it reads no dropped `KD`
      simp only [Bool.not_eq_true] at h2
      simp only [dropBlock, h1, h2, Bool.false_eq_true, ↓reduceIte]
      cases hst with
      | mk _ frame hmem' htheory hside hpers =>
        obtain ⟨hlw, hpt⟩ := hrel
        obtain ⟨w, hw⟩ := Multiset.le_iff_exists_add.1 hlw
        refine ⟨⟨frame.linear + w + filterLinear st.conclusion,
          t.persistent ∪ filterPersistent st.conclusion⟩, GSteps.single ?_, ?_⟩
        · refine GTransition.mk' st ⟨frame.linear + w, t.persistent⟩ hmem' htheory hside ?_ ?_ rfl
          · intro f hf
            rcases hpt f (hpers hf) with h | ⟨u, rfl, hd⟩
            · exact h
            · exfalso
              simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
              rw [readsDroppedKD_iff.mpr ⟨u, hf.1, hd⟩] at h2
              cases h2
          · cases t
            simp only at hw ⊢
            rw [hw, Multiset.add_assoc, Multiset.add_comm (filterLinear _) w, ← Multiset.add_assoc]
        · refine ⟨Multiset.le_iff_exists_add.2 ⟨w, ?_⟩, fun f hf => ?_⟩
          · simp only
            rw [Multiset.add_assoc, Multiset.add_comm w, ← Multiset.add_assoc]
          · simp only [Finset.mem_union] at hf ⊢
            rcases hf with hf | hf
            · rcases hpt f hf with h | ⟨u, rfl, hd⟩
              · exact .inl (.inl h)
              · exact .inr ⟨u, rfl, kdDropped_append _ hd⟩
            · exact .inl (.inr hf)

/-- **The first pass keeps a trace a trace of the registry**, on a trace meeting the merges. -/
theorem dropKDAfterKU_traces (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hku : MergedBy GFact.isKU dt)
    (hkd : MergedBy GFact.isKD dt) : registry.DetailedTraces (dropKDAfterKU registry dt) :=
  let ⟨_, hs⟩ := htr
  let ⟨t, ht, _⟩ := GSteps.rewrite_withPrefix DropRel
    (fun _ _ _ _ _ hp hpre hst hrel => dropBlock_spec hr hp hku hkd hpre hst hrel) hs DropRel.init
  ⟨t, ht⟩

/-- **The shape of a block**: nothing, for a step that logs nothing; or one step with the step's
conclusion and label. -/
theorem dropBlock_shape (hr : Requirements registry) {pre : GDetailedTrace Sig} {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules) :
    (dropBlock registry pre st = [] ∧ st.lawfulRule.rule.actions = []) ∨
      ∃ b, dropBlock registry pre st = [b] ∧ b.conclusion = st.conclusion ∧ b.label = st.label := by
  have single : ∀ b, dropBlock registry pre st = [b] →
      ∃ b, dropBlock registry pre st = [b] ∧ b.conclusion = st.conclusion ∧ b.label = st.label :=
    fun b hb =>
      have hm : b ∈ dropBlock registry pre st := by rw [hb]; exact List.mem_singleton_self _
      ⟨b, hb, (dropBlock_conclusion_label hm).1, (dropBlock_conclusion_label hm).2.1⟩
  by_cases h1 : concludesKnownKD pre st = true
  · obtain ⟨u, hu, -⟩ := concludesKnownKD_iff.mp h1
    exact .inl ⟨by simp [dropBlock, h1], (kd_silent (hr.ruleOk hmem) (concludesKD_of_mem hu)).1⟩
  · simp only [Bool.not_eq_true] at h1
    by_cases h2 : readsDroppedKD pre st = true
    · by_cases h3 : st.lawfulRule = AttackerRules.iequality Sig
      · exact .inl ⟨by simp [dropBlock, h1, h2, h3], by rw [h3]; rfl⟩
      · cases hreb : rebase registry pre st with
        | none => exact .inr (single st (by simp [dropBlock, h1, h2, h3, hreb]))
        | some lr =>
            exact .inr (single { st with lawfulRule := lr } (by simp [dropBlock, h1, h2, h3, hreb]))
    · simp only [Bool.not_eq_true] at h2
      exact .inr (single st (by simp [dropBlock, h1, h2]))

/-- The first pass keeps `kuFreeLabels`: a block has its step's label, or is empty for a step
that logs nothing. -/
theorem kuFreeLabels_dropKDAfterKU (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    (dropKDAfterKU registry dt).kuFreeLabels = dt.kuFreeLabels := by
  refine GDetailedTrace.kuFreeLabels_rewrite fun pre st hp => ?_
  have hmem : st.lawfulRule ∈ registry.rules := registry.rule_mem_of_mem htr (hp.subset (by simp))
  rcases dropBlock_shape hr (pre := pre) hmem with ⟨hb, hact⟩ | ⟨b, hb, -, hl⟩
  · rw [hb, GDetailedTrace.kuFreeLabels_nil]
    refine (GDetailedTrace.kuFreeLabels_singleton_eq_nil fun a ha => ?_).symm
    rw [GStep.label, hact] at ha
    simp at ha
  · rw [hb]
    simp [GDetailedTrace.kuFreeLabels, hl]

/-- **The first pass keeps a trace valid**, on a trace meeting the merges. -/
theorem dropKDAfterKU_valid (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hku : MergedBy GFact.isKU dt) (hkd : MergedBy GFact.isKD dt) :
    registry.ValidTrace (dropKDAfterKU registry dt) :=
  hv.of_kuFreeLabels (dropKDAfterKU_traces hr hv.1 hku hkd) (kuFreeLabels_dropKDAfterKU hr hv.1)

end DropRun

/-! ### What the first pass establishes and keeps -/

section DropKeeps

variable (registry : GRuleRegistry Sig)

/-- A block has at most one step. -/
theorem dropBlock_length_le (pre : GDetailedTrace Sig) (st : GStep Sig) :
    (dropBlock registry pre st).length ≤ 1 := by
  unfold dropBlock
  split
  · simp
  · split
    · split
      · simp
      · split <;> simp
    · simp

/-- A step of the first pass's result has the conclusion and label of a step of the trace, and
is that step or no `coerce`. -/
theorem mem_dropKDAfterKU {dt : GDetailedTrace Sig} {b : GStep Sig}
    (hb : b ∈ dropKDAfterKU registry dt) :
    ∃ st ∈ dt, b.conclusion = st.conclusion ∧ b.label = st.label ∧
      (b = st ∨ b.lawfulRule ≠ AttackerRules.coerce Sig) := by
  obtain ⟨pre, st, hp, hm⟩ := GDetailedTrace.mem_rewrite hb
  exact ⟨st, hp.subset (by simp), dropBlock_conclusion_label hm⟩

/-- The steps of the first pass's result, with their conclusions and labels, are a sublist of the
trace's. -/
theorem dropKDAfterKU_map_sublist (dt : GDetailedTrace Sig) :
    List.Sublist ((dropKDAfterKU registry dt).map fun st => (st.conclusion, st.label))
      (dt.map fun st => (st.conclusion, st.label)) := by
  induction dt using List.reverseRecOn with
  | nil => simp [dropKDAfterKU]
  | append_singleton dt st ih =>
      rw [dropKDAfterKU, GDetailedTrace.rewrite_append_singleton, List.map_append,
        List.map_append]
      refine List.Sublist.append ih ?_
      have key : ∀ b ∈ dropBlock registry dt st, (b.conclusion, b.label) = (st.conclusion, st.label) :=
        fun b hb => by
          obtain ⟨h1, h2, -⟩ := dropBlock_conclusion_label hb
          rw [h1, h2]
      have hl := dropBlock_length_le registry dt st
      rcases hshape : dropBlock registry dt st with _ | ⟨b, _ | ⟨c, rest⟩⟩
      · simp
      · simp only [List.map_cons, List.map_nil]
        rw [key b (by rw [hshape]; exact List.mem_singleton_self _)]
      · rw [hshape] at hl
        simp at hl

/-- **After the first pass, no step concludes `KD t` after a step concluding `KU t`.** -/
theorem dropKDAfterKU_kdFirst (dt : GDetailedTrace Sig) :
    PairwiseOrdered (fun a b : GStep Sig => ∀ t, GFact.KU t ∈ a.conclusion →
      GFact.KD t ∉ b.conclusion) (dropKDAfterKU registry dt) := by
  induction dt using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton dt st ih =>
      unfold PairwiseOrdered
      rw [dropKDAfterKU, GDetailedTrace.rewrite_append_singleton, List.pairwise_append]
      refine ⟨ih, ?_, ?_⟩
      · -- a block has at most one step
        have hl := dropBlock_length_le registry dt st
        rcases hshape : dropBlock registry dt st with _ | ⟨b, _ | ⟨c, rest⟩⟩
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
        · rw [hshape] at hl
          simp at hl
      · intro a ha b hb t hka hkb
        obtain ⟨st', hst', hca, -, -⟩ := mem_dropKDAfterKU registry ha
        have hknown : kuConcludedIn dt t = true :=
          kuConcludedIn_iff.mpr ⟨st', hst', hca ▸ hka⟩
        obtain ⟨hcb, -, -⟩ := dropBlock_conclusion_label hb
        rw [hcb] at hkb
        have h1 : concludesKnownKD dt st = true := concludesKnownKD_iff.mpr ⟨t, hkb, hknown⟩
        simp [dropBlock, h1] at hb

end DropKeeps


/-! ## The redundancy elimination, part two: construction after deconstruction becomes `coerce` -/

section Coerce

/-- The term of a step's one `KU` conclusion. -/
def kuConclusion? (st : GStep Sig) : Option Sig.GTerm :=
  match st.lawfulRule.rule.conclusions with
  | [.KU p] => some (st.theory.normTerm (p.eval st.valuation))
  | _ => none

/-- `coerce t`, as a step in the theory `T`. -/
def coerceAt (T : GTheory Sig) (t : Sig.GTerm) : GStep Sig :=
  ⟨AttackerRules.coerce Sig, fun _ => t, T⟩

/-- What the second pass puts in the place of a step: `coerce t` for a step other than a
`coerce` that concludes `KU t` for a `t` that is not transparent and whose `KD t` a step of
`pre` concluded; the step itself otherwise. -/
def coerceKnownStep (transparent : Sig.GTerm → Bool) (pre : GDetailedTrace Sig)
    (st : GStep Sig) : GStep Sig :=
  match kuConclusion? st with
  | some t =>
      if !decide (st.lawfulRule = AttackerRules.coerce Sig) && !transparent t &&
          kdConcludedIn pre t then
        coerceAt st.theory t
      else st
  | none => st

/-- **The second pass of the elimination**: every construction of a message the attacker has
deconstructed before becomes a `coerce` of it, unless the message is transparent.  It keeps
every conclusion and label. -/
def coerceKnown (transparent : Sig.GTerm → Bool) (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite fun pre st => [coerceKnownStep transparent pre st]

theorem kuConclusion?_spec {st : GStep Sig} {t : Sig.GTerm} (h : kuConclusion? st = some t) :
    ∃ p, st.lawfulRule.rule.conclusions = [.KU p] ∧
      st.theory.normTerm (p.eval st.valuation) = t := by
  unfold kuConclusion? at h
  split at h
  · rename_i p hcs
    exact ⟨p, hcs, Option.some.inj h⟩
  · cases h

/-- **The rules concluding `KU` log what they conclude.** -/
theorem ku_shape {rules : List (GLawfulProtocolRule Sig)} {lr : GLawfulProtocolRule Sig}
    (hok : ruleOkB rules lr = true) (hku : concludesKU lr.rule = true) :
    ∃ p, lr.rule.conclusions = [.KU p] ∧ lr.rule.actions = [.KU p] := by
  rcases ku_classified hok hku with h | h | h | ⟨f, -, h⟩
  · subst h; exact ⟨_, rfl, rfl⟩
  · subst h; exact ⟨_, rfl, rfl⟩
  · subst h; exact ⟨_, rfl, rfl⟩
  · rw [h]; exact ⟨_, rfl, rfl⟩

/-- **Every rule of the registry that concludes `KU` concludes it alone, and logs it**: what the
second pass needs of a registry. -/
def KUShape (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, concludesKU lr.rule = true →
    ∃ p, lr.rule.conclusions = [.KU p] ∧ lr.rule.actions = [.KU p]

theorem Requirements.kuShape {registry : GRuleRegistry Sig} (hr : Requirements registry) :
    KUShape registry :=
  fun _ hmem hku => ku_shape (hr.ruleOk hmem) hku

variable {registry : GRuleRegistry Sig}

/-- **The second pass keeps a step's conclusion and label.** -/
theorem coerceKnownStep_spec (hshape : KUShape registry) {transparent : Sig.GTerm → Bool}
    {pre : GDetailedTrace Sig} {st : GStep Sig} (hmem : st.lawfulRule ∈ registry.rules) :
    (coerceKnownStep transparent pre st).conclusion = st.conclusion ∧
      (coerceKnownStep transparent pre st).label = st.label := by
  unfold coerceKnownStep
  split
  · rename_i t ht
    split
    · obtain ⟨p, hcs, rfl⟩ := kuConclusion?_spec ht
      obtain ⟨p', hcs', hact⟩ := hshape _ hmem
        (List.any_eq_true.mpr ⟨_, by rw [hcs]; exact List.mem_singleton_self _, rfl⟩)
      rw [hcs] at hcs'
      simp only [List.cons.injEq, GFactPattern.KU.injEq, and_true] at hcs'
      subst hcs'
      have hidem := st.theory.normTerm_idempotent (p.eval st.valuation)
      constructor
      · simp [GStep.conclusion, coerceAt, AttackerRules.coerce, hcs, evalT_KU', hidem]
      · simp [GStep.label, coerceAt, AttackerRules.coerce, hact, evalT_actKU', hidem]
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **The second pass keeps the conclusions and labels, in order.** -/
theorem coerceKnown_map (hshape : KUShape registry) {transparent : Sig.GTerm → Bool}
    {dt : GDetailedTrace Sig} (hdt : ∀ st ∈ dt, st.lawfulRule ∈ registry.rules) :
    (coerceKnown transparent dt).map (fun st => (st.conclusion, st.label)) =
      dt.map fun st => (st.conclusion, st.label) := by
  induction dt using List.reverseRecOn with
  | nil => rfl
  | append_singleton dt st ih =>
      simp only [coerceKnown] at ih ⊢
      rw [GDetailedTrace.rewrite_append_singleton, List.map_append, List.map_append,
        ih fun x hx => hdt x (by simp [hx])]
      obtain ⟨h1, h2⟩ := coerceKnownStep_spec hshape (transparent := transparent) (pre := dt)
        (hdt st (by simp))
      simp [h1, h2]

theorem kuFreeLabels_of_labels {dt dt' : GDetailedTrace Sig}
    (h : dt'.map GStep.label = dt.map GStep.label) : dt'.kuFreeLabels = dt.kuFreeLabels := by
  unfold GDetailedTrace.kuFreeLabels
  have := congrArg (List.map fun l : ActionLabel Sig => l.filter fun a => a.isKU = false) h
  simp only [List.map_map, Function.comp_def] at this
  rw [this]

/-- **The second pass keeps a trace a trace**: the `KD t` the new `coerce` reads is in the state,
since a step before concluded it. -/
theorem coerceKnown_traces (hco : AttackerRules.coerce Sig ∈ registry.rules)
    {transparent : Sig.GTerm → Bool} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    registry.DetailedTraces (coerceKnown transparent dt) := by
  refine GRuleRegistry.DetailedTraces.rewrite (fun pre st s s' t _ hpre hst hle => ?_) htr
  have keepIt : ∃ t', GSteps registry t [st] t' ∧ s'.Le t' := by
    obtain ⟨t', g, le⟩ := hst.mono hle
    exact ⟨t', GSteps.single g, le⟩
  unfold coerceKnownStep
  split
  · rename_i u hu
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      obtain ⟨-, hkdc⟩ := hc
      obtain ⟨p, hcs, rfl⟩ := kuConclusion?_spec hu
      have hth := hst.theory_eq
      have hidem := st.theory.normTerm_idempotent (p.eval st.valuation)
      have hkd : GFact.KD (st.theory.normTerm (p.eval st.valuation)) ∈ t.persistent :=
        hle.2 ((kd_mem_iff hpre).mpr hkdc)
      obtain ⟨t', g, -⟩ := GTransition.of_available (registry := registry)
        (st := coerceAt st.theory (st.theory.normTerm (p.eval st.valuation))) hco hth
        (fun c hc => by simp [coerceAt, AttackerRules.coerce] at hc)
        (by simp [coerceAt, AttackerRules.coerce, GStep.premise, filterLinear, evalT_KD'])
        (fun f hf => by
          simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
          simp only [coerceAt, AttackerRules.coerce, GStep.premise, List.map_cons, List.map_nil,
            Multiset.mem_coe, List.mem_singleton, evalT_KD', GTermPattern.eval_metaVar,
            hidem] at hf
          rw [hf.1]
          exact hkd)
      refine ⟨t', GSteps.single g, hst.le_of_replacement hle (GSteps.single g) ?_ ?_⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        simp [coerceAt, AttackerRules.coerce, GStep.premise, filterLinear, evalT_KD']
      · intro f hf
        rw [mem_conclusion_of_eq hcs, evalT_KU'] at hf
        subst hf
        refine ⟨rfl, g.concluded_mem ?_ rfl⟩
        simp [coerceAt, AttackerRules.coerce, GStep.conclusion, evalT_KU', hidem]
    · exact keepIt
  · exact keepIt

/-- **After the second pass, a step concluding `KU t` after a step concluding `KD t` is a
`coerce`, or `t` is transparent.** -/
theorem coerceKnown_kuAfterKD (hshape : KUShape registry) {transparent : Sig.GTerm → Bool}
    {dt : GDetailedTrace Sig} (hdt : ∀ st ∈ dt, st.lawfulRule ∈ registry.rules) :
    PairwiseOrdered (fun a b : GStep Sig => ∀ t, GFact.KD t ∈ a.conclusion →
      GFact.KU t ∈ b.conclusion → b.lawfulRule = AttackerRules.coerce Sig ∨ transparent t = true)
      (coerceKnown transparent dt) := by
  induction dt using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton dt st ih =>
      unfold PairwiseOrdered at ih ⊢
      simp only [coerceKnown] at ih ⊢
      rw [GDetailedTrace.rewrite_append_singleton, List.pairwise_append]
      refine ⟨ih fun x hx => hdt x (by simp [hx]), List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb t hka hkb
      rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨pre', st', hp', hm'⟩ := GDetailedTrace.mem_rewrite ha
      rw [List.mem_singleton] at hm'
      subst hm'
      have hst' : st' ∈ dt := hp'.subset (by simp)
      rw [(coerceKnownStep_spec hshape (hdt st' (by simp [hst']))).1] at hka
      have hkdc : kdConcludedIn dt t = true := kdConcludedIn_iff.mpr ⟨st', hst', hka⟩
      have hstmem := hdt st (by simp)
      rw [(coerceKnownStep_spec hshape (transparent := transparent) (pre := dt) hstmem).1] at hkb
      obtain ⟨p, hcs, -⟩ := hshape _ hstmem (concludesKU_of_mem hkb)
      have hku : kuConclusion? st = some t := by
        rw [mem_conclusion_of_eq hcs, evalT_KU', GFact.KU.injEq] at hkb
        simp [kuConclusion?, hcs, hkb]
      by_cases hco : st.lawfulRule = AttackerRules.coerce Sig
      · left
        simp [coerceKnownStep, hku, hco]
      · by_cases htt : transparent t = true
        · exact .inr htt
        · left
          simp only [Bool.not_eq_true] at htt
          simp [coerceKnownStep, hku, hco, htt, hkdc, coerceAt]

end Coerce

/-! ## The elimination, and what it establishes -/

section Eliminate

variable (registry : GRuleRegistry Sig)

/-- **The redundancy elimination of deconstruction before construction**: the first pass drops
deconstruction after construction (and rebases the destructions that read it), the second turns
construction after deconstruction into `coerce`. -/
def eliminate (transparent : Sig.GTerm → Bool) (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  coerceKnown transparent (dropKDAfterKU registry dt)

variable {registry}

/-- A relation on conclusions, as a pairwise criterion, depends only on the conclusions. -/
theorem PairwiseOrdered.of_map_conclusion {R : Conclusion Sig → Conclusion Sig → Prop}
    {dt dt' : GDetailedTrace Sig} (h : dt'.map GStep.conclusion = dt.map GStep.conclusion)
    (hp : PairwiseOrdered (fun a b : GStep Sig => R a.conclusion b.conclusion) dt) :
    PairwiseOrdered (fun a b : GStep Sig => R a.conclusion b.conclusion) dt' := by
  unfold PairwiseOrdered at *
  rw [← List.pairwise_map (f := GStep.conclusion)] at hp ⊢
  rwa [h]

private theorem steps_mem {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ st ∈ dt, st.lawfulRule ∈ registry.rules :=
  fun _ hst => registry.rule_mem_of_mem htr hst

theorem kuFreeLabels_eliminate (hr : Requirements registry) {transparent : Sig.GTerm → Bool}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hku : MergedBy GFact.isKU dt)
    (hkd : MergedBy GFact.isKD dt) :
    (eliminate registry transparent dt).kuFreeLabels = dt.kuFreeLabels := by
  have htr₁ := dropKDAfterKU_traces hr htr hku hkd
  rw [eliminate, kuFreeLabels_of_labels (dt := dropKDAfterKU registry dt), kuFreeLabels_dropKDAfterKU hr htr]
  have := congrArg (List.map Prod.snd)
    (coerceKnown_map hr.kuShape (transparent := transparent) (steps_mem htr₁))
  simpa [List.map_map, Function.comp_def] using this

/-- **The elimination keeps a trace valid**, on a trace meeting the merges. -/
theorem eliminate_valid (hr : Requirements registry) {transparent : Sig.GTerm → Bool}
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hku : MergedBy GFact.isKU dt)
    (hkd : MergedBy GFact.isKD dt) : registry.ValidTrace (eliminate registry transparent dt) :=
  hv.of_kuFreeLabels (coerceKnown_traces hr.coerce_mem (dropKDAfterKU_traces hr hv.1 hku hkd))
    (kuFreeLabels_eliminate hr hv.1 hku hkd)

/-- **The elimination establishes the criterion**, on a trace meeting the merges. -/
theorem eliminate_criterion (hr : Requirements registry) {transparent : Sig.GTerm → Bool}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hku : MergedBy GFact.isKU dt)
    (hkd : MergedBy GFact.isKD dt) :
    DeconstructionFirst transparent (eliminate registry transparent dt) := by
  have htr₁ := dropKDAfterKU_traces hr htr hku hkd
  have hmap := congrArg (List.map Prod.fst)
    (coerceKnown_map hr.kuShape (transparent := transparent) (steps_mem htr₁))
  simp only [List.map_map, Function.comp_def] at hmap
  have ha := PairwiseOrdered.of_map_conclusion
    (R := fun A B => ∀ t, GFact.KU t ∈ A → GFact.KD t ∉ B) hmap
    (dropKDAfterKU_kdFirst registry dt)
  have hb := coerceKnown_kuAfterKD hr.kuShape (transparent := transparent) (steps_mem htr₁)
  exact List.Pairwise.and ha hb

/-- **A step of the elimination's result** has the conclusion and label of a step of the trace;
it is that step, or no `coerce`, or a `coerce` of a term that is not transparent. -/
theorem mem_eliminate (hr : Requirements registry) {transparent : Sig.GTerm → Bool}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hku : MergedBy GFact.isKU dt)
    (hkd : MergedBy GFact.isKD dt) {b : GStep Sig} (hb : b ∈ eliminate registry transparent dt) :
    ∃ st ∈ dt, b.conclusion = st.conclusion ∧ b.label = st.label ∧
      (b = st ∨ b.lawfulRule ≠ AttackerRules.coerce Sig ∨
        ∀ t, GFact.KU t ∈ b.conclusion → transparent t = false) := by
  have htr₁ := dropKDAfterKU_traces hr htr hku hkd
  obtain ⟨pre, st₁, hp, hm⟩ := GDetailedTrace.mem_rewrite hb
  rw [List.mem_singleton] at hm
  subst hm
  have hst₁ : st₁ ∈ dropKDAfterKU registry dt := hp.subset (by simp)
  obtain ⟨st, hst, hc, hl, hor⟩ := mem_dropKDAfterKU registry hst₁
  obtain ⟨hc', hl'⟩ := coerceKnownStep_spec hr.kuShape (transparent := transparent) (pre := pre)
    (steps_mem htr₁ _ hst₁)
  refine ⟨st, hst, hc'.trans hc, hl'.trans hl, ?_⟩
  unfold coerceKnownStep
  split
  · rename_i u hu
    split
    · rename_i hcnd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcnd
      refine .inr (.inr fun t ht => ?_)
      have : GFact.KU t = GFact.KU (st₁.theory.normTerm u) := by
        simpa [coerceAt, AttackerRules.coerce, GStep.conclusion, evalT_KU'] using ht
      rw [GFact.KU.injEq] at this
      obtain ⟨p, -, rfl⟩ := kuConclusion?_spec hu
      rw [this, st₁.theory.normTerm_idempotent]
      exact hcnd.1.2
    · rcases hor with h | h
      · exact .inl h
      · exact .inr (.inl h)
  · rcases hor with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- The steps of the elimination's result, with their conclusions and labels, are a sublist of
the trace's. -/
theorem eliminate_map_sublist (hr : Requirements registry) {transparent : Sig.GTerm → Bool}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hku : MergedBy GFact.isKU dt)
    (hkd : MergedBy GFact.isKD dt) :
    List.Sublist ((eliminate registry transparent dt).map fun st => (st.conclusion, st.label))
      (dt.map fun st => (st.conclusion, st.label)) := by
  rw [eliminate, coerceKnown_map hr.kuShape (steps_mem (dropKDAfterKU_traces hr htr hku hkd))]
  exact dropKDAfterKU_map_sublist registry dt

/-- **The elimination keeps every step-local criterion that holds of every step whose rule is no
construction rule**: the steps it puts in are `coerce`s and destructions moved onto another
deconstruction rule, and it keeps the others as they are.  Normal construction, which reads
construction steps only, is such a criterion. -/
theorem eliminate_stepLocal {Good : GStep Sig → Prop} {transparent : Sig.GTerm → Bool}
    {dt : GDetailedTrace Sig} (h : StepLocal Good dt)
    (hnc : ∀ st : GStep Sig, (∀ g, st.lawfulRule.rule ≠ AttackerRules.kuApplyRule Sig g) →
      Good st) :
    StepLocal Good (eliminate registry transparent dt) := by
  -- the first pass: a block is nothing, the step, or the step moved onto a deconstruction rule
  have h₁ : StepLocal Good (dropKDAfterKU registry dt) := by
    refine StepLocal.rewrite h fun pre st _ st' hst' => ?_
    unfold dropBlock at hst'
    split at hst'
    · simp at hst'
    · split at hst'
      · split at hst'
        · simp at hst'
        · split at hst'
          · rename_i lr hlr
            rw [List.mem_singleton] at hst'
            subst hst'
            refine .inr (hnc _ fun g hg => ?_)
            unfold rebase at hlr
            split at hlr
            · obtain ⟨-, q, keys', hcv⟩ := rebaseWalk_some _ _ _ hlr
              have hc := (covers_spec hcv).2.2.1
              rw [show ({ st with lawfulRule := lr } : GStep Sig).lawfulRule = lr from rfl] at hg
              rw [hg] at hc
              simp [AttackerRules.kuApplyRule] at hc
            · cases hlr
          · exact .inl (List.mem_singleton.mp hst')
      · exact .inl (List.mem_singleton.mp hst')
  -- the second pass: a step, or a `coerce`
  unfold eliminate coerceKnown
  refine StepLocal.rewrite h₁ fun pre st _ st' hst' => ?_
  rw [List.mem_singleton] at hst'
  subst hst'
  unfold coerceKnownStep
  split
  · split
    · refine .inr (hnc _ fun g hg => ?_)
      have := congrArg GProtocolRule.conclusions hg
      simp [coerceAt, AttackerRules.coerce, AttackerRules.kuApplyRule, AttackerRules.x] at this
    · exact .inl rfl
  · exact .inl rfl

end Eliminate

/-! ## What the criterion gives the checker -/

/-- **Deconstruction before construction on a trace**, for a registry whose rules derive the
`KU` they log (`kuLogDerivesB`) and log nothing where they conclude `KD`: on a trace that meets
the criterion, a step concluding `KD u` comes before a step logging `KU u`, which is a `coerce`
unless `u` is transparent. -/
theorem kdBeforeKu_of_criterion {registry : GRuleRegistry Sig}
    (hlog : registry.kuLogDerivesB = true)
    (hsilent : ∀ lr ∈ registry.rules, concludesKD lr.rule = true → lr.rule.actions = [])
    {transparent : Sig.GTerm → Bool} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hn : DeconstructionFirst transparent dt) {i j : Nat}
    (hi : i < dt.length) (hj : j < dt.length) {u : Sig.GTerm}
    (hkd : GFact.KD u ∈ (dt[i]'hi).conclusion) (hku : GAction.KU u ∈ (dt[j]'hj).label) :
    i < j ∧ ((dt[j]'hj).lawfulRule = AttackerRules.coerce Sig ∨ transparent u = true) := by
  have hkuc : GFact.KU u ∈ (dt[j]'hj).conclusion :=
    (GStep.derives_of_kuLogged hlog (registry.rule_mem_of_traces htr hj) hku).1
  have hpw := List.pairwise_iff_getElem.mp hn
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact ⟨hlt, (hpw i j hi hj hlt).2 u hkd hkuc⟩
  · exfalso
    subst heq
    have hact := hsilent _ (registry.rule_mem_of_traces htr hi) (concludesKD_of_mem hkd)
    rw [GStep.label, hact] at hku
    simp at hku
  · exact absurd hkd ((hpw j i hj hi hgt).1 u hkuc)

/-- **Deconstruction before construction on a trace**: on a trace of a registry passing the
requirements that meets the criterion, a step concluding `KD u` comes before a step logging
`KU u`, which is a `coerce` unless `u` is transparent. -/
theorem kdBeforeKu_of_deconstructionFirst {registry : GRuleRegistry Sig}
    (hr : Requirements registry) {transparent : Sig.GTerm → Bool} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hn : DeconstructionFirst transparent dt) {i j : Nat}
    (hi : i < dt.length) (hj : j < dt.length) {u : Sig.GTerm}
    (hkd : GFact.KD u ∈ (dt[i]'hi).conclusion) (hku : GAction.KU u ∈ (dt[j]'hj).label) :
    i < j ∧ ((dt[j]'hj).lawfulRule = AttackerRules.coerce Sig ∨ transparent u = true) :=
  kdBeforeKu_of_criterion hr.kuLogDerives (fun _ hmem hkd => (kd_silent (hr.ruleOk hmem) hkd).1)
    htr hn hi hj hkd hku

end DeconstructionFirst

/-! ## The redundancy criterion -/

open DeconstructionFirst in
/-- **Deconstruction before construction as a redundancy criterion**, on top of earlier criteria
`Pre` that include the merges (`hmerges`) and that its elimination keeps (`hpre`). -/
def deconstructionFirstStep (registry : GRuleRegistry Sig) (hr : Requirements registry)
    (transparent : Sig.GTerm → Bool) (Pre : GDetailedTrace Sig → Prop)
    (hmerges : ∀ dt, Pre dt → MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt)
    (hpre : ∀ dt, registry.ValidTrace dt → Pre dt → Pre (eliminate registry transparent dt)) :
    RedundancyStep registry Pre where
  criterion := DeconstructionFirst transparent
  eliminate := eliminate registry transparent
  valid dt hv h := eliminate_valid hr hv (hmerges dt h).1 (hmerges dt h).2
  establishes dt hv h := eliminate_criterion hr hv.1 (hmerges dt h).1 (hmerges dt h).2
  preserves := hpre
  labels dt hv h := kuFreeLabels_eliminate hr hv.1 (hmerges dt h).1 (hmerges dt h).2

/-- The merges survive a pass whose steps, with their conclusions and labels, are a sublist of the
trace's. -/
theorem MergedBy.of_map_sublist {P : GFact Sig → Bool} {dt dt' : GDetailedTrace Sig}
    (hs : List.Sublist (dt'.map fun st => (st.conclusion, st.label))
      (dt.map fun st => (st.conclusion, st.label)))
    (h : MergedBy P dt) : MergedBy P dt' := by
  let R : Conclusion Sig × ActionLabel Sig → Conclusion Sig × ActionLabel Sig → Prop :=
    fun a b => ∀ f ∈ b.1, P f = true →
      (f ∈ b.1 ∧ (∀ g ∈ b.1, g = f) ∧ ∀ x ∈ b.2, x.isKU = true) → f ∉ a.1
  have key : ∀ l : GDetailedTrace Sig, MergedBy P l ↔
      (l.map fun st => (st.conclusion, st.label)).Pairwise R := by
    intro l
    rw [List.pairwise_map]
    rfl
  rw [key] at h ⊢
  exact h.sublist hs

end Tamalean.Core
