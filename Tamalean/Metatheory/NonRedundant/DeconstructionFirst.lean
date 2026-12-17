module

public import Tamalean.Metatheory.Normalized.DeconChain
public import Tamalean.Metatheory.NonRedundant.Merges
public import Tamalean.Metatheory.Normalized.Constructible
public import Tamalean.Metatheory.Normalized.FreshnessSound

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
components), at a gate `argwise` of symbols (the carrier's, `GTheory.argwise`: the symbols at
which it normalizes argument-wise).  This file has what the built-in criteria's ordering reads of
it; their elimination is `DeductionOrder.eliminateAt` (`RedundancyDeductionOrder.lean`):

* **the criterion** (`DeconstructionFirst`, on ordered pairs of steps): no step concludes `KD t`
  after a step concluding `KU t`; and a step concluding `KU t` after a step concluding `KD t` is a
  `coerce`, or `t` is transparent, or `t` is an application of a symbol outside the gate
  (`nonArgwiseHead`).  The last clause makes it weaker than N6, which asks for the `coerce` at
  every application but a pair or an inverse.  The checker orders the two steps whatever the
  term, and adds the `coerce` only at an application of a symbol inside the gate
  (`Reduction.kdBeforeKu`), every value of which is an application of that symbol; outside the
  gate a value need not be one (over Diffie–Hellman `exp(<'a', 'b'>, one)` normalizes to
  `<'a', 'b'>`, which pairing forbids to `coerce`), so the checker cannot add the `coerce` there.
  The criterion asks what the checker and the search enforce, and that is what
  Tamarin's constraint solver enforces too: its simplifier orders a `KD` conclusion before the
  `KU` action of the same message (`exploitUniqueMsgOrder`, `Simplify.hs`), and its search rejects
  a `coerce` of a pair, an inverse or a product (`illegalCoerce`, `Goals.hs`); neither asks the
  step with the `KU` action to be a `coerce`.  Over Diffie–Hellman the gate's clause covers N6's
  own exception for an inverse, as `inv` is outside the gate.  A theorem over the traces the
  criterion keeps holds on more traces than one over N6's, and the elimination, which puts the
  `coerce` at every term that is not transparent, gives the criterion
  (`DeconstructionFirst.of_coerced`).
* **the elimination's second pass** (`coerceKnown`), a map that keeps every conclusion and label:
  a step concluding `KU t` for a `KD t` concluded before it, other than a `coerce` and for a `t`
  that is not transparent, becomes `coerce t`.  The built-in criteria's elimination ends with it.
* **a check of the registry** (`DeconstructionFirst.okB`, with `DeconstructionFirst.Requirements`
  adding the carrier's law `GTheory.KeepsArgwiseRoots`), decided once per model by the kernel: the
  attacker's rules as the only ones concluding knowledge, Tamarin's per-position deconstruction
  rules closed under the walk down their equation (`walkClosed`; `AttackerRules.kdRulesOf`
  generates them, `destructionWalk`), every walk through symbols at which the carrier is
  argument-wise (`walkArgwise`), and no theory-deconstruction rule (`d_exp`, `d_xor`).  The
  completeness statements read the check of one rule (`ruleOkB`), and build the built-in
  criteria's requirements from it (`DeductionOrder.Requirements.ofChecks`).

The checker's use of the criterion (`Reduction.kdBeforeKu`) lives on the checker's side; what it
needs is proved here as a trace fact (`kdBeforeKu_of_criterion`): on a non-redundant trace, a step
concluding `KD u` comes before a step logging `KU u`, which is a `coerce` unless `u` is
transparent or an application of a symbol outside the gate.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The criterion -/

/-- **`t` is an application of a symbol outside the gate `argwise`**: over the carrier's gate
(`GTheory.argwise`), an application of a symbol at which the carrier does not normalize
argument-wise, whose values need not be applications of that symbol. -/
def nonArgwiseHead (argwise : Sig.FunSym → Bool) : Sig.GTerm → Bool
  | .func f _ => !argwise f
  | _ => false

/-- **Deconstruction before construction, for an ordered pair of steps** (Tamarin's
normal-form condition N6, at the gate `argwise`): the later step `b` concludes no `KD t` for a
`KU t` the earlier step `a` concluded; and when `b` concludes `KU t` for a `KD t` that `a`
concluded, `b` is a `coerce`, or `t` is transparent (an application of a transparent constructor,
which the attacker builds from its components), or `t` is an application of a symbol outside the
gate (`nonArgwiseHead`).  N6 asks for the `coerce` there too, but at a pair or an inverse; the
gate's clause leaves out what neither the checker nor Tamarin's solver enforces (the module's
docstring). -/
def DeconstructionFirstPair (transparent : Sig.GTerm → Bool) (argwise : Sig.FunSym → Bool)
    (a b : GStep Sig) : Prop :=
  (∀ t, GFact.KU t ∈ a.conclusion → GFact.KD t ∉ b.conclusion) ∧
    ∀ t, GFact.KD t ∈ a.conclusion → GFact.KU t ∈ b.conclusion →
      b.lawfulRule = AttackerRules.coerce Sig ∨ transparent t = true ∨
        nonArgwiseHead argwise t = true

/-- **The criterion of deconstruction before construction** (Tamarin's N6, at the gate
`argwise`): every step is in that relation with every later one. -/
def DeconstructionFirst (transparent : Sig.GTerm → Bool) (argwise : Sig.FunSym → Bool) :
    GDetailedTrace Sig → Prop :=
  PairwiseOrdered (DeconstructionFirstPair transparent argwise)

/-- **The criterion at a gate holds where the `coerce` comes at every term that is not
transparent**, as the elimination gives it (`coerceKnown_kuAfterKD`): the gate's clause only
admits more traces. -/
theorem DeconstructionFirst.of_coerced {transparent : Sig.GTerm → Bool}
    (argwise : Sig.FunSym → Bool) {dt : GDetailedTrace Sig}
    (h : PairwiseOrdered (fun a b : GStep Sig =>
      (∀ t, GFact.KU t ∈ a.conclusion → GFact.KD t ∉ b.conclusion) ∧
        ∀ t, GFact.KD t ∈ a.conclusion → GFact.KU t ∈ b.conclusion →
          b.lawfulRule = AttackerRules.coerce Sig ∨ transparent t = true) dt) :
    DeconstructionFirst transparent argwise dt :=
  List.Pairwise.imp (fun ⟨h₁, h₂⟩ => ⟨h₁, fun t ha hb => (h₂ t ha hb).imp_right .inl⟩) h

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The criterion for one pair, with its quantifiers bounded by the steps' conclusions. -/
theorem deconstructionFirstPair_iff (transparent : Sig.GTerm → Bool) (argwise : Sig.FunSym → Bool)
    (a b : GStep Sig) :
    DeconstructionFirstPair transparent argwise a b ↔
      (∀ f ∈ a.conclusion, ∀ g ∈ b.conclusion, f.kuTerm? = none ∨ f.kuTerm? ≠ g.kdTerm?) ∧
      (∀ f ∈ a.conclusion, ∀ g ∈ b.conclusion, f.kdTerm? = none ∨ f.kdTerm? ≠ g.kuTerm? ∨
        b.lawfulRule = AttackerRules.coerce Sig ∨
        f.kdTerm?.map (fun t => transparent t || nonArgwiseHead argwise t) = some true) := by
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
                rcases h₂ t hf hg with h | h | h
                · exact .inr (.inr (.inl h))
                · exact .inr (.inr (.inr (by simp [h])))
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

instance (transparent : Sig.GTerm → Bool) (argwise : Sig.FunSym → Bool) (a b : GStep Sig) :
    Decidable (DeconstructionFirstPair transparent argwise a b) :=
  -- Each conjunct on its own: the whole is past the default size of an instance search.
  @decidable_of_iff _ _ (deconstructionFirstPair_iff transparent argwise a b).symm
    (@instDecidableAnd _ _ inferInstance inferInstance)

instance (transparent : Sig.GTerm → Bool) (argwise : Sig.FunSym → Bool) (dt : GDetailedTrace Sig) :
    Decidable (DeconstructionFirst transparent argwise dt) := by
  unfold DeconstructionFirst PairwiseOrdered
  infer_instance

/-! ## What the check asks of the registry -/

namespace DeconstructionFirst
open Tamalean.Engine.DeconstructionFirst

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

/-- The bound on the depth of the walk down an equation (`walkClosed`): deeper than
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
only** (`walkClosed`): from the `KD` premise `p`, every application on the path to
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

/-- **What the check asks of one rule**: only `coerce`, `pub`, `gen_fresh` and the
construction rules conclude `KU`; a rule concluding `KD` logs nothing and concludes nothing else;
and a rule reading `KD` is `coerce` or a destruction whose walk is closed (`walkClosed`). -/
def ruleOkB (rules : List (GLawfulProtocolRule Sig)) (lr : GLawfulProtocolRule Sig) : Bool :=
  (!concludesKU lr.rule || decide (lr = AttackerRules.coerce Sig) ||
      decide (lr = AttackerRules.pub Sig) || decide (lr = AttackerRules.genFresh Sig) ||
      isConstruction lr) &&
    (!concludesKD lr.rule || (lr.rule.actions.isEmpty && decide (lr.rule.conclusions.length = 1))) &&
    (!readsKD lr.rule || decide (lr = AttackerRules.coerce Sig) ||
      match destruction? lr.rule with
      | some (c, keys, ρ) => walkClosed rules ρ walkFuel c keys
      | none => false)

/-- **What deconstruction before construction needs of a registry's rules**, decided once per
model: fresh names from the `fr` rule only (`freshPayloadCheck`); rules that derive the knowledge
they log or conclude alone (the merges' requirements); `coerce`; every rule `ruleOkB`; every rule
constructor-only (the registry's flag, `GRuleRegistry.constructorOnly`), so that the `KD` premise
of a destruction is a constructor pattern; and every destruction's walk through symbols of the
carrier's gate only (`walkArgwiseB`, at `GTheory.argwiseAt`). -/
def okB (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Bool :=
  registry.freshPayloadCheck &&
    registry.kuLogDerivesB && registry.kuDerivesB && registry.kdDerivesB &&
    decide (AttackerRules.coerce Sig ∈ registry.rules) && registry.rules.all (ruleOkB registry.rules)
    && registry.constructorOnly && registry.rules.all (walkArgwiseB registry.theory.argwiseAt)

/-- **A registry's evidence that it passes the check**: the check of its rules (`okB`), decided
by the kernel, and the law of its carrier that no construction concludes an application of
another argument-wise symbol (`GTheory.KeepsArgwiseRoots`), which a structural normalizer has and
so has one with ground equations.  The frontend declares it for every model that passes, and the
completeness statements build the built-in criteria's requirements from it
(`DeductionOrder.Requirements.ofChecks`, `CriteriaScope.of_checks`). -/
structure Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Type where
  ok : okB registry = true
  roots : registry.theory.KeepsArgwiseRoots

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] (hr : Requirements registry)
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

theorem coerce_mem : AttackerRules.coerce Sig ∈ registry.rules := hr.parts.2.2.2.2.1

theorem ruleOk {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) :
    ruleOkB registry.rules lr = true :=
  hr.parts.2.2.2.2.2.1 lr h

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

/-- **A rule that reads `KD`** is `coerce` or a destruction whose walk is closed. -/
theorem kd_reader (hok : ruleOkB rules lr = true) (hrd : readsKD lr.rule = true) :
    lr = AttackerRules.coerce Sig ∨
      ∃ c keys ρ, destruction? lr.rule = some (c, keys, ρ) ∧
        walkClosed rules ρ walkFuel c keys = true := by
  simp only [ruleOkB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at hok
  obtain ⟨-, h⟩ := hok
  rcases h with (h | h) | h
  · rw [h] at hrd; cases hrd
  · exact .inl h
  · refine .inr ?_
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

/-! ## What a prefix concludes -/

section Prefix

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]

/-- A step of `pre` concludes `KU u`. -/
def kuConcludedIn (pre : GDetailedTrace Sig) (u : Sig.GTerm) : Bool :=
  pre.any fun a => decide (GFact.KU u ∈ a.conclusion)

/-- A step of `pre` concludes `KD u`. -/
def kdConcludedIn (pre : GDetailedTrace Sig) (u : Sig.GTerm) : Bool :=
  pre.any fun a => decide (GFact.KD u ∈ a.conclusion)

end Prefix

/-! ### Facts of terms, and the terms of facts -/

section Facts

variable {T : GTheory Sig} {v : Sig.TermValuation}

theorem evalT_eq_KD {C : GFactPattern Sig} {u : Sig.GTerm} :
    C.evalT T v = GFact.KD u ↔ ∃ p, C = .KD p ∧ T.normTerm (p.eval v) = u := by
  cases C <;> simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

theorem evalT_eq_KU {C : GFactPattern Sig} {u : Sig.GTerm} :
    C.evalT T v = GFact.KU u ↔ ∃ p, C = .KU p ∧ T.normTerm (p.eval v) = u := by
  cases C <;> simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

theorem evalT_KD' (p : Sig.GTermPattern) :
    (GFactPattern.KD p).evalT T v = GFact.KD (T.normTerm (p.eval v)) :=
  evalT_eq_KD.mpr ⟨p, rfl, rfl⟩

theorem evalT_KU' (p : Sig.GTermPattern) :
    (GFactPattern.KU p).evalT T v = GFact.KU (T.normTerm (p.eval v)) :=
  evalT_eq_KU.mpr ⟨p, rfl, rfl⟩

theorem evalT_actKU' (p : Sig.GTermPattern) :
    (GActionPattern.KU p).evalT T v = GAction.KU (T.normTerm (p.eval v)) := by
  simp [GActionPattern.evalT, T.normAction_eq, GAction.eval, GAction.mapTerms]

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

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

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

end Knowledge

/-! ### The walk down an equation -/

section Walk

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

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

end Walk

/-! ## The second pass: construction after deconstruction becomes `coerce`

The built-in criteria's elimination ends with this pass (`DeductionOrder.eliminateAt`, in
`RedundancyDeductionOrder.lean`), after its own first pass. -/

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

/-- **Every rule of the registry that concludes `KU` concludes it alone, and logs it**: what the
second pass needs of a registry. -/
def KUShape (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ lr ∈ registry.rules, concludesKU lr.rule = true →
    ∃ p, lr.rule.conclusions = [.KU p] ∧ lr.rule.actions = [.KU p]

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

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
      simp only [List.cons.injEq, GFact.KU.injEq, and_true] at hcs'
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

/-- A relation on conclusions, as a pairwise criterion, depends only on the conclusions. -/
theorem PairwiseOrdered.of_map_conclusion {R : Conclusion Sig → Conclusion Sig → Prop}
    {dt dt' : GDetailedTrace Sig} (h : dt'.map GStep.conclusion = dt.map GStep.conclusion)
    (hp : PairwiseOrdered (fun a b : GStep Sig => R a.conclusion b.conclusion) dt) :
    PairwiseOrdered (fun a b : GStep Sig => R a.conclusion b.conclusion) dt' := by
  unfold PairwiseOrdered at *
  rw [← List.pairwise_map (f := GStep.conclusion)] at hp ⊢
  rwa [h]

/-! ## What the criterion gives the checker -/

/-- **Deconstruction before construction on a trace**, for a registry whose rules derive the
`KU` they log (`kuLogDerivesB`) and log nothing where they conclude `KD`: on a trace that meets
the criterion, a step concluding `KD u` comes before a step logging `KU u`, which is a `coerce`
unless `u` is transparent or an application of a symbol outside the gate. -/
theorem kdBeforeKu_of_criterion {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hlog : registry.kuLogDerivesB = true)
    (hsilent : ∀ lr ∈ registry.rules, concludesKD lr.rule = true → lr.rule.actions = [])
    {transparent : Sig.GTerm → Bool} {argwise : Sig.FunSym → Bool} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hn : DeconstructionFirst transparent argwise dt)
    {i j : Nat} (hi : i < dt.length) (hj : j < dt.length) {u : Sig.GTerm}
    (hkd : GFact.KD u ∈ (dt[i]'hi).conclusion) (hku : GAction.KU u ∈ (dt[j]'hj).label) :
    i < j ∧ ((dt[j]'hj).lawfulRule = AttackerRules.coerce Sig ∨ transparent u = true ∨
      nonArgwiseHead argwise u = true) := by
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

end DeconstructionFirst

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

end Tamalean.Metatheory
