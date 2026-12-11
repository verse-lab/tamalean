module

public import Tamalean.Core.Textbook.DestructorConstructions.Registry
public import Tamalean.Core.Normalized.ModuloTheorySound

/-!
# The textbook attacker

The top layer of Tamalean's semantics: the attacker of the message deduction rules `MD` of
Tamarin's publications (Schmidt, Meier, Cremers, Basin, CSF 2012).  It has one knowledge fact `K`,
and rules that receive every sent message, send every known message, know every public name and
every fresh name drawn, apply any function symbol to known messages, and take a union apart:

    Out(x)                 --[]->      K(x)
    K(x)                   --[K(x)]->  In(x)
                           --[]->      K($x)
    Fr(~x)                 --[]->      K(~x)
    K(x₁), …, K(xₙ)        --[]->      K(f(x₁, …, xₙ))     for every function symbol f
    K(x ++ y)              --[]->      K(x)                for a union ++ of the model

The rules of CSF 2012 have no union, and so no rule that takes one apart; this rule only makes the
attacker stronger.

Tamarin's implementation does not use these rules.  It has no fact `K` (its knowledge facts are
`KUFact` and `KDFact`, `lib/theory/src/Theory/Model/Fact.hs`:137-148): it splits the attacker's
knowledge into `KU` and `KD`, the split attacker of the layer below (`specialIntruderRules`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`:88-96).  `K(x)` is there only the action of `isend`,
`[!KU(x)] --[K(x)]-> [In(x)]`, which its manual calls "Tamarin's built-in message deduction rule"
(`manual/src/007_property-specification.md`:148).  That action is the one lemmas read, here as
there.

Every function symbol is an uninterpreted symbol of its arity, and the attacker applies each
alike; what an application means is the equations' business: modulo them, `sdec(senc(m, k), k)`
is `m`, and `(x ⊕ y) ⊕ y` is `x`.  Freshness is the default attacker's `fr`, with its built-in
`Fresh` action (`AttackerRules.fr`, `LIMITATIONS.md` §3.1); the only other action is `send`'s `K`,
the action lemmas read.

**Taking a union apart.**  No application yields a part of a union, so the attacker has one more
rule per union symbol: he learns `~s` from `~s ++ 'a'`.  The union symbols are those the model's
equations name (`ModuloTheory.unions`): the symbol of the multiset theory
(`Tamalean.Theories.Multiset.Symbols`) under `builtins: multiset`, none otherwise.  In Tamarin the
flag `enableMSet` of a signature (`MaudeSig`, `lib/term/src/Term/Maude/Signature.hs`) adds the union
symbol and its intruder rules, among them `d_union`, `[!KD(x ++ y)] --> [!KD(x)]`
(`multisetIntruderRules`, `lib/theory/src/Theory/Tools/IntruderRules.hs`:386-399), the same rule
over `KD`.  Its premise is matched modulo the equations, so `x` is any non-empty proper
sub-multiset of a union he knows; the union is commutative, so one rule takes out `y` too.

**Why the attacker is told its union symbols.**  No equation could give him this rule: with a
destructor `elem` and `elem(x ++ y) = x`, commutativity would give
`elem(x ++ y) = elem(y ++ x) = y`, so `x = y` for all terms.  So the rule is one of the
attacker's own, and it has to name the union.  In Tamarin that needs nothing: the union is a
fixed operator of its term language (`AC Union`, `ACSym` in
`lib/term/src/Term/Term/FunctionSymbols.hs`:138), which `d_union` names directly.  In Tamalean
every function symbol belongs to the model's signature (under `builtins: multiset` the frontend
generates `mun`), and a signature does not say which of its symbols is a union.  So there is one
textbook attacker, defined for every signature, and the model's theory names its union symbols
for it (`ModuloTheory.unions`), as its equations say what an application means; a model without
a union names none, and the rule does not occur.

**The layers.**  Lemmas mean what they mean against this attacker, over traces modulo the model's
equations (`ModuloTheory.Holds registry.textbook φ`).  Below it are the split attacker's traces over
normal forms (`KU` and `KD`, the registry's own attacker, the one the prover searches), and below
those the non-redundant traces.  The bridge from this layer to the middle one
(`ModuloTheory.holds_textbook_iff_registry`, `Bridge.lean`) passes through the split attacker with a
construction rule for every destructor (`GRuleRegistry.withDestructorConstructions`, the registry
with destructor constructions in the names of the code) modulo the equations, as an internal step.

**The textbook registry** of a registry, `registry.textbook`, has the registry's protocol rules (the
rules of role `protocol`) after these rules, over the registry's theory; its statements are about
the registry's equations, and its union symbols are theirs (the `ModuloTheory` instance below).  It
reads nothing else of the registry: not its attacker's rules.  It is a registry like any other: its
traces are taken by the same semantics, so an application concludes the normal form of the
application.  That it has the same lemmas as the registry with destructor constructions for every
closed formula without `KU` actions whose time quantifiers are guarded is `Bridge.lean`.

**The knowledge fact** is `GFact.K`, which no rule of the lower layers produces.  Every rule and
every proof about this attacker reads it through the section below (`know`, `knowFact`, and the
maps to and from the split attacker's facts, `toSplit` and `ofSplit`).
-/

@[expose] public section

namespace Tamalean.Core

/-- **A fact of the attacker's knowledge**: `KU` or `KD`, and the textbook attacker's `K`. -/
def GFact.isKnowledge {Sig : GProtocolSignature} : GFact Sig → Bool
  | .KD _ | .KU _ | .K _ => true
  | _ => false

namespace TextbookAttacker

variable (Sig : GProtocolSignature)

/-! ## The knowledge fact -/

/-- **The textbook attacker's knowledge fact, as a pattern**: `MD`'s `K(p)`. -/
def know (p : Sig.GTermPattern) : GFactPattern Sig := .K p

/-- **The textbook attacker's knowledge fact**: `MD`'s `K(t)`. -/
def knowFact (t : Sig.GTerm) : GFact Sig := .K t

/-- **The split attacker's fact for a fact of the textbook attacker**: `KU(t)` for `K(t)`, every
other fact itself. -/
def toSplit : GFact Sig → GFact Sig
  | .K t => .KU t
  | f => f

/-- **The textbook attacker's fact for a fact of the split attacker**: `K(t)` for both `KU(t)` and
`KD(t)`, every other fact itself. -/
def ofSplit : GFact Sig → GFact Sig
  | .KD t => knowFact Sig t
  | .KU t => knowFact Sig t
  | f => f

variable {Sig}

@[simp] theorem evalT_know (T : GTheory Sig) (ρ : Sig.TermValuation) (p : Sig.GTermPattern) :
    (know Sig p).evalT T ρ = knowFact Sig (T.normTerm (p.eval ρ)) := by
  simp [know, knowFact, GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms]

@[simp] theorem knowFact_isPersistent (t : Sig.GTerm) : (knowFact Sig t).isPersistent = true :=
  rfl

@[simp] theorem toSplit_knowFact (t : Sig.GTerm) : toSplit Sig (knowFact Sig t) = .KU t := rfl

@[simp] theorem ofSplit_K (t : Sig.GTerm) : ofSplit Sig (.K t) = knowFact Sig t := rfl

@[simp] theorem ofSplit_KU (t : Sig.GTerm) : ofSplit Sig (.KU t) = knowFact Sig t := rfl

@[simp] theorem ofSplit_KD (t : Sig.GTerm) : ofSplit Sig (.KD t) = knowFact Sig t := rfl

@[simp] theorem ofSplit_In (t : Sig.GTerm) : ofSplit Sig (.In t) = .In t := rfl

@[simp] theorem ofSplit_Out (t : Sig.GTerm) : ofSplit Sig (.Out t) = .Out t := rfl

@[simp] theorem ofSplit_Fr (t : Sig.GTerm) : ofSplit Sig (.Fr t) = .Fr t := rfl

@[simp] theorem toSplit_In (t : Sig.GTerm) : toSplit Sig (.In t) = .In t := rfl

@[simp] theorem toSplit_Out (t : Sig.GTerm) : toSplit Sig (.Out t) = .Out t := rfl

@[simp] theorem toSplit_Fr (t : Sig.GTerm) : toSplit Sig (.Fr t) = .Fr t := rfl

/-- The maps keep whether a fact is persistent. -/
@[simp] theorem toSplit_isPersistent (f : GFact Sig) :
    (toSplit Sig f).isPersistent = f.isPersistent := by
  cases f <;> rfl

@[simp] theorem ofSplit_isPersistent (f : GFact Sig) :
    (ofSplit Sig f).isPersistent = f.isPersistent := by
  cases f <;> rfl

/-- The maps fix every fact that is not knowledge: the protocol's facts, `In`, `Out` and `Fr`. -/
theorem toSplit_of_notKnowledge {f : GFact Sig} (h : f.isKnowledge = false) :
    toSplit Sig f = f := by
  cases f <;> simp_all [GFact.isKnowledge, toSplit]

theorem ofSplit_of_notKnowledge {f : GFact Sig} (h : f.isKnowledge = false) :
    ofSplit Sig f = f := by
  cases f <;> simp_all [GFact.isKnowledge, ofSplit]

/-- A linear fact is not knowledge. -/
theorem isKnowledge_of_linear {f : GFact Sig} (h : f.isPersistent = false) :
    f.isKnowledge = false := by
  cases f <;> simp_all [GFact.isKnowledge]

/-! ## The rules -/

variable (Sig)

open AttackerRules in
/-- `[Out(x)] --> [K(x)]`: the attacker receives every sent message. -/
def recv : GLawfulProtocolRule Sig where
  rule :=
    { name := "recv"
      params := [x_id]
      premises := [.Out x]
      actions := []
      conclusions := [know Sig x] }
  role := .attacker

open AttackerRules in
/-- `[K(x)] --[K(x)]-> [In(x)]`: the attacker sends every message he knows, and the action `K`
records it, as in `MD`.  Tamarin's implementation logs the same action in its `isend`,
`[!KU(x)] --[K(x)]-> [In(x)]`. -/
def send : GLawfulProtocolRule Sig where
  rule :=
    { name := "isend"
      params := [x_id]
      premises := [know Sig x]
      actions := [.K x]
      conclusions := [.In x] }
  role := .attacker

open AttackerRules in
/-- `[] --> [K($x)]`: the attacker knows every public name. -/
def pub : GLawfulProtocolRule Sig where
  rule :=
    { name := "pub"
      params := [x_id]
      premises := []
      actions := []
      conclusions := [know Sig x]
      sideConditions := [.isConst x] }
  role := .attacker

open AttackerRules in
/-- `[Fr(~x)] --> [K(~x)]`: the attacker knows every fresh name he draws. -/
def fresh : GLawfulProtocolRule Sig where
  rule :=
    { name := "fresh"
      params := [x_id]
      premises := [.Fr x]
      actions := []
      conclusions := [know Sig x] }
  role := .attacker

/-- The argument patterns of an application of `f`: the variables `?0, …, ?(n-1)`. -/
def argPatterns (f : Sig.FunSym) : List Sig.GTermPattern :=
  (List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩

/-- **The rule that applies the function symbol `f`**:
`[K(x₁), …, K(xₙ)] --> [K(f(x₁, …, xₙ))]`.  Silent, as in `MD`. -/
def applyRule (f : Sig.FunSym) : GProtocolRule Sig :=
  { name := s!"apply_{Sig.funName f}"
    params := (List.range (Sig.funArity f)).map (⟨·⟩)
    premises := (argPatterns Sig f).map (know Sig)
    actions := []
    conclusions := [know Sig (.func f (argPatterns Sig f))]
    sideConditions := [] }

theorem applyRule_valid (f : Sig.FunSym) : (applyRule Sig f).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [applyRule, argPatterns, know, GProtocolRule.metas, GFactPattern.metas_K,
      GTermPattern.metas_metaVar, GTermPattern.metas_func, List.flatMap_nil,
      List.append_nil, List.flatMap_cons, List.flatMap_map, List.map_map,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Function.comp_apply] at hid ⊢
    grind
  · simp [applyRule, argPatterns, know, GProtocolRule.wellFormed, List.all_map,
      Function.comp_def]

/-- The rule that applies `f`, as a rule of the attacker. -/
def apply (f : Sig.FunSym) : GLawfulProtocolRule Sig :=
  { rule := applyRule Sig f, role := .attacker, valid := applyRule_valid Sig f }

open AttackerRules in
/-- **The rule that takes a union apart**, at the union `S.mun` of the multiset theory:
`[K(x ++ y)] --> [K(x)]`, the counterpart over `K` of the split attacker's `d_union`,
`[!KD(x ++ y)] --> [!KD(x)]`.  Silent. -/
def takeApart (S : Theories.Multiset.Symbols Sig.toGTermSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := s!"take_apart_{Sig.funName S.mun}"
      params := [x_id, y_id]
      premises := [know Sig (.func S.mun [x, y])]
      actions := []
      conclusions := [know Sig x] }
  role := .attacker
  valid := by
    simp [GProtocolRule.valid, GProtocolRule.wellScoped, GProtocolRule.metas,
      GProtocolRule.wellFormed, know, S.arity]

/-- **The textbook attacker's rules**, for the union symbols `unions` of the model's equations:
`fr`, `recv`, `send`, `pub`, `fresh`, the rule that applies each function symbol, and the rule
that takes each union apart. -/
def rules (unions : List (Theories.Multiset.Symbols Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  [AttackerRules.fr Sig, recv Sig, send Sig, pub Sig, fresh Sig] ++
    Sig.funSymbols.map (apply Sig) ++ unions.map (takeApart Sig)

variable {unions : List (Theories.Multiset.Symbols Sig.toGTermSignature)}

theorem apply_mem_rules (f : Sig.FunSym) : apply Sig f ∈ rules Sig unions :=
  List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨f, Sig.funSymbols_complete f, rfl⟩))

theorem takeApart_mem_rules {S : Theories.Multiset.Symbols Sig.toGTermSignature} (hS : S ∈ unions) :
    takeApart Sig S ∈ rules Sig unions :=
  List.mem_append_right _ (List.mem_map.mpr ⟨S, hS, rfl⟩)

/-- A rule of the textbook attacker takes no union apart (it is one of `rules Sig []`), or takes
one of the unions apart. -/
theorem mem_rules {lr : GLawfulProtocolRule Sig} :
    lr ∈ rules Sig unions ↔ lr ∈ rules Sig [] ∨ ∃ S ∈ unions, lr = takeApart Sig S := by
  simp only [rules, List.mem_append, List.map_nil, List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro (h | ⟨S, hS, rfl⟩)
    · exact .inl h
    · exact .inr ⟨S, hS, rfl⟩
  · rintro (h | ⟨S, hS, rfl⟩)
    · exact .inl h
    · exact .inr ⟨S, hS, rfl⟩

/-- The rules of the textbook attacker that take no union apart. -/
theorem mem_rules_nil {lr : GLawfulProtocolRule Sig} :
    lr ∈ rules Sig [] ↔ lr = AttackerRules.fr Sig ∨ lr = recv Sig ∨ lr = send Sig ∨
      lr = pub Sig ∨ lr = fresh Sig ∨ ∃ f, lr = apply Sig f := by
  simp only [rules, List.map_nil, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro (h | ⟨f, -, rfl⟩)
    · rcases h with h | h | h | h | h <;> simp [h]
    · exact .inr (.inr (.inr (.inr (.inr ⟨f, rfl⟩))))
  · rintro (h | h | h | h | h | ⟨f, rfl⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact .inr ⟨f, Sig.funSymbols_complete f, rfl⟩

variable {Sig}

/-- **The union symbol of a rule**: `u` for the split attacker's union deconstruction at `u`
(`AttackerRules.kdUnionRule`), none for every other rule. -/
def unionOf? (lr : GLawfulProtocolRule Sig) : Option Sig.FunSym :=
  match lr.rule.premises with
  | [.KD (.func u _)] => if lr.rule = AttackerRules.kdUnionRule Sig u then some u else none
  | _ => none

theorem unionOf?_spec {lr : GLawfulProtocolRule Sig} {u : Sig.FunSym} (h : unionOf? lr = some u) :
    lr.rule = AttackerRules.kdUnionRule Sig u := by
  unfold unionOf? at h
  split at h
  · split at h
    · rename_i hr
      cases h
      exact hr
    · cases h
  · cases h

theorem unionOf?_of_rule {lr : GLawfulProtocolRule Sig} {u : Sig.FunSym}
    (h : lr.rule = AttackerRules.kdUnionRule Sig u) : unionOf? lr = some u := by
  unfold unionOf?
  rw [h]
  simp [AttackerRules.kdUnionRule]

end TextbookAttacker

/-! ## The textbook registry -/

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

/-- **The protocol rules of a registry**: its rules of role `protocol`. -/
def protocolRules (registry : GRuleRegistry Sig) : List (GLawfulProtocolRule Sig) :=
  registry.rules.filter fun lr => decide (lr.role = .protocol)

theorem mem_protocolRules {registry : GRuleRegistry Sig} {lr : GLawfulProtocolRule Sig} :
    lr ∈ registry.protocolRules ↔ lr ∈ registry.rules ∧ lr.role = .protocol := by
  simp [protocolRules]

/-- **The textbook registry**: the textbook attacker's rules (`TextbookAttacker.rules`) for the
union symbols of the registry's equations (`ModuloTheory.unions`), then the registry's protocol
rules.  Its attacker applies every function symbol, so its flag `constructorOnly` is `false`.  Its
normalizer is the registry's (the instance after this namespace). -/
def textbook (registry : GRuleRegistry Sig) [ModuloTheory registry] : GRuleRegistry Sig where
  rules := TextbookAttacker.rules Sig (ModuloTheory.unions registry) ++ registry.protocolRules
  constructorOnly := false
  constructorOnly_sound := fun h => absurd h Bool.false_ne_true

variable (registry : GRuleRegistry Sig) [ModuloTheory registry]

@[simp] theorem textbook_rules :
    registry.textbook.rules =
      TextbookAttacker.rules Sig (ModuloTheory.unions registry) ++ registry.protocolRules := rfl

/-- A rule of the textbook registry is a rule of the textbook attacker that takes no union apart,
the rule that takes a union of the equations apart, or a protocol rule of the registry. -/
theorem mem_textbook {lr : GLawfulProtocolRule Sig} :
    lr ∈ registry.textbook.rules ↔
      lr ∈ TextbookAttacker.rules Sig [] ∨
        (∃ S ∈ ModuloTheory.unions registry, lr = TextbookAttacker.takeApart Sig S) ∨
        (lr ∈ registry.rules ∧ lr.role = .protocol) := by
  rw [textbook_rules, List.mem_append,
    TextbookAttacker.mem_rules Sig (unions := ModuloTheory.unions registry), mem_protocolRules,
    or_assoc]

theorem apply_mem_textbook (f : Sig.FunSym) :
    TextbookAttacker.apply Sig f ∈ registry.textbook.rules :=
  List.mem_append_left _ (TextbookAttacker.apply_mem_rules Sig f)

theorem takeApart_mem_textbook {S : Tamalean.Theories.Multiset.Symbols Sig.toGTermSignature}
    (hS : S ∈ ModuloTheory.unions registry) :
    TextbookAttacker.takeApart Sig S ∈ registry.textbook.rules :=
  List.mem_append_left _ (TextbookAttacker.takeApart_mem_rules Sig hS)

theorem attacker_mem_textbook {lr : GLawfulProtocolRule Sig}
    (h : lr = AttackerRules.fr Sig ∨ lr = TextbookAttacker.recv Sig ∨
      lr = TextbookAttacker.send Sig ∨ lr = TextbookAttacker.pub Sig ∨
      lr = TextbookAttacker.fresh Sig) : lr ∈ registry.textbook.rules := by
  refine List.mem_append_left _
    ((TextbookAttacker.mem_rules Sig).mpr (.inl ((TextbookAttacker.mem_rules_nil Sig).mpr ?_)))
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

theorem protocol_mem_textbook {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules)
    (hr : lr.role = .protocol) : lr ∈ registry.textbook.rules :=
  List.mem_append_right _ (mem_protocolRules.mpr ⟨h, hr⟩)

end GRuleRegistry

/-! ## The equations the textbook registry's statements are about -/

variable {Sig : GProtocolSignature}

/-- **The textbook registry's equations are the registry's**, with the same union symbols. -/
instance (registry : GRuleRegistry Sig) [M : ModuloTheory registry] :
    ModuloTheory registry.textbook where
  equations := M.equations
  unions := M.unions

/-- **The textbook registry's normalizer is the registry's.** -/
instance GRuleRegistry.textbookCarrier (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] : RegistryCarrier registry.textbook :=
  ⟨registry.theory⟩

@[simp] theorem GRuleRegistry.textbook_theory (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [ModuloTheory registry] :
    registry.textbook.theory = registry.theory := rfl

/-- **The textbook registry's normalizer decides its equations**, as the registry's does. -/
instance (registry : GRuleRegistry Sig) [RegistryCarrier registry] [ModuloTheory registry]
    [F : LawfulCarrier registry] : LawfulCarrier registry.textbook where
  normalizing := F.normalizing
  fresh_fixed := F.fresh_fixed
  const_fixed := F.const_fixed

@[simp] theorem ModuloTheory.equations_textbook (registry : GRuleRegistry Sig)
    [ModuloTheory registry] :
    ModuloTheory.equations registry.textbook = ModuloTheory.equations registry := rfl

/-- **The union symbols of a registry's equations**, as symbols: the union `mun` of each record
(`ModuloTheory.unions`). -/
def ModuloTheory.unionSymbols (registry : GRuleRegistry Sig) [ModuloTheory registry] :
    List Sig.FunSym :=
  (ModuloTheory.unions registry).map (·.mun)

theorem ModuloTheory.mem_unionSymbols {registry : GRuleRegistry Sig} [ModuloTheory registry]
    {u : Sig.FunSym} :
    u ∈ ModuloTheory.unionSymbols registry ↔ ∃ S ∈ ModuloTheory.unions registry, S.mun = u :=
  List.mem_map

/-- A union symbol of the equations is binary. -/
theorem ModuloTheory.arity_of_mem_unionSymbols {registry : GRuleRegistry Sig}
    [ModuloTheory registry] {u : Sig.FunSym} (hu : u ∈ ModuloTheory.unionSymbols registry) :
    Sig.funArity u = 2 := by
  obtain ⟨S, -, rfl⟩ := ModuloTheory.mem_unionSymbols.mp hu
  exact S.arity

end Tamalean.Core
