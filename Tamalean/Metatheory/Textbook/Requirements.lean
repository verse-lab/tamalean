module

public import Tamalean.Metatheory.Textbook.Registry
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
public import Tamalean.Metatheory.Theory.UnionNormalForm

/-!
# What the bridge to the textbook attacker needs of a model

The bridge between the textbook attacker (`Registry.lean`) and the split attacker with destructor
constructions (`GRuleRegistry.withDestructorConstructions`) replaces, in one direction, every step
of the split attacker by steps of the textbook attacker.  Receiving, sending, public and own fresh
names, and the construction rules (the split attacker's applications of a symbol) have a counterpart
rule.  Every other rule of the split attacker must be *derivable*: it reads and concludes only
knowledge (`KU`, `KD`), logs only `KU`, has no side condition, and each term it concludes is built
from the terms it reads by applications, or is the right-hand side of an equation of the model whose
left-hand side is so built (`TextbookAttacker.derivable`).  The model's deconstruction rules are: an
equation's rule `[KD(c), KU(k⃗)] --> [KD(y)]` concludes the right-hand side `y` of `d(…) = y`, whose
left-hand side the attacker builds from `c` and `k⃗`; a theory deconstruction `[KD(xᵢ), KU(xⱼ)] -->
[KD(f(x⃗))]` (`d_exp`, `d_xor`) concludes an application of its premises; `coerce`
concludes what it reads.  The union deconstruction `[KD(x ++ y)] --> [KD(x)]` (`d_mun`)
is not derivable, since no application yields a part of a union: its counterpart is the theory's
rule that takes the union apart (`ModuloTheory.unionSymbols`).

The check (`TextbookAttacker.okB`) is decided once per model by the kernel, over the model's rules
and its equations; with a faithful normalizer (`ModuloTheory`) it gives the simulation its blocks
(`TextbookAttacker.derivable_reaches`): from a state where the attacker knows the terms a rule
reads, silent steps of the textbook attacker that apply function symbols lead to one where he knows
what it concludes.  The other direction needs the split attacker's rules for receiving, sending,
public and own fresh names, `coerce`, and a construction rule for every symbol that is not a
destructor (the registry with destructor constructions adds the destructors'); over a union it needs
the union laws too (`TextbookAttacker.UnionLaws`, below).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace TextbookAttacker

/-! ## Patterns the attacker builds -/

open Tamalean.Spec.TextbookAttacker

mutual

/-- **`p` is built from the patterns `prems` by applications**: it is one of them, or an
application of a symbol, at its arity, to patterns built from them. -/
def builtFrom (prems : List Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .func f args => prems.contains (.func f args) ||
      (args.length == Sig.funArity f && builtFromList prems args)
  | .metaVar m => prems.contains (.metaVar m)
  | .fresh n => prems.contains (.fresh n)
  | .const c => prems.contains (.const c)

/-- `builtFrom` of every pattern of a list. -/
def builtFromList (prems : List Sig.GTermPattern) : List Sig.GTermPattern → Bool
  | [] => true
  | a :: as => builtFrom prems a && builtFromList prems as

end

theorem builtFromList_eq (prems : List Sig.GTermPattern) :
    ∀ as : List Sig.GTermPattern, builtFromList prems as = as.all (builtFrom prems)
  | [] => rfl
  | a :: as => by simp [builtFromList, builtFromList_eq prems as]

theorem builtFrom_func (prems : List Sig.GTermPattern) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) :
    builtFrom prems (.func f args) = (prems.contains (.func f args) ||
      (args.length == Sig.funArity f && args.all (builtFrom prems))) := by
  rw [builtFrom, builtFromList_eq]

/-- **`c` is derivable from the patterns `prems`** modulo the equations `E`: built from them, or
the right-hand side of an equation whose left-hand side is built from them. -/
def derivable (E : Equations Sig.toGTermSignature) (prems : List Sig.GTermPattern)
    (c : Sig.GTermPattern) : Bool :=
  builtFrom prems c || E.any fun e => e.2 == c && builtFrom prems e.1

/-! ## The check -/

/-- The term of a knowledge pattern, `KU(p)`, `KD(p)` or `K(p)`. -/
def knowledgeTerm : GFactPattern Sig → Option Sig.GTermPattern
  | .KU p | .KD p | .K p => some p
  | _ => none

/-- The action is `KU`. -/
def logsKU : GActionPattern Sig → Bool
  | .KU _ => true
  | _ => false

/-- **A rule of the split attacker that the textbook attacker derives**: it has no side condition,
logs only `KU`, reads only knowledge, and every term it concludes, all knowledge, is derivable from
the terms it reads (`derivable`).  `coerce`, the construction rules, the
deconstruction rules of the model's equations and the theory deconstructions are. -/
def derivedB (E : Equations Sig.toGTermSignature) (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.sideConditions.isEmpty && lr.rule.actions.all logsKU &&
    lr.rule.premises.all (fun F => (knowledgeTerm F).isSome) &&
    lr.rule.conclusions.all fun C => match knowledgeTerm C with
      | some c => derivable E (lr.rule.premises.filterMap knowledgeTerm) c
      | none => false

/-- **The union deconstruction at one of the union symbols `us`**: the textbook registry takes the
union apart. -/
def unionRuleB (us : List Sig.FunSym) (lr : GLawfulProtocolRule Sig) : Bool :=
  match unionOf? lr with
  | some u => us.contains u
  | none => false

theorem unionRuleB_spec {us : List Sig.FunSym} {lr : GLawfulProtocolRule Sig}
    (h : unionRuleB us lr = true) : ∃ u ∈ us, lr.rule = AttackerRules.kdUnionRule Sig u := by
  unfold unionRuleB at h
  split at h
  · rename_i u hu
    exact ⟨u, List.contains_iff_mem.mp h, unionOf?_spec hu⟩
  · cases h

/-- **A rule of the registry has a counterpart in the textbook attacker**: a protocol rule (the
textbook registry has it), `fr`, `isend`, `irecv`, `pub` or `gen_fresh` (it has a rule for each), a
derived rule (`derivedB`), or the union deconstruction at one of the union symbols `us`
(`unionRuleB`). -/
def ruleOkB (E : Equations Sig.toGTermSignature) (us : List Sig.FunSym)
    (lr : GLawfulProtocolRule Sig) : Bool :=
  decide (lr.role = .protocol) || decide (lr = TextbookAttacker.fr Sig) ||
    decide (lr = AttackerRules.isend Sig) || decide (lr = AttackerRules.irecv Sig) ||
    decide (lr = AttackerRules.pub Sig) || decide (lr = AttackerRules.genFresh Sig) ||
    derivedB E lr || unionRuleB us lr

/-- **What the bridge to the textbook attacker needs of a registry**, for its equations `E`: the
split attacker's rules for receiving, sending, public and own fresh names, `fr` and `coerce`; the
construction rule of every symbol that is not a destructor; and a counterpart of every rule
(`ruleOkB`), so a union deconstruction only at a union symbol (`ModuloTheory.unionSymbols`). -/
def okB (registry : GRuleRegistry Sig) [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
    (E : Equations Sig.toGTermSignature) : Bool :=
  decide (TextbookAttacker.fr Sig ∈ registry.rules) &&
    decide (AttackerRules.isend Sig ∈ registry.rules) &&
    decide (AttackerRules.irecv Sig ∈ registry.rules) &&
    decide (AttackerRules.coerce Sig ∈ registry.rules) &&
    decide (AttackerRules.pub Sig ∈ registry.rules) &&
    decide (AttackerRules.genFresh Sig ∈ registry.rules) &&
    Sig.funSymbols.all (fun f => Sig.isDestructor f ||
      decide (AttackerRules.kuApplyLawful Sig f ∈ registry.rules)) &&
    registry.rules.all (ruleOkB E (ModuloTheory.unionSymbols registry))

/-- The parts of the check. -/
structure Ok (registry : GRuleRegistry Sig) [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
    (E : Equations Sig.toGTermSignature) : Prop where
  fr : TextbookAttacker.fr Sig ∈ registry.rules
  isend : AttackerRules.isend Sig ∈ registry.rules
  irecv : AttackerRules.irecv Sig ∈ registry.rules
  coerce : AttackerRules.coerce Sig ∈ registry.rules
  pub : AttackerRules.pub Sig ∈ registry.rules
  genFresh : AttackerRules.genFresh Sig ∈ registry.rules
  construction : ∀ f, Sig.isDestructor f = false → AttackerRules.kuApplyLawful Sig f ∈ registry.rules
  rule : ∀ lr ∈ registry.rules, ruleOkB E (ModuloTheory.unionSymbols registry) lr = true

theorem ok_of_okB {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
    {E : Equations Sig.toGTermSignature} (h : okB registry E = true) : Ok registry E := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun f hf => ?_, h8⟩
  rcases h7 f (Sig.funSymbols_complete f) with h | h
  · rw [hf] at h; cases h
  · exact h

/-- What `ruleOkB` says of a rule. -/
theorem ruleOkB_cases {E : Equations Sig.toGTermSignature} {us : List Sig.FunSym}
    {lr : GLawfulProtocolRule Sig} (h : ruleOkB E us lr = true) :
    lr.role = .protocol ∨ lr = TextbookAttacker.fr Sig ∨ lr = AttackerRules.isend Sig ∨
      lr = AttackerRules.irecv Sig ∨ lr = AttackerRules.pub Sig ∨
      lr = AttackerRules.genFresh Sig ∨ derivedB E lr = true ∨ unionRuleB us lr = true := by
  simpa only [ruleOkB, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h

/-- What `derivedB` says of a rule. -/
structure Derived (E : Equations Sig.toGTermSignature) (lr : GLawfulProtocolRule Sig) : Prop where
  sides : lr.rule.sideConditions = []
  actions : ∀ A ∈ lr.rule.actions, logsKU A = true
  premises : ∀ F ∈ lr.rule.premises, ∃ p, knowledgeTerm F = some p
  conclusions : ∀ C ∈ lr.rule.conclusions, ∃ c, knowledgeTerm C = some c ∧
    derivable E (lr.rule.premises.filterMap knowledgeTerm) c = true

theorem derived_of_derivedB {E : Equations Sig.toGTermSignature} {lr : GLawfulProtocolRule Sig}
    (h : derivedB E lr = true) : Derived E lr := by
  simp only [derivedB, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hs, ha⟩, hp⟩, hc⟩ := h
  refine ⟨hs, ha, fun F hF => Option.isSome_iff_exists.mp (hp F hF), fun C hC => ?_⟩
  have := hc C hC
  revert this
  cases knowledgeTerm C with
  | none => simp
  | some c => exact fun h => ⟨c, rfl, h⟩

theorem knowledgeTerm_eq_some {F : GFactPattern Sig} {p : Sig.GTermPattern}
    (h : knowledgeTerm F = some p) : F = .KU p ∨ F = .KD p ∨ F = .K p := by
  cases F <;> simp_all [knowledgeTerm]

/-! ## Unions

The simulation of the textbook attacker by the split attacker with destructor constructions over a
union (`Unions.lean`) keeps, for every term the textbook attacker knows, where the split attacker
with destructor constructions has it from: its `KD`, or its parts.  So an application of a
destructor that reduces by an equation has to yield a term whose origin the split attacker with
destructor constructions has: a public name or a nullary application, or a direct argument of an
argument-wise symbol in the one argument of the equation that contains it, whose deconstruction rule
(`AttackerRules.kdApplyRule`) the registry has (`shallowB`).  Pairs and symmetric and asymmetric
encryption are so; an equation whose right-hand side sits deeper is outside. -/

/-- **An equation whose result the split attacker with destructor constructions has from its
parts**: its right-hand side is a public name, a nullary application, or a direct argument of an
argument-wise symbol in exactly one argument of the left-hand side, whose deconstruction rule the
registry has. -/
def shallowB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (r : GRewriteRule Sig.toGTermSignature) : Bool :=
  (match r.rhs with
    | .const _ => true
    | .func _ [] => true
    | _ => false) ||
  (match r.args.filter (r.rhs.occursIn ·) with
    | [.func g ps] => registry.theory.argwise g && ps.contains r.rhs &&
        registry.rules.any fun lr => decide (lr.rule = AttackerRules.kdApplyRule Sig r)
    | _ => false)

theorem shallow_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {r : GRewriteRule Sig.toGTermSignature}
    (h : shallowB registry r = true) :
    (∃ c, r.rhs = .const c) ∨ (∃ c, r.rhs = .func c []) ∨
      ∃ g ps, r.args.filter (r.rhs.occursIn ·) = [.func g ps] ∧ registry.theory.argwise g = true ∧
        r.rhs ∈ ps ∧ ∃ lr ∈ registry.rules, lr.rule = AttackerRules.kdApplyRule Sig r := by
  unfold shallowB at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · revert h
    cases hr : r.rhs with
    | const c => exact fun _ => .inl ⟨c, rfl⟩
    | func c ps =>
        cases ps with
        | nil => exact fun _ => .inr (.inl ⟨c, rfl⟩)
        | cons _ _ => simp
    | metaVar _ => simp
    | fresh _ => simp
  · right; right
    split at h
    · rename_i g ps hf
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hg, hps⟩, lr, hlr, hlrr⟩ := h
      exact ⟨g, ps, hf, hg, by simpa using hps, lr, hlr, hlrr⟩
    · cases h

/-- **What the simulation over unions needs of a registry, decided**: each theory's attacker rule
takes a union apart (`SplitAttacker.takeApartSymbol?`), each union symbol
(`ModuloTheory.unionSymbols`) is a constructor at which normalization is not argument-wise and at
which the registry's attacker has the union deconstruction (`AttackerRules.kdUnionRule`), and
every equation of `D` is shallow (`shallowB`).  With the check (`okB`), the registry's attacker has
the union deconstruction exactly at the union symbols. -/
def unionOkB (registry : GRuleRegistry Sig) [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
    (D : DestructorRules Sig.toGTermSignature) : Bool :=
  (ModuloTheory.attackerRules registry).all (SplitAttacker.takeApartSymbol? · |>.isSome) &&
  (ModuloTheory.unionSymbols registry).all (fun u => !Sig.isDestructor u &&
    !registry.theory.argwise u &&
    registry.rules.any fun lr => decide (lr.rule = AttackerRules.kdUnionRule Sig u)) &&
    D.rules.all (shallowB registry)

/-- **What the simulation of the textbook attacker over unions needs of a registry**, for its
destructor equations `D`: the decided part (`unionOkB`); the normalizer read through `D` at
destructors (`GTheory.DestructorNormal`); each union symbol of the equations a union of the
carrier (`GTheory.UnionCarrier`) that no other constructor makes (`GTheory.UnionRoots`); and a
theory that does not cancel (`GTheory.NoCancel`).  The models over multiset union meet it. -/
structure UnionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    (D : DestructorRules Sig.toGTermSignature) : Prop where
  ok : unionOkB registry D = true
  normal : registry.theory.DestructorNormal D
  carrier : ∀ u ∈ ModuloTheory.unionSymbols registry, registry.theory.UnionCarrier u
  roots : ∀ u ∈ ModuloTheory.unionSymbols registry, registry.theory.UnionRoots u
  noCancel : registry.theory.NoCancel

namespace UnionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
  {D : DestructorRules Sig.toGTermSignature} (hU : UnionRequirements registry D)
include hU

/-- Each theory's attacker rule takes a union apart. -/
theorem takesApart {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ ModuloTheory.attackerRules registry) :
    ∃ u, SplitAttacker.takeApartSymbol? lr = some u := by
  have h := hU.ok
  simp only [unionOkB, Bool.and_eq_true, List.all_eq_true] at h
  exact Option.isSome_iff_exists.mp (h.1.1 lr hlr)

theorem union_parts {u : Sig.FunSym} (hu : u ∈ ModuloTheory.unionSymbols registry) :
    Sig.isDestructor u = false ∧ registry.theory.argwise u = false ∧ Sig.funArity u = 2 ∧
      ∃ lr ∈ registry.rules, lr.rule = AttackerRules.kdUnionRule Sig u := by
  have h := hU.ok
  simp only [unionOkB, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 u hu
  simp only [Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, ModuloTheory.arity_of_mem_unionSymbols hu, this.2⟩

theorem shallow {r : GRewriteRule Sig.toGTermSignature} (hr : r ∈ D.rules) :
    (∃ c, r.rhs = .const c) ∨ (∃ c, r.rhs = .func c []) ∨
      ∃ g ps, r.args.filter (r.rhs.occursIn ·) = [.func g ps] ∧ registry.theory.argwise g = true ∧
        r.rhs ∈ ps ∧ ∃ lr ∈ registry.rules, lr.rule = AttackerRules.kdApplyRule Sig r := by
  have h := hU.ok
  simp only [unionOkB, Bool.and_eq_true, List.all_eq_true] at h
  exact shallow_cases (h.2 r hr)

end UnionRequirements

/-- **The union laws of a registry**: its theories bring no attacker rule, or it meets the
requirements of the simulation over unions (`UnionRequirements`) for some destructor
equations. -/
def UnionLaws (registry : GRuleRegistry Sig) [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry] : Prop :=
  ModuloTheory.attackerRules registry = [] ∨ ∃ D, UnionRequirements registry D

/-- Under the union laws each theory's attacker rule takes a union apart. -/
theorem UnionLaws.takesApart {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry] (hu : UnionLaws registry)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ ModuloTheory.attackerRules registry) :
    ∃ u, SplitAttacker.takeApartSymbol? lr = some u := by
  rcases hu with h | ⟨_, hU⟩
  · rw [h] at hlr
    cases hlr
  · exact hU.takesApart hlr

/-! ## Silent blocks of applications -/

section Blocks

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]

/-- **A silent block of the textbook attacker from `s` to `s'`**: steps of the textbook registry,
all silent, that keep the linear facts and every persistent fact. -/
def Reaches (registry : GRuleRegistry Sig) [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry] (s : GState Sig)
    (blk : GDetailedTrace Sig) (s' : GState Sig) : Prop :=
  GSteps registry.textbook s blk s' ∧ s'.linear = s.linear ∧ s.persistent ⊆ s'.persistent ∧
    ∀ st ∈ blk, st.label = 0

theorem Reaches.refl (s : GState Sig) : Reaches registry s [] s :=
  ⟨.refl s, rfl, fun _ h => h, by simp⟩

theorem Reaches.trans {s₁ s₂ s₃ : GState Sig} {b₁ b₂ : GDetailedTrace Sig}
    (h₁ : Reaches registry s₁ b₁ s₂) (h₂ : Reaches registry s₂ b₂ s₃) :
    Reaches registry s₁ (b₁ ++ b₂) s₃ :=
  ⟨h₁.1.append h₂.1, h₂.2.1.trans h₁.2.1, fun _ h => h₂.2.2.1 (h₁.2.2.1 h), by
    intro st hst
    rcases List.mem_append.mp hst with h | h
    · exact h₁.2.2.2 st h
    · exact h₂.2.2.2 st h⟩

/-- The pattern `q` at `ρ` is known in `s`. -/
def Knows (T : GTheory Sig) (ρ : Sig.TermValuation) (s : GState Sig) (q : Sig.GTermPattern) :
    Prop :=
  knowFact Sig (T.normTerm (q.eval ρ)) ∈ s.persistent

theorem Knows.mono {T : GTheory Sig} {ρ : Sig.TermValuation} {s s' : GState Sig}
    {q : Sig.GTermPattern} (h : Knows T ρ s q) (hs : s.persistent ⊆ s'.persistent) :
    Knows T ρ s' q :=
  hs h

/-- The valuation that sends `?i` to the `i`-th term of `as`. -/
def listValuation (as : List Sig.GTerm) : Sig.TermValuation :=
  fun m => as[m.val]?.getD (.const "")

theorem map_listValuation (as : List Sig.GTerm) :
    (List.range as.length).map (fun i => listValuation as ⟨i⟩) = as := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [listValuation, List.getElem?_eq_getElem h₂]

/-- **The rule that applies `f` fires on known normal arguments**: one silent step gives the
attacker the normal form of the application. -/
theorem apply_reaches {s : GState Sig} {f : Sig.FunSym} {as : List Sig.GTerm}
    (hlen : as.length = Sig.funArity f) (hn : ∀ a ∈ as, registry.theory.normTerm a = a)
    (hk : ∀ a ∈ as, knowFact Sig a ∈ s.persistent) :
    ∃ s', Reaches registry s [⟨apply Sig f, listValuation as, registry.theory⟩] s' ∧
      knowFact Sig (registry.theory.normTerm (.func f as)) ∈ s'.persistent := by
  set T := registry.theory
  set st : GStep Sig := ⟨apply Sig f, listValuation as, T⟩
  have hargs : (argPatterns Sig f).map (fun p => p.eval (listValuation as)) = as := by
    rw [argPatterns, List.map_map, ← hlen]
    exact map_listValuation as
  have hprem : ∀ F ∈ st.premise, F.isPersistent = true ∧ F ∈ s.persistent := by
    intro F hF
    obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hF
    simp only [st, apply, applyRule, List.mem_map] at hP
    obtain ⟨p, hp, rfl⟩ := hP
    rw [evalT_know]
    refine ⟨knowFact_isPersistent _, ?_⟩
    have hpa : p.eval (listValuation as) ∈ as := by
      have := List.mem_map_of_mem (f := fun p => p.eval (listValuation as)) hp
      rwa [hargs] at this
    rw [hn _ hpa]
    exact hk _ hpa
  have hconc : st.conclusion = {knowFact Sig (T.normTerm (.func f as))} := by
    simp only [st, GStep.conclusion, apply, applyRule, List.map_cons, List.map_nil,
      evalT_know, GTermPattern.eval_func, hargs]
    rfl
  have ht := DestructorConstructions.fire_persistent (registry := registry.textbook) (t := s)
    (st := st) (registry.apply_mem_textbook f) rfl
    (by intro c hc; simp [st, apply, applyRule] at hc)
    (DestructorConstructions.filterLinear_eq_zero fun F hF => (hprem F hF).1)
    (fun F hF => (hprem F (DestructorConstructions.mem_filterPersistent.mp hF).1).2)
    (by rw [hconc]; exact DestructorConstructions.filterLinear_eq_zero (by simp))
  refine ⟨_, ⟨GSteps.single ht, rfl, fun _ h => Finset.mem_union_left _ h, ?_⟩,
    Finset.mem_union_right _ (DestructorConstructions.mem_filterPersistent.mpr
      ⟨by rw [hconc]; simp, by simp⟩)⟩
  intro st' hst'
  rw [List.mem_singleton] at hst'
  subst hst'
  simp [st, GStep.label, apply, applyRule]

variable {ρ : Sig.TermValuation} {prems : List Sig.GTermPattern}

/-- **Blocks for a list**: when every pattern of `cs` has a block from any state that knows
`prems`, so does the whole list, one block after the other. -/
theorem reaches_all {P : Sig.GTermPattern → Prop}
    (hP : ∀ c, P c → ∀ s, (∀ q ∈ prems, Knows registry.theory ρ s q) →
      ∃ blk s', Reaches registry s blk s' ∧ Knows registry.theory ρ s' c) :
    ∀ cs : List Sig.GTermPattern, (∀ c ∈ cs, P c) → ∀ s,
      (∀ q ∈ prems, Knows registry.theory ρ s q) →
      ∃ blk s', Reaches registry s blk s' ∧ ∀ c ∈ cs, Knows registry.theory ρ s' c
  | [], _, s, _ => ⟨[], s, .refl s, by simp⟩
  | c :: cs, h, s, hs => by
      obtain ⟨b₁, s₁, h₁, hc⟩ := hP c (h c List.mem_cons_self) s hs
      obtain ⟨b₂, s₂, h₂, hcs⟩ := reaches_all hP cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
        s₁ (fun q hq => (hs q hq).mono h₁.2.2.1)
      refine ⟨b₁ ++ b₂, s₂, h₁.trans h₂, fun c' hc' => ?_⟩
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc.mono h₂.2.2.1
      · exact hcs c' hc'

/-- **A pattern built from known patterns is known after a silent block of applications.** -/
theorem builtFrom_reaches :
    ∀ p : Sig.GTermPattern, builtFrom prems p = true → ∀ s,
      (∀ q ∈ prems, Knows registry.theory ρ s q) →
      ∃ blk s', Reaches registry s blk s' ∧ Knows registry.theory ρ s' p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h s hs
      exact ⟨[], s, .refl s, hs _ (List.elem_iff.mp (by simpa [builtFrom] using h))⟩
  | fresh n =>
      intro h s hs
      exact ⟨[], s, .refl s, hs _ (List.elem_iff.mp (by simpa [builtFrom] using h))⟩
  | const c =>
      intro h s hs
      exact ⟨[], s, .refl s, hs _ (List.elem_iff.mp (by simpa [builtFrom] using h))⟩
  | func f args ih =>
      intro h s hs
      rw [builtFrom_func] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      rcases h with h | ⟨hlen, hargs⟩
      · exact ⟨[], s, .refl s, hs _ (List.elem_iff.mp h)⟩
      · set T := registry.theory
        obtain ⟨b₁, s₁, h₁, hk⟩ := reaches_all
          (P := fun c => builtFrom prems c = true ∧ (builtFrom prems c = true → ∀ s,
            (∀ q ∈ prems, Knows registry.theory ρ s q) →
            ∃ blk s', Reaches registry s blk s' ∧ Knows registry.theory ρ s' c))
          (fun c hc s hs => hc.2 hc.1 s hs) args (fun c hc => ⟨hargs c hc, ih c hc⟩) s hs
        set as := args.map fun a => T.normTerm (a.eval ρ)
        obtain ⟨s₂, h₂, hm⟩ := apply_reaches (registry := registry) (s := s₁) (f := f)
          (as := as) (by simp [as, hlen])
          (fun a ha => by
            obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
            exact T.normTerm_idempotent _)
          (fun a ha => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            exact hk p hp)
        refine ⟨b₁ ++ _, s₂, h₁.trans h₂, ?_⟩
        show knowFact Sig (T.normTerm ((GTermPattern.func f args).eval ρ)) ∈ s₂.persistent
        rw [GTermPattern.eval_func,
          T.normFunc_congr f _ as (by simp [as, List.map_map, Function.comp_def,
            T.normTerm_idempotent])]
        exact hm

/-- **A pattern derivable from known patterns is known after a silent block of applications**,
for a normalizer faithful to the equations. -/
theorem derivable_reaches {E : Equations Sig.toGTermSignature}
    (hE : IsNormalizingFor E registry.theory.normTerm) {c : Sig.GTermPattern}
    (h : derivable E prems c = true) {s : GState Sig}
    (hs : ∀ q ∈ prems, Knows registry.theory ρ s q) :
    ∃ blk s', Reaches registry s blk s' ∧ Knows registry.theory ρ s' c := by
  simp only [derivable, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨e, he, rfl, hb⟩
  · exact builtFrom_reaches c h s hs
  · obtain ⟨blk, s', h', hk⟩ := builtFrom_reaches e.1 hb s hs
    refine ⟨blk, s', h', ?_⟩
    have heq : registry.theory.normTerm (e.1.eval ρ) = registry.theory.normTerm (e.2.eval ρ) :=
      (hE _ _).mp (EquationalEq.equation (show (e.1, e.2) ∈ E from he) ρ)
    unfold Knows at hk ⊢
    rwa [← heq]

end Blocks

end TextbookAttacker

end Tamalean.Metatheory
