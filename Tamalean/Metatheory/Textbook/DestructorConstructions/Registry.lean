module

import Tamalean.Metatheory.Normalized.ModuloTheorySound
public import Tamalean.Metatheory.Normalized.RegistrySound
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Mathlib.Data.Finset.Basic

/-!
# The registry with a construction rule for every destructor

Tamarin gives its split attacker a construction rule for every public function symbol,
destructors included (`c_sdec`, `c_fst`, …: `constructionRules` in
`lib/theory/src/Theory/Tools/IntruderRules.hs`).  That attacker can therefore build an
application of a destructor symbol that the destructor's equation does not reduce, such as
`sdec(m, k)` for an `m` that is no encryption under `k`: a *stuck* term.  So can the textbook
attacker, which applies every function symbol (`Tamalean/Metatheory/Textbook/Registry.lean`).  The
default attacker (`defaultAttackerRules`) constructs at constructor symbols only
(`AttackerRules.kuApplyRules`), so no term of its traces is stuck (`DestructorFree.lean`).

The **registry with destructor constructions** of a registry,
`registry.withDestructorConstructions`, is the registry with the missing construction rules
appended: one rule `ku_d` per destructor symbol `d` of the signature
(`AttackerRules.destructorConstructions`), Tamarin's `c_d`.  Nothing else changes.  The symbols that
head a ground equation (`verify`) and the symbols of an equational builtin (`exp`, `⊕`, `++`, …) are
no destructor symbols and have their construction rules already; so the registry with destructor
constructions of a registry built the standard way has a construction rule for every function symbol
(`GRuleRegistry.kuApplyRule_mem_withDestructorConstructions`).  It is the internal step of the
bridge from the textbook attacker to the registry (`Tamalean/Metatheory/Textbook/Layers.lean`).

It is a registry like any other, over the same theory: its traces are taken by the same semantics
(`Semantics.lean`, and modulo the equations `QuotientSemantics.lean`), a destructor construction
concludes the normal form of the application (the application itself when it is stuck, the
equation's right-hand side when it reduces), and its statements are about the same equations (the
`ModuloTheory` instance below).  Its rules are not constructor-only, so its flag says so
(`constructorOnly := false`), and none of the results that rest on a constructor-only registry
(the destructor-freeness of traces, the checker's sharp gates, the derived sources) applies to it.

Since the registry's rules come first, a rule keeps its index
(`getElem?_withDestructorConstructions`), and every trace of the registry is one of the registry
with destructor constructions (`Inclusion.lean`).

That removing the destructor constructions changes no lemma of a class of formulas, the way back
to the registry, is in `Bridge.lean` (`ModuloTheory.holds_withDestructorConstructions_iff`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

namespace AttackerRules
open Tamalean.Engine.AttackerRules

variable (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]

/-- **The construction rule of the destructor symbol `d`**,
`[KU x₁, …, KU xₙ] --[KU d(x₁, …, xₙ)]-> [KU d(x₁, …, xₙ)]`: Tamarin's `c_d`.  It is a lawful
attacker rule (`kuApplyRule_valid`), though not a constructor-only one. -/
def destructorConstruction (d : Sig.FunSym) : GLawfulProtocolRule Sig where
  rule := kuApplyRule Sig d
  role := .attacker
  valid := kuApplyRule_valid Sig d

/-- **The destructor constructions**: the construction rule of every destructor symbol of the
signature, in the order of `funSymbols`. -/
def destructorConstructions : List (GLawfulProtocolRule Sig) :=
  (Sig.funSymbols.filter Sig.isDestructor).map (destructorConstruction Sig)

theorem mem_destructorConstructions {lr : GLawfulProtocolRule Sig} :
    lr ∈ destructorConstructions Sig ↔
      ∃ d, Sig.isDestructor d = true ∧ lr = destructorConstruction Sig d := by
  simp only [destructorConstructions, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨d, ⟨-, hd⟩, rfl⟩
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, ⟨Sig.funSymbols_complete d, hd⟩, rfl⟩

/-- Every destructor symbol has its construction rule among the destructor constructions. -/
theorem destructorConstruction_mem {d : Sig.FunSym} (hd : Sig.isDestructor d = true) :
    destructorConstruction Sig d ∈ destructorConstructions Sig :=
  (mem_destructorConstructions Sig).mpr ⟨d, hd, rfl⟩

/-- A destructor construction is an attacker rule. -/
theorem role_of_mem_destructorConstructions {lr : GLawfulProtocolRule Sig}
    (h : lr ∈ destructorConstructions Sig) : lr.role = .attacker := by
  obtain ⟨d, -, rfl⟩ := (mem_destructorConstructions Sig).mp h
  rfl

/-- **The destructor constructions conclude no `K`**: each concludes `KU`. -/
theorem destructorConstructions_noKB :
    ∀ lr ∈ destructorConstructions Sig, lr.rule.noKB = true := by
  intro lr h
  obtain ⟨d, -, rfl⟩ := (mem_destructorConstructions Sig).mp h
  rfl

/-- **A destructor construction is not constructor-only**: its action and its conclusion apply
the destructor. -/
theorem destructorConstruction_constructorOnly {d : Sig.FunSym}
    (hd : Sig.isDestructor d = true) :
    (destructorConstruction Sig d).rule.constructorOnly = false := by
  simp [destructorConstruction, kuApplyRule, GProtocolRule.constructorOnly, hd]

end AttackerRules

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory

namespace GRuleRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The registry with destructor constructions**: the registry's rules, then the construction rule
of every destructor symbol (`AttackerRules.destructorConstructions`), over the same normalizer
(`withDestructorConstructionsCarrier`).  Its rules are not constructor-only, so its flag is `false`
(`GRuleRegistry.constructorOnly`), and a gate that reads the flag stays closed on it. -/
def withDestructorConstructions (registry : GRuleRegistry Sig) : GRuleRegistry Sig where
  rules := registry.rules ++ AttackerRules.destructorConstructions Sig
  constructorOnly := false
  constructorOnly_sound := fun h => absurd h Bool.false_ne_true

/-- **The normalizer of the registry with destructor constructions is the registry's.** -/
instance withDestructorConstructionsCarrier (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : RegistryCarrier registry.withDestructorConstructions :=
  ⟨registry.theory⟩

@[simp] theorem withDestructorConstructions_theory (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] :
    registry.withDestructorConstructions.theory = registry.theory := rfl

variable (registry : GRuleRegistry Sig)

@[simp] theorem withDestructorConstructions_rules :
    registry.withDestructorConstructions.rules =
      registry.rules ++ AttackerRules.destructorConstructions Sig := rfl

/-- The flag of the registry with destructor constructions is `false`: nothing reads it as
constructor-only. -/
@[simp] theorem withDestructorConstructions_constructorOnly :
    registry.withDestructorConstructions.constructorOnly = false := rfl

/-- **The registry with destructor constructions concludes `K` exactly when the registry does**: the
destructor constructions conclude `KU` (`AttackerRules.destructorConstructions_noKB`). -/
@[simp] theorem noKB_withDestructorConstructions :
    registry.withDestructorConstructions.noKB = registry.noKB := by
  have h := List.all_eq_true.mpr (AttackerRules.destructorConstructions_noKB Sig)
  simp only [noKB, withDestructorConstructions_rules, List.all_append] at h ⊢
  rw [h, Bool.and_true]

/-- Every rule of the registry is a rule of the registry with destructor constructions. -/
theorem mem_withDestructorConstructions {lr : GLawfulProtocolRule Sig}
    (h : lr ∈ registry.rules) : lr ∈ registry.withDestructorConstructions.rules :=
  List.mem_append_left _ h

/-- The registry's rules are a prefix of those of the registry with destructor constructions. -/
theorem rules_prefix_withDestructorConstructions :
    registry.rules <+: registry.withDestructorConstructions.rules :=
  List.prefix_append _ _

/-- **A rule keeps its index** in the registry with destructor constructions, so a witness of the
registry names the same rules in the registry with destructor constructions (`Witness.StepD.rule`).
-/
theorem getElem?_withDestructorConstructions {i : Nat} (h : i < registry.rules.length) :
    registry.withDestructorConstructions.rules[i]? = registry.rules[i]? := by
  rw [withDestructorConstructions_rules, List.getElem?_append_left h]

/-- The registry with destructor constructions has the construction rule of every destructor symbol.
-/
theorem destructorConstruction_mem_withDestructorConstructions {d : Sig.FunSym}
    (hd : Sig.isDestructor d = true) :
    AttackerRules.destructorConstruction Sig d ∈ registry.withDestructorConstructions.rules :=
  List.mem_append_right _ (AttackerRules.destructorConstruction_mem Sig hd)

/-- **The registry with destructor constructions is not constructor-only** as soon as the signature
has a destructor symbol, as every model the frontend generates does (implicit pairing's `fst`). -/
theorem not_constructorOnly_withDestructorConstructions [RegistryCarrier registry]
    {d : Sig.FunSym} (hd : Sig.isDestructor d = true) :
    ¬ registry.withDestructorConstructions.ConstructorOnly := by
  intro h
  have := h _ (registry.destructorConstruction_mem_withDestructorConstructions hd)
  rw [AttackerRules.destructorConstruction_constructorOnly Sig hd] at this
  cases this

/-- **A construction rule for every function symbol.**  For a registry built the standard way, the
registry with destructor constructions has, for every symbol `f`, the construction rule `ku_f`: the
default attacker's for a constructor (`AttackerRules.kuApplyRules`), the destructor construction for
a destructor. -/
theorem kuApplyRule_mem_withDestructorConstructions
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys unions : List Sig.FunSym}
    {protoRules : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys unions ++ protoRules)
    (f : Sig.FunSym) :
    ∃ lr ∈ registry.withDestructorConstructions.rules,
      lr.rule = AttackerRules.kuApplyRule Sig f ∧ lr.role = .attacker := by
  cases hf : Sig.isDestructor f with
  | true =>
      exact ⟨_, registry.destructorConstruction_mem_withDestructorConstructions hf, rfl, rfl⟩
  | false =>
      have hmem : f ∈ Sig.funSymbols.filter (fun g => !Sig.isDestructor g) :=
        List.mem_filter.mpr ⟨Sig.funSymbols_complete f, by simp [hf]⟩
      refine ⟨⟨AttackerRules.kuApplyRule Sig f, .attacker, AttackerRules.kuApplyRule_valid Sig f⟩,
        registry.mem_withDestructorConstructions ?_, rfl, rfl⟩
      rw [hrules, defaultAttackerRules]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ ?_))))
      rw [AttackerRules.kuApplyRules, List.mem_map]
      exact ⟨⟨f, hmem⟩, List.mem_attach _ _, rfl⟩

end GRuleRegistry

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine

/-! ## The equations the statements over the registry with destructor constructions are about

The registry with destructor constructions has the registry's carrier, so its normalizer is
faithful to the registry's equations, and its statements are about them: a `.spthy` lemma stated
over the registry with destructor constructions and the same lemma over the registry name the same
equations. -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The equations of the registry with destructor constructions are the registry's.** -/
instance (registry : GRuleRegistry Sig) [M : ModuloTheory registry] :
    ModuloTheory registry.withDestructorConstructions where
  equations := M.equations

/-- **The normalizer of the registry with destructor constructions decides its equations**, as the
registry's does. -/
instance (registry : GRuleRegistry Sig) [RegistryCarrier registry] [ModuloTheory registry]
    [F : LawfulCarrier registry] : LawfulCarrier registry.withDestructorConstructions where
  normalizing := F.normalizing
  fresh_fixed := F.fresh_fixed
  const_fixed := F.const_fixed

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

@[simp] theorem ModuloTheory.equations_withDestructorConstructions
    (registry : GRuleRegistry Sig) [ModuloTheory registry] :
    ModuloTheory.equations registry.withDestructorConstructions =
      ModuloTheory.equations registry := rfl

end Tamalean.Engine
