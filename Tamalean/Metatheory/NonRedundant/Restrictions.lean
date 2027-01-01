module

public import Tamalean.Metatheory.NonRedundant.Redundancy

/-!
# Restrictions: the traces a model admits

Tamarin's restrictions filter the traces of a theory: every lemma is stated over the traces that
satisfy every restriction, and an exists-trace lemma asks for such a trace ("Restrictions specify
restrictions on the set of traces considered, i.e., they filter the set of traces of a protocol",
Tamarin's manual).  A restriction is a closed trace formula, and the traces a model admits under
the restrictions `Rs` are its valid traces on which every formula of `Rs` holds
(`GRuleRegistry.AdmittedTraces registry Rs`, over normalized traces).  A refinement proof shows that
the traces of an implementation are among them.

A lemma of a model with restrictions is, through its model's bridge, its formula under them over
normalized traces (`(φ.restricted Rs).Holds registry`, `(ψ.admitted Rs).Sat registry`, below).
Over the traces some criteria keep, the statements under restrictions are
`TraceFormula.HoldsNonRedundantUnder`/`SatNonRedundantUnder`, and
`ModuloTheory.HoldsNonRedundantUnder`/`SatNonRedundantUnder` over the model's criteria, which a
`.spthy` lemma on `KU` restated over non-redundant traces becomes.

The valid traces themselves (`GRuleRegistry.ValidTrace`) do not change: a restriction with an
existential ("every `A` is followed by a `B`") does not hold of every prefix of a trace it holds
of, and the elimination of redundant steps removes steps, so the admitted traces are not closed
under either, which every argument about valid traces relies on.

**The formula method.**  A statement under restrictions is the statement of one formula without
them: `HoldsNonRedundantUnder registry R Rs φ ↔ (φ.restricted Rs).HoldsNonRedundant registry R`,
where `φ.restricted Rs` is `Rs`'s conjunction implying `φ`, and the same for the exists-trace form,
with `ψ.admitted Rs`, the conjunction of `Rs` and `ψ` (`holdsNonRedundantUnder_iff`,
`satNonRedundantUnder_iff`).  The tactics prove a statement under restrictions as the statement of
that formula: the restrictions become formulas of the seed, which the search saturates like the
lemma's own universals, and the kernel's check of a trace evaluates them on it, so a
counterexample or a witness the tactics report is an admitted trace.

**Reuse.**  A lemma proved under restrictions is reused on a lemma whose restrictions contain its
own, as one more restriction of it (`RestrictedReuse.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The formulas -/

/-- The conjunction of the formulas `Rs`: `tt` for none, the formula itself for one. -/
def TraceFormula.conj : List (TraceFormula Sig) → TraceFormula Sig
  | [] => .tt
  | [r] => r
  | r :: rs => .and r (conj rs)

/-- **`φ` under the restrictions `Rs`**: their conjunction implies `φ`; `φ` itself under none. -/
def TraceFormula.restricted (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig) :
    TraceFormula Sig :=
  match Rs with
  | [] => φ
  | _ => .imp (conj Rs) φ

/-- **`ψ` on a trace the restrictions `Rs` admit**: their conjunction and `ψ`; `ψ` itself under
none. -/
def TraceFormula.admitted (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) :
    TraceFormula Sig :=
  match Rs with
  | [] => ψ
  | _ => .and (conj Rs) ψ

theorem TraceFormula.evalE_conj (E : Equations Sig.toGTermSignature) (dt : QTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ Rs : List (TraceFormula Sig), (conj Rs).evalE E dt tv iv ↔ ∀ r ∈ Rs, r.evalE E dt tv iv
  | [] => by simp [conj, evalE]
  | [r] => by simp [conj]
  | r :: r' :: rs => by
      simp only [conj, evalE, evalE_conj E dt tv iv (r' :: rs), List.forall_mem_cons]

theorem TraceFormula.evalT_conj (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ Rs : List (TraceFormula Sig), (conj Rs).evalT T dt tv iv ↔ ∀ r ∈ Rs, r.evalT T dt tv iv
  | [] => by simp [conj, evalT]
  | [r] => by simp [conj]
  | r :: r' :: rs => by
      simp only [conj, evalT, evalT_conj T dt tv iv (r' :: rs), List.forall_mem_cons]

theorem TraceFormula.evalE_restricted (E : Equations Sig.toGTermSignature)
    (dt : QTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig) :
    (φ.restricted Rs).evalE E dt tv iv ↔
      ((∀ r ∈ Rs, r.evalE E dt tv iv) → φ.evalE E dt tv iv) := by
  cases Rs with
  | nil => simp [restricted]
  | cons r rs => simp only [restricted, evalE, evalE_conj]

theorem TraceFormula.evalE_admitted (E : Equations Sig.toGTermSignature)
    (dt : QTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) :
    (ψ.admitted Rs).evalE E dt tv iv ↔ (∀ r ∈ Rs, r.evalE E dt tv iv) ∧ ψ.evalE E dt tv iv := by
  cases Rs with
  | nil => simp [admitted]
  | cons r rs => simp only [admitted, evalE, evalE_conj]

theorem TraceFormula.evalT_restricted (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (Rs : List (TraceFormula Sig))
    (φ : TraceFormula Sig) :
    (φ.restricted Rs).evalT T dt tv iv ↔
      ((∀ r ∈ Rs, r.evalT T dt tv iv) → φ.evalT T dt tv iv) := by
  cases Rs with
  | nil => simp [restricted]
  | cons r rs => simp only [restricted, evalT, evalT_conj]

theorem TraceFormula.evalT_admitted (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (Rs : List (TraceFormula Sig))
    (ψ : TraceFormula Sig) :
    (ψ.admitted Rs).evalT T dt tv iv ↔ (∀ r ∈ Rs, r.evalT T dt tv iv) ∧ ψ.evalT T dt tv iv := by
  cases Rs with
  | nil => simp [admitted]
  | cons r rs => simp only [admitted, evalT, evalT_conj]

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The admitted traces -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The normalized traces the registry admits under the restrictions `Rs`**: the valid traces
on which every restriction holds. -/
def GRuleRegistry.AdmittedTraces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Rs : List (TraceFormula Sig))
    (dt : GDetailedTrace Sig) : Prop :=
  registry.ValidTrace dt ∧
    ∀ r ∈ Rs, r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Over normalized and non-redundant traces -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- `all-traces φ` over the admitted traces the criteria `R` keep. -/
def TraceFormula.HoldsNonRedundantUnder (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (R : RedundancyCriteria registry) (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig) :
    Prop :=
  ∀ dt, registry.AdmittedTraces Rs dt → R.NonRedundant dt →
    φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- `exists-trace ψ` over the admitted traces the criteria `R` keep. -/
def TraceFormula.SatNonRedundantUnder (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (R : RedundancyCriteria registry) (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) :
    Prop :=
  ∃ dt, registry.AdmittedTraces Rs dt ∧ R.NonRedundant dt ∧
    ψ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

section Normalized

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {R : RedundancyCriteria registry}
  (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig)

theorem TraceFormula.holdsNonRedundantUnder_iff :
    φ.HoldsNonRedundantUnder registry R Rs ↔ (φ.restricted Rs).HoldsNonRedundant registry R := by
  simp only [HoldsNonRedundantUnder, GRuleRegistry.AdmittedTraces, HoldsNonRedundant,
    evalT_restricted]
  exact ⟨fun h dt hv hn hr => h dt ⟨hv, hr⟩ hn, fun h dt ⟨hv, hr⟩ hn => h dt hv hn hr⟩

theorem TraceFormula.satNonRedundantUnder_iff :
    φ.SatNonRedundantUnder registry R Rs ↔ (φ.admitted Rs).SatNonRedundant registry R := by
  simp only [SatNonRedundantUnder, GRuleRegistry.AdmittedTraces, SatNonRedundant,
    evalT_admitted]
  exact ⟨fun ⟨dt, ⟨hv, hr⟩, hn, hφ⟩ => ⟨dt, hv, hn, hr, hφ⟩,
    fun ⟨dt, hv, hn, hr, hφ⟩ => ⟨dt, ⟨hv, hr⟩, hn, hφ⟩⟩

end Normalized

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace ModuloTheory

/-- **The all-traces statement under restrictions over the model's non-redundant traces**, over
the criteria of the registry's `HasRedundancyCriteria` instance, as `ModuloTheory.HoldsNonRedundant`
is without restrictions. -/
abbrev HoldsNonRedundantUnder (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    [H : HasRedundancyCriteria registry] (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig) :
    Prop :=
  TraceFormula.HoldsNonRedundantUnder registry H.criteria Rs φ

/-- **The exists-trace statement under restrictions over the model's non-redundant traces.** -/
abbrev SatNonRedundantUnder (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    [H : HasRedundancyCriteria registry] (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) :
    Prop :=
  TraceFormula.SatNonRedundantUnder registry H.criteria Rs ψ

end ModuloTheory

end Tamalean.Engine
