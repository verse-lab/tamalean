module

public import Tamalean.Metatheory.NonRedundant.Redundancy

/-!
# Restrictions: the traces a model admits

Tamarin's restrictions filter the traces of a theory: every lemma is stated over the traces that
satisfy every restriction, and an exists-trace lemma asks for such a trace ("Restrictions specify
restrictions on the set of traces considered, i.e., they filter the set of traces of a protocol",
Tamarin's manual).  A restriction is a closed trace formula, and the traces a model admits under
the restrictions `Rs` are its valid traces on which every formula of `Rs` holds:
`ModuloTheory.AdmittedTraces registry Rs` over `E`-classes, `GRuleRegistry.AdmittedTraces
registry Rs` over normalized traces.  A refinement proof shows that the traces of an
implementation are among them.

The statements under restrictions are stated over these traces, in the forms the statements
without restrictions have (the layers of `Redundancy.lean`):

1. every trace, modulo the equations: `ModuloTheory.HoldsUnder registry Rs φ` and
   `ModuloTheory.SatUnder registry Rs ψ`, which a `.spthy` lemma becomes in a theory with
   restrictions;
2. every normalized trace: `TraceFormula.HoldsUnder`, `TraceFormula.SatUnder`;
3. every non-redundant trace: `TraceFormula.HoldsNonRedundantUnder`/`SatNonRedundantUnder`, and
   `ModuloTheory.HoldsNonRedundantUnder`/`SatNonRedundantUnder` over the model's criteria.

The valid traces themselves (`GRuleRegistry.ValidTrace`) do not change: a restriction with an
existential ("every `A` is followed by a `B`") does not hold of every prefix of a trace it holds
of, and the elimination of redundant steps removes steps, so the admitted traces are not closed
under either, which every argument about valid traces relies on.

**The formula method.**  A statement under restrictions is the statement of one formula without
them: `HoldsUnder registry Rs φ ↔ Holds registry (φ.restricted Rs)`, where `φ.restricted Rs` is
`Rs`'s conjunction implying `φ`, and `SatUnder registry Rs ψ ↔ Sat registry (ψ.admitted Rs)`,
with the conjunction of `Rs` and `ψ`; one theorem for each form (`holdsUnder_iff`,
`satUnder_iff`, …).  The tactics prove a statement under restrictions by rewriting it with them:
the restrictions become formulas of the seed, which the search saturates like the lemma's own
universals, and the kernel's check of a trace evaluates them on it, so a counterexample or a
witness the tactics report is an admitted trace.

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

namespace ModuloTheory

variable (registry : GRuleRegistry Sig) [ModuloTheory registry]

/-- **The traces the registry admits under the restrictions `Rs`, modulo its equations**: its
valid traces over `E`-classes (the traces `ModuloTheory.Holds` quantifies over) on which every
restriction holds. -/
def AdmittedTraces (Rs : List (TraceFormula Sig)) (dt : QTrace Sig) : Prop :=
  QTraces registry.rules (equations registry) dt ∧ dt.FreshUniqueE (equations registry) ∧
    ∀ r ∈ Rs, r.evalE (equations registry) dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- **The all-traces statement under restrictions, modulo the registry's equations**: every
trace the restrictions `Rs` admit satisfies `φ`.  A `.spthy` lemma of a theory with restrictions
states this of the model's textbook registry. -/
def HoldsUnder (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig) : Prop :=
  ∀ dt, AdmittedTraces registry Rs dt →
    φ.evalE (equations registry) dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- **The exists-trace statement under restrictions, modulo the registry's equations**: some trace
the restrictions `Rs` admit satisfies `ψ`. -/
def SatUnder (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) : Prop :=
  ∃ dt, AdmittedTraces registry Rs dt ∧
    ψ.evalE (equations registry) dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

variable {registry}

/-- **The formula method**: `φ` holds on every admitted trace exactly when `φ.restricted Rs` holds
on every trace.  The tactics rewrite with it. -/
theorem holdsUnder_iff (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig) :
    HoldsUnder registry Rs φ ↔ Holds registry (φ.restricted Rs) := by
  simp only [HoldsUnder, AdmittedTraces, Holds, TraceFormula.HoldsE,
    TraceFormula.evalE_restricted]
  exact ⟨fun h dt hq hf hr => h dt ⟨hq, hf, hr⟩, fun h dt ⟨hq, hf, hr⟩ => h dt hq hf hr⟩

/-- **The formula method for witnesses**: an admitted trace satisfies `ψ` exactly when some trace
satisfies `ψ.admitted Rs`. -/
theorem satUnder_iff (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) :
    SatUnder registry Rs ψ ↔ Sat registry (ψ.admitted Rs) := by
  simp only [SatUnder, AdmittedTraces, Sat, TraceFormula.SatE, TraceFormula.evalE_admitted]
  exact ⟨fun ⟨dt, ⟨hq, hf, hr⟩, hψ⟩ => ⟨dt, hq, hf, hr, hψ⟩,
    fun ⟨dt, hq, hf, hr, hψ⟩ => ⟨dt, ⟨hq, hf, hr⟩, hψ⟩⟩

end ModuloTheory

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

/-- `all-traces φ` over the normalized traces the restrictions `Rs` admit. -/
def TraceFormula.HoldsUnder (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Rs : List (TraceFormula Sig))
    (φ : TraceFormula Sig) : Prop :=
  ∀ dt, registry.AdmittedTraces Rs dt →
    φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- `exists-trace ψ` over the normalized traces the restrictions `Rs` admit. -/
def TraceFormula.SatUnder (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Rs : List (TraceFormula Sig))
    (ψ : TraceFormula Sig) : Prop :=
  ∃ dt, registry.AdmittedTraces Rs dt ∧
    ψ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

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

theorem TraceFormula.holdsUnder_iff :
    φ.HoldsUnder registry Rs ↔ (φ.restricted Rs).Holds registry := by
  simp only [HoldsUnder, GRuleRegistry.AdmittedTraces, Holds, evalT_restricted]
  exact ⟨fun h dt hd hf hr => h dt ⟨⟨hd, hf⟩, hr⟩, fun h dt ⟨⟨hd, hf⟩, hr⟩ => h dt hd hf hr⟩

theorem TraceFormula.satUnder_iff :
    φ.SatUnder registry Rs ↔ (φ.admitted Rs).Sat registry := by
  simp only [SatUnder, GRuleRegistry.AdmittedTraces, Sat, evalT_admitted]
  exact ⟨fun ⟨dt, ⟨⟨hd, hf⟩, hr⟩, hφ⟩ => ⟨dt, hd, hf, hr, hφ⟩,
    fun ⟨dt, hd, hf, hr, hφ⟩ => ⟨dt, ⟨⟨hd, hf⟩, hr⟩, hφ⟩⟩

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
