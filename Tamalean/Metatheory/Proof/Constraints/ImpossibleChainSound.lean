module

public import Tamalean.Engine.Proof.Constraints.ImpossibleChain
public import Tamalean.Metatheory.Proof.Constraints.HeadsSound
public import Tamalean.Metatheory.Normalized.DeconChain
public import Tamalean.Metatheory.NonRedundant.Redundancy
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Normalized.Origination

/-!
# A chain whose end its start cannot reach: the proofs

**The chain law of a table of heads** (`HeadTable.ChainLaw`): on the valid traces a model's
criteria keep, a chain from `KD(u)` that ends at `KD(g(…))` has an application of `g` at an open
position of `u`.  Two theories prove it:

* **a registry whose deconstruction rules conclude open subterms** (`chainSubtermsB`), on every
  trace (`chainLaw_of_subterms`): each step of the chain reads `KD` of an application of an
  argument-wise symbol and concludes a term at an open position below it (`openSubB_spec`), so
  the chain's end sits at an open position of its start.  With the table that opens every
  position (`HeadTable.all`), whose law every carrier has (`HeadTable.law_all`), that is the
  free carrier's and a destructor layer's case;
* **Diffie–Hellman**, on the traces that meet normal deduction, with the table that closes the
  exponent (`DHGroup.DeductionRequirements.chainLaw`, from `DHGroup.chainEnd_of_deconPath`).

**The closer is sound** (`impossibleChain_sound`): a realization of the context realizes the
chain, as a path of the trace (`DeconPath`), and the nodes at its two ends, whose `KD` conclusion
and premise are the path's ends (`node_conclusion?`, `node_premise?`); the end, an application of
an argument-wise `g` after the definitions, is an application of `g`; and by the chain law the
start has one at an open position, which `chainMayReach`, read after the definitions with the
metavariables the context sorts as names, rules out (`mayOpen_sound`).

**As a forbidden pattern** (`ChainHeads.pattern`): a theory's table with its law and its chain law
(`ChainHeads`) gives the closer as a pattern of the criteria whose traces the chain law is about.
The built-in criteria take it from their requirements (`DeductionOrder.Requirements.chains`).

The code is in `ImpossibleChain.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.DeconstructionFirst Tamalean.Engine.DeconstructionFirst

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The chain law -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.DeconstructionFirst Tamalean.Engine.DeconstructionFirst
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace HeadTable

/-- **The chain law of a table of heads**, on the valid traces that meet `NR`: a chain of
deconstruction steps (`DeconPath`) from the conclusion `KD(u)` to the premise `KD(g(bs))` has an
application of `g` at an open position of `u`.  Tamarin's `possibleRootSyms` reads it: the root
symbols a chain can reach from its start are those at the positions a deconstruction reaches. -/
def ChainLaw (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (H : HeadTable Sig.toGTermSignature)
    (NR : GDetailedTrace Sig → Prop) : Prop :=
  ∀ ⦃dt : GDetailedTrace Sig⦄, registry.ValidTrace dt → NR dt →
    ∀ ⦃π : Nat → Nat → Option (Nat × Nat)⦄ ⦃i k j l : Nat⦄, DeconPath dt π i k j l →
      ∀ ⦃u : Sig.GTerm⦄ ⦃g : Sig.FunSym⦄ ⦃bs : List Sig.GTerm⦄,
        dt.conclusion? i k = some (.KD u) → dt.premise? j l = some (.KD (.func g bs)) →
          ∃ bs', H.Open (.func g bs') u

/-- A chain law on the traces that meet `NR` holds on those that meet anything stronger. -/
theorem ChainLaw.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {H : HeadTable Sig.toGTermSignature}
    {NR NR' : GDetailedTrace Sig → Prop} (h : H.ChainLaw registry NR)
    (hw : ∀ dt, NR' dt → NR dt) : H.ChainLaw registry NR' :=
  fun _ hv hn => h hv (hw _ hn)

/-- **The table that rules nothing out has the law at every carrier**: by it, every symbol makes
every head. -/
theorem law_all (T : GTheory Sig) : (HeadTable.all Sig.toGTermSignature).Law T :=
  fun _ _ _ _ _ _ => .inl rfl

end HeadTable

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.DeconstructionFirst Tamalean.Engine.DeconstructionFirst
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Rules that conclude an open subterm -/

namespace Refutation.Checker
open Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {H : HeadTable Sig.toGTermSignature} {argwise : Sig.FunSym → Bool}

theorem openSubArgsB_spec {ρ : Sig.GTermPattern} {f : Sig.FunSym} {n : Nat} :
    ∀ {i : Nat} {cs : List Sig.GTermPattern}, openSubArgsB H argwise ρ f n i cs = true →
      ∃ k c, cs[k]? = some c ∧ H.opn f (i + k) n = true ∧
        (c = ρ ∨ openSubB H argwise ρ c = true)
  | _, [], h => by simp [openSubArgsB] at h
  | i, c :: cs, h => by
      simp only [openSubArgsB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨ho, hc⟩ | h
      · exact ⟨0, c, rfl, ho, hc⟩
      · obtain ⟨k, c', hk, ho, hc⟩ := openSubArgsB_spec h
        exact ⟨k + 1, c', hk, by rwa [show i + 1 + k = i + (k + 1) by omega] at ho, hc⟩

/-- **What the check gives**: the pattern is an application of an argument-wise symbol, and the
normal form of every instance of `ρ` sits at an open position of the normal form of the
pattern's. -/
theorem openSubB_spec {T : GTheory Sig} {ρ : Sig.GTermPattern} (v : Sig.TermValuation) :
    ∀ c : Sig.GTermPattern, openSubB H T.argwise ρ c = true →
      (∃ f cs, c = .func f cs ∧ T.argwise f = true) ∧
        H.Open (T.normTerm (ρ.eval v)) (T.normTerm (c.eval v)) := by
  intro c
  induction c using GTermPattern.inductionOn with
  | metaVar _ => intro h; simp [openSubB] at h
  | fresh _ | const _ => intro h; simp [openSubB] at h
  | func f cs ih =>
      intro h
      simp only [openSubB, Bool.and_eq_true] at h
      obtain ⟨hf, h⟩ := h
      refine ⟨⟨f, cs, rfl, hf⟩, ?_⟩
      obtain ⟨k, c, hk, ho, hc⟩ := openSubArgsB_spec h
      have hc' : H.Open (T.normTerm (ρ.eval v)) (T.normTerm (c.eval v)) := by
        rcases hc with rfl | hc
        · exact .refl _
        · exact (ih c (List.mem_of_getElem? hk) hc).2
      rw [GTermPattern.eval_func, T.argwise_sound f hf]
      refine .arg (i := k) ?_ (by simpa using ho) hc'
      simp [hk]

end Refutation.Checker

section Subterms

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {H : HeadTable Sig.toGTermSignature}

/-- **A deconstruction step of a registry that passes `chainSubtermsB` concludes a term at an open
position of the `KD` it reads.** -/
theorem kd_open_of_chainSubterms (hR : chainSubtermsB registry H = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) {d : Nat} (hd : d < dt.length)
    (hdec : (dt[d]'hd).lawfulRule.rule.isDeconstruction = true) {kd : Nat} {m : Sig.GTerm}
    (hp : dt.premise? d kd = some (.KD m)) :
    ∃ w, dt.conclusion? d 0 = some (.KD w) ∧ H.Open w m := by
  have hth : (dt[d]'hd).theory = registry.theory := registry.step_theory htr hd
  have hmem : (dt[d]'hd).lawfulRule ∈ registry.rules := by
    obtain ⟨_, hs⟩ := htr
    obtain ⟨_, _, _, htrans⟩ := hs.decompose hd
    exact htrans.rule_mem
  obtain ⟨⟨c, keys, ρ⟩, hds⟩ := Option.isSome_iff_exists.mp hdec
  obtain ⟨-, -, hconc, -, -, -⟩ := destruction?_spec hds
  have hkdm : registry.theory.normTerm (c.eval (dt[d]'hd).valuation) = m := by
    obtain ⟨_, hp'⟩ := GDetailedTrace.premise?_eq_some.mp hp
    rw [← hth]
    exact ((GStep.kd_of_destruction hds m).1).mp (GStep.mem_premise_iff.mpr ⟨kd, hp'⟩)
  have hcw : dt.conclusion? d 0 =
      some (.KD (registry.theory.normTerm (ρ.eval (dt[d]'hd).valuation))) := by
    refine GDetailedTrace.conclusion?_eq_some.mpr ⟨hd, ?_⟩
    rw [← hth]
    simp [GStep.conclusion?, hconc, GFactPattern.evalT, (dt[d]'hd).theory.normFact_eq,
      GFact.eval, GFact.mapTerms]
  refine ⟨_, hcw, ?_⟩
  have hok := List.all_eq_true.mp hR _ hmem
  simp only [hds, Bool.or_eq_true, decide_eq_true_eq] at hok
  rw [← hkdm]
  rcases hok with rfl | hsub
  · exact .refl _
  · exact (openSubB_spec (T := registry.theory) _ c hsub).2

/-- **The chain law of a registry whose deconstruction rules conclude open subterms**, on every
valid trace: every step of a chain concludes a term at an open position of what it reads
(`kd_open_of_chainSubterms`), so the chain's end sits at an open position of its start. -/
theorem chainLaw_of_subterms (hR : chainSubtermsB registry H = true)
    (NR : GDetailedTrace Sig → Prop) : H.ChainLaw registry NR := by
  intro dt hv _ π i k j l hpath u g bs hu ht
  refine ⟨bs, ?_⟩
  suffices key : ∀ {i k j l : Nat}, DeconPath dt π i k j l → ∀ {w : Sig.GTerm},
      dt.conclusion? i k = some (.KD w) → H.Open w u → ∀ {t : Sig.GTerm},
        dt.premise? j l = some (.KD t) → H.Open t u from
    key hpath hu (.refl _) ht
  intro i k j l hpath
  induction hpath with
  | here _ _ hc hp =>
      intro w hw hwu t ht'
      rw [hw] at hc
      cases hc
      rw [hp] at ht'
      cases ht'
      exact hwu
  | step _ _ hc hp hd hdec _ ih =>
      intro w hw hwu t ht'
      rw [hw] at hc
      cases hc
      obtain ⟨w', hw', ho⟩ := kd_open_of_chainSubterms hR hv.1 hd hdec hp
      exact ih hw' (ho.trans hwu) ht'

end Subterms

/-! ## The closer -/

namespace Refutation.Checker
open Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The ends `chainEnds` lists** come from a chain of the context and nodes at its two ends, the
one concluding `KD(o)` at the chain's conclusion, the other reading `KD(e)` at its premise. -/
theorem mem_chainEnds {ctx : Ctx Sig} {o e : Sig.GTermPattern} (h : (o, e) ∈ chainEnds ctx) :
    ∃ s k t l n₁ n₂, Constraint.chain s k t l ∈ ctx ∧ Constraint.node s n₁ ∈ ctx ∧
      Constraint.node t n₂ ∈ ctx ∧ n₁.conclusion? k = some (.KD o) ∧
        n₂.premise? l = some (.KD e) := by
  simp only [chainEnds, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  cases c with
  | chain s k t l =>
      simp only [List.mem_flatMap] at h
      obtain ⟨c', hc', h⟩ := h
      cases c' with
      | node s' n₁ =>
          simp only at h
          split at h
          · rename_i hs
            subst hs
            split at h
            · rename_i o' hconc
              obtain ⟨e', he', heq⟩ := List.mem_map.mp h
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              simp only [kdPremisesAt, List.mem_filterMap] at he'
              obtain ⟨c'', hc'', he''⟩ := he'
              cases c'' with
              | node t' n₂ =>
                  simp only at he''
                  split at he''
                  · rename_i ht
                    subst ht
                    split at he''
                    · rename_i e'' hprem
                      simp only [Option.some.injEq] at he''
                      subst he''
                      exact ⟨s', k, t', l, n₁, n₂, hc, hc', hc'', hconc, hprem⟩
                    · cases he''
                  · cases he''
              | formula _ | termCondition _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _
              | irreducibleAC _ | last _ | solved _ => simp at he''
            · simp at h
          · simp at h
      | formula _ | termCondition _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _
      | irreducibleAC _ | last _ | solved _ => simp at h
  | formula _ | termCondition _ | node _ _ | edge _ _ _ _ | irreducible _ | irreducibleAC _
  | last _ | solved _ => simp at h

/-- **The impossible-chain closer is sound**, for a table with its law and its chain law on the
traces that meet `NR`: on a valid trace that meets `NR`, no valuation realizes a context the closer
accepts. -/
theorem impossibleChain_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {H : HeadTable Sig.toGTermSignature}
    (hL : H.Law registry.theory) {NR : GDetailedTrace Sig → Prop}
    (hC : H.ChainLaw registry NR) {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : NR dt) {ctx : Ctx Sig} (h : impossibleChain registry H ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  simp only [impossibleChain, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨-, ⟨o, e⟩, hoe, hun⟩ := h
  obtain ⟨s, k, t, l, n₁, n₂, hch, hn₁, hn₂, hconc, hprem⟩ := mem_chainEnds hoe
  have hex := Ctx.expand_holds henv
  have hdefs := ctxDefs_sound registry hex
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx.expand).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry hex)
  have hres := resolveN_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx.expand).length + 1)
  simp only [chainEndUnreachable] at hun
  split at hun
  · rename_i g as hend
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hun
    obtain ⟨hg, hno⟩ := hun
    have htr := hv.1
    have hpath : DeconPath dt π (iv s) k (iv t) l := henv _ hch
    -- the start: the node's `KD` conclusion is the path's
    obtain ⟨hs, -, hcs⟩ := node_conclusion? (henv _ hn₁)
    have hcon : dt.conclusion? (iv s) k = some (.KD (registry.theory.normTerm (o.eval tv))) := by
      refine GDetailedTrace.conclusion?_eq_some.mpr ⟨hs, ?_⟩
      have h1 := hcs k
      rw [hconc] at h1
      rw [GStep.conclusion?, registry.step_theory htr hs, h1]
      simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval, GFact.mapTerms]
    -- the end: the node's `KD` premise, an application of `g`
    obtain ⟨ht, -, hpt⟩ := node_premise? (henv _ hn₂)
    have hpre : dt.premise? (iv t) l = some (.KD (.func g
        (as.map fun a => registry.theory.normTerm (a.eval tv)))) := by
      refine GDetailedTrace.premise?_eq_some.mpr ⟨ht, ?_⟩
      have h1 := hpt l
      rw [hprem] at h1
      rw [GStep.premise?, registry.step_theory htr ht, h1]
      have he := hres e
      rw [hend, GTermPattern.eval_func, registry.theory.argwise_sound g hg] at he
      simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval, GFact.mapTerms,
        ← he, List.map_map]
    obtain ⟨bs', hopen⟩ := hC hv hn hpath hcon hpre
    rw [← hres o] at hopen
    exact mayOpen_sound hat hL g _ hno bs' hopen
  · simp at hun

end Refutation.Checker

/-! ## As a forbidden pattern -/

/-- **A theory's table of heads, with its law and its chain law** on the traces that meet `NR`:
what the impossible-chain closer needs (`impossibleChain_sound`).  A registry whose deconstruction
rules conclude open subterms has one on every trace (`ChainHeads.ofSubterms`); a registry over
Diffie–Hellman has one on the traces that meet normal deduction
(`DHGroup.DeductionRequirements.chainHeads`). -/
structure ChainHeads (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop) where
  /-- The table: which positions a chain reaches. -/
  heads : HeadTable Sig.toGTermSignature
  /-- The carrier's law of the table. -/
  law : heads.Law registry.theory
  /-- Every chain ends at a root at an open position of its start. -/
  chains : heads.ChainLaw registry NR

namespace ChainHeads

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {NR : GDetailedTrace Sig → Prop}

/-- **The impossible-chain closer as a forbidden pattern** of the traces that meet `NR`. -/
def pattern (c : ChainHeads registry NR) : ForbiddenPattern registry NR where
  name := "impossibleChain"
  check := LeafView.ignore (impossibleChain registry c.heads)
  sound hv hn _ h hreal := impossibleChain_sound registry c.law c.chains hv hn h hreal

/-- The table and its laws on the traces that meet anything stronger. -/
def weaken {NR' : GDetailedTrace Sig → Prop} (c : ChainHeads registry NR)
    (hw : ∀ dt, NR' dt → NR dt) : ChainHeads registry NR' :=
  ⟨c.heads, c.law, c.chains.weaken hw⟩

/-- **A registry whose deconstruction rules conclude open subterms** (`chainSubtermsB`, decided
by the kernel) has the table that opens every position, on every trace. -/
def ofSubterms (h : chainSubtermsB registry (HeadTable.all Sig.toGTermSignature) = true) :
    ChainHeads registry NR :=
  ⟨HeadTable.all _, HeadTable.law_all _, chainLaw_of_subterms h NR⟩

end ChainHeads

end Tamalean.Metatheory
