module

public import Tamalean.Metatheory.Theories.Xor.Deduction
public import Tamalean.Metatheory.Proof.Checker.RedundancySlices

/-!
# Normal deduction under xor: the known terms are closed under `⊕`

For a registry over xor, the terms the attacker knows (as `KU` or as `KD`) are closed under `⊕`
by steps that meet the criterion of normal deduction: from a run that meets the criterion and
derives nothing twice, in which `a` and `b` are known, a block of such steps after which
`(a ⊕ b)↓` is known.  It is the theory's part of the criterion's elimination (`TheoryClosure`).
The argument is by the **leaves** of the known terms, read off the run:

* **the leaves of a known term** (`leaves`): a term whose `KD` the run first concludes by
  `d_xor_0` has the leaves of that step's two premises, and so has one whose `KU` it first
  concludes by `ku_xor` (and not as `KD`); `zero`, known only as `KU`, has none; every other
  known term is its own leaf.  A known term is the sum of its leaves (`leaves_spec`), and every
  leaf is known and is **extracted** (the run has its `KD`, which no `d_xor_0` of the run
  concludes) or has at most one summand (`Leaf`): `pub`, `gen_fresh` and the constructions of
  other symbols conclude no sum.  Where the run first concludes a term by a step that is not
  `d_xor_0`, no `d_xor_0` of it concludes the term, since the run derives nothing twice.
* **the sum of a list of leaves is made known** (`sumBlock`, by induction on the list): where
  it is known, nothing; where it is `zero`, `ku_zero`.  Otherwise take a summand `σ` of it and a
  leaf `ℓ` of the list with `σ` among its summands (one exists: `σ` is a summand of an odd number
  of them).  The sum `v` of the other leaves is made known first.  `σ` is no summand of `v`, and
  `v` is not `zero` (the sum would be `ℓ`, which is known); then:
  - if `v` and `ℓ` share no summand, `ku_xor(v, ℓ)`, after a `coerce` of each that the run has
    only as `KD`: a normal application;
  - if they share one, `ℓ` has two summands (`σ` and that one), so it is extracted, and
    `d_xor_0(ℓ, v)` (after a `coerce` of `v` if needed) is admitted: a common summand, and `σ`
    kept.  No xor deconstruction of the run concluded `KD ℓ`: none before the block, since `ℓ` is
    extracted, and none in it, since every `d_xor_0` the block emits concludes a term that was
    not known.
* **at `⊕`** (`closureBlock`): the sum of the leaves of `a` and of `b`; **at `zero`**, `ku_zero`.

Every leaf stays a leaf of the growing run, so the induction runs on it.  The argument is
Tamarin's normal message deduction for xor (CSF'18, Theorem 1), which proves the closure by
another induction (its Lemma 3); this one reads the run instead.

The closure is proved locally (`Local.localClosure`): from what it reads of a registry at xor's
two symbols (`Local`), for any tests that agree with xor's there and whose other steps land off
xor's layer, so that it is xor's slice next to other theories.  A construction at another symbol
that concluded a known term then concluded an atom.  `DeductionRequirements registry xr zr` is
what a registry over xor alone must satisfy, and `closure` the result.  The blocks are data,
which the kernel evaluates in the criterion's elimination; the recursions take their fuel from
the run's length and the leaves' number.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff concluded_of_mem)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What normal deduction needs of a registry over xor at `xr`, `zr`**:

* normal construction's requirements (`normal`), whose Boolean part the kernel decides;
* the carrier's normal forms as normal deduction reads them (`carrier`: `DeductionCarrier`);
* the theory symbols are `⊕` and `zero`, with their arities (`symbols`, decided by the kernel);
* every rule that reads `KD` is `coerce`, a deconstruction rule of a theory
  symbol, or a destruction whose walk is closed (`readers`, decided by the kernel). -/
structure DeductionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (xr zr : Sig.FunSym) : Type where
  normal : NormalConstruction.Requirements registry
  carrier : DeductionCarrier registry.theory xr zr
  symbols : symbolsOkB xr zr normal.inT = true
  readers : registry.rules.all (NormalDeduction.readerOkB registry normal.inT) = true

/-- **The two symbols of xor are constructors**: what the attacker's steps at them need, to be
steps of the default attacker's rules. -/
structure Constructors (xr zr : Sig.FunSym) : Prop where
  xor : Sig.isDestructor xr = false
  zero : Sig.isDestructor zr = false

/-- xor's tests, for its two symbols alone: what a slice of xor reads. -/
abbrev localTests (xr zr : Sig.FunSym) : TheoryDeduction Sig := deduction xr zr (xorSymbols xr zr)

open Tamalean.Engine.KnowledgeInvariant in
/-- **What xor's closures read of a registry**: the carrier's normal forms at `xr` and `zr`
(`CancelCarrier`), the registry's shape and fresh names' payload, `coerce` and `d_xor_0`, and the
two symbols, constructors with their arities and not argument-wise.  Nothing about other symbols,
so a registry with other theories next to xor has it. -/
structure Local (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (xr zr : Sig.FunSym) : Prop where
  carrier : CancelCarrier registry.theory xr zr
  split : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys
  payload : registry.freshPayloadCheck = true
  coerce : AttackerRules.coerce Sig ∈ registry.rules
  constructors : Constructors xr zr
  arity_xor : Sig.funArity xr = 2
  arity_zero : Sig.funArity zr = 0
  kdXor : AttackerRules.kdTheory Sig xr 0 constructors.xor ∈ registry.rules
  argwise : registry.theory.argwise xr = false

/-! ## Sums of lists -/

/-- The sum of a list of terms, in normal form. -/
def xsum (T : GTheory Sig) (xr zr : Sig.FunSym) : List Sig.GTerm → Sig.GTerm
  | [] => .func zr []
  | x :: xs => T.normTerm (.func xr [x, xsum T xr zr xs])

/-- The number of times `u` is a summand of a term of the list. -/
def xcountL (xr zr : Sig.FunSym) (u : Sig.GTerm) (L : List Sig.GTerm) : Nat :=
  (L.map fun x => (xflat xr zr x).count u).sum

section CountL

variable {xr zr : Sig.FunSym} {u : Sig.GTerm}

theorem xcountL_nil : xcountL xr zr u [] = 0 := rfl

theorem xcountL_cons (x : Sig.GTerm) (L : List Sig.GTerm) :
    xcountL xr zr u (x :: L) = (xflat xr zr x).count u + xcountL xr zr u L := by
  simp [xcountL]

theorem xcountL_append (L M : List Sig.GTerm) :
    xcountL xr zr u (L ++ M) = xcountL xr zr u L + xcountL xr zr u M := by
  simp [xcountL, List.map_append, List.sum_append]

theorem xcountL_perm {L M : List Sig.GTerm} (h : L.Perm M) :
    xcountL xr zr u L = xcountL xr zr u M :=
  (h.map _).sum_nat

/-- No term of the list has the summand: it is no summand of the list. -/
theorem xcountL_eq_zero {L : List Sig.GTerm} (h : ∀ x ∈ L, u ∉ xflat xr zr x) :
    xcountL xr zr u L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
      rw [xcountL_cons, List.count_eq_zero.mpr (h x (List.mem_cons_self ..)),
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

end CountL

namespace CancelCarrier

variable {T : GTheory Sig} {xr zr : Sig.FunSym} (h : CancelCarrier T xr zr)
include h

theorem xsum_normal : ∀ L : List Sig.GTerm, T.normTerm (xsum T xr zr L) = xsum T xr zr L
  | [] => h.zero_normal
  | _ :: _ => T.normTerm_idempotent _

/-- **The summands of the sum of a list of normal forms**: a summand's multiplicity is its
number of occurrences among the terms' summands, modulo 2. -/
theorem count_xsum : ∀ {L : List Sig.GTerm}, (∀ x ∈ L, T.normTerm x = x) → ∀ u,
    (xflat xr zr (xsum T xr zr L)).count u = xcountL xr zr u L % 2
  | [], _, u => by
      show (xflat xr zr (.func zr [] : Sig.GTerm)).count u = 0 % 2
      rw [show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero]
      rfl
  | x :: xs, hL, u => by
      have ih := count_xsum (L := xs) (fun y hy => hL y (List.mem_cons_of_mem _ hy)) u
      show (xflat xr zr (T.normTerm (.func xr [x, xsum T xr zr xs]))).count u = _
      rw [h.count_xor (hL x (List.mem_cons_self ..)) (h.xsum_normal xs), ih, xcountL_cons]
      omega

/-- **Two normal forms with the same summands modulo 2 are one.** -/
theorem eq_of_count_mod {s t : Sig.GTerm} (hs : T.normTerm s = s) (ht : T.normTerm t = t)
    (hc : ∀ u, (xflat xr zr s).count u % 2 = (xflat xr zr t).count u % 2) : s = t :=
  h.ext_count hs ht fun u => by
    have h₁ := h.count_le_one hs u
    have h₂ := h.count_le_one ht u
    have := hc u
    omega

end CancelCarrier

/-! ## Leaves -/

/-- The steps before the first step of a run that concludes `f`, and that step. -/
def firstConcluding (f : GFact Sig) : GDetailedTrace Sig → Option (GDetailedTrace Sig × GStep Sig)
  | [] => none
  | a :: rest =>
      if f ∈ a.conclusion then some ([], a)
      else (firstConcluding f rest).map fun p => (a :: p.1, p.2)

theorem firstConcluding_some {f : GFact Sig} :
    ∀ {dt pre : GDetailedTrace Sig} {a : GStep Sig}, firstConcluding f dt = some (pre, a) →
      ∃ rest, dt = pre ++ a :: rest ∧ f ∈ a.conclusion ∧ ∀ b ∈ pre, f ∉ b.conclusion
  | [], _, _, h => by cases h
  | b :: rest, pre, a, h => by
      unfold firstConcluding at h
      split at h
      · rename_i hb
        cases h
        exact ⟨rest, rfl, hb, by simp⟩
      · rename_i hb
        obtain ⟨⟨pre', a'⟩, hp, hpa⟩ := Option.map_eq_some_iff.mp h
        cases hpa
        obtain ⟨rest', rfl, hc, hpre⟩ := firstConcluding_some hp
        refine ⟨rest', rfl, hc, fun c hc' => ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hb
        · exact hpre c hc'

theorem firstConcluding_none {f : GFact Sig} :
    ∀ {dt : GDetailedTrace Sig}, firstConcluding f dt = none → ∀ b ∈ dt, f ∉ b.conclusion
  | [], _, _, hb => by cases hb
  | a :: rest, h, b, hb => by
      unfold firstConcluding at h
      split at h
      · cases h
      · rename_i ha
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact firstConcluding_none (Option.map_eq_none_iff.mp h) b hb

/-- **The leaves of a known term**, read off the run `dt` with the fuel `n`: a term whose `KD`
the run first concludes by `d_xor_0` has the leaves of the step's two premises; one the run does
not have as `KD`: none for `zero`, and the leaves of the two premises of a `ku_xor` that first
concludes its `KU`; every other term is its own leaf. -/
def leavesAux (T : GTheory Sig) (xr zr : Sig.FunSym) :
    Nat → GDetailedTrace Sig → Sig.GTerm → List Sig.GTerm
  | 0, _, u => [u]
  | n + 1, dt, u =>
      match firstConcluding (.KD u) dt with
      | some (pre, a) =>
          if a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig xr 0 then
            leavesAux T xr zr n pre (T.normTerm (a.valuation ⟨0⟩)) ++
              leavesAux T xr zr n pre (T.normTerm (a.valuation ⟨1⟩))
          else [u]
      | none =>
          if u = .func zr [] then []
          else
            match firstConcluding (.KU u) dt with
            | some (pre, a) =>
                if a.lawfulRule.rule = AttackerRules.kuApplyRule Sig xr then
                  leavesAux T xr zr n pre (T.normTerm (a.valuation ⟨0⟩)) ++
                    leavesAux T xr zr n pre (T.normTerm (a.valuation ⟨1⟩))
                else [u]
            | none => [u]

/-- The leaves of a known term of a run. -/
def leaves (T : GTheory Sig) (xr zr : Sig.FunSym) (dt : GDetailedTrace Sig) (u : Sig.GTerm) :
    List Sig.GTerm :=
  leavesAux T xr zr dt.length dt u

/-- **A leaf of a run**: a known normal form that the run has as `KD` concluded by no xor
deconstruction of the run (an **extracted** term), or that has at most one summand. -/
def Leaf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (xr zr : Sig.FunSym) (dt : GDetailedTrace Sig)
    (t : GState Sig) (ℓ : Sig.GTerm) : Prop :=
  registry.theory.normTerm ℓ = ℓ ∧ Known t ℓ ∧
    ((GFact.KD ℓ ∈ t.persistent ∧ ∀ a ∈ dt,
        a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig xr 0 → GFact.KD ℓ ∉ a.conclusion) ∨
      (xflat xr zr ℓ).length ≤ 1)

/-! ## The blocks -/

section Blocks

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {xr zr : Sig.FunSym} (K : Constructors xr zr)

/-- `ku_xor(a, b)`. -/
def kuXor (a b : Sig.GTerm) : GStep Sig := kuStep registry xr K.xor [a, b]

/-- `ku_zero`. -/
def kuZero : GStep Sig := kuStep registry zr K.zero []

/-- `d_xor_0(t, k)`: from `KD t` and `KU k`. -/
def dXor (t k : Sig.GTerm) : GStep Sig := deconstructionStep registry xr 0 K.xor [t, k]

/-- **The block that makes the sum of a list of leaves known**, after the run `cur`, with the
fuel `n`: nothing where the sum is known, `ku_zero` where it is `zero`; otherwise the sum `v` of
the list without a leaf `ℓ` that has the first summand of the sum, then `ku_xor(v, ℓ)` where `v`
and `ℓ` share no summand, and `d_xor_0(ℓ, v)` where they share one. -/
def sumBlock : Nat → GDetailedTrace Sig → List Sig.GTerm → GDetailedTrace Sig
  | 0, cur, _ => if knownIn cur (.func zr []) then [] else [kuZero registry K]
  | n + 1, cur, L =>
      if knownIn cur (xsum registry.theory xr zr L) then []
      else if xsum registry.theory xr zr L = .func zr [] then [kuZero registry K]
      else
        match (xflat xr zr (xsum registry.theory xr zr L)).head? with
        | none => []
        | some σ =>
            match L.find? (fun ℓ => (xflat xr zr ℓ).contains σ) with
            | none => []
            | some ℓ =>
                if disjointSums xr zr (xsum registry.theory xr zr (L.erase ℓ)) ℓ then
                  sumBlock n cur (L.erase ℓ) ++
                    (coerceTo registry (cur ++ sumBlock n cur (L.erase ℓ))
                        (xsum registry.theory xr zr (L.erase ℓ)) ++
                      (coerceTo registry (cur ++ sumBlock n cur (L.erase ℓ)) ℓ ++
                        [kuXor registry K (xsum registry.theory xr zr (L.erase ℓ)) ℓ]))
                else
                  sumBlock n cur (L.erase ℓ) ++
                    (coerceTo registry (cur ++ sumBlock n cur (L.erase ℓ))
                        (xsum registry.theory xr zr (L.erase ℓ)) ++
                      [dXor registry K ℓ (xsum registry.theory xr zr (L.erase ℓ))])

/-- **The block of the closure**, by the symbol: at `⊕`, the sum of the leaves of the two
arguments; at `zero`, `ku_zero`. -/
def closureBlock (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) :
    GDetailedTrace Sig :=
  match args with
  | [a, b] =>
      if g = xr then
        sumBlock registry K
          (leaves registry.theory xr zr acc a ++ leaves registry.theory xr zr acc b).length acc
          (leaves registry.theory xr zr acc a ++ leaves registry.theory xr zr acc b)
      else []
  | [] => if g = zr then [kuZero registry K] else []
  | _ => []

end Blocks

/-! ## Runs and the steps that derive -/

section Runs

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- A run of `pre ++ a :: rest` runs `pre`, then `a`. -/
theorem runSplit {pre rest : GDetailedTrace Sig} {a : GStep Sig} {t : GState Sig}
    (h : GSteps registry initialState (pre ++ a :: rest) t) :
    ∃ s₁ s₂, GSteps registry initialState pre s₁ ∧ GTransition registry s₁ a s₂ := by
  obtain ⟨s₁, s₂, hpre, htr⟩ := h.decompose (i := pre.length) (by simp)
  refine ⟨s₁, s₂, ?_, ?_⟩
  · simpa using hpre
  · simpa using htr

/-- A persistent fact of a run's prefix is a fact of the run. -/
theorem persistentPrefix {pre suf : GDetailedTrace Sig} {s₁ t : GState Sig}
    (hpre : GSteps registry initialState pre s₁)
    (hdt : GSteps registry initialState (pre ++ suf) t) {f : GFact Sig}
    (hf : f ∈ s₁.persistent) (hp : f.isPersistent = true) : f ∈ t.persistent := by
  obtain ⟨c, hc, hcf⟩ := concluded_of_mem hpre (GState.mem_def.mpr (.inr hf))
  exact hdt.concluded_mem (List.mem_append_left _ hc) hcf hp

/-- Two steps of a run that derives nothing twice, one in a prefix and one after it. -/
theorem mergedPair_of_mem {P : GFact Sig → Bool} {pre suf : GDetailedTrace Sig}
    (h : MergedBy P (pre ++ suf)) {a b : GStep Sig} (ha : a ∈ pre) (hb : b ∈ suf) :
    MergedPair P a b := by
  unfold MergedBy PairwiseOrdered at h
  exact (List.pairwise_append.mp h).2.2 a ha b hb

end Runs

section Derives

variable {st : GStep Sig} {xr : Sig.FunSym}

/-- An xor deconstruction derives what it concludes. -/
theorem derives_of_dXor (hr : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig xr 0)
    {f : GFact Sig} (hf : f ∈ st.conclusion) : st.Derives f := by
  refine ⟨hf, fun g hg => ?_, by simp [deconstruction_label hr]⟩
  rw [deconstruction_mem_conclusion hr] at hg hf
  rw [hg, hf]

/-- A construction derives what it concludes. -/
theorem derives_of_construction {g : Sig.FunSym}
    (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) {f : GFact Sig}
    (hf : f ∈ st.conclusion) : st.Derives f := by
  refine ⟨hf, fun f' hf' => ?_, construction_label_isKU hr⟩
  rw [construction_mem_conclusion hr] at hf hf'
  rw [hf, hf']

end Derives

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}
  (C : Local registry xr zr)

include C in
theorem ok : SymbolsOk xr zr (xorSymbols xr zr) := symbolsOk_xorSymbols C.arity_xor C.arity_zero

include C in
theorem kuApply_mem {g : Sig.FunSym} (hg : Sig.isDestructor g = false) :
    AttackerRules.kuApply Sig g hg ∈ registry.rules := by
  obtain ⟨axioms, ps, thys, hs⟩ := C.split
  exact kuApply_mem_of_split hs hg

/-- **A construction at a symbol other than xor's concludes a term off xor's layer**, on a run
that meets tests landing off it there. -/
theorem offLayer_of_landsOff {D : TheoryDeduction Sig}
    (hl : D.LandsOff registry.theory (localTests xr zr)) {dt : GDetailedTrace Sig}
    {t : GState Sig} (hdt : GSteps registry initialState dt t) (hnd : normalDeduction D dt)
    {st : GStep Sig} (hst : st ∈ dt) {g : Sig.FunSym} (hgd : Sig.isDestructor g = false)
    (hgX : xorSymbols xr zr g = false) (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    onLayer (xorSymbols xr zr)
      (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) = false := by
  have hth : st.theory = registry.theory := hdt.step_theory st hst
  have h := hl g hgd hgX ((constructionArgs st.valuation g).map registry.theory.normTerm)
    (by simp [constructionArgs])
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact registry.theory.normTerm_idempotent b)
    (fun hDg => by
      have := (hnd.1 st hst).1 g hDg hr
      rwa [hth] at this)
  rwa [registry.theory.normFunc_congr g _ (constructionArgs st.valuation g)
    (by simp [registry.theory.normTerm_idempotent])] at h

/-! ## Leaves -/

/-- **A leaf of a prefix is a leaf of the run**, on a run that derives no `KD` twice: an xor
deconstruction after the prefix that concluded `KD ℓ` would derive it again. -/
theorem Leaf.lift {pre suf : GDetailedTrace Sig} {s₁ t : GState Sig}
    (hpre : GSteps registry initialState pre s₁)
    (hdt : GSteps registry initialState (pre ++ suf) t)
    (honce : MergedBy GFact.isKD (pre ++ suf)) {ℓ : Sig.GTerm}
    (h : Leaf registry xr zr pre s₁ ℓ) : Leaf registry xr zr (pre ++ suf) t ℓ := by
  obtain ⟨hn, hk, hl⟩ := h
  refine ⟨hn, hk.imp (fun h => persistentPrefix hpre hdt h rfl)
    (fun h => persistentPrefix hpre hdt h rfl), hl.imp_left fun ⟨hKD, hcl⟩ => ⟨?_, ?_⟩⟩
  · exact persistentPrefix hpre hdt hKD rfl
  · intro a ha hr hc
    rcases List.mem_append.mp ha with ha | ha
    · exact hcl a ha hr hc
    · obtain ⟨c, hc', hcf⟩ := concluded_of_mem hpre (GState.mem_def.mpr (.inr hKD))
      exact mergedPair_of_mem honce hc' ha _ hc rfl (derives_of_dXor hr hc) hcf

include C in
/-- **What the leaves of a known term are**: the term is the sum of its leaves, and each is a
leaf of the run. -/
theorem leavesAux_spec {D : TheoryDeduction Sig}
    (hl : D.LandsOff registry.theory (localTests xr zr)) :
    ∀ (n : Nat) (dt : GDetailedTrace Sig) {t : GState Sig} (u : Sig.GTerm),
    dt.length ≤ n → GSteps registry initialState dt t → DerivedOnce dt → normalDeduction D dt →
    Known t u →
    (∀ x, (xflat xr zr u).count x % 2 =
      xcountL xr zr x (leavesAux registry.theory xr zr n dt u) % 2) ∧
    ∀ ℓ ∈ leavesAux registry.theory xr zr n dt u, Leaf registry xr zr dt t ℓ
  | 0, dt, t, u, hlen, hdt, _, _, hk => by
      obtain rfl : dt = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      exfalso
      rcases hk with hk | hk <;>
        · obtain ⟨c, hc, -⟩ := concluded_of_mem hdt (GState.mem_def.mpr (.inr hk))
          cases hc
  | n + 1, dt, t, u, hlen, hdt, honce, hnd, hk => by
      have hT := C.carrier
      have hu : registry.theory.normTerm u = u := Known.normal hdt hk
      -- a term is its own leaf
      have self : ∀ (hl : Leaf registry xr zr dt t u),
          (∀ x, (xflat xr zr u).count x % 2 = xcountL xr zr x [u] % 2) ∧
            ∀ ℓ ∈ [u], Leaf registry xr zr dt t ℓ :=
        fun hl => ⟨fun x => by rw [xcountL_cons, xcountL_nil, Nat.add_zero],
          fun ℓ hℓ => by rw [List.mem_singleton.mp hℓ]; exact hl⟩
      -- the leaves of the two premises of a step, as those of its conclusion
      have premises : ∀ {pre rest : GDetailedTrace Sig} {a : GStep Sig} {s₁ : GState Sig},
          dt = pre ++ a :: rest → GSteps registry initialState pre s₁ →
          a.theory = registry.theory →
          u = registry.theory.normTerm (.func xr [registry.theory.normTerm (a.valuation ⟨0⟩),
            registry.theory.normTerm (a.valuation ⟨1⟩)]) →
          Known s₁ (registry.theory.normTerm (a.valuation ⟨0⟩)) →
          Known s₁ (registry.theory.normTerm (a.valuation ⟨1⟩)) →
          (∀ x, (xflat xr zr u).count x % 2 = xcountL xr zr x
              (leavesAux registry.theory xr zr n pre (registry.theory.normTerm (a.valuation ⟨0⟩)) ++
                leavesAux registry.theory xr zr n pre
                  (registry.theory.normTerm (a.valuation ⟨1⟩))) % 2) ∧
            ∀ ℓ ∈ leavesAux registry.theory xr zr n pre
                (registry.theory.normTerm (a.valuation ⟨0⟩)) ++
              leavesAux registry.theory xr zr n pre (registry.theory.normTerm (a.valuation ⟨1⟩)),
              Leaf registry xr zr dt t ℓ := by
        intro pre rest a s₁ hsplit hpre _ hueq hk₀ hk₁
        subst hsplit
        have hlen' : pre.length ≤ n := by simp at hlen; omega
        have honce' : DerivedOnce pre :=
          ⟨honce.1.sublist (List.sublist_append_left _ _),
            honce.2.sublist (List.sublist_append_left _ _)⟩
        have hnd' : normalDeduction D pre := hnd.sublist (List.sublist_append_left _ _)
        obtain ⟨c₀, l₀⟩ := leavesAux_spec hl n pre _ hlen' hpre honce' hnd' hk₀
        obtain ⟨c₁, l₁⟩ := leavesAux_spec hl n pre _ hlen' hpre honce' hnd' hk₁
        refine ⟨fun x => ?_, fun ℓ hℓ => ?_⟩
        · rw [hueq, hT.count_xor (registry.theory.normTerm_idempotent _)
            (registry.theory.normTerm_idempotent _), xcountL_append]
          have := c₀ x
          have := c₁ x
          omega
        · rcases List.mem_append.mp hℓ with hℓ | hℓ
          · exact Leaf.lift hpre hdt honce.2 (l₀ ℓ hℓ)
          · exact Leaf.lift hpre hdt honce.2 (l₁ ℓ hℓ)
      unfold leavesAux
      cases hfd : firstConcluding (GFact.KD u) dt with
      | some p =>
          obtain ⟨pre, a⟩ := p
          obtain ⟨rest, hsplit, hca, hfirst⟩ := firstConcluding_some hfd
          simp only []
          split
          · -- `d_xor_0` concluded `KD u` first: the leaves of its two premises
            rename_i hr
            obtain ⟨s₁, s₂, hpre, htr⟩ := runSplit (hsplit ▸ hdt)
            have hth : a.theory = registry.theory := htr.theory_eq
            have har := C.ok.arity_xor
            have hKD₀ := htr.persistent_premise
              (deconstruction_mem_premise hr (k := 0) (by rw [har]; exact Nat.two_pos)) rfl
            have hKU₁ := htr.persistent_premise
              (deconstruction_mem_premise hr (k := 1) (by rw [har]; exact Nat.one_lt_two)) rfl
            simp only [↓reduceIte, hth, Nat.one_ne_zero] at hKD₀ hKU₁
            refine premises hsplit hpre hth ?_ (.inr hKD₀) (.inl hKU₁)
            rw [deconstruction_mem_conclusion hr, hth, GFact.KD.injEq] at hca
            rw [hca]
            refine registry.theory.normFunc_congr xr _ _ ?_
            simp [constructionArgs, har, List.range_succ, registry.theory.normTerm_idempotent]
          · -- another step concluded `KD u` first: no `d_xor_0` concludes it
            rename_i hr
            refine self (⟨hu, hk, .inl ⟨?_, fun b hb hrb hcb => ?_⟩⟩)
            · exact hdt.concluded_mem (hsplit ▸ List.mem_append_right _ (List.mem_cons_self ..))
                hca rfl
            · rw [hsplit] at hb honce
              rcases List.mem_append.mp hb with hb | hb
              · exact hfirst b hb hcb
              · rcases List.mem_cons.mp hb with rfl | hb
                · exact hr hrb
                · have hpair : MergedPair GFact.isKD a b := by
                    have h2 := honce.2
                    unfold MergedBy PairwiseOrdered at h2
                    exact (List.pairwise_cons.mp (List.pairwise_append.mp h2).2.1).1 b hb
                  exact hpair _ hcb rfl (derives_of_dXor hrb hcb) hca
      | none =>
          have hKDn : GFact.KD u ∉ t.persistent := fun h => by
            obtain ⟨c, hc, hcf⟩ := concluded_of_mem hdt (GState.mem_def.mpr (.inr h))
            exact firstConcluding_none hfd c hc hcf
          have hKU : GFact.KU u ∈ t.persistent := hk.resolve_right hKDn
          simp only []
          split
          · -- `zero` has no leaf
            rename_i hz
            refine ⟨fun x => ?_, fun _ h => absurd h List.not_mem_nil⟩
            rw [hz, show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero]
            rfl
          · rename_i hz
            cases hfu : firstConcluding (GFact.KU u) dt with
            | none =>
                exfalso
                obtain ⟨c, hc, hcf⟩ := concluded_of_mem hdt (GState.mem_def.mpr (.inr hKU))
                exact firstConcluding_none hfu c hc hcf
            | some p =>
                obtain ⟨pre, a⟩ := p
                obtain ⟨rest, hsplit, hca, hfirst⟩ := firstConcluding_some hfu
                simp only []
                split
                · -- `ku_xor` concluded `KU u` first: the leaves of its two premises
                  rename_i hr
                  obtain ⟨s₁, s₂, hpre, htr⟩ := runSplit (hsplit ▸ hdt)
                  have hth : a.theory = registry.theory := htr.theory_eq
                  have har := C.ok.arity_xor
                  have hKU₀ := htr.persistent_premise
                    (construction_mem_premise hr (k := 0) (by rw [har]; exact Nat.two_pos)) rfl
                  have hKU₁ := htr.persistent_premise
                    (construction_mem_premise hr (k := 1) (by rw [har]; exact Nat.one_lt_two)) rfl
                  rw [hth] at hKU₀ hKU₁
                  refine premises hsplit hpre hth ?_ (.inl hKU₀) (.inl hKU₁)
                  rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hca
                  rw [hca]
                  refine registry.theory.normFunc_congr xr _ _ ?_
                  simp [constructionArgs, har, List.range_succ,
                    registry.theory.normTerm_idempotent]
                · -- another step concluded `KU u` first: a term with one summand
                  rename_i hr
                  refine self ⟨hu, hk, .inr ?_⟩
                  rcases ku_only_cases_of C.split C.payload hdt hKU hKDn with
                    ⟨c, rfl⟩ | ⟨m, rfl⟩ | ⟨st, hst, g, hgd, hrg, hstT, hug, -⟩
                  · rw [xflat_atom (isAtom_const c)]; exact Nat.le_refl _
                  · rw [xflat_atom (isAtom_fresh m)]; exact Nat.le_refl _
                  · cases hgT : xorSymbols xr zr g with
                    | false =>
                        rw [C.ok.xflat_offLayer (by
                          rw [hug]; exact offLayer_of_landsOff hl hdt hnd hst hgd hgT hrg)]
                        exact Nat.le_refl _
                    | true =>
                        exfalso
                        rcases C.ok.only g hgT with rfl | rfl
                        · -- a `ku_xor` concluded it, after the first step: it derived it again
                          have hcst : GFact.KU u ∈ st.conclusion := by
                            rw [construction_mem_conclusion hrg, hstT, hug]
                          rw [hsplit] at hst honce
                          rcases List.mem_append.mp hst with hst | hst
                          · exact hfirst st hst hcst
                          · rcases List.mem_cons.mp hst with rfl | hst
                            · exact hr hrg
                            · have hpair : MergedPair GFact.isKU a st := by
                                have h1 := honce.1
                                unfold MergedBy PairwiseOrdered at h1
                                exact (List.pairwise_cons.mp
                                  (List.pairwise_append.mp h1).2.1).1 st hst
                              exact hpair _ hcst rfl (derives_of_construction hrg hcst) hca
                        · -- `ku_zero` concludes `zero`
                          apply hz
                          rw [hug]
                          have : constructionArgs st.valuation g = [] := by
                            simp [constructionArgs, C.ok.arity_zero]
                          rw [this]
                          exact C.carrier.zero_normal

include C in
theorem leaves_spec {D : TheoryDeduction Sig} (hl : D.LandsOff registry.theory (localTests xr zr))
    {dt : GDetailedTrace Sig} {t : GState Sig} {u : Sig.GTerm}
    (hdt : GSteps registry initialState dt t) (honce : DerivedOnce dt) (hnd : normalDeduction D dt)
    (hk : Known t u) :
    (∀ x, (xflat xr zr u).count x % 2 =
      xcountL xr zr x (leaves registry.theory xr zr dt u) % 2) ∧
    ∀ ℓ ∈ leaves registry.theory xr zr dt u, Leaf registry xr zr dt t ℓ :=
  C.leavesAux_spec hl dt.length dt u (Nat.le_refl _) hdt honce hnd hk

/-! ## The steps, and what each extends -/

/-- **`ku_xor(a, b)`**, for a sum of two normal forms that is normal. -/
theorem kuXor_extends {D : TheoryDeduction Sig} (hD : D.AgreesOn (localTests xr zr))
    {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcrit : normalDeduction D cur) {a b : Sig.GTerm}
    (ha : registry.theory.normTerm a = a) (hb : registry.theory.normTerm b = b)
    (hKa : GFact.KU a ∈ t.persistent) (hKb : GFact.KU b ∈ t.persistent)
    (hn : xorNormal xr zr a b = true) :
    ∃ t', Extends registry D cur t [kuXor registry C.constructors a b] t' ∧
      GFact.KU (registry.theory.normTerm (.func xr [a, b])) ∈ t'.persistent :=
  Extends.construction (D := D) (C.kuApply_mem C.constructors.xor)
    hcrit (args := [a, b]) (by simp [C.ok.arity_xor])
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rwa [ha]
      · rwa [hb])
    (fun _ => by
      rw [hD.normalApp xr (by simp [localTests, deduction, xorSymbols])]
      change normalApp xr zr xr [registry.theory.normTerm a, registry.theory.normTerm b] = true
      rw [ha, hb]
      simpa [normalApp] using hn)

/-- **`ku_zero`.** -/
theorem kuZero_extends {D : TheoryDeduction Sig} (hD : D.AgreesOn (localTests xr zr))
    {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcrit : normalDeduction D cur) :
    ∃ t', Extends registry D cur t [kuZero registry C.constructors] t' ∧
      GFact.KU (.func zr []) ∈ t'.persistent := by
  obtain ⟨t', ext, hKU⟩ := Extends.construction (D := D) (C.kuApply_mem C.constructors.zero)
    hcrit (args := []) (by simp [C.ok.arity_zero]) (by simp)
    (fun _ => by rw [hD.normalApp zr (by simp [localTests, deduction, xorSymbols])]; rfl)
  rw [C.carrier.zero_normal] at hKU
  exact ⟨t', ext, hKU⟩

/-- **`d_xor_0(t, k)`**, for a normal sum `t` the run has as `KD`, which no xor deconstruction
of the run concluded, and a normal key `k` the run has as `KU` that `admitsKey`. -/
theorem dXor_extends {D : TheoryDeduction Sig} (hD : D.AgreesOn (localTests xr zr))
    {cur : GDetailedTrace Sig} {s : GState Sig}
    (hcrit : normalDeduction D cur) {t k : Sig.GTerm}
    (ht : registry.theory.normTerm t = t) (hk : registry.theory.normTerm k = k)
    (hKD : GFact.KD t ∈ s.persistent) (hKU : GFact.KU k ∈ s.persistent)
    (hadm : admitsKey xr zr t k = true)
    (hnf : ∀ a ∈ cur, a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig xr 0 →
      GFact.KD t ∉ a.conclusion) :
    ∃ s', Extends registry D cur s [dXor registry C.constructors t k] s' ∧
      GFact.KD (registry.theory.normTerm (.func xr [t, k])) ∈ s'.persistent := by
  have har := C.ok.arity_xor
  have hi : 0 < Sig.funArity xr := by rw [har]; exact Nat.two_pos
  refine Extends.deconstruction (D := D) C.kdXor hcrit (args := [t, k])
    (by simp [har]) hi
    (by
      intro j hj
      match j, hj with
      | 0, _ => simpa [ht] using hKD
      | 1, _ => simpa [hk] using hKU)
    (by
      rw [hD.admits xr (by simp [localTests, deduction, xorSymbols])]
      simp [deduction, admits, argVal, har, List.range_succ, ht, hk, hadm])
    (fun _ p hp hpg a ha hra => ?_)
  obtain ⟨-, hp1⟩ := TheoryDeduction.mem_notItself.mp ((hD.notFollows p (.inr (by
    rw [hpg]; simp [localTests, deduction, xorSymbols]))).mp hp)
  rw [← hp1, hpg] at hra
  have : registry.theory.normTerm (argVal [t, k] ⟨0⟩) = t := by simp [argVal, ht]
  rw [this]
  exact hnf a ha hra

/-- What `d_xor_0(t, k)` concludes. -/
theorem dXor_conclusion {t k u : Sig.GTerm}
    (h : GFact.KD u ∈ (dXor registry C.constructors t k).conclusion) :
    u = registry.theory.normTerm (.func xr [t, k]) := by
  have hr : (dXor registry C.constructors t k).lawfulRule.rule =
      AttackerRules.kdTheoryRule Sig xr 0 := rfl
  rw [deconstruction_mem_conclusion hr, GFact.KD.injEq] at h
  rw [h]
  change registry.theory.normTerm (.func xr (constructionArgs (argVal [t, k]) xr)) = _
  rw [constructionArgs_argVal (by simp [C.ok.arity_xor])]

/-- `coerce`, `ku_xor` and `ku_zero` are no xor deconstruction. -/
theorem not_dXor_of_coerceTo {cur : GDetailedTrace Sig} {v : Sig.GTerm} :
    ∀ a ∈ coerceTo registry cur v,
      a.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig xr 0 := by
  intro a ha hr
  unfold coerceTo at ha
  split at ha
  · cases ha
  · rw [List.mem_singleton.mp ha] at hr
    exact coerce_ne_kdTheoryRule hr

theorem not_dXor_of_kuStep {g : Sig.FunSym} {hg : Sig.isDestructor g = false}
    {args : List Sig.GTerm} :
    (kuStep registry g hg args).lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig xr 0 :=
  fun h => kdTheoryRule_ne_kuApplyRule h.symm

/-! ## The sum of a list of leaves -/

/-- **The sum of a list of leaves is made known**, after a run on which every term of the list
is a leaf, by a block that extends the run, every xor deconstruction of which concludes a term
that was not known. -/
theorem sumBlock_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn (localTests xr zr)) :
    ∀ (n : Nat) (L : List Sig.GTerm) {cur : GDetailedTrace Sig}
    {t : GState Sig}, L.length ≤ n → GSteps registry initialState cur t →
    normalDeduction D cur → (∀ ℓ ∈ L, Leaf registry xr zr cur t ℓ) →
    ∃ t', Extends registry D cur t (sumBlock registry C.constructors n cur L) t' ∧
      Known t' (xsum registry.theory xr zr L) ∧
      ∀ a ∈ sumBlock registry C.constructors n cur L,
        a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig xr 0 →
        ∀ u, GFact.KD u ∈ a.conclusion → ¬ Known t u
  | 0, L, cur, t, hlen, hcur, hcrit, _ => by
      obtain rfl : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      simp only [sumBlock]
      split
      · rename_i hkn
        exact ⟨t, Extends.refl hcrit t, (known_iff hcur).mpr hkn, fun _ h => absurd h
          List.not_mem_nil⟩
      · obtain ⟨t', ext, hKU⟩ := C.kuZero_extends hD (t := t) hcrit
        exact ⟨t', ext, .inl hKU, fun a ha hr => by
          rw [List.mem_singleton.mp ha] at hr; exact absurd hr not_dXor_of_kuStep⟩
  | n + 1, L, cur, t, hlen, hcur, hcrit, hL => by
      have hT := C.carrier
      have hidem := registry.theory.normTerm_idempotent
      have hLn : ∀ x ∈ L, registry.theory.normTerm x = x := fun x hx => (hL x hx).1
      have hw := hT.xsum_normal L
      simp only [sumBlock]
      split
      · rename_i hkn
        exact ⟨t, Extends.refl hcrit t, (known_iff hcur).mpr hkn, fun _ h => absurd h
          List.not_mem_nil⟩
      rename_i hkn
      have hkn' : ¬ Known t (xsum registry.theory xr zr L) := fun h =>
        hkn ((known_iff hcur).mp h)
      split
      · rename_i hz
        obtain ⟨t', ext, hKU⟩ := C.kuZero_extends hD (t := t) hcrit
        exact ⟨t', ext, .inl (hz ▸ hKU), fun a ha hr => by
          rw [List.mem_singleton.mp ha] at hr; exact absurd hr not_dXor_of_kuStep⟩
      rename_i hz
      -- the first summand of the sum, and a leaf that has it
      have hne := hT.xflat_ne_nil hw hz
      obtain ⟨σ, hσ⟩ : ∃ σ, (xflat xr zr (xsum registry.theory xr zr L)).head? = some σ := by
        cases hh : (xflat xr zr (xsum registry.theory xr zr L)) with
        | nil => exact absurd hh hne
        | cons c cs => exact ⟨c, rfl⟩
      have hσw : σ ∈ xflat xr zr (xsum registry.theory xr zr L) := List.mem_of_head? hσ
      have hσ1 : (xflat xr zr (xsum registry.theory xr zr L)).count σ = 1 := by
        have := List.count_pos_iff.mpr hσw
        have := hT.count_le_one hw σ
        omega
      have hodd : xcountL xr zr σ L % 2 = 1 := by
        rw [← hT.count_xsum hLn σ, hσ1]
      obtain ⟨ℓ, hℓf⟩ : ∃ ℓ, L.find? (fun ℓ => (xflat xr zr ℓ).contains σ) = some ℓ := by
        cases hf : L.find? (fun ℓ => (xflat xr zr ℓ).contains σ) with
        | some ℓ => exact ⟨ℓ, rfl⟩
        | none =>
            exfalso
            have h0 := xcountL_eq_zero (xr := xr) (zr := zr) (u := σ) (L := L) fun x hx hσx => by
              have := List.find?_eq_none.mp hf x hx
              simp [hσx] at this
            rw [h0] at hodd
            cases hodd
      simp only [hσ, hℓf]
      have hℓL : ℓ ∈ L := List.mem_of_find?_eq_some hℓf
      have hσℓ : σ ∈ xflat xr zr ℓ := by simpa using List.find?_some hℓf
      have hleaf := hL ℓ hℓL
      have hℓn := hleaf.1
      have hℓk := hleaf.2.1
      -- the sum of the other leaves first
      generalize hL' : L.erase ℓ = L' at *
      have hperm : L.Perm (ℓ :: L') := hL' ▸ List.perm_cons_erase hℓL
      have hlen' : L'.length ≤ n := by
        have := hperm.length_eq
        simp at this
        omega
      have hL'sub : ∀ x ∈ L', x ∈ L := fun x hx => hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx)
      obtain ⟨t₂, e₁, hKv, hdx₁⟩ := sumBlock_spec hD n L' hlen' hcur hcrit
        fun x hx => hL x (hL'sub x hx)
      generalize hv : xsum registry.theory xr zr L' = v at *
      have hvn : registry.theory.normTerm v = v := hv ▸ hT.xsum_normal L'
      -- the sum is `v ⊕ ℓ`
      have hcount : ∀ u, (xflat xr zr (xsum registry.theory xr zr L)).count u % 2 =
          ((xflat xr zr v).count u + (xflat xr zr ℓ).count u) % 2 := by
        intro u
        rw [hT.count_xsum hLn u, xcountL_perm hperm, xcountL_cons, ← hv,
          hT.count_xsum (fun x hx => hLn x (hL'sub x hx)) u]
        omega
      have hwvl : xsum registry.theory xr zr L = registry.theory.normTerm (.func xr [v, ℓ]) :=
        hT.eq_of_count_mod hw (hidem _) fun u => by
          rw [hcount u, hT.count_xor hvn hℓn]
          omega
      have hwlv : xsum registry.theory xr zr L = registry.theory.normTerm (.func xr [ℓ, v]) :=
        hT.eq_of_count_mod hw (hidem _) fun u => by
          rw [hcount u, hT.count_xor hℓn hvn]
          omega
      -- `σ` is no summand of `v`, and `v` is not `zero`
      have hσv : σ ∉ xflat xr zr v := by
        intro h
        have h₁ := hcount σ
        rw [hσ1, List.count_eq_one_of_mem (hT.xflat_nodup hvn) h,
          List.count_eq_one_of_mem (hT.xflat_nodup hℓn) hσℓ] at h₁
        cases h₁
      have hvz : v ≠ .func zr [] := by
        rintro rfl
        apply hkn'
        have : xsum registry.theory xr zr L = ℓ := hT.eq_of_count_mod hw hℓn fun u => by
          rw [hcount u, show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero]
          simp
        rw [this]
        exact hℓk
      have hℓz : ℓ ≠ .func zr [] := by
        rintro rfl
        rw [show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero] at hσℓ
        cases hσℓ
      -- `ℓ` is still a leaf after the block
      have hcur₁ := e₁.steps hcur
      have hleaf₁ : Leaf registry xr zr (cur ++ sumBlock registry C.constructors n cur L') t₂ ℓ := by
        refine ⟨hℓn, hℓk.mono e₁.le.2, hleaf.2.2.imp_left fun ⟨hKD, hcl⟩ => ⟨e₁.le.2 hKD, ?_⟩⟩
        intro a ha hr hc
        rcases List.mem_append.mp ha with ha | ha
        · exact hcl a ha hr hc
        · exact hdx₁ a ha hr ℓ hc hℓk
      split
      · -- no common summand: `ku_xor(v, ℓ)`
        rename_i hdisj
        obtain ⟨t₃, e₂, hKUv⟩ := coerceTo_extends (D := D) C.coerce hcur₁ hKv
          e₁.criterion (fun _ h => h)
        obtain ⟨t₄, e₃, hKUℓ⟩ := coerceTo_extends (D := D) C.coerce hcur₁
          (hℓk.mono e₁.le.2) e₂.criterion e₂.le.2
        obtain ⟨t₅, e₄, hKU⟩ := C.kuXor_extends hD e₃.criterion hvn hℓn (e₃.le.2 hKUv) hKUℓ
          (xorNormal_iff.mpr ⟨hvz, hℓz, disjointSums_iff.mp hdisj⟩)
        refine ⟨t₅, e₁.trans (e₂.trans (e₃.trans e₄)), .inl (hwvl ▸ hKU), ?_⟩
        intro a ha hr
        rcases List.mem_append.mp ha with ha | ha
        · exact hdx₁ a ha hr
        rcases List.mem_append.mp ha with ha | ha
        · exact absurd hr (not_dXor_of_coerceTo a ha)
        rcases List.mem_append.mp ha with ha | ha
        · exact absurd hr (not_dXor_of_coerceTo a ha)
        · rw [List.mem_singleton.mp ha] at hr
          exact absurd hr not_dXor_of_kuStep
      · -- a common summand: `ℓ` is extracted, and `d_xor_0(ℓ, v)` is admitted
        rename_i hdisj
        obtain ⟨x, hxv, hxℓ⟩ : ∃ x ∈ xflat xr zr v, x ∈ xflat xr zr ℓ := by
          by_contra hno
          exact hdisj (disjointSums_iff.mpr fun y hy hyl => hno ⟨y, hy, hyl⟩)
        have hxσ : x ≠ σ := fun h => hσv (h ▸ hxv)
        have hlen2 : ¬ (xflat xr zr ℓ).length ≤ 1 := by
          intro hle
          match hl : xflat xr zr ℓ, hle with
          | [], _ => rw [hl] at hσℓ; cases hσℓ
          | [y], _ =>
              rw [hl, List.mem_singleton] at hσℓ hxℓ
              exact hxσ (hxℓ.trans hσℓ.symm)
        obtain ⟨-, -, hl⟩ := hleaf₁
        obtain ⟨hKDℓ, hclℓ⟩ := hl.resolve_right hlen2
        obtain ⟨t₃, e₂, hKUv⟩ := coerceTo_extends (D := D) C.coerce hcur₁ hKv
          e₁.criterion (fun _ h => h)
        obtain ⟨t₄, e₃, hKD⟩ := C.dXor_extends hD e₂.criterion hℓn hvn (e₂.le.2 hKDℓ) hKUv
          (admitsKey_iff.mpr ⟨⟨x, hxℓ, hxv⟩, σ, hσℓ, hσv⟩)
          (fun a ha hr hc => by
            rcases List.mem_append.mp ha with ha | ha
            · exact hclℓ a ha hr hc
            · exact not_dXor_of_coerceTo a ha hr)
        refine ⟨t₄, e₁.trans (e₂.trans e₃), .inr (hwlv ▸ hKD), ?_⟩
        intro a ha hr u hu
        rcases List.mem_append.mp ha with ha | ha
        · exact hdx₁ a ha hr u hu
        rcases List.mem_append.mp ha with ha | ha
        · exact absurd hr (not_dXor_of_coerceTo a ha)
        · rw [List.mem_singleton.mp ha] at hu
          rw [C.dXor_conclusion hu, ← hwlv]
          exact hkn'

/-! ## The closure -/

include C in
/-- `closureBlock` closes the known terms under the symbols of xor, locally: for any tests that
agree with xor's at its symbols and land off its layer elsewhere. -/
theorem closureBlock_localSpec :
    LocalClosure.Spec registry (localTests xr zr) (closureBlock registry C.constructors) := by
  intro D hD hl acc t g args hacc hcrit honce hg hlen hargs hnew
  have hT := C.carrier
  rcases C.ok.only g hg with hgx | hgz
  · subst g
    rw [C.ok.arity_xor] at hlen
    match args, hlen, hargs, hnew with
    | [a, b], _, hargs, hnew =>
        simp only [closureBlock, ↓reduceIte]
        obtain ⟨ha, hKa⟩ := hargs a (by simp)
        obtain ⟨hb, hKb⟩ := hargs b (by simp)
        obtain ⟨ca, la⟩ := C.leaves_spec hl hacc honce hcrit hKa
        obtain ⟨cb, lb⟩ := C.leaves_spec hl hacc honce hcrit hKb
        generalize hL : leaves registry.theory xr zr acc a ++
          leaves registry.theory xr zr acc b = L
        have hLleaf : ∀ ℓ ∈ L, Leaf registry xr zr acc t ℓ := by
          intro ℓ hℓ
          rw [← hL] at hℓ
          rcases List.mem_append.mp hℓ with hℓ | hℓ
          · exact la ℓ hℓ
          · exact lb ℓ hℓ
        obtain ⟨t', ext, hK, -⟩ := C.sumBlock_spec hD L.length L (Nat.le_refl _) hacc hcrit hLleaf
        refine ⟨t', ext, ?_⟩
        have : xsum registry.theory xr zr L = registry.theory.normTerm (.func xr [a, b]) :=
          hT.eq_of_count_mod (hT.xsum_normal L) (registry.theory.normTerm_idempotent _)
            fun u => by
              rw [hT.count_xsum (fun x hx => (hLleaf x hx).1) u, hT.count_xor ha hb u, ← hL,
                xcountL_append]
              have := ca u
              have := cb u
              omega
        rwa [this] at hK
  · subst g
    rw [C.ok.arity_zero] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    simp only [closureBlock, ↓reduceIte]
    obtain ⟨t', ext, hK⟩ := C.kuZero_extends hD (t := t) hcrit
    exact ⟨t', ext, .inl (by rwa [C.carrier.zero_normal])⟩

include C in
/-- **The closure of the known terms under the symbols of xor, locally.** -/
def localClosure : LocalClosure registry (localTests xr zr) where
  exists_block := ⟨_, C.closureBlock_localSpec⟩

end Local

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}
  (C : DeductionRequirements registry xr zr)

/-- The theory's tests, for the registry's theory symbols. -/
abbrev tests : TheoryDeduction Sig := deduction xr zr C.normal.inT

theorem ok : SymbolsOk xr zr C.normal.inT := symbolsOk_of C.symbols

include C in
theorem xor_constructor : Sig.isDestructor xr = false := C.normal.not_destructor C.ok.xor
include C in
theorem zero_constructor : Sig.isDestructor zr = false := C.normal.not_destructor C.ok.zero

include C in
/-- The two symbols are constructors. -/
theorem constructors : Constructors xr zr := ⟨C.xor_constructor, C.zero_constructor⟩

include C in
/-- **What xor's closures read**, from a registry over xor. -/
theorem toLocal : Local registry xr zr where
  carrier := C.carrier.toCancelCarrier
  split := C.normal.split
  payload := C.normal.payload
  coerce := C.normal.coerce_mem
  constructors := C.constructors
  arity_xor := C.ok.arity_xor
  arity_zero := C.ok.arity_zero
  kdXor := C.normal.kdTheory_mem C.ok.xor C.xor_constructor (by rw [C.ok.arity_xor]; decide)
  argwise := C.normal.not_argwise C.ok.xor

/-- `xorSymbols` is the registry's theory symbols. -/
theorem inT_eq (g : Sig.FunSym) : C.normal.inT g = xorSymbols xr zr g := by
  cases h : C.normal.inT g with
  | true => rcases C.ok.only g h with rfl | rfl <;> simp [xorSymbols]
  | false =>
      have hx : g ≠ xr := by
        rintro rfl
        rw [C.ok.xor] at h
        cases h
      have hz : g ≠ zr := by
        rintro rfl
        rw [C.ok.zero] at h
        cases h
      simp [xorSymbols, hx, hz]

/-- The registry's tests agree with xor's local ones. -/
theorem agrees : C.tests.AgreesOn (localTests xr zr) where
  inT g h := by
    show C.normal.inT g = true
    rw [C.inT_eq]
    exact h
  normalApp _ _ := rfl
  admits _ _ := rfl
  notFollows _ _ := Iff.rfl

/-- The registry's tests land off xor's layer elsewhere: the other constructors keep their roots
off it. -/
theorem landsOff : C.tests.LandsOff registry.theory (localTests xr zr) := by
  intro g hgd hgX args _ _ _
  have hgT : C.normal.inT g = false := by rw [C.inT_eq]; exact hgX
  have h := (C.normal.roots g hgd hgT args).1
  have hlay : ∀ t : Sig.GTerm, onLayer C.normal.inT t = onLayer (xorSymbols xr zr) t := by
    intro t; cases t <;> simp [onLayer, C.inT_eq]
  change onLayer (xorSymbols xr zr) _ = false
  rw [← hlay]
  exact h

/-- `closureBlock` closes the known terms under the symbols of xor. -/
theorem closureBlock_spec :
    TheoryClosure.Spec registry C.tests (closureBlock registry C.constructors) :=
  fun {_ _ g _} hacc hnd hdo hg hlen hargs hnot =>
    Local.closureBlock_localSpec C.toLocal C.agrees C.landsOff hacc hnd hdo
      (show xorSymbols xr zr g = true by rw [← C.inT_eq]; exact hg) hlen hargs hnot

/-- **The closure of the known terms under the symbols of xor.** -/
def closure : TheoryClosure registry C.tests where
  exists_block := ⟨_, C.closureBlock_spec⟩

end DeductionRequirements

end Tamalean.Metatheory.Theories.Xor
