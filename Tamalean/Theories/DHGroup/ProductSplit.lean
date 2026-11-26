module

public import Tamalean.Theories.DHGroup.DeductionOrder
public import Tamalean.Core.Proof.Checker.RedundancyProductSplit
import Tamalean.Core.Theory.GroupsSound

/-!
# The product split under Diffie–Hellman

What the Diffie–Hellman group supplies for the product split (`DeductionOrder.SplitClosure`,
`RedundancyProductSplit.lean`): its group of exponents, `mult` with `inv` and `one`, as the
carrier records it (`splitGroups`), with what the split needs of it (`splitGroup`), and the block
that makes `KU v` known after a run that has `KD v`, for a product or an inverse `v`, with the
atoms of every product it coerces known first (`splitBlock`).

* **The atoms are known** (the factor invariant, `FactorRestricted.atoms_known`): on a model that
  passes the multiplication restriction, every atom of a term the attacker knows, a leaf of its
  signed bag, is known up to inverse: as `KU` or `KD` of itself, or of its inverse.  An atom known
  as `KD` is derived as `KU`; one known as `KD` of its inverse is deconstructed by `d_inv_0` first;
  one known as `KU` of its inverse only is known, since `ku_inv` built the inverse from it
  (`inv_built`).
* **The derivation of `KU` from `KD`** (`kuFromKDSplit`) is deconstruction before construction's
  (`DeductionOrder.kuFromKD`: a transparent application is rebuilt from its components, which are
  projected only where the run knows them neither as `KU` nor as `KD`, and built from public names
  where they have no fresh name), with one more case: a product or an inverse is coerced only
  after the `KU` of each of its atoms.  An atom of a product is a strict subterm of it, so the
  derivation recurses on smaller terms; it is defined with the term's size as fuel.

The groups are those the carrier records at the symbols of the DH group (`splitGroups`), whose
law (`GTheory.groups`) gives the coefficient law the split reads.  A carrier that records none
gets an empty split, which holds of every trace.
-/

@[expose] public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization
open Tamalean.Core.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff
  kuConcludedIn_iff kdConcludedIn_iff)
open Tamalean.Core.DeductionOrder (Kept Grows)
open Tamalean.Core.KnowledgeInvariant Tamalean.Core.StandardRegistry

variable {Sig : GProtocolSignature}

/-! ## The group of exponents, as the carrier records it -/

/-- **The groups of the split**: those the carrier records at the DH group's `mult`, `inv` and
`one`. -/
def splitGroups (registry : GRuleRegistry Sig) (S : Symbols Sig.toGTermSignature) :
    List (SymbolGroup Sig.toGTermSignature) :=
  registry.theory.groups.filter fun G =>
    decide (G.op = S.mult) && decide (G.inv = some S.inv) && decide (G.unit = S.one)

theorem mem_splitGroups {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
    {G : SymbolGroup Sig.toGTermSignature} (h : G ∈ splitGroups registry S) :
    G ∈ registry.theory.groups ∧ G = ⟨S.mult, some S.inv, S.one⟩ := by
  simp only [splitGroups, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hG, ⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨hG, ?_⟩
  cases G
  simp_all

/-- A term headed by the group of exponents: a product or an inverse. -/
def productOrInv (S : Symbols Sig.toGTermSignature) : Sig.GTerm → Bool
  | .func f [_, _] => decide (f = S.mult)
  | .func f [_] => decide (f = S.inv)
  | _ => false

/-- The atoms of a term in the group of exponents, as its signed bag has them. -/
def leaves (S : Symbols Sig.toGTermSignature) (t : Sig.GTerm) : List Sig.GTerm :=
  (gflat S.mult S.inv S.one t).1 ++ (gflat S.mult S.inv S.one t).2

theorem headedT_eq {S : Symbols Sig.toGTermSignature} (t : Sig.GTerm) :
    (SymbolGroup.mk S.mult (some S.inv) S.one).headedT t = productOrInv S t := by
  match t with
  | .func f [_, _] => simp [SymbolGroup.headedT, productOrInv]
  | .func f [_] => simp [SymbolGroup.headedT, productOrInv, eq_comm]
  | .func f [] => rfl
  | .func f (_ :: _ :: _ :: _) => rfl
  | .fresh _ => rfl
  | .const _ => rfl

/-- **The atoms of the group's degree are the leaves of the signed bag.** -/
theorem mem_atomsT_iff {S : Symbols Sig.toGTermSignature} {u : Sig.GTerm} :
    ∀ t : Sig.GTerm, u ∈ (SymbolGroup.mk S.mult (some S.inv) S.one).atomsT t ↔ u ∈ leaves S t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => simp [SymbolGroup.atomsT, leaves, gflat]
  | const c => simp [SymbolGroup.atomsT, leaves, gflat]
  | func f args ih =>
      match args, ih with
      | [a, b], ih =>
          by_cases hf : f = S.mult
          · subst hf
            have ha := ih a (by simp)
            have hb := ih b (by simp)
            simp only [SymbolGroup.atomsT, ↓reduceIte, List.mem_append, ha, hb, leaves, gflat,
              gadd]
            constructor
            · rintro ((h | h) | (h | h)) <;> simp [h]
            · rintro ((h | h) | (h | h)) <;> simp [h]
          · simp [SymbolGroup.atomsT, leaves, gflat, hf]
      | [a], ih =>
          by_cases hi : f = S.inv
          · subst hi
            have ha := ih a (by simp)
            simp only [SymbolGroup.atomsT, ↓reduceIte, ha, leaves, gflat, Prod.fst_swap,
              Prod.snd_swap, List.mem_append]
            exact Or.comm
          · have hi' : ¬ (some S.inv = some f) := fun h => hi (Option.some.inj h).symm
            simp [SymbolGroup.atomsT, leaves, gflat, hi, hi']
      | [], _ =>
          by_cases hu : f = S.one
          · simp [SymbolGroup.atomsT, leaves, gflat, hu]
          · simp [SymbolGroup.atomsT, leaves, gflat, hu]
      | _ :: _ :: _ :: _, _ => simp [SymbolGroup.atomsT, leaves, gflat]

/-- An atom the split reads off a term is a leaf of its signed bag. -/
theorem leaves_of_splitAtoms {S : Symbols Sig.toGTermSignature} {u t : Sig.GTerm}
    (h : u ∈ (SymbolGroup.mk S.mult (some S.inv) S.one).splitAtoms t) : u ∈ leaves S t := by
  unfold SymbolGroup.splitAtoms at h
  split at h
  · exact (mem_atomsT_iff t).mp (List.mem_filter.mp h).1
  · cases h

mutual

/-- The size of a term: the number of its nodes. -/
def termSize : Sig.GTerm → Nat
  | .func _ args => termsSize args + 1
  | _ => 1

/-- The sizes of terms, added up. -/
def termsSize : List Sig.GTerm → Nat
  | [] => 0
  | a :: as => termSize a + termsSize as

end

/-- An argument is smaller than the application. -/
theorem termSize_lt_of_mem {f : Sig.FunSym} {a : Sig.GTerm} :
    ∀ {args : List Sig.GTerm}, a ∈ args → termSize a < termSize (.func f args) := by
  have key : ∀ {args : List Sig.GTerm}, a ∈ args → termSize a ≤ termsSize args := by
    intro args
    induction args with
    | nil => intro h; cases h
    | cons b bs ih =>
        intro h
        simp only [termsSize]
        rcases List.mem_cons.mp h with rfl | h
        · omega
        · have := ih h; omega
  intro args h
  have := key h
  simp only [termSize]
  omega

/-- A leaf of a term headed by the group is smaller than the term. -/
theorem termSize_le_of_mem_leaves {S : Symbols Sig.toGTermSignature} {u : Sig.GTerm} :
    ∀ t : Sig.GTerm, u ∈ leaves S t → termSize u ≤ termSize t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => simp [leaves, gflat]; rintro rfl; rfl
  | const c => simp [leaves, gflat]; rintro rfl; rfl
  | func f args ih =>
      match args, ih with
      | [a, b], ih =>
          by_cases hf : f = S.mult
          · subst hf
            intro h
            have : u ∈ leaves S a ∨ u ∈ leaves S b := by
              simp only [leaves, gflat, ↓reduceIte, gadd, List.mem_append] at h
              simp only [leaves, List.mem_append]
              rcases h with (h | h) | (h | h) <;> simp [h]
            rcases this with h | h
            · have := ih a (by simp) h
              simp only [termSize, termsSize]
              omega
            · have := ih b (by simp) h
              simp only [termSize, termsSize]
              omega
          · simp [leaves, gflat, hf]; rintro rfl; rfl
      | [a], ih =>
          by_cases hi : f = S.inv
          · subst hi
            intro h
            have h' : u ∈ leaves S a := by
              simp only [leaves, gflat, ↓reduceIte, Prod.fst_swap, Prod.snd_swap,
                List.mem_append] at h
              simp only [leaves, List.mem_append]
              exact h.symm
            have := ih a (by simp) h'
            simp only [termSize, termsSize]
            omega
          · simp [leaves, gflat, hi]; rintro rfl; rfl
      | [], _ =>
          by_cases hu : f = S.one
          · simp [leaves, gflat, hu]
          · simp [leaves, gflat, hu]; rintro rfl; rfl
      | _ :: _ :: _ :: _, _ =>
          intro h
          simp [leaves, gflat] at h
          subst h
          exact Nat.le_refl _

/-- **A leaf of a product or an inverse is strictly smaller than it.** -/
theorem termSize_lt_of_leaf {S : Symbols Sig.toGTermSignature} {u t : Sig.GTerm}
    (ht : productOrInv S t = true) (h : u ∈ leaves S t) : termSize u < termSize t := by
  match t, ht with
  | .func f [a, b], ht =>
      simp only [productOrInv, decide_eq_true_eq] at ht
      subst ht
      have : u ∈ leaves S a ∨ u ∈ leaves S b := by
        simp only [leaves, gflat, ↓reduceIte, gadd, List.mem_append] at h
        simp only [leaves, List.mem_append]
        rcases h with (h | h) | (h | h) <;> simp [h]
      simp only [termSize, termsSize]
      rcases this with h | h
      · have := termSize_le_of_mem_leaves a h; omega
      · have := termSize_le_of_mem_leaves b h; omega
  | .func f [a], ht =>
      simp only [productOrInv, decide_eq_true_eq] at ht
      subst ht
      have h' : u ∈ leaves S a := by
        simp only [leaves, gflat, ↓reduceIte, Prod.fst_swap, Prod.snd_swap,
          List.mem_append] at h
        simp only [leaves, List.mem_append]
        exact h.symm
      have := termSize_le_of_mem_leaves a h'
      simp only [termSize, termsSize]
      omega


/-! ## The block -/

section Blocks

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
  {S : Symbols Sig.toGTermSignature} (K : Constructors S)

/-- For the `i`-th component `a` of `f(whole)`, after the run `cur`: nothing where the run has its
`KU`; its construction from public names where it has no fresh name; its derivation `d` where the
run has its `KD`; its projection and its derivation otherwise. -/
def componentBlock (d : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig)
    (h : TransparentHead registry) (whole : List Sig.GTerm) (cur : GDetailedTrace Sig) (i : Nat)
    (a : Sig.GTerm) : GDetailedTrace Sig :=
  if kuConcludedIn cur a then []
  else if a.freshFree then constructKU registry a
  else if kdConcludedIn cur a then d cur a
  else projStep registry h i whole :: d (cur ++ [projStep registry h i whole]) a

/-- The components `as` of `f(whole)`, the first of them the `i`-th, one after the other. -/
def componentsWith (d : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig)
    (h : TransparentHead registry) (whole : List Sig.GTerm) :
    GDetailedTrace Sig → Nat → List Sig.GTerm → GDetailedTrace Sig
  | _, _, [] => []
  | cur, i, a :: as =>
      componentBlock registry d h whole cur i a ++
        componentsWith d h whole (cur ++ componentBlock registry d h whole cur i a) (i + 1) as

/-- For an atom `u`, after the run `cur`: nothing where the run has its `KU`; its derivation `d`
where the run has its `KD`; `d_inv_0` and its derivation where the run has `KD` of its inverse;
nothing otherwise, where `ku_inv` built the inverse from it. -/
def atomBlockWith (d : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig)
    (cur : GDetailedTrace Sig) (u : Sig.GTerm) : GDetailedTrace Sig :=
  if kuConcludedIn cur u then []
  else if kdConcludedIn cur u then d cur u
  else if kdConcludedIn cur (.func S.inv [u]) then
    dInv registry K (.func S.inv [u]) :: d (cur ++ [dInv registry K (.func S.inv [u])]) u
  else []

/-- The atoms `us`, one after the other. -/
def atomsWith (d : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig) :
    GDetailedTrace Sig → List Sig.GTerm → GDetailedTrace Sig
  | _, [] => []
  | cur, u :: us =>
      atomBlockWith registry K d cur u ++ atomsWith d (cur ++ atomBlockWith registry K d cur u) us

/-- **The derivation of `KU t` from `KD t`, the atoms of a product first**, with fuel `n`: a
transparent application is rebuilt from its components; a product or an inverse is coerced after
the `KU` of each of its atoms; any other term is coerced.  The fuel is the size of the term
(`splitBlock`), which bounds the depth of the recursion: components and atoms are smaller. -/
def kuFromKDSplit : Nat → GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig
  | 0, _, t => [coerceStep registry t]
  | n + 1, cur, .func f args =>
      match headFor registry heads f args.length with
      | some h => componentsWith registry (kuFromKDSplit n) h args cur 0 args ++
          [constructStep registry h args]
      | none =>
          if productOrInv S (.func f args) then
            atomsWith registry K (kuFromKDSplit n) cur (leaves S (.func f args)) ++
              [coerceStep registry (.func f args)]
          else [coerceStep registry (.func f args)]
  | _ + 1, _, t => [coerceStep registry t]

/-- **The block of the product split**: nothing where the run has `KU v`; the derivation of
`KU v` from `KD v`, the atoms of a product first, otherwise. -/
def splitBlock (acc : GDetailedTrace Sig) (v : Sig.GTerm) : GDetailedTrace Sig :=
  if kuConcludedIn acc v then [] else kuFromKDSplit registry heads K (termSize v + 1) acc v

end Blocks


namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S)

/-! ## The group of exponents meets what the split needs -/

/-- **A group of the split meets what the split needs**: the carrier's law gives the coefficient
law; `inv` and `mult` are the theory's, unary and binary; and a normal application at `exp`, `one`
or `DH-neutral` is no product and no inverse. -/
theorem splitGroup {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ splitGroups registry S) :
    GroupSplit.Group registry C.tests G := by
  obtain ⟨hmem, rfl⟩ := mem_splitGroups hG
  refine ⟨(registry.theory.groups_sound _ hmem).2.coeffLaw, ⟨S.inv, rfl, C.ok.arity_inv, C.ok.inv⟩,
    ⟨C.ok.arity_mult, C.ok.mult⟩, ?_⟩
  intro g hg hop hinv args hlen hargs hn
  rcases C.ok.only g hg with rfl | rfl | rfl | rfl | rfl
  · rw [C.ok.arity_exp] at hlen
    match args, hlen with
    | [b, x], _ =>
        have hn' : expNormal S b x = true := by
          simpa [tests, deduction, normalApp, S.exp_ne_mult] using hn
        rw [C.dh.normal_exp (hargs b (by simp)) (hargs x (by simp)) hn']
        simp [SymbolGroup.headedT, S.exp_ne_mult]
  · exact absurd rfl hop
  · exact absurd rfl hinv
  · rw [C.ok.arity_one] at hlen
    rw [List.length_eq_zero_iff.mp hlen, C.dh.one]
    rfl
  · rw [C.ok.arity_neutral] at hlen
    rw [List.length_eq_zero_iff.mp hlen, C.dh.neutral]
    rfl

/-! ## What the block does -/

variable {heads : List (TransparentHead registry)}

/-- The groups of the split, with what the split needs of each. -/
theorem splitGroups_spec :
    ∀ G ∈ splitGroups registry S, GroupSplit.Group registry C.requirements.deduction G :=
  fun _ hG => C.splitGroup hG

/-- A group of the split is the group of exponents. -/
theorem headedT_of_mem {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ splitGroups registry S)
    (t : Sig.GTerm) : G.headedT t = productOrInv S t := by
  rw [(mem_splitGroups hG).2, headedT_eq]

/-- A step that coerces no product or inverse coerces nothing a group of the split heads. -/
theorem no_product {st : GStep Sig}
    (h : st.lawfulRule = AttackerRules.coerce Sig →
      productOrInv S (st.theory.normTerm (st.valuation ⟨0⟩)) = false) :
    st.lawfulRule = AttackerRules.coerce Sig → ∀ G ∈ splitGroups registry S,
      G.headedT (st.theory.normTerm (st.valuation ⟨0⟩)) = false :=
  fun hco G hG => by rw [headedT_of_mem hG]; exact h hco


/-! ## The block's specification -/

/-- **The construction of a term without a fresh name concludes `KU` only of terms without a fresh
name**: its subterms and public names. -/
theorem constructKU_freshFree {a : Sig.GTerm} (hn : registry.theory.normTerm a = a)
    (hff : a.freshFree = true) (hwf : a.wellFormed = true) :
    ∀ st ∈ constructKU registry a, ∀ x, GFact.KU x ∈ st.conclusion → x.freshFree = true := by
  intro st hst x hx
  rcases constructKU_steps registry a st hst with ⟨c, rfl⟩ | ⟨f, hf, args, rfl, hsub⟩
  · rw [GStep.conclusion] at hx
    simp only [pubStep, AttackerRules.pub, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, GTermPattern.eval, AttackerRules.x, GFact.KU.injEq] at hx
    rw [hx, registry.theory.atomsFixed.2 c]
    rfl
  · have hr : (kuStep registry f hf args).lawfulRule.rule = AttackerRules.kuApplyRule Sig f := rfl
    rw [construction_mem_conclusion hr, GFact.KU.injEq] at hx
    have hlen : args.length = Sig.funArity f := by
      have := GTerm.wellFormed_of_subterm hsub hwf
      rw [GTerm.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    have happ : registry.theory.normTerm (.func f args) = .func f args :=
      registry.theory.subtermNormal _ _ hn hsub
    change x = registry.theory.normTerm (.func f (constructionArgs (argVal args) f)) at hx
    rw [hx, constructionArgs_argVal hlen, happ]
    exact GTerm.freshFree_of_subterm hsub hff

variable {heads : List (TransparentHead registry)}
  (hF : DeductionOrder.FreshFacts registry C.tests)
include hF

/-- **The derivation of `KU u` from `KD u`, the atoms of a product first, is a block of the
split**, given fuel above the term's size: it grows the run, keeps the split, adds `KU` only of
terms the run then has as `KD` or without a fresh name, and ends with `KU u`. -/
theorem kuFromKDSplit_spec :
    ∀ (n : Nat) (u : Sig.GTerm) (cur : GDetailedTrace Sig) (t : GState Sig),
    termSize u < n → GSteps registry initialState cur t →
    Kept registry C.tests heads true cur → GroupSplit.criterion (splitGroups registry S) cur →
    registry.theory.normTerm u = u → GFact.KD u ∈ t.persistent →
    ∃ t', DeductionOrder.SplitGrows registry C.tests heads (splitGroups registry S) cur t
        (kuFromKDSplit registry heads C.constructors n cur u) t' ∧
      GFact.KU u ∈ t'.persistent := by
  have hs : ∀ g ∈ C.tests.single, C.tests.inT g = true ∧ 0 < Sig.funArity g :=
    fun g hg => C.requirements.single_spec hg
  have hna : ∀ g, C.tests.inT g = true → registry.theory.argwise g = false :=
    fun g hg => C.normal.not_argwise hg
  have hco := C.normal.coerce_mem
  have hG := C.splitGroups_spec
  -- a step that concludes no `KU` coerces nothing
  have noKU : ∀ st : GStep Sig, (∀ x, GFact.KU x ∉ st.conclusion) →
      st.lawfulRule = AttackerRules.coerce Sig →
      productOrInv S (st.theory.normTerm (st.valuation ⟨0⟩)) = false := by
    intro st h hc
    exact absurd ((coerce_mem_conclusion hc).mpr rfl) (h _)
  -- `coerce v`, for a term that is no transparent application and no product
  have coerceSG : ∀ (v : Sig.GTerm) (cur : GDetailedTrace Sig) (t : GState Sig),
      GSteps registry initialState cur t → Kept registry C.tests heads true cur →
      GroupSplit.criterion (splitGroups registry S) cur → registry.theory.normTerm v = v →
      transparentTerm registry heads v = false → productOrInv S v = false →
      GFact.KD v ∈ t.persistent →
      ∃ t', DeductionOrder.SplitGrows registry C.tests heads (splitGroups registry S) cur t
          [coerceStep registry v] t' ∧ GFact.KU v ∈ t'.persistent := by
    intro v cur t hcur hk hc hv hnt hnp hKD
    obtain ⟨t', htr, hle, hKU⟩ := coerceStep_fires hco hv hKD
    have g := DeductionOrder.grows_of_derived hs hna hk (.coerce v hv hnt) htr hle
      (fun u hu => by rw [coerce_mem_conclusion rfl] at hu; cases hu)
      (fun _ u hu => by rw [coerce_mem_conclusion rfl] at hu; cases hu)
    refine ⟨t', DeductionOrder.SplitGrows.of_grows C.requirements hG hcur g ?_ ?_ hc, hKU⟩
    · intro st hst
      rw [List.mem_singleton.mp hst]
      refine no_product (registry := registry) fun _ => ?_
      simpa [coerceStep, hv] using hnp
    · intro st hst x hx
      rw [List.mem_singleton.mp hst, coerce_mem_conclusion rfl, GFact.KU.injEq] at hx
      simp only [coerceTerm, coerceStep, hv] at hx
      subst hx
      exact .inl (hle.2 hKD)
  intro n
  induction n with
  | zero => intro u _ _ h; omega
  | succ n ih =>
    intro u cur t hsz hcur hk hc hn hKD
    cases u with
    | fresh m =>
        simp only [kuFromKDSplit]
        exact coerceSG _ cur t hcur hk hc hn rfl rfl hKD
    | const c =>
        simp only [kuFromKDSplit]
        exact coerceSG _ cur t hcur hk hc hn rfl rfl hKD
    | func f args =>
      simp only [kuFromKDSplit]
      split
      · -- a transparent application: its components, then its construction
        rename_i h hh
        obtain ⟨hmem, hf, hlen⟩ := headFor_spec registry heads hh
        subst hf
        obtain ⟨harity, harg, -, hcm, hcr, hps⟩ := h.ok'
        have hargs := args_normalized registry harg hn
        have key : ∀ (as : List Sig.GTerm) (i : Nat) (cur : GDetailedTrace Sig) (t : GState Sig),
            as = args.drop i → GSteps registry initialState cur t →
            Kept registry C.tests heads true cur →
            GroupSplit.criterion (splitGroups registry S) cur →
            GFact.KD (.func h.f args) ∈ t.persistent →
            ∃ t', DeductionOrder.SplitGrows registry C.tests heads (splitGroups registry S) cur t
                (componentsWith registry (kuFromKDSplit registry heads C.constructors n) h args
                  cur i as) t' ∧
              ∀ a ∈ as, GFact.KU a ∈ t'.persistent := by
          intro as
          induction as with
          | nil =>
              intro i cur t _ _ hk hc _
              exact ⟨t, by simpa [componentsWith] using DeductionOrder.SplitGrows.refl hk hc t,
                by simp⟩
          | cons a as iha =>
              intro i cur t hdrop hcur hk hc hKDw
              have hi : i < args.length := by
                by_contra hge
                rw [List.drop_eq_nil_of_le (by omega)] at hdrop
                cases hdrop
              rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hdrop
              obtain ⟨rfl, hrest⟩ := hdrop
              have hi' : i < h.arity := hlen ▸ hi
              have hai := hargs _ (List.getElem_mem hi)
              have hsza : termSize args[i] < n := by
                have := termSize_lt_of_mem (f := h.f) (List.getElem_mem hi)
                omega
              -- the component's block
              have hblk : ∃ t₁, DeductionOrder.SplitGrows registry C.tests heads
                  (splitGroups registry S) cur t
                  (componentBlock registry (kuFromKDSplit registry heads C.constructors n) h
                    args cur i args[i]) t₁ ∧
                  GFact.KU args[i] ∈ t₁.persistent := by
                unfold componentBlock
                by_cases hku : kuConcludedIn cur args[i] = true
                · rw [ite_eq_left hku]
                  exact ⟨t, DeductionOrder.SplitGrows.refl hk hc t, (ku_mem_iff hcur).mpr hku⟩
                rw [ite_eq_right hku]
                by_cases hfa : args[i].freshFree = true
                · -- a component without a fresh name: its construction from public names
                  rw [ite_eq_left hfa]
                  have hcw : (GTerm.func h.f args).Constructible :=
                    hF.reachable hcur _ (GState.mem_def.mpr (.inr hKDw)) _ (by simp [GFact.terms])
                  have hca := hcw.of_subterm (.func (List.getElem_mem hi) (.refl _))
                  obtain ⟨t₁, g₁, hK₁⟩ := DeductionOrder.Grows.ofConstruction hF hk hai hfa hca
                  have hcs := DeductionOrder.constructKU_step_facts hF.canonical hai hca.2
                  refine ⟨t₁, DeductionOrder.SplitGrows.of_grows C.requirements hG hcur g₁
                    (fun st hst hco' => absurd hco' (hcs st hst).2.2.1)
                    (fun st hst x hx => .inr (constructKU_freshFree hai hfa hca.2 st hst
                      x hx)) hc, hK₁⟩
                rw [ite_eq_right hfa]
                by_cases hkd : kdConcludedIn cur args[i] = true
                · rw [ite_eq_left hkd]
                  exact ih _ cur t hsza hcur hk hc hai ((kd_mem_iff hcur).mpr hkd)
                rw [ite_eq_right hkd]
                -- project the component, then derive its `KU`
                obtain ⟨hpm, hpp, hpc, _, hpsc⟩ := hps i hi'
                have hpr : (projStep registry h i args).lawfulRule = h.projs[i] := by
                  simp [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
                obtain ⟨t₁, htr₁, hle₁, hc₁⟩ := fire_available registry
                  (st := projStep registry h i args) (hpr ▸ hpm) rfl (by rw [hpr]; exact hpsc)
                  (DerivedStep.proj h hmem i hi' args).noLinearPremise
                  (by
                    intro F hF
                    rw [GStep.premise, hpr, hpp] at hF
                    simp only [List.map_cons, List.map_nil, Multiset.mem_coe,
                      List.mem_singleton] at hF
                    subst hF
                    simp only [projStep]
                    rw [evalT_KD, GTermPattern.eval_func, hlen, argPats_eval args, hn]
                    exact hKDw)
                have hconc : ∀ F ∈ (projStep registry h i args).conclusion,
                    F = GFact.KD args[i] := by
                  intro F hF
                  rw [GStep.conclusion, hpr, hpc] at hF
                  simpa [evalT_KD, projStep, argVal, GTermPattern.eval_metaVar,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hai] using hF
                have hKDa : GFact.KD args[i] ∈ t₁.persistent := by
                  refine hc₁ _ ?_ (by simp)
                  rw [GStep.conclusion, hpr, hpc]
                  simp [evalT_KD, projStep, argVal, GTermPattern.eval_metaVar,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hai]
                have g₁ := DeductionOrder.grows_of_derived hs hna hk (.proj h hmem i hi' args)
                  htr₁ hle₁
                  (fun u hu => by
                    have := hconc _ hu
                    rw [GFact.KD.injEq] at this
                    rw [this]
                    simpa using hku)
                  (fun _ u hu => by
                    have := hconc _ hu
                    rw [GFact.KD.injEq] at this
                    rw [this]
                    simpa using hfa)
                have hnoKU : ∀ x, GFact.KU x ∉ (projStep registry h i args).conclusion :=
                  fun x hx => by cases hconc _ hx
                have s₁ := DeductionOrder.SplitGrows.of_grows C.requirements hG hcur g₁
                  (fun st hst => by
                    rw [List.mem_singleton.mp hst]
                    exact no_product (registry := registry) (noKU _ hnoKU))
                  (fun st hst x hx => by
                    rw [List.mem_singleton.mp hst] at hx
                    exact absurd hx (hnoKU x)) hc
                obtain ⟨t₂, s₂, hKU⟩ := ih _ _ t₁ hsza (g₁.steps hcur) g₁.kept s₁.split hai hKDa
                exact ⟨t₂, s₁.trans s₂, hKU⟩
              obtain ⟨t₁, s₁, hKU₁⟩ := hblk
              obtain ⟨t₂, s₂, hKUs⟩ := iha (i + 1) _ t₁ hrest (s₁.grows.steps hcur)
                s₁.grows.kept s₁.split (s₁.grows.le.2 hKDw)
              refine ⟨t₂, ?_, fun b hb => ?_⟩
              · simp only [componentsWith]
                exact s₁.trans s₂
              · rcases List.mem_cons.mp hb with rfl | hb
                · exact s₂.grows.le.2 hKU₁
                · exact hKUs b hb
        obtain ⟨t₃, s₃, hKUs⟩ := key args 0 cur t (by simp) hcur hk hc hKD
        -- rebuild the application
        have hcr' : (constructStep registry h args).lawfulRule.rule =
            AttackerRules.kuApplyRule Sig h.f := hcr
        obtain ⟨t₄, htr₄, hle₄, hc₄⟩ := fire_available registry
          (st := constructStep registry h args) hcm rfl
          (by rw [hcr']; rfl)
          (DerivedStep.construct h hmem args).noLinearPremise
          (by
            intro F hF
            rw [GStep.premise, hcr'] at hF
            simp only [AttackerRules.kuApplyRule, Multiset.mem_coe, List.map_map,
              List.mem_map, List.mem_range] at hF
            obtain ⟨k, hk, rfl⟩ := hF
            have hk' : k < args.length := by omega
            simp only [Function.comp_def, evalT_KU, GTermPattern.eval_metaVar, constructStep,
              argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
            rw [hargs _ (List.getElem_mem hk')]
            exact hKUs _ (List.getElem_mem hk'))
        have g₄ := DeductionOrder.grows_of_derived hs hna s₃.grows.kept
          (.construct h hmem args) htr₄ hle₄
          (fun u hu => by
            rw [GStep.conclusion, hcr'] at hu
            simp [AttackerRules.kuApplyRule] at hu)
          (fun _ u hu => by
            rw [GStep.conclusion, hcr'] at hu
            simp [AttackerRules.kuApplyRule] at hu)
        have hKUw : GFact.KU (.func h.f args) ∈ t₄.persistent := by
          refine hc₄ _ ?_ (by simp)
          rw [GStep.conclusion, hcr']
          simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
            List.mem_singleton, evalT_KU, GTermPattern.eval_func, GFact.KU.injEq]
          have : ((List.range (Sig.funArity h.f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
              (GTermPattern.eval · (argVal args)) = args := by
            rw [harity, hlen]
            exact argPats_eval args
          simp only [constructStep] at this ⊢
          rw [this, hn]
        have s₄ := DeductionOrder.SplitGrows.of_grows C.requirements hG
          (s₃.grows.steps hcur) g₄
          (fun st hst hco' => by
            rw [List.mem_singleton.mp hst] at hco'
            exact absurd (congrArg (·.rule) hco' |>.symm.trans hcr') coerce_not_construction)
          (fun st hst x hx => by
            rw [List.mem_singleton.mp hst, construction_mem_conclusion hcr', GFact.KU.injEq] at hx
            refine .inl ?_
            have : x = .func h.f args := by
              rw [hx]
              have : ((List.range (Sig.funArity h.f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
                  (GTermPattern.eval · (argVal args)) = args := by
                rw [harity, hlen]
                exact argPats_eval args
              simp only [constructStep, constructionArgs] at this ⊢
              simp only [List.map_map, Function.comp_def, GTermPattern.eval_metaVar] at this
              rw [this, hn]
            rw [this]
            exact hle₄.2 (s₃.grows.le.2 hKD))
          s₃.split
        exact ⟨t₄, s₃.trans s₄, hKUw⟩
      · rename_i hh
        have hnt : transparentTerm registry heads (.func f args) = false := by
          simp [transparentTerm, hh]
        split
        · -- a product or an inverse: its atoms, then its `coerce`
          rename_i hp
          have hsz' : ∀ w ∈ leaves S (.func f args), termSize w < n := fun w hw => by
            have := termSize_lt_of_leaf hp hw
            omega
          have hknown : ∀ w ∈ leaves S (.func f args), KnownUpToInverse S t w := by
            intro w hw
            refine C.factors.atoms_known hcur (.inr hKD) ?_
            simpa [leaves, InBag] using hw
          have key : ∀ (us : List Sig.GTerm) (cur : GDetailedTrace Sig) (t : GState Sig),
              (∀ w ∈ us, w ∈ leaves S (.func f args) ∧ KnownUpToInverse S t w) →
              GSteps registry initialState cur t → Kept registry C.tests heads true cur →
              GroupSplit.criterion (splitGroups registry S) cur →
              ∃ t', DeductionOrder.SplitGrows registry C.tests heads (splitGroups registry S)
                  cur t (atomsWith registry C.constructors
                    (kuFromKDSplit registry heads C.constructors n) cur us) t' ∧
                ∀ w ∈ us, GFact.KU w ∈ t'.persistent := by
            intro us
            induction us with
            | nil =>
                intro cur t _ _ hk hc
                exact ⟨t, by simpa [atomsWith] using DeductionOrder.SplitGrows.refl hk hc t,
                  by simp⟩
            | cons w us ihu =>
                intro cur t hus hcur hk hc
                obtain ⟨hwl, hwk⟩ := hus w (List.mem_cons_self ..)
                have hwa : IsGAtom S.mult S.inv S.one w :=
                  isGAtom_of_inBag (t := .func f args) (by simpa [leaves, InBag] using hwl)
                have hblk : ∃ t₁, DeductionOrder.SplitGrows registry C.tests heads
                    (splitGroups registry S) cur t
                    (atomBlockWith registry C.constructors
                      (kuFromKDSplit registry heads C.constructors n) cur w) t₁ ∧
                    GFact.KU w ∈ t₁.persistent := by
                  unfold atomBlockWith
                  by_cases h₁ : kuConcludedIn cur w = true
                  · rw [ite_eq_left h₁]
                    exact ⟨t, DeductionOrder.SplitGrows.refl hk hc t, (ku_mem_iff hcur).mpr h₁⟩
                  rw [ite_eq_right h₁]
                  by_cases h₂ : kdConcludedIn cur w = true
                  · rw [ite_eq_left h₂]
                    have hKDw := (kd_mem_iff hcur).mpr h₂
                    exact ih w cur t (hsz' w hwl) hcur hk hc (Known.normal hcur (.inr hKDw)) hKDw
                  rw [ite_eq_right h₂]
                  by_cases h₃ : kdConcludedIn cur (.func S.inv [w]) = true
                  · -- `KD` of the inverse: `d_inv_0`, then the derivation of the atom's `KU`
                    rw [ite_eq_left h₃]
                    have hKDi := (kd_mem_iff hcur).mpr h₃
                    have hnorm := Known.normal hcur (.inr hKDi)
                    obtain ⟨t₁, b₁, hKD₁⟩ := C.dInv_builds hk.deduction hnorm hKDi (by simp [isInv])
                    rw [C.inv_inv_atom hwa hnorm] at hKD₁
                    have hi : 0 < Sig.funArity S.inv := by rw [C.ok.arity_inv]; exact Nat.one_pos
                    have hrule : (dInv registry C.constructors (.func S.inv [w])).lawfulRule.rule =
                        AttackerRules.kdTheoryRule Sig S.inv 0 := rfl
                    have hval : ∀ v, GFact.KD v ∈
                        (dInv registry C.constructors (.func S.inv [w])).conclusion → v = w := by
                      intro v hv
                      rw [deconstruction_mem_conclusion hrule, GFact.KD.injEq] at hv
                      rw [hv]
                      change registry.theory.normTerm (.func S.inv
                        (constructionArgs (argVal [.func S.inv [w]]) S.inv)) = w
                      rw [constructionArgs_argVal (by simp [C.ok.arity_inv])]
                      exact C.inv_inv_atom hwa hnorm
                    have g₁ : Grows registry C.tests heads true cur t
                        [dInv registry C.constructors (.func S.inv [w])] t₁ := by
                      refine DeductionOrder.Grows.of_extends_single hk b₁.ext (fun hco' => ?_)
                        (fun f _ hf => ?_) (fun v hv => ?_) (fun _ v hv => ?_)
                        (fun ⟨g, hg, hg'⟩ => ?_)
                      · have := congrArg (·.rule) hco'
                        exact absurd (this.symm.trans hrule) coerce_ne_kdTheoryRule
                      · exact absurd (kdTheoryRule_inj hi (hrule.symm.trans hf)).2 (by omega)
                      · rw [hval v hv]
                        simpa using h₁
                      · rw [hval v hv]
                        have := hk.kd_freshFree hcur rfl hKDi
                        simpa [GTerm.freshFree_func] using this
                      · rw [show C.tests.single = [S.exp] from rfl, List.mem_singleton] at hg
                        subst hg
                        exact S.exp_ne_inv (kdTheoryRule_inj hi (hrule.symm.trans hg')).1.symm
                    have hnoKU : ∀ x, GFact.KU x ∉
                        (dInv registry C.constructors (.func S.inv [w])).conclusion := by
                      intro x hx
                      rw [deconstruction_mem_conclusion hrule] at hx
                      cases hx
                    have s₁ := DeductionOrder.SplitGrows.of_grows C.requirements hG hcur g₁
                      (fun st hst => by
                        rw [List.mem_singleton.mp hst]
                        exact no_product (registry := registry) (noKU _ hnoKU))
                      (fun st hst x hx => by
                        rw [List.mem_singleton.mp hst] at hx
                        exact absurd hx (hnoKU x)) hc
                    obtain ⟨t₂, s₂, hKU⟩ := ih w _ t₁ (hsz' w hwl) (g₁.steps hcur) g₁.kept
                      s₁.split (Known.normal (g₁.steps hcur) (.inr hKD₁)) hKD₁
                    exact ⟨t₂, s₁.trans s₂, hKU⟩
                  · -- the inverse is known only by construction: `ku_inv` built it from the atom
                    rw [ite_eq_right h₃]
                    exfalso
                    have hkd : GFact.KD (.func S.inv [w]) ∉ t.persistent :=
                      fun h => h₃ ((kd_mem_iff hcur).mp h)
                    rcases hwk with (hk' | hk') | hk' | hk'
                    · exact h₁ ((ku_mem_iff hcur).mp hk')
                    · exact h₂ ((kd_mem_iff hcur).mp hk')
                    · exact h₁ ((ku_mem_iff hcur).mp (C.inv_built hcur hk.deduction hk' hkd))
                    · exact hkd hk'
                obtain ⟨t₁, s₁, hKU₁⟩ := hblk
                obtain ⟨t₂, s₂, hKUs⟩ := ihu _ t₁
                  (fun v hv => ⟨(hus v (List.mem_cons_of_mem _ hv)).1,
                    (hus v (List.mem_cons_of_mem _ hv)).2.mono s₁.grows.le.2⟩)
                  (s₁.grows.steps hcur) s₁.grows.kept s₁.split
                refine ⟨t₂, ?_, fun v hv => ?_⟩
                · simp only [atomsWith]
                  exact s₁.trans s₂
                · rcases List.mem_cons.mp hv with rfl | hv
                  · exact s₂.grows.le.2 hKU₁
                  · exact hKUs v hv
          obtain ⟨t₁, s₁, hKUs⟩ := key (leaves S (.func f args)) cur t
            (fun w hw => ⟨hw, hknown w hw⟩) hcur hk hc
          -- the `coerce` of the product, after its atoms
          have hKD₁ := s₁.grows.le.2 hKD
          obtain ⟨t₂, htr₂, hle₂, hKU₂⟩ := coerceStep_fires hco hn hKD₁
          have g₂ := DeductionOrder.grows_of_derived hs hna s₁.grows.kept (.coerce _ hn hnt) htr₂
            hle₂ (fun u hu => by rw [coerce_mem_conclusion rfl] at hu; cases hu)
            (fun _ u hu => by rw [coerce_mem_conclusion rfl] at hu; cases hu)
          have s₂ := DeductionOrder.SplitGrows.coerce C.requirements (s₁.grows.steps hcur) g₂ hn
            hKD₁ (fun G hGm e he => hKUs e (by
              rw [(mem_splitGroups hGm).2] at he
              exact leaves_of_splitAtoms he)) s₁.split
          exact ⟨t₂, s₁.trans s₂, hKU₂⟩
        · rename_i hp
          exact coerceSG _ cur t hcur hk hc hn hnt (by simpa using hp) hKD

/-! ## The closure -/

omit hF in
/-- **What Diffie–Hellman supplies for the product split**: the group of exponents the carrier
records (`splitGroups`), and the block that derives a product's or an inverse's `KU` from its
`KD`, its atoms first (`splitBlock`). -/
def splitClosure (heads : List (TransparentHead registry)) :
    DeductionOrder.SplitClosure registry C.tests heads where
  groups := splitGroups registry S
  group _ hG := C.splitGroup hG
  block := splitBlock registry heads C.constructors
  spec := by
    intro acc t v hF hacc hk hc hv hKD _
    unfold splitBlock
    by_cases hku : kuConcludedIn acc v = true
    · rw [ite_eq_left hku]
      exact ⟨t, Grows.refl hk t, (ku_mem_iff hacc).mpr hku, by simpa using hc,
        fun _ h => .inl h⟩
    · rw [ite_eq_right hku]
      obtain ⟨t', s, hKU⟩ := C.kuFromKDSplit_spec hF (termSize v + 1) v acc t (by omega) hacc hk hc hv hKD
      exact ⟨t', s.grows, hKU, s.split, s.kuFrom⟩

omit hF in
/-- **The requirements of deconstruction before construction for a registry over the DH
group**: those of normal deduction, those of the commutative criterion, the check that the
carrier's commutative symbols are the group's, which the kernel decides, and the group's block
(`orderClosure`), and its group for the product split (`splitClosure`), for the transparent
heads `heads`. -/
def order (hc : CommutativeDeconstruction.Requirements registry)
    (hcomm : registry.theory.commutative.all C.normal.inT = true)
    (heads : List (TransparentHead registry)) : DeductionOrder.Requirements registry heads where
  deduction := C.requirements
  commutative := hc
  commutativeTheory := hcomm
  closure := C.orderClosure heads
  split := C.splitClosure heads

end DeductionRequirements

end Tamalean.Theories.DHGroup
