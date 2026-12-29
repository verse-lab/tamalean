module

public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Normalized.Constructible
import Tamalean.Metatheory.Theories.DHGroup.FreshNames
import Tamalean.Metatheory.Theories.DHGroup.Composable
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.Theory.SortedInsertSound

/-!
# The module's construction laws

The carrier of a model over the module (the module with the model's equations layered on,
`RTheory.withDestructors`) has the construction laws (`GTheory.ConstructionLaws`), which fresh
names under deconstruction before construction take: normalizing a destructor-free, well-formed
term gives one, and one without a fresh name when the term has none
(`constructionLaws_withDestructors`).

The module's normalizing constructor keeps every property closed under subterms that its eight
symbols' applications at their arities keep (`top_closed`): it applies them to its arguments, to
subterms of them, and to terms it builds so, through the additive group (`gmul`, `ginv`), the
ring's product (`rmul`), exponentiation over the ring (`DHRing.expTop`) and the module's product
and scalar action (`gmultTop`, `expTop`).  It is the DH group's argument
(`DHGroup.top_closed`) for the module.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF gmul ginv)
open Tamalean.Metatheory.Theories.DHGroup (InBag)
open Tamalean.Engine.Theories.ExpRing (rmul)

section Closure

variable {TSig : GTermSignature} [Destructors TSig] (Q : GTerm TSig → Prop) (S : Symbols TSig)

/-- **The module's normalizing constructor keeps a property closed under subterms**, which its
eight symbols' applications at their arities to terms with it have.  Any other application is the
application itself (`hdef`). -/
theorem top_closed (hsub : ∀ {u t : GTerm TSig}, u.IsSubterm t → Q t → Q u)
    (hzero : Q (.func S.zero [])) (hone : Q (.func S.one [])) (hneutral : Q (.func S.neutral []))
    (hadd : ∀ a b, Q a → Q b → Q (.func S.add [a, b])) (hneg : ∀ a, Q a → Q (.func S.neg [a]))
    (hmult : ∀ a b, Q a → Q b → Q (.func S.mult [a, b]))
    (hexp : ∀ a b, Q a → Q b → Q (.func S.exp [a, b]))
    (hgmult : ∀ a b, Q a → Q b → Q (.func S.gmult [a, b]))
    (f : TSig.FunSym) (args : List (GTerm TSig)) (hargs : ∀ a ∈ args, Q a)
    (hdef : Q (.func f args)) : Q (top S f args) := by
  -- a comb of terms with the property, over a symbol whose applications keep it
  have encode_closed : ∀ {op u : TSig.FunSym}, Q (.func u []) →
      (∀ a b, Q a → Q b → Q (.func op [a, b])) →
      ∀ L : List (GTerm TSig), (∀ c ∈ L, Q c) → Q (encode op u L) := by
    intro op u hu hop L hL
    cases L with
    | nil => exact hu
    | cons c cs =>
        exact DHGroup.rebuild_closed Q hop cs c (hL c (by simp)) fun d hd => hL d (by simp [hd])
  have sorted_closed : ∀ {op u : TSig.FunSym}, Q (.func u []) →
      (∀ a b, Q a → Q b → Q (.func op [a, b])) →
      ∀ L : List (GTerm TSig), (∀ c ∈ L, Q c) → Q (encode op u (insertAll L [])) := by
    intro op u hu hop L hL
    refine encode_closed hu hop _ fun c hc => ?_
    rcases mem_insertAll.mp hc with hc | hc
    · exact hL c hc
    · simp at hc
  -- the additive group
  have hbag : ∀ a, Q a → ∀ v, InBag v (gflat S.add S.neg S.zero a) → Q v :=
    fun a ha v hv => hsub (DHGroup.gflat_atoms a v hv).2 ha
  have gmul_closed : ∀ a b, Q a → Q b → Q (gmul S.add S.neg S.zero a b) := fun a b ha hb =>
    DHGroup.gNF_closed Q hzero hadd hneg _ fun v hv => by
      rcases DHGroup.inBag_gadd hv with hv | hv
      · exact hbag a ha v hv
      · exact hbag b hb v hv
  have ginv_closed : ∀ a, Q a → Q (ginv S.add S.neg S.zero a) := fun a ha =>
    DHGroup.gNF_closed Q hzero hadd hneg _ fun v hv => hbag a ha v hv.symm
  -- the ring's product
  have mulN_closed : ∀ m k, Q m → Q k → Q (DHMonoid.mulN S.mult S.one m k) := fun m k hm hk =>
    sorted_closed hone hmult _ fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hsub (ACU.isSubterm_of_mem_xflat he) hm
      · exact hsub (ACU.isSubterm_of_mem_xflat he) hk
  have rmul_closed : ∀ a b, Q a → Q b → Q (rmul S.toRing a b) := fun a b ha hb => by
    have key : ∀ {P R : List (GTerm TSig)}, (∀ m ∈ P, Q m) → (∀ k ∈ R, Q k) →
        ∀ v ∈ ExpRing.pairs S.mult S.one P R, Q v := by
      intro P R hP hR v hv
      obtain ⟨m, hm, k, hk, rfl⟩ := ExpRing.mem_pairs (S := S.toRing) hv
      exact mulN_closed m k (hP m hm) (hR k hk)
    have hA₁ : ∀ m ∈ (gflat S.add S.neg S.zero a).1, Q m := fun m hm => hbag a ha m (.inl hm)
    have hA₂ : ∀ m ∈ (gflat S.add S.neg S.zero a).2, Q m := fun m hm => hbag a ha m (.inr hm)
    have hB₁ : ∀ m ∈ (gflat S.add S.neg S.zero b).1, Q m := fun m hm => hbag b hb m (.inl hm)
    have hB₂ : ∀ m ∈ (gflat S.add S.neg S.zero b).2, Q m := fun m hm => hbag b hb m (.inr hm)
    refine DHGroup.gNF_closed Q hzero hadd hneg _ fun v hv => ?_
    rcases hv with hv | hv <;> rcases List.mem_append.mp hv with hv | hv
    · exact key hA₁ hB₁ v hv
    · exact key hA₂ hB₂ v hv
    · exact key hA₁ hB₂ v hv
    · exact key hA₂ hB₁ v hv
  -- exponentiation over the ring
  have dhrExp_closed : ∀ b e, Q b → Q e → Q (DHRing.expTop S.toDHRing b e) := by
    intro b e hb he
    by_cases h0 : e = .func S.zero []
    · rw [h0, DHRing.expTop_zero]; exact hneutral
    rw [DHRing.expTop_of_ne S.toDHRing h0]
    by_cases h1 : e = .func S.one []
    · subst h1; rw [DHMonoid.expTop_one]; exact hb
    by_cases hn : b = .func S.neutral []
    · subst hn; rw [DHMonoid.expTop_neutral h1]; exact hneutral
    by_cases hna : Spine.IsApp S.exp b
    · obtain ⟨b', e', rfl⟩ := hna
      rw [DHMonoid.expTop_exp h1]
      have hb' := hsub (.func (by simp) (.refl b')) hb
      have he' := hsub (.func (by simp) (.refl e')) hb
      split
      · exact hb'
      · exact hexp _ _ hb' (rmul_closed e' e he' he)
    · rw [DHMonoid.expTop_other h1 hn hna]
      exact hexp _ _ hb he
  -- the module's product
  have fbase_closed : ∀ t, Q t → Q (fbase S.exp t) := by
    intro t ht
    by_cases h : Spine.IsApp S.exp t
    · obtain ⟨b, p, rfl⟩ := h; rw [fbase_exp]; exact hsub (.func (by simp) (.refl _)) ht
    · rw [fbase_of_not h]; exact ht
  have fexp_closed : ∀ t, Q t → Q (fexp S.exp S.one t) := by
    intro t ht
    by_cases h : Spine.IsApp S.exp t
    · obtain ⟨b, p, rfl⟩ := h; rw [fexp_exp]; exact hsub (.func (by simp) (.refl _)) ht
    · rw [fexp_of_not h]; exact hone
  have mkF_closed : ∀ b p, Q b → Q p → Q (mkF S.exp S.one b p) := by
    intro b p hb hp
    unfold mkF
    split
    · exact hb
    · exact hexp b p hb hp
  have ins_closed : ∀ f, Q f → ∀ L : List (GTerm TSig), (∀ w ∈ L, Q w) →
      ∀ v ∈ ins S f L, Q v := by
    intro f hf L
    induction L with
    | nil =>
        intro _ v hv
        rw [ins, List.mem_singleton] at hv
        subst hv; exact hf
    | cons g gs ih =>
        intro hL v hv
        have hg := hL g (by simp)
        have hgs : ∀ w ∈ gs, Q w := fun w hw => hL w (List.mem_cons_of_mem g hw)
        by_cases hb : fbase S.exp f = fbase S.exp g
        · simp only [ins, ite_eq_left hb] at hv
          split at hv
          · exact hgs v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact mkF_closed _ _ (fbase_closed g hg)
              (gmul_closed _ _ (fexp_closed f hf) (fexp_closed g hg))
          · exact hgs v hv
        · simp only [ins, ite_eq_right hb] at hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hg
          · exact ih hgs v hv
  have foldr_closed : ∀ L : List (GTerm TSig), (∀ w ∈ L, Q w) → ∀ M : List (GTerm TSig),
      (∀ w ∈ M, Q w) → ∀ v ∈ M.foldr (ins S) L, Q v := by
    intro L hL M
    induction M with
    | nil => intro _ v hv; exact hL v hv
    | cons m ms ih =>
        intro hM v hv
        rw [List.foldr_cons] at hv
        exact ins_closed m (hM m (by simp)) _
          (ih fun w hw => hM w (List.mem_cons_of_mem m hw)) v hv
  have hflat : ∀ a, Q a → ∀ w ∈ xflat S.gmult S.neutral a, Q w :=
    fun a ha w hw => hsub (ACU.isSubterm_of_mem_xflat hw) ha
  have gmultTop_closed : ∀ a b, Q a → Q b → Q (gmultTop S a b) := fun a b ha hb =>
    sorted_closed hneutral hgmult _ (foldr_closed _ (hflat a ha) _ (hflat b hb))
  have expTop_closed : ∀ b e, Q b → Q e → Q (expTop S b e) := by
    intro b e hb he
    unfold expTop
    split
    · exact hneutral
    · refine sorted_closed hneutral hgmult _ fun v hv => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
      exact dhrExp_closed c e (hflat b hb c hc) he
  -- the constructor
  by_cases h₁ : (f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ args.length = 2
  · obtain ⟨hf', hl⟩ := h₁
    match args, hl with
    | [a, b], _ =>
        have ha := hargs a (by simp)
        have hb := hargs b (by simp)
        rcases hf' with rfl | rfl | rfl | rfl
        · rw [top_add]; exact gmul_closed a b ha hb
        · rw [top_mult]; exact rmul_closed a b ha hb
        · rw [top_exp]; exact expTop_closed a b ha hb
        · rw [top_gmult]; exact gmultTop_closed a b ha hb
  by_cases h₂ : f = S.neg ∧ args.length = 1
  · obtain ⟨rfl, hl⟩ := h₂
    match args, hl with
    | [a], _ =>
        rw [top_neg]
        exact ginv_closed a (hargs a (by simp))
  rw [top_id S f args h₁ h₂]
  exact hdef

end Closure

/-! ## The construction laws -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The eight symbols of the module are constructors, at their arities**: decidable. -/
def symbolsConstructorsB (S : Symbols Sig.toGTermSignature) : Bool :=
  [S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult].all
    (fun f => !Sig.isDestructor f) &&
  ([S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult].map Sig.funArity ==
    [2, 1, 0, 2, 0, 2, 0, 2])

/-- An application of a constructor at its arity to constructible terms is constructible. -/
private theorem constructible_func {f : Sig.FunSym} {args : List Sig.GTerm}
    (hf : Sig.isDestructor f = false) (hlen : args.length = Sig.funArity f)
    (h : ∀ a ∈ args, a.Constructible) : (GTerm.func f args).Constructible := by
  refine ⟨?_, ?_⟩
  · rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
    exact ⟨by simpa using hf, fun a ha => (h a ha).1⟩
  · rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨hlen, fun a ha => (h a ha).2⟩

/-- An application to terms without a fresh name has none. -/
private theorem freshFree_func {f : Sig.FunSym} {args : List Sig.GTerm}
    (h : ∀ a ∈ args, a.freshFree = true) : (GTerm.func f args).freshFree = true := by
  rw [GTerm.freshFree_func, List.all_eq_true]
  exact h

private theorem forall_mem_pair {P : Sig.GTerm → Prop} {a b : Sig.GTerm} (ha : P a) (hb : P b) :
    ∀ x ∈ [a, b], P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

section Laws

variable (S : Symbols Sig.toGTermSignature)

/-- **The module's normalizing constructor keeps terms constructible**, at a constructor applied
at its arity to constructible terms. -/
theorem top_constructible (hS : symbolsConstructorsB S = true) (f : Sig.FunSym)
    (args : List Sig.GTerm) (hf : Sig.isDestructor f = false)
    (hlen : args.length = Sig.funArity f) (h : ∀ a ∈ args, a.Constructible) :
    (top S f args).Constructible := by
  simp only [symbolsConstructorsB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true', List.map_cons, List.map_nil, beq_iff_eq, List.cons.injEq, and_true]
    at hS
  obtain ⟨⟨da, dn, dz, dm, d1, de, du, dg⟩, aa, an, az, am, a1, ae, au, ag⟩ := hS
  exact top_closed GTerm.Constructible S (fun hs ht => ht.of_subterm hs)
    (constructible_func dz (by simp [az]) (by simp))
    (constructible_func d1 (by simp [a1]) (by simp))
    (constructible_func du (by simp [au]) (by simp))
    (fun a b ha hb => constructible_func da (by simp [aa]) (forall_mem_pair ha hb))
    (fun a ha => constructible_func dn (by simp [an]) (by simpa using ha))
    (fun a b ha hb => constructible_func dm (by simp [am]) (forall_mem_pair ha hb))
    (fun a b ha hb => constructible_func de (by simp [ae]) (forall_mem_pair ha hb))
    (fun a b ha hb => constructible_func dg (by simp [ag]) (forall_mem_pair ha hb))
    f args h (constructible_func hf hlen h)

/-- **The module's normalizing constructor keeps terms without a fresh name without one.** -/
theorem top_freshFree (f : Sig.FunSym) (args : List Sig.GTerm)
    (h : ∀ a ∈ args, a.freshFree = true) : (top S f args).freshFree = true :=
  top_closed (fun t : Sig.GTerm => t.freshFree = true) S
    (fun hs ht => GTerm.freshFree_of_subterm hs ht) rfl rfl rfl
    (fun a b ha hb => freshFree_func (forall_mem_pair (P := fun t => t.freshFree = true) ha hb))
    (fun a ha => freshFree_func (by simpa using ha))
    (fun a b ha hb => freshFree_func (forall_mem_pair (P := fun t => t.freshFree = true) ha hb))
    (fun a b ha hb => freshFree_func (forall_mem_pair (P := fun t => t.freshFree = true) ha hb))
    (fun a b ha hb => freshFree_func (forall_mem_pair (P := fun t => t.freshFree = true) ha hb))
    f args h (freshFree_func h)

/-- **A normal form of the carrier is one of the module's normalizing constructor**: at a symbol
of the module the carrier runs the module's table, which is the module's constructor away from a
binary `gmult` (`top_eq_off`) and on normal forms there (`top_eq_of_canon`); a head of the model's
equations is no symbol of the module, where the constructor builds the application. -/
theorem canon_of_normal (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)) {t : Sig.GTerm}
    (ht : (NormalizedEquationalTheory.carrier S D hd).normTerm t = t) : Canon (top S) t := by
  induction t using GTerm.inductionOn with
  | fresh n => trivial
  | const s => trivial
  | func f args ih =>
      have hsub : ∀ a ∈ args, (NormalizedEquationalTheory.carrier S D hd).normTerm a = a :=
        fun a ha => (NormalizedEquationalTheory.carrier S D hd).subtermNormal _ _ ht
          (.func ha (.refl a))
      have hc : ∀ a ∈ args, Canon (top S) a := fun a ha => ih a ha (hsub a ha)
      refine canon_func.mpr ⟨hc, ?_⟩
      have h1 : destrTop (NormalizedEquationalTheory.rtheory S) D f args = .func f args := by
        have h2 : (NormalizedEquationalTheory.carrier S D hd).normTerm (.func f args) =
            destrTop (NormalizedEquationalTheory.rtheory S) D f
              (args.map (NormalizedEquationalTheory.carrier S D hd).normTerm) := by
          show norm _ _ = _
          rw [norm_func]
          rfl
        rw [(List.map_congr_left hsub).trans (List.map_id args)] at h2
        exact h2.symm.trans ht
      cases hr : D.ruleFor f with
      | none =>
          rw [destrTop_of_none _ D hr] at h1
          change (perSymbol S).top f args = _ at h1
          by_cases hg : f = S.gmult ∧ args.length = 2
          · rw [top_eq_of_canon S f args hc]; exact h1
          · rw [top_eq_off S f args hg]; exact h1
      | some r =>
          obtain ⟨hrm, hh⟩ := D.ruleFor_some hr
          have hop : (perSymbol S).isOpaque f = true := hh ▸ hd.head_opaque r hrm
          have nm : ∀ {g : Sig.FunSym} {k}, (perSymbol S).lookup g = some k → f ≠ g :=
            fun hl he => by rw [he, SymbolNormalizer.isOpaque_of_lookup hl] at hop; cases hop
          exact top_id S f args
            (fun ⟨h, _⟩ => by
              rcases h with h | h | h | h
              · exact nm (lookup_add S) h
              · exact nm (lookup_mult S) h
              · exact nm (lookup_exp S) h
              · exact nm (lookup_gmult S) h)
            (fun ⟨h, _⟩ => nm (lookup_neg S) h)

/-- **The layer over the module's table, on normal forms, is the module's normalizing constructor,
or gives the right-hand side of a rule at the head.** -/
theorem destrTop_of_constructor (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)) (f : Sig.FunSym)
    (args : List Sig.GTerm)
    (hargs : ∀ a ∈ args, (NormalizedEquationalTheory.carrier S D hd).normTerm a = a) :
    destrTop (NormalizedEquationalTheory.rtheory S) D f args = top S f args ∨
      ∃ r ∈ D.rules, r.head = f ∧ ∃ τ,
        destrTop (NormalizedEquationalTheory.rtheory S) D f args = r.rhs.eval τ := by
  have hdef : (perSymbol S).top f args = top S f args := by
    by_cases hg : f = S.gmult ∧ args.length = 2
    · exact (top_eq_of_canon S f args fun a ha => canon_of_normal S D hd (hargs a ha)).symm
    · exact (top_eq_off S f args hg).symm
  cases hr : D.ruleFor f with
  | none => exact .inl ((destrTop_of_none _ D hr args).trans hdef)
  | some r =>
      cases hm : dmatchList r.args args [] with
      | none => exact .inl ((destrTop_of_nomatch _ D hr hm).trans hdef)
      | some σ =>
          obtain ⟨hrm, hh⟩ := D.ruleFor_some hr
          exact .inr ⟨r, hrm, hh, _, destrTop_of_match _ D hr hm⟩

/-- **The carrier of a model over the module has the construction laws**
(`GTheory.ConstructionLaws`): the module's table with the model's equations layered on it, whose
right-hand sides at constructors are public constants or nullary constructors (`hrhs`), over the
eight symbols as constructors at their arities (`hS`). -/
theorem constructionLaws_withDestructors (hS : symbolsConstructorsB S = true)
    (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S))
    (hrhs : D.rhsConstructorB = true) :
    (NormalizedEquationalTheory.carrier S D hd).ConstructionLaws := by
  have hnorm : ∀ (args : List Sig.GTerm),
      ∀ a ∈ args.map (norm (destrTop (NormalizedEquationalTheory.rtheory S) D)),
        (NormalizedEquationalTheory.carrier S D hd).normTerm a = a := fun _ a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact (NormalizedEquationalTheory.carrier S D hd).normTerm_idempotent b
  refine ⟨fun t => ?_, fun t => ?_⟩
  · change t.constructorOnly = true → t.wellFormed = true →
      (norm (destrTop (NormalizedEquationalTheory.rtheory S) D) t).constructorOnly = true ∧
        (norm (destrTop (NormalizedEquationalTheory.rtheory S) D) t).wellFormed = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro hco hwf; exact ⟨hco, hwf⟩
    | func f args ih =>
        intro hco hwf
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rw [norm_func]
        rcases destrTop_of_constructor S D hd f
            (args.map (norm (destrTop (NormalizedEquationalTheory.rtheory S) D))) (hnorm args) with
          h | ⟨r, hr, rfl, τ, h⟩
        · rw [h]
          refine top_constructible S hS _ _ hf (by simpa using hwf.1) fun a ha => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact ih b hb (hco.2 b hb) (hwf.2 b hb)
        · rw [h]
          obtain ⟨h1, h2, -⟩ := DestructorRules.rhsConstructorB_spec hrhs hr hf τ
          exact ⟨h1, h2⟩
  · change t.constructorOnly = true → t.freshFree = true →
      (norm (destrTop (NormalizedEquationalTheory.rtheory S) D) t).freshFree = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro _ hff; exact hff
    | func f args ih =>
        intro hco hff
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.freshFree_func, List.all_eq_true] at hff
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rw [norm_func]
        rcases destrTop_of_constructor S D hd f
            (args.map (norm (destrTop (NormalizedEquationalTheory.rtheory S) D))) (hnorm args) with
          h | ⟨r, hr, rfl, τ, h⟩
        · rw [h]
          refine top_freshFree S _ _ fun a ha => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact ih b hb (hco.2 b hb) (hff b hb)
        · rw [h]
          exact (DestructorRules.rhsConstructorB_spec hrhs hr hf τ).2.2

end Laws

end Tamalean.Metatheory.Theories.DHModule
