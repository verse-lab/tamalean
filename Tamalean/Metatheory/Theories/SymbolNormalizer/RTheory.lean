module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Laws
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Group
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Ring
public import Tamalean.Metatheory.Theory.JoinSound
public import Tamalean.Metatheory.Proof.Invariants.ACLayerAtoms
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Variants
public import Tamalean.Metatheory.Theories.SymbolNormalizer.CancelGroup
import Tamalean.Metatheory.ModuloE.EquationsSound

/-!
# A theory described per symbol, as a rewrite theory with its laws

From `LawfulSymbolNormalizer` alone: `SymbolNormalizer.top` is canonical on canonical arguments
(`topCanon`), certified (`cert`), has the layer-atom law (`layerAtomsClosed`) and is composable
(`composable`), so it has the swap law (`RTheory.Composable.swapAtEach`).
`SymbolNormalizer.rtheory` is the rewrite theory, whose kept symbols keep their arguments
(`RTheory.keepsArgs`: the search splits an equation of two of their applications) and whose AC-only
symbols are unions (`RTheory.unions`: the search matches an equation at one), and
`NormalizedEquationalTheory.ofSymbolNormalizer` the theory the frontend reads
(`NormalizedEquationalTheory.lean`).  It records the
tables of variants of the symbols with rules at the root (`SymbolNormalizer.variants`) and of its
groups' actions (`SymbolNormalizer.actionVariants`), on which the search splits.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} {P : SymbolNormalizer TSig} {E : Equations TSig}
  {rules : Equations TSig} (h : LawfulSymbolNormalizer P E rules)

/-! ## An AC symbol -/

section AC

variable {f u : TSig.FunSym} {m : Option (MergeForm TSig)} (hf : P.lookup f = some (.ac u m))

include h hf

theorem ac_unit : P.top u [] = .func u [] := (h.symbols f _ hf).1.1

theorem ac_top (a b : GTerm TSig) : P.top f [a, b] = (acMerge P u m).sum f u a b :=
  top_ac hf a b

theorem ac_merge : MergeLaws (acMerge P u m) E f u (layer P) (CanonAtom P.top f u) :=
  (h.symbols f _ hf).2.2

theorem ac_hasACU : ACU.HasACU E f u where
  ac e he := by
    refine (h.equations e).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨f⟩, ?_, he⟩))
    exact List.mem_filterMap.mpr ⟨(f, .ac u m), mem_of_lookup hf, rfl⟩
  unit := (h.symbols f _ hf).2.1

theorem canon_ac_top {a b : GTerm TSig} (ha : Canon P.top a) (hb : Canon P.top b) :
    Canon P.top (P.top f [a, b]) := by
  rw [ac_top h hf]
  exact canon_sum (ac_top h hf) (ac_unit h hf) (ac_merge h hf) ha hb

end AC

/-! ## An AC-only symbol -/

section ACOnly

variable {f : TSig.FunSym} (hf : P.lookup f = some .acOnly)

include h in
/-- AC's equations of an AC symbol of the theory are among the theory's. -/
theorem acSpec₁_sub {k : SymbolNorm TSig} (hf : P.lookup f = some k) (hk : k.isAC = true) :
    (AC.acSpec₁ f).equations ⊆ E := by
  intro e he
  refine (h.equations e).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨f⟩, ?_, ?_⟩))
  · exact List.mem_filterMap.mpr ⟨(f, k), mem_of_lookup hf, by simp [hk]⟩
  · simpa [AC.ACSpec.equations, AC.acSpec₁] using he

include hf

/-- A canonical term is canonical for AC of `f`. -/
theorem acCanon_of_canon : ∀ t : GTerm TSig, Canon P.top t → AC.Canon (AC.acSpec₁ f) t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; trivial
  | const s => intro _; trivial
  | func g args ih =>
      intro ht
      obtain ⟨hargs, hfix⟩ := canon_func.mp ht
      refine (AC.canon_func _ _ _).mpr ⟨fun a ha => ih a ha (hargs a ha), ?_⟩
      by_cases hg : g = f
      · subst hg; rw [← top_acOnly hf]; exact hfix
      · exact AC.acTop_none _ _ _ (by simp [AC.declFor_acSpec₁, Ne.symm hg])

/-- A term canonical for AC of `f`, whose `f`-atoms are canonical, is canonical. -/
theorem canon_of_acCanon : ∀ t : GTerm TSig, AC.Canon (AC.acSpec₁ f) t →
    (∀ y ∈ AC.bag f t, Canon P.top y) → Canon P.top t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _ hy; exact hy _ (by simp [AC.bag, Spine.spineOf])
  | const s => intro _ hy; exact hy _ (by simp [AC.bag, Spine.spineOf])
  | func g args ih =>
      intro ht hy
      by_cases happ : g = f ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := happ
        match args, hl, ih, ht, hy with
        | [b, e], _, ih, ht, hy =>
            obtain ⟨hargs, hfix⟩ := (AC.canon_func _ _ _).mp ht
            have hbag : AC.bag g (.func g [b, e]) = AC.bag g b ++ [e] := by
              simp [AC.bag, Spine.spineOf]
            rw [hbag] at hy
            refine canon_func.mpr ⟨fun a ha => ?_, by rw [top_acOnly hf]; exact hfix⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact ih a (by simp) (hargs a (by simp)) fun y hy' =>
                hy y (List.mem_append_left _ hy')
            · exact hy a (by simp)
      · refine hy _ ?_
        rw [AC.bag_of_not_app]
        · simp
        · rintro ⟨a, b, he⟩
          cases he
          exact happ ⟨rfl, rfl⟩

/-- AC normalization of canonical arguments at `f` is canonical. -/
theorem canon_acOnly_top {a b : GTerm TSig} (ha : Canon P.top a) (hb : Canon P.top b) :
    Canon P.top (AC.acTop (AC.acSpec₁ f) f [a, b]) := by
  have hd : (AC.acSpec₁ f).declFor f = some ⟨f⟩ := by simp [AC.declFor_acSpec₁]
  have ha' := acCanon_of_canon hf a ha
  have hb' := acCanon_of_canon hf b hb
  refine canon_of_acCanon hf _
    (AC.canon_acTop _ f [a, b] fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption) fun y hy => ?_
  rw [AC.bag_acTop_ac _ hd ha' hb'] at hy
  rcases List.mem_append.mp ((Sorted.mem_insertAll (ys := [])).mp hy |>.resolve_right
      (by simp)) with hy | hy
  · exact canon_of_subterm (AC.bag_subterm f a y hy) ha
  · exact canon_of_subterm (AC.bag_subterm f b y hy) hb

end ACOnly

/-! ## An abelian group -/

include h in
/-- A group's laws, from its equations among the theory's. -/
theorem group_hasGroup {f i u : TSig.FunSym} {m : Option (MergeForm TSig)}
    (hf : P.lookup f = some (.group i u m)) : DHGroup.HasGroup E f i u :=
  hasGroup_of_mem (acSpec₁_sub h hf rfl) (h.symbols f _ hf).2.2.1

/-- **A group's equations have one normal form on both sides**, on normal values. -/
theorem agree_groupEquations (hs : ∀ f k, P.lookup f = some k → SymbolLaws P E f k)
    {f i u : TSig.FunSym} {m : Option (MergeForm TSig)} (hf : P.lookup f = some (.group i u m))
    {e : GTermPattern TSig × GTermPattern TSig} (he : e ∈ SymbolNorm.groupEquations f i u)
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
  obtain ⟨hi, hu, -, hM, hN⟩ := hs f _ hf
  simp only [SymbolNorm.groupEquations, SymbolNorm.unitEquation, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, canon_norm_eq (hσ _), top_kept hu]
  · exact mulM_unit _ _ (top_groupM hf) (top_inverseM hi hf) hM hN (hσ _)
  · exact mulM_inv _ _ (top_groupM hf) (top_inverseM hi hf) hM hN (hσ _)

/-- An AC symbol, from an AC declaration of the theory. -/
theorem acDecl_entry {d : AC.SpineDecl TSig} (hd : d ∈ P.acDecls) :
    (∃ u m, P.lookup d.head = some (.ac u m)) ∨ P.lookup d.head = some .acOnly ∨
      (∃ i u m, P.lookup d.head = some (.group i u m)) ∨
        ∃ a n z o, P.lookup d.head = some (.ring a n z o) := by
  obtain ⟨⟨f, k⟩, hk, he⟩ := List.mem_filterMap.mp hd
  cases k with
  | ac u' m => cases he; exact .inl ⟨u', m, lookup_of_mem hk⟩
  | acOnly => cases he; exact .inr (.inl (lookup_of_mem hk))
  | group i u m => cases he; exact .inr (.inr (.inl ⟨i, u, m, lookup_of_mem hk⟩))
  | ring a n z o => cases he; exact .inr (.inr (.inr ⟨a, n, z, o, lookup_of_mem hk⟩))
  | kept | inverse _ _ | root _ => cases he

/-! ## A ring's product -/

/-- A ring's product computes the ring's operations, from its entry's facts and its sum's. -/
theorem ringOps_of_symbols (hs : ∀ f k, P.lookup f = some k → SymbolLaws P E f k)
    {f a n z o : TSig.FunSym} (hf : P.lookup f = some (.ring a n z o)) :
    ∃ (hd : [a, n, z, f, o].Nodup) (har : [a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]),
      ExpRing.RingOps (ringSyms hd har) P.top := by
  obtain ⟨ha, ho, hd, har, -⟩ := hs f _ hf
  obtain ⟨hn, hz, -⟩ := hs a _ ha
  exact ⟨hd, har, ringOps hf ha hn hz ho⟩

include h in
/-- A ring's equations, AC and its sum's among them, are among the theory's. -/
theorem ring_eqs_sub {f a n z o : TSig.FunSym} (hf : P.lookup f = some (.ring a n z o))
    (hd : [a, n, z, f, o].Nodup) (har : [a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]) :
    Engine.Theories.ExpRing.eqs (ringSyms hd har) ⊆ E := by
  obtain ⟨ha, -, -, -, hE⟩ := h.symbols f _ hf
  obtain ⟨-, -, hG, -⟩ := h.symbols a _ ha
  rw [Engine.Theories.ExpRing.eqs_eq]
  intro e he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact acSpec₁_sub h ha rfl he
  · exact acSpec₁_sub h hf rfl he
  · simp only [Engine.Theories.ExpRing.eqsWithoutAC, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hG _ (by simp [SymbolNorm.groupEquations, SymbolNorm.unitEquation, GTermPattern.x])
    · exact hG _ (by simp [SymbolNorm.groupEquations])
    · exact hE _ (by simp [SymbolNorm.ringEquations, SymbolNorm.unitEquation, GTermPattern.x])
    · exact hE _ (by simp [SymbolNorm.ringEquations, GTermPattern.x, GTermPattern.y,
        GTermPattern.z])

/-! ## Canonical -/

/-- **`top` maps canonical arguments to canonical results**, from the facts per symbol alone. -/
theorem topCanon_of_symbols (hs : ∀ f k, P.lookup f = some k → SymbolLaws P E f k) :
    TopCanon P.top := by
  intro f args hargs
  rw [canonList_iff] at hargs
  have hfunc : P.top f args = .func f args → Canon P.top (P.top f args) := fun he => by
    rw [he]; exact canon_func.mpr ⟨hargs, he⟩
  cases hl : P.lookup f with
  | none => exact hfunc (top_of_isOpaque (isOpaque_iff.mpr hl) args)
  | some k =>
      have hk := hs f k hl
      cases k with
      | kept => exact hfunc (top_kept hl args)
      | ac u m =>
          by_cases hlen : args.length = 2
          · match args, hlen, hargs with
            | [a, b], _, hargs =>
                rw [top_ac hl]
                exact canon_sum (top_ac hl) hk.1.1 hk.2.2 (hargs a (by simp)) (hargs b (by simp))
          · exact hfunc (top_ac_of_length hl hlen)
      | group i u m =>
          obtain ⟨hi, hu, -, hM, hN⟩ := hk
          by_cases hlen : args.length = 2
          · match args, hlen, hargs with
            | [a, b], _, hargs =>
                exact canon_mulM _ _ (top_groupM hl) (top_inverseM hi hl) (top_kept hu []) hM hN
                  (hargs a (by simp)) (hargs b (by simp))
          · exact hfunc (top_group_of_length hl hlen)
      | inverse m u =>
          obtain ⟨mg, hk⟩ := hk
          obtain ⟨-, hu, -, hM, hN⟩ := hs m _ hk
          by_cases hlen : args.length = 1
          · match args, hlen, hargs with
            | [a], _, hargs =>
                exact canon_invM _ _ (top_groupM hk) (top_inverseM hl hk) (top_kept hu []) hM hN
                  (hargs a (by simp))
          · exact hfunc (top_inverse_of_length hl hlen)
      | acOnly =>
          by_cases hlen : args.length = 2
          · match args, hlen, hargs with
            | [a, b], _, hargs =>
                rw [top_acOnly hl]
                exact canon_acOnly_top hl (hargs a (by simp)) (hargs b (by simp))
          · exact hfunc (by rw [top_acOnly hl]; exact AC.acTop_len _ _ _ hlen)
      | ring a n z o =>
          by_cases hlen : args.length = 2
          · match args, hlen, hargs with
            | [a, b], _, hargs =>
                obtain ⟨_, _, hR⟩ := ringOps_of_symbols hs hl
                exact canon_ring hR (hargs a (by simp)) (hargs b (by simp))
          · exact hfunc (top_ring_of_length hl hlen)
      | root r =>
          cases hr : r.rewrite f args with
          | none => exact hfunc (by rw [top_root hl, hr]; rfl)
          | some t => rw [top_root hl, hr]; exact hk.normal args t hargs hr

include h in
/-- **`top` maps canonical arguments to canonical results.** -/
theorem topCanon : TopCanon P.top := topCanon_of_symbols h.symbols

include h in
theorem canon_norm' (t : GTerm TSig) : Canon P.top (norm P.top t) := canon_norm (topCanon h) t

/-! ## Certified -/

include h in
/-- **`top` rewrites by the equations only.** -/
theorem stays_equal (f : TSig.FunSym) (args : List (GTerm TSig)) :
    EquationalEq E (.func f args) (P.top f args) := by
  cases hl : P.lookup f with
  | none => rw [top_of_isOpaque (isOpaque_iff.mpr hl)]; exact .refl _
  | some k =>
      have hk := h.symbols f k hl
      cases k with
      | kept => rw [top_kept hl]; exact .refl _
      | ac u m =>
          by_cases hlen : args.length = 2
          · match args, hlen with
            | [a, b], _ =>
                rw [ac_top h hl]
                exact eq_sum (ac_hasACU h hl) (ac_merge h hl) a b
          · rw [top_ac_of_length hl hlen]; exact .refl _
      | acOnly =>
          rw [top_acOnly hl]
          exact EquationalEq.mono (acSpec₁_sub h hl rfl) (AC.acTop_stays_equal _ f args)
      | group i u m =>
          obtain ⟨-, -, -, hM, hN⟩ := hk
          by_cases hlen : args.length = 2
          · match args, hlen with
            | [a, b], _ =>
                rw [top_groupM hl]; exact eq_gmulM _ _ hM hN (group_hasGroup h hl) a b
          · rw [top_group_of_length hl hlen]; exact .refl _
      | inverse m u =>
          obtain ⟨mg, hk⟩ := hk
          obtain ⟨-, -, -, hM, hN⟩ := h.symbols m _ hk
          by_cases hlen : args.length = 1
          · match args, hlen with
            | [a], _ =>
                rw [top_inverseM hl hk]; exact eq_ginvM _ _ hM hN (group_hasGroup h hk) a
          · rw [top_inverse_of_length hl hlen]; exact .refl _
      | ring a n z o =>
          by_cases hlen : args.length = 2
          · match args, hlen with
            | [a, b], _ =>
                obtain ⟨hd, har, -⟩ := ringOps_of_symbols h.symbols hl
                exact eq_ring hl (ring_eqs_sub h hl hd har) a b
          · rw [top_ring_of_length hl hlen]; exact .refl _
      | root r =>
          rw [top_root hl]
          cases hr : r.rewrite f args with
          | none => exact .refl _
          | some t => exact hk.equal args t hr

include h in
/-- **Both sides of each equation have one normal form.** -/
theorem equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ E → ∀ tv, norm P.top (lhs.eval tv) = norm P.top (rhs.eval tv) := by
  intro lhs rhs hmem tv
  have hidem : ∀ t, norm P.top (norm P.top t) = norm P.top t :=
    norm_idempotent_of_topCanon (topCanon h)
  rw [norm_eval_normTerm_valuation hidem tv lhs, norm_eval_normTerm_valuation hidem tv rhs]
  have hc : ∀ x, Canon P.top (norm P.top (tv x)) := fun x => canon_norm' h _
  rcases List.mem_append.mp ((h.equations _).mp hmem) with hac | hr
  · obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp hac
    rcases acDecl_entry hd with ⟨u, m, hf⟩ | hf | ⟨i, u, m, hf⟩ | ⟨a, n, z, o, hf⟩
    · have hop := ac_top h hf
      have hM := ac_merge h hf
      simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
      have hx : ∀ x, ∀ v ∈ Theories.Xor.xflat d.head u (norm P.top (tv x)),
          CanonAtom P.top d.head u v :=
        fun x => canonAtom_xflat hop hM (hc x)
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
          norm_func, canon_norm_eq (hc _), hop]
      · exact sum_swap hM (hx _) (hx _) (hx _)
      · exact sum_comm hM (hx _) (hx _)
    · -- AC normalization's own agreement, on values canonical for both
      have hA := AC.acTop_equations_agree (AC.acSpec₁ d.head) lhs rhs
        (by simpa [AC.ACSpec.equations, AC.acSpec₁] using he) fun x => norm P.top (tv x)
      have hcA : ∀ x, norm (AC.acTop (AC.acSpec₁ d.head)) (norm P.top (tv x)) = norm P.top (tv x) :=
        fun x => AC.canon_norm_eq _ _ (acCanon_of_canon hf _ (hc x))
      simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [AC.acNorm, GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
          List.map_nil, norm_func, canon_norm_eq (hc _), hcA, top_acOnly hf] at hA ⊢ <;>
        exact hA
    · obtain ⟨hi, hu, -, hM, hN⟩ := h.symbols _ _ hf
      simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
          norm_func, canon_norm_eq (hc _)]
      · exact mulM_swap _ _ (top_groupM hf) (top_inverseM hi hf) (top_kept hu []) hM hN
          (hc _) (hc _) (hc _)
      · exact mulM_comm _ _ (top_groupM hf) (top_inverseM hi hf) hM hN (hc _) (hc _)
    · obtain ⟨_, _, hR⟩ := ringOps_of_symbols h.symbols hf
      exact agree_ringAC hR he _ hc
  · exact h.rules_agree _ hr _ hc

include h in
/-- **`top` is a certified normalizing constructor for the equations.** -/
theorem cert : NormalizerCert E P.top where
  stays_equal := stays_equal h
  output_normal := output_normal_of_topCanon (topCanon h)
  equations_agree := equations_agree h

/-! ## Only AC reaches the solver -/

/-- A term canonical for each declaration's one-symbol spec is canonical for the spec. -/
theorem acCanon_of_decls (A : AC.ACSpec TSig) :
    ∀ t : GTerm TSig, (∀ d ∈ A.decls, AC.Canon (AC.acSpec₁ d.head) t) → AC.Canon A t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; trivial
  | const s => intro _; trivial
  | func g args ih =>
      intro hd
      rw [AC.canon_func]
      refine ⟨fun a ha => ih a ha fun d hdm => ((AC.canon_func _ _ _).mp (hd d hdm)).1 a ha, ?_⟩
      cases hA : A.declFor g with
      | none => exact AC.acTop_id A g args (.inl hA)
      | some d =>
          have hdm := AC.declFor_mem A hA
          have hhead := AC.declFor_head A hA
          rw [Join.acTop_congr (A' := AC.acSpec₁ d.head) (by simp [hA, AC.declFor_acSpec₁, hhead])]
          exact ((AC.canon_func _ _ _).mp (hd d hdm)).2

include h in
/-- **Normal forms are AC-canonical.** -/
theorem acNormal (t : GTerm TSig) :
    norm (AC.acTop P.acSpec) (norm P.top t) = norm P.top t := by
  refine AC.canon_norm_eq _ _ (acCanon_of_decls _ _ fun d hd => ?_)
  rcases acDecl_entry hd with ⟨u, m, hf⟩ | hf | ⟨i, u, m, hf⟩ | ⟨a, n, z, o, hf⟩
  · have hop := ac_top h hf
    have hM := ac_merge h hf
    exact (ACU.canon_ac (op := d.head) (u := u) (fun _ _ hc => canon_args hc)
      (fun t ht => (canon_xflat hop hM t ht).1) (encode_xflat hop hM) _
      (canon_norm' h t)).1
  · exact acCanon_of_canon hf _ (canon_norm' h t)
  · obtain ⟨hi, -, -, hM, hN⟩ := h.symbols _ _ hf
    exact acCanon_mulM _ _ (top_groupM hf) (top_inverseM hi hf) hM hN _ (canon_norm' h t)
  · obtain ⟨_, _, hR⟩ := ringOps_of_symbols h.symbols hf
    exact ring_acCanon hR _ (canon_norm' h t)

/-! ## The clash gates -/

theorem topShape_of_shapeSafe {f : TSig.FunSym} (hs : P.shapeSafe f = true)
    (args : List (GTerm TSig)) : Spine.topShape (P.top f args) = some (f, args.length) := by
  cases hl : P.lookup f with
  | none => rw [top_of_isOpaque (isOpaque_iff.mpr hl) args]; rfl
  | some k =>
      have hm := mem_of_lookup hl
      cases k with
      | kept => rw [top_kept hl args]; rfl
      | acOnly => rw [top_acOnly hl]; exact AC.topShape_acTop _ _ _
      | ac _ _ | group _ _ _ | inverse _ _ | ring _ _ _ _ | root _ =>
          exfalso
          simp only [SymbolNormalizer.shapeSafe, Bool.not_eq_eq_eq_not, Bool.not_true,
            List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and] at hs
          simpa [SymbolNorm.keepsShape] using hs _ hm rfl

theorem shapeSafe_of_isOpaque {f : TSig.FunSym} (h : P.isOpaque f = true) :
    P.shapeSafe f = true := by
  simp only [SymbolNormalizer.isOpaque, SymbolNormalizer.shapeSafe, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.any_eq_false, beq_iff_eq, Bool.and_eq_true, not_and] at h ⊢
  exact fun e he hf => absurd hf (h e he)

/-- The clash gates are sound. -/
theorem gatedShape : GTermPattern.GatedShape (norm P.top) P.isOpaque P.shapeSafe where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    rw [norm_func, topShape_of_shapeSafe hf, List.length_map]
  argwise f hf args := by rw [norm_func, top_of_isOpaque hf]
  opaque_shape _ hf := shapeSafe_of_isOpaque hf

/-! ## Local -/

include h in
/-- **The layer-atom law**: at a symbol of the theory, a layer atom of the result is one of an
argument. -/
theorem layerAtomsClosed : LayerAtomsClosed (layer P) P.top := by
  intro f hf args v hv
  obtain ⟨k, hl⟩ := lookup_of_layer hf
  have hk := h.symbols f k hl
  have hfunc : P.top f args = .func f args → ∃ a ∈ args, v ∈ layerAtoms (layer P) a :=
    fun he => (mem_layerAtoms_func_in hf).mp (he ▸ hv)
  cases k with
  | kept => exact hfunc (top_kept hl args)
  | ac u m =>
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [a, b], _ =>
            rw [ac_top h hl] at hv
            rcases layerAtoms_sum hf (h.symbols f _ hl).1.2 (ac_merge h hl) hv
              with h' | h'
            · exact ⟨a, by simp, h'⟩
            · exact ⟨b, by simp, h'⟩
      · exact hfunc (top_ac_of_length hl hlen)
  | root r =>
      cases hr : r.rewrite f args with
      | none => exact hfunc (by rw [top_root hl, hr]; rfl)
      | some t =>
          rw [top_root hl, hr] at hv
          exact hk.layer args t hr v hv
  | acOnly =>
      rw [top_acOnly hl] at hv
      exact AC.layerAtoms_acTop _ hf args hv
  | group i u m =>
      obtain ⟨hi, hu, -, hM, hN⟩ := id hk
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [a, b], _ =>
            rw [top_groupM hl] at hv
            rcases layerAtoms_gmulM _ _ hM hN hf (layer_of_lookup hi) (layer_of_lookup hu) hv
              with h' | h'
            · exact ⟨a, by simp, h'⟩
            · exact ⟨b, by simp, h'⟩
      · exact hfunc (top_group_of_length hl hlen)
  | inverse m u =>
      obtain ⟨mg, hk⟩ := id hk
      obtain ⟨-, hu, -, hM, hN⟩ := h.symbols m _ hk
      by_cases hlen : args.length = 1
      · match args, hlen with
        | [a], _ =>
            rw [top_inverseM hl hk] at hv
            exact ⟨a, by simp, layerAtoms_ginvM _ _ hM hN (layer_of_lookup hk) hf
              (layer_of_lookup hu) hv⟩
      · exact hfunc (top_inverse_of_length hl hlen)
  | ring a' n z o =>
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [a, b], _ =>
            obtain ⟨hn, hz, -⟩ := h.symbols a' _ hk.1
            rcases layerAtoms_ring hl (layer_of_lookup hk.1) (layer_of_lookup hn)
                (layer_of_lookup hz) hf (layer_of_lookup hk.2.1) hv with h' | h'
            · exact ⟨a, by simp, h'⟩
            · exact ⟨b, by simp, h'⟩
      · exact hfunc (top_ring_of_length hl hlen)

include h in
theorem alien_subterm : ∀ f, P.isOpaque f = false → ∀ (args : List (GTerm TSig)) (v : GTerm TSig),
    v.IsSubterm (P.top f args) → (∀ g bs, v = .func g bs → P.isOpaque g = true) →
    ∃ a ∈ args, v.IsSubterm a :=
  fun f hf args v hsub hv => (layerAtomsClosed h).alien_subterm f (by simp [layer, hf]) args v hsub
    fun g bs he => by simp [layer, hv g bs he]

include h in
/-- **The weak freshness law**: a fresh name of a normal form is one of an argument's. -/
theorem fresh_occurs : NormFreshOccurs (norm P.top) := by
  intro f args n he
  rw [norm_func] at he
  cases hf : P.isOpaque f
  · obtain ⟨c, hcm, hsub⟩ := alien_subterm h f hf _ (.fresh n) (by rw [he]; exact .refl _)
      (fun _ _ heq => by cases heq)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    exact ⟨a, ha, hsub⟩
  · rw [top_of_isOpaque hf] at he
    cases he

/-! ## The groups -/

theorem groupAt_of_check {op i u : TSig.FunSym} (hg : P.groupAtB op i u = true) :
    P.lookup op = some (.group i u none) ∧ P.lookup i = some (.inverse op u) ∧
      P.lookup u = some .kept := by
  unfold SymbolNormalizer.groupAtB at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · split at h1
    · next i' u' hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        rw [hl, h1.1, h1.2]
    · cases h1
  · split at h2
    · next m u' hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [hl, h2.1, h2.2]
    · cases h2
  · split at h3
    · assumption
    · cases h3

theorem mem_groups {G : SymbolGroup TSig} (hG : G ∈ P.groups) :
    (∃ op i u, P.groupAtB op i u = true ∧ G = ⟨op, some i, u⟩) ∨
      ∃ op u, P.lookup op = some (.ac u (some .cancel)) ∧ P.lookup u = some .kept ∧
        G = ⟨op, none, u⟩ := by
  obtain ⟨⟨op, k⟩, hm, he⟩ := List.mem_filterMap.mp hG
  dsimp only at he
  split at he
  · split at he
    · next hg => cases he; exact .inl ⟨_, _, _, hg, rfl⟩
    · cases he
  · split at he
    · next hu => cases he; exact .inr ⟨_, _, lookup_of_mem hm, hu, rfl⟩
    · cases he
  · cases he

section Group

variable {op i u : TSig.FunSym} (hg : P.groupAtB op i u = true)

include hg in
theorem norm_groupOp (a b : GTerm TSig) :
    norm P.top (.func op [a, b]) = Theories.DHGroup.gmul op i u (norm P.top a) (norm P.top b) := by
  rw [norm_func]; exact top_group (groupAt_of_check hg).1 _ _

include hg in
theorem norm_groupInv (a : GTerm TSig) :
    norm P.top (.func i [a]) = Theories.DHGroup.ginv op i u (norm P.top a) := by
  rw [norm_func]; exact top_inverse (groupAt_of_check hg).2.1 (groupAt_of_check hg).1 _

include hg in
theorem norm_groupUnit : norm P.top (.func u []) = .func u [] := by
  rw [norm_func]; exact top_kept (groupAt_of_check hg).2.2 _

include h hg in
/-- **The law of a table's group**: the normal forms of `a·a⁻¹` and `u`, of `(a·b⁻¹)·b` and `a`,
of `u·a` and `a`, of `a·b` and `b·a`, and of `(a·b)·c` and `a·(b·c)` agree, by their coefficients
(`canon_ext_coef`). -/
theorem group_law : (⟨op, some i, u⟩ : SymbolGroup TSig).Law (norm P.top) := by
  obtain ⟨hop, hi, hu⟩ := groupAt_of_check hg
  have tm : ∀ a b, P.top op [a, b] = Theories.DHGroup.gmul op i u a b := top_group hop
  have ti : ∀ a, P.top i [a] = Theories.DHGroup.ginv op i u a := top_inverse hi hop
  have tu : P.top u [] = .func u [] := top_kept hu []
  have hc := canon_norm' h
  have hm := norm_groupOp hg
  have hv := norm_groupInv hg
  have ho := norm_groupUnit hg
  refine ⟨fun a => ?_, fun a b => ?_, fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · simp only [SymbolGroup.mulT, SymbolGroup.invT, SymbolGroup.unitT, hm, hv, ho]
    exact canon_ext_coef tm ti (canon_gmul tm ti tu (hc a) (canon_ginv tm ti tu (hc a)))
      (canon_groupUnit tu) fun x => by
        simp only [DHGroup.coef_gmul, DHGroup.coef_ginv, DHGroup.coef_one]; omega
  · simp only [SymbolGroup.mulT, SymbolGroup.invT, hm, hv]
    refine canon_ext_coef tm ti (canon_gmul tm ti tu (canon_gmul tm ti tu (hc a)
      (canon_ginv tm ti tu (hc b))) (hc b)) (hc a) fun x => ?_
    simp only [DHGroup.coef_gmul, DHGroup.coef_ginv]
    omega
  · simp only [SymbolGroup.mulT, SymbolGroup.unitT, hm, ho]
    exact gmul_one_left_of_canon tm ti (hc a)
  · simp only [SymbolGroup.mulT, hm]
    exact canon_ext_coef tm ti (canon_gmul tm ti tu (hc a) (hc b))
      (canon_gmul tm ti tu (hc b) (hc a)) fun x => by simp only [DHGroup.coef_gmul]; omega
  · simp only [SymbolGroup.mulT, hm]
    exact canon_ext_coef tm ti (canon_gmul tm ti tu (canon_gmul tm ti tu (hc a) (hc b)) (hc c))
      (canon_gmul tm ti tu (hc a) (canon_gmul tm ti tu (hc b) (hc c))) fun x => by
        simp only [DHGroup.coef_gmul]; omega

include hg in
/-- **The degree law of a table's group** (`degreeLaw_of_ops`). -/
theorem group_degreeLaw : (⟨op, some i, u⟩ : SymbolGroup TSig).DegreeLaw (norm P.top) :=
  DHGroup.degreeLaw_of_ops (norm_groupOp hg) (norm_groupInv hg) (norm_groupUnit hg)

include h hg in
/-- **A table's group is torsion-free**: the coefficients of `aⁿ⁺¹` are `n + 1` times those of
`a`, so where they are all `0`, those of `a` are, and `a` is the unit. -/
theorem group_torsionFree : (⟨op, some i, u⟩ : SymbolGroup TSig).TorsionFree (norm P.top) := by
  obtain ⟨hop, hi, hu⟩ := groupAt_of_check hg
  have tm : ∀ a b, P.top op [a, b] = Theories.DHGroup.gmul op i u a b := top_group hop
  have ti : ∀ a, P.top i [a] = Theories.DHGroup.ginv op i u a := top_inverse hi hop
  have tu : P.top u [] = .func u [] := top_kept hu []
  have hc := canon_norm' h
  have hm := norm_groupOp hg
  have ho := norm_groupUnit hg
  have hpow : ∀ (a : GTerm TSig) (n : Nat),
      Canon P.top (norm P.top ((⟨op, some i, u⟩ : SymbolGroup TSig).powT a n)) ∧
      ∀ x, DHGroup.coef op i u x (norm P.top ((⟨op, some i, u⟩ : SymbolGroup TSig).powT a n)) =
        n * DHGroup.coef op i u x (norm P.top a) := by
    intro a n
    induction n with
    | zero =>
        simp only [SymbolGroup.powT, SymbolGroup.unitT, ho]
        exact ⟨canon_groupUnit tu, fun x => by simp [DHGroup.coef_one]⟩
    | succ n ih =>
        simp only [SymbolGroup.powT, SymbolGroup.mulT, hm] at ih ⊢
        refine ⟨canon_gmul tm ti tu (hc a) ih.1, fun x => ?_⟩
        have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
        rw [DHGroup.coef_gmul, ih.2 x, hn, Int.add_mul, Int.one_mul, Int.add_comm]
  intro n a hn
  simp only [SymbolGroup.unitT, ho] at hn ⊢
  refine canon_ext_coef tm ti (hc a) (canon_groupUnit tu) fun x => ?_
  have := (hpow a (n + 1)).2 x
  rw [hn, DHGroup.coef_one] at this
  rw [DHGroup.coef_one]
  have hn' : ((n + 1 : Nat) : Int) ≠ 0 := by omega
  exact (Int.mul_eq_zero.mp this.symm).resolve_left hn'

end Group

include h in
/-- **The table's groups have their laws.** -/
theorem groups_sound : ∀ G ∈ P.groups, G.Law (norm P.top) ∧ G.DegreeLaw (norm P.top) ∧
    G.inTheory P.isOpaque = true := by
  intro G hG
  rcases mem_groups hG with ⟨op, i, u, hg, rfl⟩ | ⟨op, u, hop, hu, rfl⟩
  · obtain ⟨hop, hi, hu⟩ := groupAt_of_check hg
    refine ⟨group_law h hg, group_degreeLaw hg, ?_⟩
    simp [SymbolGroup.inTheory, isOpaque_of_lookup hop, isOpaque_of_lookup hi,
      isOpaque_of_lookup hu]
  · refine ⟨cancel_law (canon_norm' h) hop hu, cancel_degreeLaw (canon_norm' h) hop hu, ?_⟩
    simp [SymbolGroup.inTheory, isOpaque_of_lookup hop, isOpaque_of_lookup hu]

include h in
/-- …and are torsion-free. -/
theorem torsionFree_sound : ∀ G ∈ P.groups, G.hasInverse = true → G.TorsionFree (norm P.top) := by
  intro G hG hi
  rcases mem_groups hG with ⟨op, i, u, hg, rfl⟩ | ⟨op, u, -, -, rfl⟩
  · exact group_torsionFree h hg
  · cases hi

/-! ## The tower heads -/

/-- **A group's action that distributes over no symbol is a tower head**: over an atom `a`,
`f(a, e)` is `a` or `f(a, e)`, and `f(f(a, w), e)` is `f(a, w)`, `a` or `f(a, w·e)`. -/
theorem towerHead_sound : ∀ f, P.towerHead f = true →
    P.isOpaque f = false ∧ GTermPattern.TowerTop P.top f := by
  intro f hf
  unfold SymbolNormalizer.towerHead at hf
  split at hf
  · next m i o n hl =>
      refine ⟨isOpaque_of_lookup hl, fun a ha w e => ?_⟩
      have ht : ∀ b, P.top f [b, e] =
          Theories.DHMonoid.expTop f o n (Theories.DHGroup.gmul m i o) b e := fun b => by
        rw [top_root hl]; rfl
      rw [ht, ht]
      simp only [Theories.DHMonoid.expTop, GTermPattern.InTower]
      refine ⟨?_, ?_⟩
      · split
        · exact .inl rfl
        · split
          · rename_i h; subst h; cases ha
          · cases a with
            | func _ _ => cases ha
            | _ => exact .inr ⟨e, rfl⟩
      · by_cases he : e = .func o []
        · simp only [he, ↓reduceIte]; exact .inr ⟨w, rfl⟩
        · simp only [he, ↓reduceIte, GTerm.func.injEq, List.cons_ne_nil, and_false]
          split
          · exact .inl rfl
          · exact .inr ⟨_, rfl⟩
  · cases hf

/-! ## The variants of a group's action -/

/-- A kept symbol's application is its own normal form. -/
theorem top_of_keepsArgs {P : SymbolNormalizer TSig} {f : TSig.FunSym} (h : P.keepsArgs f = true)
    (args : List (GTerm TSig)) : P.top f args = .func f args := by
  obtain ⟨⟨g, k⟩, hm, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, hk⟩ := he
  cases k <;> simp at hk
  exact top_kept (lookup_of_mem hm) args

/-- A term is no argument of its own application. -/
private theorem ne_func_left (f : TSig.FunSym) (t r : GTerm TSig) : t ≠ .func f [t, r] := by
  intro h
  have := congrArg sizeOf h
  simp only [GTerm.func.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at this
  omega

/-- A term is no argument's argument of an application. -/
private theorem ne_func_left_left (f g : TSig.FunSym) (a b c : GTerm TSig) :
    a ≠ .func f [.func g [a, b], c] := by
  intro h
  have := congrArg sizeOf h
  simp only [GTerm.func.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at this
  omega

theorem mem_actionVariants {V : SymbolVariants TSig} (hV : V ∈ P.actionVariants) :
    ∃ f m i o n, P.lookup f = some (.root (.action (.group m i o) n none)) ∧
      P.groupAtB m i o = true ∧ P.keepsArgs n = true ∧ V = SymbolNormalizer.actionTable f m o n ∧
      V.inTheory P.isOpaque = true := by
  obtain ⟨⟨f, k⟩, hm, hk⟩ := List.mem_filterMap.mp hV
  dsimp only at hk
  split at hk
  · split at hk
    · next hc =>
        cases hk
        simp only [Bool.and_eq_true] at hc
        exact ⟨f, _, _, _, _, lookup_of_mem hm, hc.1.1, hc.1.2, rfl, hc.2⟩
    · cases hk
  · cases hk

section Action

open SymbolNormalizer (actionTable actionUnitExponent actionNeutralBase actionCollapse actionTower
  actionIrreducible)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)

variable {f m i o n : TSig.FunSym} (hf : P.lookup f = some (.root (.action (.group m i o) n none)))

include hf in
theorem top_groupAction (b e : GTerm TSig) :
    P.top f [b, e] = Theories.DHMonoid.expTop f o n (Theories.DHGroup.gmul m i o) b e := by
  rw [top_root hf]; rfl

include hf in
/-- **A normal application of a group's action** has normal arguments, an exponent other than the
unit, and a base neither the absorbing base nor an application of the action. -/
theorem canon_groupAction {b e : GTerm TSig} :
    Canon P.top (.func f [b, e]) ↔ Canon P.top b ∧ Canon P.top e ∧ e ≠ .func o [] ∧
      b ≠ .func n [] ∧ ¬ Spine.IsApp f b := by
  rw [canon_func, top_groupAction hf]
  constructor
  · rintro ⟨hargs, hfix⟩
    have he1 : e ≠ .func o [] := by
      rintro rfl
      rw [expTop_one] at hfix
      exact ne_func_left _ _ _ hfix
    have hbn : b ≠ .func n [] := by
      rintro rfl
      rw [expTop_neutral he1] at hfix
      simp at hfix
    have hba : ¬ Spine.IsApp f b := by
      rintro ⟨b', e', rfl⟩
      rw [expTop_exp he1] at hfix
      split at hfix
      · exact ne_func_left_left _ _ _ _ _ hfix
      · simp only [GTerm.func.injEq, List.cons.injEq] at hfix
        exact ne_func_left _ _ _ hfix.2.1
    exact ⟨hargs b (by simp), hargs e (by simp), he1, hbn, hba⟩
  · rintro ⟨hb, he, he1, hbn, hba⟩
    refine ⟨fun a ha => ?_, expTop_other he1 hbn hba⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption

variable (hg : P.groupAtB m i o = true)

include h hf hg in
/-- **The covering law of a group's action's variants**, in every closed set of normal forms: the
five cases of the action at two normal forms, with the values of the metavariables subterms of
the arguments or the normal form of a product of two of them. -/
theorem actionTable_coverIn :
    (actionTable f m o n).CoverIn (norm P.top) (fun g => !P.isOpaque g) := by
  obtain ⟨hop, hi, hu⟩ := groupAt_of_check hg
  have tm : ∀ a b, P.top m [a, b] = Theories.DHGroup.gmul m i o a b := top_group hop
  have ti : ∀ a, P.top i [a] = Theories.DHGroup.ginv m i o a := top_inverse hi hop
  have tu : P.top o [] = .func o [] := top_kept hu []
  have ht := topCanon h
  intro Q hQ args hl hargs
  match args, hl with
  | [b, e], _ =>
  have hPb := hargs b (by simp)
  have hPe := hargs e (by simp)
  have hb := hQ.normal b hPb
  have he := hQ.normal e hPe
  have hcb : Canon P.top b := hb ▸ canon_norm ht b
  have hce : Canon P.top e := he ▸ canon_norm ht e
  have hexp : norm P.top (.func f [b, e]) =
      Theories.DHMonoid.expTop f o n (Theories.DHGroup.gmul m i o) b e := by
    rw [norm_func]; simp [hb, he, top_groupAction hf]
  by_cases he1 : e = .func o []
  · -- the exponent is the unit
    subst he1
    refine ⟨actionUnitExponent o, by simp [actionTable], fun _ => b, fun _ _ => hPb, ?_⟩
    refine ⟨by simp [actionUnitExponent, hb, he], by simp [actionUnitExponent],
      by simp [actionUnitExponent], ?_⟩
    simp only [actionTable, actionUnitExponent, GTermPattern.eval_metaVar]
    rw [hexp, expTop_one, hb]
  by_cases hbn : b = .func n []
  · -- the base is the absorbing base
    subst hbn
    refine ⟨actionNeutralBase n, by simp [actionTable], fun _ => e, fun _ _ => hPe, ?_⟩
    refine ⟨by simp [actionNeutralBase, hb, he], by simp [actionNeutralBase],
      by simp [actionNeutralBase], ?_⟩
    simp only [actionTable, actionNeutralBase, GTermPattern.eval_func, List.map_nil]
    rw [hexp, expTop_neutral he1, hb]
  by_cases hba : Spine.IsApp f b
  · -- the base is an application of the action
    obtain ⟨b', e', rfl⟩ := hba
    obtain ⟨hb', he', _, hb'n, hb'a⟩ := (canon_groupAction hf).mp hcb
    have hnb' := canon_norm_eq hb'
    have hPb' : Q b' := hQ.sub _ _ hPb (.func (by simp) (.refl _))
    have hPe' : Q e' := hQ.sub _ _ hPb (.func (by simp) (.refl _))
    have hmul : norm P.top (.func m [e', e]) = Theories.DHGroup.gmul m i o e' e := by
      rw [norm_func]; simp [canon_norm_eq he', he, tm]
    have hcm := canon_gmul tm ti tu he' hce
    by_cases hm : Theories.DHGroup.gmul m i o e' e = .func o []
    · -- the tower collapses
      refine ⟨actionCollapse f m o, by simp [actionTable], fun x => [b', e', e].getD x.val b',
        fun x _ => ?_, ?_⟩
      · rcases x with ⟨_ | _ | _ | _⟩ <;> simp [hPb', hPe', hPe]
      refine ⟨by simp [actionCollapse, hb, he], ?_, by simp [actionCollapse, hb], ?_⟩
      · simp only [actionCollapse, List.mem_singleton, forall_eq, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hmul, hm, canon_norm_eq (canon_groupUnit tu)]
      · simp only [actionTable, actionCollapse, GTermPattern.eval_metaVar, List.getD_cons_zero]
        rw [hexp, expTop_exp he1, hnb']
        split
        · rfl
        · contradiction
    · -- the tower is the irreducible `f(b', e'·e)`
      have hPF : Q (Theories.DHGroup.gmul m i o e' e) :=
        hmul ▸ hQ.app m [e', e] (by simp [isOpaque_of_lookup hop]) (by simp [hPe', hPe])
      refine ⟨actionTower f m, by simp [actionTable],
        fun x => [b', e', e, Theories.DHGroup.gmul m i o e' e].getD x.val b', fun x _ => ?_, ?_⟩
      · rcases x with ⟨_ | _ | _ | _ | _⟩ <;> simp [hPb', hPe', hPe, hPF]
      refine ⟨by simp [actionTower, hb, he], ?_, ?_, ?_⟩
      · simp only [actionTower, List.mem_singleton, forall_eq, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hmul, canon_norm_eq hcm]
      · simp only [actionTower, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        exact ⟨hb, canon_norm_eq ((canon_groupAction hf).mpr ⟨hb', hcm, hm, hb'n, hb'a⟩)⟩
      · simp only [actionTable, actionTower, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hexp, expTop_exp he1]
        simp only [hm, ↓reduceIte]
        rw [canon_norm_eq ((canon_groupAction hf).mpr ⟨hb', hcm, hm, hb'n, hb'a⟩)]
  · -- `f(b, e)` is irreducible
    have hirr : norm P.top (.func f [b, e]) = .func f [b, e] := by
      rw [hexp, expTop_other he1 hbn hba]
    refine ⟨actionIrreducible f, by simp [actionTable], fun x => [b, e].getD x.val b,
      fun x _ => ?_, ?_⟩
    · rcases x with ⟨_ | _ | _⟩ <;> simp [hPb, hPe]
    refine ⟨by simp [actionIrreducible, hb, he], by simp [actionIrreducible], ?_, ?_⟩
    · simp only [actionIrreducible, List.mem_singleton, forall_eq, GTermPattern.eval_func,
        GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact hirr
    · simp only [actionTable, actionIrreducible, GTermPattern.eval_func,
        GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
      simp only [List.getD_cons_succ, List.getD_cons_zero]

include h hf hg in
/-- **The rewriting law of a group's action's variants**: an application whose exponent is the
unit, whose base is the absorbing base, or whose base is an application of the action is
rewritten, to its base, to the absorbing base, or down the tower, and none of them is the
application.  The last case reads that the base is an application in normal form, the
normal-form condition on the base pattern `f(?0, ?1)`. -/
theorem actionTable_rewrites (hn : P.keepsArgs n = true) :
    (actionTable f m o n).Rewrites (norm P.top) := by
  have ht := topCanon h
  have hidem : ∀ t, norm P.top (norm P.top t) = norm P.top t :=
    fun t => canon_norm_eq (canon_norm ht t)
  have ho : norm P.top (.func o []) = .func o [] := by
    rw [norm_func]; exact top_kept (groupAt_of_check hg).2.2 []
  have hnn : norm P.top (.func n []) = .func n [] := by
    rw [norm_func]; exact top_of_keepsArgs hn []
  have hexp : ∀ {b e : GTerm TSig}, norm P.top b = b → norm P.top e = e →
      norm P.top (.func f [b, e]) =
        Theories.DHMonoid.expTop f o n (Theories.DHGroup.gmul m i o) b e := fun hb he => by
    rw [norm_func]; simp [hb, he, top_groupAction hf]
  -- the base is an application of the action in normal form: down the tower
  have htower : ∀ c : Variant TSig,
      c.args = [.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] →
      .func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] ∈ c.normal → ∀ σ : TermValuation TSig,
      (∀ p ∈ c.args, p ∈ c.normal → Variant.RootNormal (norm P.top) σ p) →
      norm P.top (.func f (c.args.map fun p => norm P.top (p.eval σ))) ≠
        .func f (c.args.map fun p => norm P.top (p.eval σ)) := by
    intro c hargs hn σ hroot
    have hr := hroot _ (by simp [hargs]) hn
    simp only [Variant.RootNormal, GTermPattern.eval_func, GTermPattern.eval_metaVar,
      List.map_cons, List.map_nil] at hr
    simp only [hargs, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
      GTermPattern.eval_func, hr]
    generalize norm P.top (σ ⟨0⟩) = b' at hr ⊢
    generalize norm P.top (σ ⟨1⟩) = e' at hr ⊢
    have hB : norm P.top (.func f [b', e']) = .func f [b', e'] := by
      rw [← hr, hidem]
    rw [hexp hB (hidem _)]
    by_cases he : norm P.top (σ ⟨2⟩) = .func o []
    · rw [he, expTop_one]
      exact ne_func_left _ _ _
    · rw [expTop_exp he]
      split
      · exact ne_func_left_left _ _ _ _ _
      · intro h
        simp only [GTerm.func.injEq, List.cons.injEq, true_and] at h
        exact ne_func_left _ _ _ h.1
  intro c hc hk σ hroot
  simp only [actionTable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- the exponent is the unit: the base
    simp only [actionTable, actionUnitExponent, List.map_cons, List.map_nil,
      GTermPattern.eval_metaVar, GTermPattern.eval_func, ho]
    rw [hexp (hidem _) ho, expTop_one]
    exact ne_func_left _ _ _
  · -- the base is the absorbing base: the absorbing base
    simp only [actionTable, actionNeutralBase, List.map_cons, List.map_nil,
      GTermPattern.eval_metaVar, GTermPattern.eval_func, hnn]
    rw [hexp hnn (hidem _)]
    by_cases he : norm P.top (σ ⟨1⟩) = .func o []
    · rw [he, expTop_one]
      exact fun h => by simp at h
    · rw [expTop_neutral he]
      exact fun h => by simp at h
  · exact htower _ rfl (by simp [actionCollapse]) σ hroot
  · exact htower _ rfl (by simp [actionTower]) σ hroot
  · simp [Variant.keepsApplication, actionIrreducible, actionTable] at hk

end Action

include h in
/-- **The tables of a table's group actions have their laws.** -/
theorem actionVariants_sound {V : SymbolVariants TSig} (hV : V ∈ P.actionVariants) :
    V.Cover (norm P.top) ∧ V.CoverIn (norm P.top) (fun f => !P.isOpaque f) ∧
      V.inTheory P.isOpaque = true ∧ V.Rewrites (norm P.top) := by
  obtain ⟨f, m, i, o, n, hf, hg, hn, rfl, hin⟩ := mem_actionVariants hV
  exact ⟨(actionTable_coverIn h hf hg).cover
      (SymbolVariants.normalClosed_of_topCanon (topCanon h) _),
    actionTable_coverIn h hf hg, hin, actionTable_rewrites h hf hg hn⟩

/-! ## The rewrite theory -/

/-- The AC engine's step at a symbol two specs declare is the same: it reads only that one is
declared. -/
theorem acTop_eq_of_declFor {A B : AC.ACSpec TSig} {f : TSig.FunSym}
    (hA : (A.declFor f).isSome = true) (hB : (B.declFor f).isSome = true)
    (args : List (GTerm TSig)) : AC.acTop A f args = AC.acTop B f args := by
  obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp hA
  obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp hB
  simp only [AC.acTop, ha, hb]
  rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl

/-- An AC-only symbol is a union: declared AC, of the theory, normalized by the AC engine. -/
theorem union_of_mem {u : TSig.FunSym} (hu : u ∈ P.unions) :
    (P.acSpec.declFor u).isSome = true ∧ P.isOpaque u = false ∧
      ∀ args : List (GTerm TSig), P.top u args = AC.acTop P.acSpec u args := by
  obtain ⟨⟨g, k⟩, hm, he⟩ := List.mem_filterMap.mp hu
  cases k <;> simp at he
  subst he
  have hl := lookup_of_mem hm
  have hd : (⟨g⟩ : AC.SpineDecl TSig) ∈ P.acDecls :=
    List.mem_filterMap.mpr ⟨(g, .acOnly), hm, by simp [SymbolNorm.isAC]⟩
  have hdecl : (P.acSpec.declFor g).isSome = true := by
    rw [AC.declFor_of_mem P.acSpec (d := ⟨g⟩) hd]; rfl
  refine ⟨hdecl, isOpaque_of_lookup hl, fun args => ?_⟩
  rw [top_acOnly hl]
  exact acTop_eq_of_declFor (by rw [AC.declFor_acSpec₁]; simp) hdecl args

/-- **The theory as a rewrite theory modulo AC.** -/
def rtheory (P : SymbolNormalizer TSig) (E rules : Equations TSig)
    (h : LawfulSymbolNormalizer P E rules) :
    RTheory TSig where
  ac := P.acSpec
  rules := rules
  top := P.top
  cert := Join.cert_of_mem_iff (cert h) fun e => (h.equations e).symm
  rules_freshFree := h.rules_freshFree
  fresh_occurs := fresh_occurs h
  acNormal := acNormal h
  subtermNormal _ _ ht hsub := isNormalized_of_subterm (topCanon h) hsub ht
  isOpaque := P.isOpaque
  shapeSafe := P.shapeSafe
  gated := gatedShape
  keepsArgs := P.keepsArgs
  keepsArgs_sound _ h := NormConstructor.keepsArgs fun args _ => top_of_keepsArgs h args
  unions := P.unions
  unions_sound _ hu := union_of_mem hu
  acInTheory d hd := by
    obtain ⟨u, m, hf⟩ | hf | ⟨i, u, m, hf⟩ | ⟨a, n, z, o, hf⟩ := acDecl_entry hd <;>
      exact isOpaque_of_lookup hf
  alienHead := true
  alienHead_sound _ := by
    intro f args hf g bs he hg
    have hf' : P.isOpaque f = false := by simpa using hf
    have hg' : P.isOpaque g = true := by simpa using hg
    rw [norm_func] at he
    obtain ⟨c, hcm, hsub⟩ := alien_subterm h f hf' _ (.func g bs) (by rw [he]; exact .refl _)
      (fun _ _ heq => by cases heq; exact hg')
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    exact ⟨a, ha, hsub⟩
  variants := P.variants ++ P.actionVariants
  variants_sound _ hV := (List.mem_append.mp hV).elim (variants_sound h (topCanon h))
    (actionVariants_sound h)
  groups := P.groups
  groups_sound := groups_sound h
  torsionFree := SymbolGroup.hasInverse
  torsionFree_sound := torsionFree_sound h
  towerHead := P.towerHead
  towerHead_sound := towerHead_sound

theorem rtheory_equations : ∀ e, e ∈ (rtheory P E rules h).equations ↔ e ∈ E :=
  fun e => (h.equations e).symm

/-- **The theory is composable** with a model's destructor equations. -/
theorem composable : (rtheory P E rules h).Composable where
  topCanon := topCanon h
  alien_subterm := alien_subterm h
  equations_inTheory e he := h.inTheory e ((rtheory_equations h e).mp he)

/-- **An AC-only symbol is a union** of the theory, which the leaf tactics read
(`NormalizedEquationalTheory.leafUnion?`). -/
theorem unionAt_acOnly [Destructors TSig] {f : TSig.FunSym} (hf : P.lookup f = some .acOnly) :
    (rtheory P E rules h).UnionAt f where
  decl := ⟨⟨f⟩, AC.declFor_of_mem P.acSpec
    (List.mem_filterMap.mpr ⟨(f, .acOnly), mem_of_lookup hf, rfl⟩)⟩
  inTheory := isOpaque_of_lookup hf
  top args := by
    show P.top f args = AC.acTop P.acSpec f args
    have hd : P.acSpec.declFor f = some ⟨f⟩ := AC.declFor_of_mem P.acSpec
      (List.mem_filterMap.mpr ⟨(f, .acOnly), mem_of_lookup hf, rfl⟩)
    rw [top_acOnly hf]
    exact Join.acTop_congr (by simp [AC.declFor_acSpec₁, hd]) args
  topCanon := topCanon h

/-- **Every symbol of a table whose entries are all AC alone is a union** of its rewrite theory. -/
theorem unionAt_of_acOnly [Destructors TSig]
    (hP : (P.entries.all fun e => e.2 matches .acOnly) = true) (f : TSig.FunSym)
    (hf : (rtheory P E rules h).isOpaque f = false) : (rtheory P E rules h).UnionAt f := by
  cases hl : P.lookup f with
  | none => cases (isOpaque_iff.mpr hl).symm.trans hf
  | some k =>
      have hk := List.all_eq_true.mp hP _ (mem_of_lookup hl)
      cases k <;> simp at hk
      exact unionAt_acOnly h hl

/-- **A table whose entries are all AC alone never normalizes an application to a fresh name.** -/
theorem top_not_fresh_of_acOnly (hP : (P.entries.all fun e => e.2 matches .acOnly) = true)
    (f : TSig.FunSym) (args : List (GTerm TSig)) : ¬ (P.top f args).IsFresh := by
  cases hl : P.lookup f with
  | none => rw [top_of_isOpaque (isOpaque_iff.mpr hl)]; exact id
  | some k =>
      have hk := List.all_eq_true.mp hP _ (mem_of_lookup hl)
      cases k <;> simp at hk
      rw [top_acOnly hl]
      exact AC.acTop_not_fresh _ f args

/-! ## Run by the engine's own code -/

section With

variable (ac : AC.ACSpec TSig) (hac : ac = P.acSpec) (top : NormConstructor TSig)
  (htop : top = P.top) (isOpaque : TSig.FunSym → Bool) (hop : isOpaque = P.isOpaque)
  (shapeSafe : TSig.FunSym → Bool) (hss : shapeSafe = P.shapeSafe)

/-- **The theory run by the engine's own code**: the rewrite theory whose AC declarations,
normalizing constructor and gates are `ac`, `top`, `isOpaque` and `shapeSafe`, equal to the
table's, with the table's laws. -/
def rtheoryWith : RTheory TSig where
  ac := ac
  rules := rules
  top := top
  cert := by subst hac htop; exact (rtheory P E rules h).cert
  rules_freshFree := h.rules_freshFree
  fresh_occurs := by subst htop; exact fresh_occurs h
  acNormal := by subst hac htop; exact acNormal h
  subtermNormal := by subst htop; exact (rtheory P E rules h).subtermNormal
  isOpaque := isOpaque
  shapeSafe := shapeSafe
  gated := by subst htop hop hss; exact gatedShape
  acInTheory := by subst hac hop; exact (rtheory P E rules h).acInTheory
  unions := P.unions
  unions_sound := by subst hac htop hop; exact (rtheory P E rules h).unions_sound
  variants := P.variants ++ P.actionVariants
  variants_sound := by subst htop hop; exact (rtheory P E rules h).variants_sound
  groups := P.groups
  groups_sound := by subst htop hop; exact groups_sound h
  torsionFree := SymbolGroup.hasInverse
  torsionFree_sound := by subst htop; exact torsionFree_sound h
  towerHead := P.towerHead
  towerHead_sound := by subst htop hop; exact towerHead_sound

@[simp] theorem rtheoryWith_isOpaque :
    (rtheoryWith h ac hac top htop isOpaque hop shapeSafe hss).isOpaque = isOpaque := rfl

@[simp] theorem rtheoryWith_top :
    (rtheoryWith h ac hac top htop isOpaque hop shapeSafe hss).top = top := rfl

@[simp] theorem rtheoryWith_ac :
    (rtheoryWith h ac hac top htop isOpaque hop shapeSafe hss).ac = ac := rfl

@[simp] theorem rtheoryWith_shapeSafe :
    (rtheoryWith h ac hac top htop isOpaque hop shapeSafe hss).shapeSafe = shapeSafe := rfl

@[simp] theorem rtheoryWith_rules :
    (rtheoryWith h ac hac top htop isOpaque hop shapeSafe hss).rules = rules := rfl

include hac htop hop in
theorem rtheoryWith_composable :
    (rtheoryWith h ac hac top htop isOpaque hop shapeSafe hss).Composable := by
  subst hac htop hop
  exact ⟨topCanon h, alien_subterm h, (composable h).equations_inTheory⟩

include htop hop in
theorem rtheoryWith_layerAtomsClosed :
    LayerAtomsClosed
      (fun f => !(rtheoryWith h ac hac top htop isOpaque hop shapeSafe hss).isOpaque f)
      (rtheoryWith h ac hac top htop isOpaque hop shapeSafe hss).top := by
  subst htop hop
  exact layerAtomsClosed h

end With

end Tamalean.Metatheory.Theories.SymbolNormalizer
