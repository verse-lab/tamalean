module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Variants
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Action

/-!
# The laws of an action's table

The table of an action at `f` (`SymbolNormalizer.actionTableOf`) has the laws a rewrite theory
records it with, from what the action's own laws need (`ExpsLaws`, `OverLaws`): its cases are the
ways an application of `f` to normal forms fails to be one (`canon_act_iff`), each with what the
action's equations rewrite it to, and the irreducible application.  So the covering law reads the
action's equations on normal forms (`actionTop_one`, `actionTop_zero`, `actionTop_neutral`,
`actionTop_tower`, `actionTop_dist`), and the rewriting law reads `canon_act_iff` alone.
Diffie–Hellman's table of exponentiation is the one of a group's action over no symbol.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.SymbolNormalizer (actionTableOf zeroExponentCases actionUnitExponent
  actionZeroExponent actionNeutralBase actionCollapse actionTower actionDist actionIrreducible)

variable {TSig : GTermSignature} {P : SymbolNormalizer TSig} {E : Equations TSig}

/-- A group's action over no symbol has Diffie–Hellman's five cases. -/
theorem actionTableOf_group (f m i o n : TSig.FunSym) :
    actionTableOf f (.group m i o) n none = Engine.SymbolNormalizer.actionTable f m o n := rfl

variable (P E f) in
/-- **What the action at `f` needs of the symbol it distributes over** (`agree_action`): an AC
entry with the unit `n` (`OverEntry`), its merge's laws, and at the linear merge in `f`'s exponent,
the exponents' product distributing over the merge's sum. -/
def OverLaws (X : Exponents TSig) (n : TSig.FunSym) (over : Option TSig.FunSym) : Prop :=
  ∀ g, over = some g → ∃ m, OverEntry P f X n g m ∧
    MergeLaws (acMerge P n m) E g n (layer P) (CanonAtom P.top g n) ∧
    ∀ h, m = some (.linear f 2 1 h (some X.one)) → ∀ a b c, Canon P.top a →
      Canon P.top b → Canon P.top c → Canon P.top (P.baseTop h [a, b]) ∧
        P.baseTop h [X.mul a c, X.mul b c] = X.mul (P.baseTop h [a, b]) c

variable {X : Exponents TSig} {n f : TSig.FunSym} {over : Option TSig.FunSym}
  (ht : TopCanon P.top) (hf : P.lookup f = some (.root (.action X n over)))
  (hX : ExpsLaws P E X) (hn : P.lookup n = some .kept) (hover : OverLaws P E f X n over)

omit ht hX hn in
include hover in
theorem OverLaws.entry : ∀ g, over = some g → ∃ m, OverEntry P f X n g m ∧
    MergeLaws (acMerge P n m) E g n (layer P) (CanonAtom P.top g n) := fun g hg => by
  obtain ⟨m, h1, h2, -⟩ := hover g hg; exact ⟨m, h1, h2⟩

include ht hf hX hn hover in
/-- **The rewriting law**: each case but the irreducible application is one that `canon_act_iff`
rules out of the normal forms. -/
theorem actionTableOf_rewrites :
    (actionTableOf f X n over).Rewrites (norm P.top) := by
  have hfg := over_ne hf (OverLaws.entry hover)
  intro c hc hk _ σ hroot
  show norm P.top (.func f _) ≠ .func f _
  -- an application of `f` to normal forms that is its own normal form is normal
  have key : ∀ {p q : GTermPattern TSig}, c.args = [p, q] →
      norm P.top (.func f [norm P.top (p.eval σ), norm P.top (q.eval σ)]) =
        .func f [norm P.top (p.eval σ), norm P.top (q.eval σ)] →
      Canon P.top (norm P.top (q.eval σ)) ∧ X.isZero (norm P.top (q.eval σ)) = false ∧
        norm P.top (q.eval σ) ≠ .func X.one [] ∧ IsBase n over (norm P.top (p.eval σ)) ∧
        ¬ Spine.IsApp f (norm P.top (p.eval σ)) := fun hpq hfix => by
    have := (canon_act_iff hf hfg).mp (hfix ▸ canon_norm ht _)
    exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  have hroot' : ∀ {g : TSig.FunSym} {p q : GTermPattern TSig},
      c.args = [.func g [p, q], .metaVar ⟨2⟩] →
      .func g [p, q] ∈ c.normal →
      Spine.IsApp g (norm P.top ((GTermPattern.func g [p, q]).eval σ)) := fun hargs hn => by
    have hr := hroot _ (by simp [hargs]) hn
    simp only [Variant.RootNormal] at hr
    exact ⟨_, _, by rw [hr]; rfl⟩
  have hnorm : ∀ {g : TSig.FunSym}, P.lookup g = some .kept →
      norm P.top (.func g [] : GTerm TSig) = .func g [] := fun hg => by
    rw [norm_func]; exact top_kept hg []
  simp only [actionTableOf, List.mem_cons, List.mem_append, List.mem_map, Option.mem_toList,
    List.not_mem_nil, or_false] at hc
  rcases hc with ((rfl | hc) | rfl | rfl | rfl | ⟨g, rfl, rfl⟩) | rfl
  · -- the unit exponent
    intro hfix
    refine (key rfl hfix).2.2.1 ?_
    simp only [GTermPattern.eval_func, List.map_nil]
    rw [norm_func]; exact hX.top_one
  · -- a ring's zero exponent
    cases X with
    | group => simp [zeroExponentCases] at hc
    | ring _ _ zr _ _ =>
        simp only [zeroExponentCases, List.mem_singleton] at hc
        subst hc
        intro hfix
        have hz := (key rfl hfix).2.1
        simp only [GTermPattern.eval_func, List.map_nil, norm_func,
          hX.zero_top zr (by simp [Exponents.isZero])] at hz
        simp [Exponents.isZero] at hz
  · -- the absorbing base
    intro hfix
    refine (key rfl hfix).2.2.2.1.ne ?_
    simp only [GTermPattern.eval_func, List.map_nil]
    exact hnorm hn
  · -- a base that is an application of `f`, down the tower to its base
    intro hfix
    exact (key rfl hfix).2.2.2.2 (hroot' rfl (by simp [actionCollapse]))
  · -- down the tower
    intro hfix
    exact (key rfl hfix).2.2.2.2 (hroot' rfl (by simp [actionTower]))
  · -- a base that is an application of what the action distributes over
    intro hfix
    exact (key rfl hfix).2.2.2.1.1 (hroot' rfl (by simp [actionDist]))
  · simp [Variant.keepsApplication, actionIrreducible, actionTableOf] at hk

include ht hf hX hn hover in
/-- **The covering law, in every closed set of normal forms**: an application of `f` to two normal
forms is one of the cases, with the values of the metavariables subterms of the arguments. -/
theorem actionTableOf_coverIn :
    (actionTableOf f X n over).CoverIn (norm P.top) (fun g => !P.isOpaque g) := by
  have hov := OverLaws.entry hover
  have hfg := over_ne hf hov
  intro Q hQ args hl hargs
  show ∃ c ∈ _, ∃ σ, _ ∧ Variant.Matches (norm P.top) f c args σ
  match args, hl with
  | [b, e], _ =>
  have hPb := hargs b (by simp)
  have hPe := hargs e (by simp)
  have hb := hQ.normal b hPb
  have he := hQ.normal e hPe
  have hcb : Canon P.top b := hb ▸ canon_norm ht b
  have hce : Canon P.top e := he ▸ canon_norm ht e
  have hact : ∀ {b e : GTerm TSig}, Canon P.top b → Canon P.top e →
      norm P.top (.func f [b, e]) = actionTop X n over f b e := fun hb he => by
    rw [norm_func]; simp [canon_norm_eq hb, canon_norm_eq he, top_action hf]
  have hkept : ∀ {g : TSig.FunSym}, P.lookup g = some .kept →
      norm P.top (.func g [] : GTerm TSig) = .func g [] := fun hg => by
    rw [norm_func]; exact top_kept hg []
  have hone : norm P.top (.func X.one [] : GTerm TSig) = .func X.one [] := by
    rw [norm_func]; exact hX.top_one
  have hsubb : ∀ {g : TSig.FunSym} {x y : GTerm TSig}, b = .func g [x, y] → Q x ∧ Q y := by
    rintro g x y rfl
    exact ⟨hQ.sub _ _ hPb (.func (by simp) (.refl _)), hQ.sub _ _ hPb (.func (by simp) (.refl _))⟩
  by_cases he1 : e = .func X.one []
  · -- the exponent is the unit
    subst he1
    refine ⟨actionUnitExponent X.one, by simp [actionTableOf], fun _ => b, fun _ _ => hPb, ?_⟩
    refine ⟨by simp [actionUnitExponent, hb, hone], by simp [actionUnitExponent],
      by simp [actionUnitExponent], ?_⟩
    simp only [actionUnitExponent, GTermPattern.eval_metaVar]
    rw [hact hcb hce, actionTop_one hf hX hn hov hcb, hb]
  cases hz : X.isZero e
  case true =>
    -- a ring's zero exponent
    cases X with
    | group => simp [Exponents.isZero] at hz
    | ring a ng zr m o =>
        obtain rfl : e = .func zr [] := by simpa [Exponents.isZero] using hz
        refine ⟨actionZeroExponent n zr, by simp [actionTableOf, zeroExponentCases],
          fun _ => b, fun _ _ => hPb, ?_⟩
        refine ⟨by simp [actionZeroExponent, hb, hX.zero_top zr hz], by simp [actionZeroExponent],
          by simp [actionZeroExponent], ?_⟩
        simp only [actionZeroExponent, GTermPattern.eval_func, List.map_nil]
        rw [hact hcb hce, actionTop_zero hz, hkept hn]
  by_cases hbn : b = .func n []
  · -- the base is the absorbing base
    subst hbn
    refine ⟨actionNeutralBase n, by simp [actionTableOf], fun _ => e, fun _ _ => hPe, ?_⟩
    refine ⟨by simp [actionNeutralBase, he, hkept hn], by simp [actionNeutralBase],
      by simp [actionNeutralBase], ?_⟩
    simp only [actionNeutralBase, GTermPattern.eval_func, List.map_nil]
    rw [hact hcb hce, actionTop_neutral hf hn hov, hkept hn]
  by_cases hba : Spine.IsApp f b
  · -- the base is an application of `f`: down the tower
    obtain ⟨b', e', rfl⟩ := hba
    obtain ⟨hb', he', hz', -, hb'B, hb'f⟩ := (canon_act_iff hf hfg).mp hcb
    obtain ⟨hPb', hPe'⟩ := hsubb rfl
    have hfb : actionTop X n over f b' e' = .func f [b', e'] := (hact hb' he').symm.trans hb
    have hmul : norm P.top (.func X.mult [e', e]) = X.mul e' e := by
      rw [norm_func]; simp [canon_norm_eq he', canon_norm_eq hce, hX.top_mul]
    have hcm := hX.canon _ _ he' hce
    have htw : norm P.top (.func f [.func f [b', e'], e]) =
        actionTop X n over f b' (X.mul e' e) := by
      rw [hact hcb hce, ← hfb, actionTop_tower hf hX hn hov hb' he' hce]
    by_cases hm : X.mul e' e = .func X.one []
    · -- the tower collapses
      refine ⟨actionCollapse f X.mult X.one, by simp [actionTableOf],
        fun x => [b', e', e].getD x.val b', fun x _ => ?_, ?_⟩
      · rcases x with ⟨_ | _ | _ | _⟩ <;> simp [hPb', hPe', hPe]
      refine ⟨by simp [actionCollapse, hb, he], ?_, by simp [actionCollapse, hb], ?_⟩
      · simp only [actionCollapse, List.mem_singleton, forall_eq, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil, List.getD_cons_succ,
          List.getD_cons_zero]
        rw [hmul, hm, hone]
      · simp only [actionCollapse, GTermPattern.eval_metaVar, List.getD_cons_zero]
        rw [htw, hm, actionTop_one hf hX hn hov hb', canon_norm_eq hb']
    · -- the tower is the irreducible `f(b', e'·e)`
      have hzm : X.isZero (X.mul e' e) = false := by
        cases h' : X.isZero (X.mul e' e)
        · rfl
        · rcases (hX.zero e' e he' hce).mp h' with h'' | h''
          · rw [hz'] at h''; cases h''
          · rw [hz] at h''; cases h''
      have hcF : Canon P.top (.func f [b', X.mul e' e]) :=
        (canon_act_iff hf hfg).mpr ⟨hb', hcm, hzm, hm, hb'B, hb'f⟩
      have hPF : Q (X.mul e' e) := hmul ▸ hQ.app X.mult [e', e] hX.mult_layer (by simp [hPe', hPe])
      refine ⟨actionTower f X.mult, by simp [actionTableOf],
        fun x => [b', e', e, X.mul e' e].getD x.val b', fun x _ => ?_, ?_⟩
      · rcases x with ⟨_ | _ | _ | _ | _⟩ <;> simp [hPb', hPe', hPe, hPF]
      refine ⟨by simp [actionTower, hb, he], ?_, ?_, ?_⟩
      · simp only [actionTower, List.mem_singleton, forall_eq, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil, List.getD_cons_succ,
          List.getD_cons_zero]
        rw [hmul, canon_norm_eq hcm]
      · simp only [actionTower, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
          List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
        exact ⟨hb, canon_norm_eq hcF⟩
      · simp only [actionTower, GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
          List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
        rw [htw, canon_norm_eq hcF, ← hact hb' hcm, canon_norm_eq hcF]
  -- with `over`, a base that is an application of it: distributed
  have hdist : ∀ g, over = some g → Spine.IsApp g b → ∃ c ∈ (actionTableOf f X n over).cases,
      ∃ σ, (∀ m ∈ c.metas, Q (σ m)) ∧ c.Matches (norm P.top) f [b, e] σ := by
    rintro g rfl ⟨b₁, b₂, rfl⟩
    obtain ⟨m, hm, hM, hd⟩ := hover g rfl
    have hb₁ := canon_args hcb b₁ (by simp)
    have hb₂ := canon_args hcb b₂ (by simp)
    obtain ⟨hPb₁, hPb₂⟩ := hsubb rfl
    refine ⟨actionDist f g, by simp [actionTableOf], fun x => [b₁, b₂, e].getD x.val b₁,
      fun x _ => ?_, ?_⟩
    · rcases x with ⟨_ | _ | _ | _⟩ <;> simp [hPb₁, hPb₂, hPe]
    refine ⟨by simp [actionDist, hb, he], by simp [actionDist], by simp [actionDist, hb], ?_⟩
    simp only [actionDist, GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
    have hsum : (acMerge P n m).sum g n b₁ b₂ = .func g [b₁, b₂] := by
      rw [← top_ac hm.1]; exact (canon_func.mp hcb).2
    rw [hact hcb hce, ← hsum, actionTop_dist hf hX hn hfg hov hm hM hd hb₁ hb₂ hce, norm_func]
    simp [hact hb₁ hce, hact hb₂ hce, top_ac hm.1]
  cases over with
  | some g =>
      by_cases hbg : Spine.IsApp g b
      · exact hdist g rfl hbg
      · -- the irreducible application
        have hirr : norm P.top (.func f [b, e]) = .func f [b, e] :=
          canon_norm_eq ((canon_act_iff hf hfg).mpr ⟨hcb, hce, hz, he1, ⟨hbg, hbn⟩, hba⟩)
        refine ⟨actionIrreducible f, by simp [actionTableOf], fun x => [b, e].getD x.val b,
          fun x _ => ?_, ?_⟩
        · rcases x with ⟨_ | _ | _⟩ <;> simp [hPb, hPe]
        exact ⟨by simp [actionIrreducible, hb, he], by simp [actionIrreducible],
          by simpa [actionIrreducible] using hirr, by simp [actionIrreducible]⟩
  | none =>
      have hirr : norm P.top (.func f [b, e]) = .func f [b, e] :=
        canon_norm_eq ((canon_act_iff hf hfg).mpr ⟨hcb, hce, hz, he1, hbn, hba⟩)
      refine ⟨actionIrreducible f, by simp [actionTableOf], fun x => [b, e].getD x.val b,
        fun x _ => ?_, ?_⟩
      · rcases x with ⟨_ | _ | _⟩ <;> simp [hPb, hPe]
      exact ⟨by simp [actionIrreducible, hb, he], by simp [actionIrreducible],
        by simpa [actionIrreducible] using hirr, by simp [actionIrreducible]⟩

end Tamalean.Metatheory.Theories.SymbolNormalizer
