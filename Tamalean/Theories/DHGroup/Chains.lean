module

public import Tamalean.Theories.DHGroup.Heads
public import Tamalean.Theories.DHGroup.DeductionClosure
public import Tamalean.Core.Normalized.DeconChain
import Tamalean.Theories.DHMonoid.NormalizeSpec

/-!
# Chains cannot extract an exponent

Under Diffie–Hellman, the attacker deconstructs an exponentiation only at its base (`d_exp_0`,
which raises `KD` of an exponentiation to a known power) and an inverse (`d_inv_0`); nothing
deconstructs a product or reads an exponent (`d_exp_1` and the `d_mult` rules never fire), and
no `d_exp_0` reads what another concluded (Tamarin's `forbiddenEdge`).  Those are the
deconstructions normal deduction admits (`normalDeduction`, at the tests `DHGroup.deduction`),
and the forbidden patterns `kdUnadmittedRule` and `kdTwice` are proved from them.  So a chain
of deconstruction steps never reaches into an exponent.

**The closedness law** (`chainEnd_of_deconPath`).  On a trace of a registry over the DH group
that meets normal deduction, a chain from `KD(o)` ends at `KD(t)` where (`ChainEnd`)

* `t` sits at an accessible position of `o`, not under an exponent (`Accessible`); or
* `t` is an exponentiation `b^e'` of the base `b` of an exponentiation `b^e` at an accessible
  position of `o`: the result of one `d_exp_0` that does not cancel, which only a step outside
  the group can follow, and none does.

So a chain never ends at a factor of an exponent of `o`, unless the factor occurs in `o` at an
accessible position as well.  The proof follows the chain:

* a destruction of the model reads an application of an argument-wise symbol and concludes a
  term at an accessible position below it, which the registry's check asks of each
  (`chainReadersB`; the destruction rules the frontend derives from a model's equations have
  constructor patterns, and pass);
* `d_inv_0` reads an inverse `inv(a)`, normal, and concludes `a` (`ginv_inv_normal`);
* `d_exp_0` reads an exponentiation `q^w`, normal, at an accessible position (the step before it
  was no `d_exp_0`), and concludes `q^w`, `q` or an exponentiation of `q` (`DHMonoid.expTop`'s
  cases);
* every other deconstruction at a symbol of the group has no admitted instance.

The factor invariant (`FactorInvariant.lean`) is not needed: no step opens a product.

**`chainMayReach` is sound** (`chainMayReach_sound`): a chain from `KD` of an instance of `o`
ends at an application of `g` only if `chainMayReach` accepts `o` and `g`.  It reads the law
through the table of heads, whose open positions are the accessible ones
(`accessible_of_open`, `open_of_accessible`).
-/

@[expose] public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Refutation.Checker
open Tamalean.Core.DeconstructionFirst (destruction? destruction?_spec)
open Tamalean.Theories.Xor (encode)

variable {Sig : GProtocolSignature}

/-! ## Open and accessible positions -/

section Positions

variable {TSig : GTermSignature} {S : Symbols TSig}

/-- **An open position of the DH table is accessible.** -/
theorem accessible_of_open {u t : GTerm TSig} (h : (heads S).Open u t) : Accessible S.exp u t := by
  induction h with
  | refl => exact .refl _
  | @arg a f args i hi ho _ ih =>
      refine .arg ?_ ih
      have hmem := List.mem_of_getElem? hi
      match args, hi, hmem with
      | [b, e], hi, hmem =>
          by_cases hf : f = S.exp
          · subst hf
            rw [accArgs_exp]
            match i, hi with
            | 0, hi =>
                injection hi with hi
                exact List.mem_singleton.mpr hi.symm
            | 1, _ => simp [heads] at ho
            | _ + 2, hi => simp at hi
          · rwa [accArgs_of_ne hf]
      | [], _, hmem => exact hmem
      | [_], _, hmem => exact hmem
      | _ :: _ :: _ :: _, _, hmem => exact hmem

theorem open_iff_accessible {u t : GTerm TSig} : (heads S).Open u t ↔ Accessible S.exp u t :=
  ⟨accessible_of_open, open_of_accessible⟩

end Positions

/-! ## The check on a registry's destructions -/

section Check

variable (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)

mutual

/-- `ρ` is a proper sub-pattern of the pattern, reached through argument-wise symbols and open
positions of the DH table. -/
def openSubB (ρ : Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .metaVar _ => false
  | .fresh _ | .const _ => false
  | .func f cs => argwise f && openSubArgsB ρ f cs.length 0 cs

/-- `openSubB` at an open argument of an application of `f` to `n` arguments, the first of the
list being argument `i`. -/
def openSubArgsB (ρ : Sig.GTermPattern) (f : Sig.FunSym) (n : Nat) :
    Nat → List Sig.GTermPattern → Bool
  | _, [] => false
  | i, c :: cs =>
      ((heads S).opn f i n && (decide (c = ρ) || openSubB ρ c)) || openSubArgsB ρ f n (i + 1) cs

end

/-- **What a chain needs of a rule**: a destruction is a deconstruction rule of a theory symbol,
or the term it concludes is a proper sub-pattern of the term it reads as `KD`, reached through
argument-wise symbols and accessible positions. -/
def chainReaderOkB (registry : GRuleRegistry Sig) (inT : Sig.FunSym → Bool)
    (lr : GLawfulProtocolRule Sig) : Bool :=
  match destruction? lr.rule with
  | some (c, _, ρ) =>
      (theoryDeconstruction? inT lr.rule).isSome || openSubB S registry.theory.argwise ρ c
  | none => true

/-- **The check on a registry for the closedness law**: every rule passes `chainReaderOkB`.
Decided by the kernel. -/
def chainReadersB (registry : GRuleRegistry Sig) (inT : Sig.FunSym → Bool) : Bool :=
  registry.rules.all (chainReaderOkB S registry inT)

variable {S argwise}

theorem openSubArgsB_spec {ρ : Sig.GTermPattern} {f : Sig.FunSym} {n : Nat} :
    ∀ {i : Nat} {cs : List Sig.GTermPattern}, openSubArgsB S argwise ρ f n i cs = true →
      ∃ k c, cs[k]? = some c ∧ (heads S).opn f (i + k) n = true ∧
        (c = ρ ∨ openSubB S argwise ρ c = true)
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
    ∀ c : Sig.GTermPattern, openSubB S T.argwise ρ c = true →
      (∃ f cs, c = .func f cs ∧ T.argwise f = true) ∧
        (heads S).Open (T.normTerm (ρ.eval v)) (T.normTerm (c.eval v)) := by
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
      have hc' : (heads S).Open (T.normTerm (ρ.eval v)) (T.normTerm (c.eval v)) := by
        rcases hc with rfl | hc
        · exact .refl _
        · exact (ih c (List.mem_of_getElem? hk) hc).2
      rw [GTermPattern.eval_func, T.argwise_sound f hf]
      refine .arg (i := k) ?_ (by simpa using ho) hc'
      simp [hk]

end Check

/-! ## The inverse of a normal inverse -/

/-- **`d_inv_0` concludes the argument of the inverse it reads**: the group inverse of a normal
`inv` node is its argument. -/
theorem DHCarrier.ginv_inv_normal {T : GTheory Sig} {e m i o n : Sig.FunSym}
    (h : DHCarrier T e m i o n) {x : Sig.GTerm}
    (ht : T.normTerm (.func i [x]) = .func i [x]) : ginv m i o (.func i [x]) = x := by
  obtain ⟨hred, hnf⟩ := h.normal_bag ht
  have h0 := h.inv_numerator_nil ht
  rw [ginv]
  generalize gflat m i o (.func i [x]) = X at hred hnf h0
  obtain ⟨P, Q⟩ := X
  simp only at h0
  subst h0
  rw [gNF_of_reduced hred.swap]
  rw [gNF_of_reduced hred] at hnf
  dsimp only [Prod.swap] at hnf ⊢
  cases Q with
  | nil =>
      have h1 : (.func o [] : Sig.GTerm) = .func i [x] := hnf
      injection h1 with h1
      exact absurd h1.symm h.inv_ne_one
  | cons q qs =>
      have h1 : (.func i [encode m o (q :: qs)] : Sig.GTerm) = .func i [x] := hnf
      simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at h1
      rw [← h1]
      rfl

/-! ## The law -/

/-- **Where a chain from `KD(o)` may end**: at a term at an accessible position of `o`, or at
an exponentiation of the base of an exponentiation at an accessible position of `o`. -/
def ChainEnd (S : Symbols Sig.toGTermSignature) (o t : Sig.GTerm) : Prop :=
  Accessible S.exp t o ∨
    ∃ b e e', t = .func S.exp [b, e'] ∧ Accessible S.exp (.func S.exp [b, e]) o

section Law

variable {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S)
  (hR : chainReadersB S registry C.normal.inT = true)
  {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
  (hn : normalDeduction C.tests dt)

/-- What the chain carries from step to step: the `KD` that the step at `i` concluded is a
chain end, and if it is not at an accessible position of `o`, the step is a `d_exp_0`. -/
private def Carried (S : Symbols Sig.toGTermSignature) (dt : GDetailedTrace Sig) (o : Sig.GTerm)
    (i : Nat) (u : Sig.GTerm) : Prop :=
  Accessible S.exp u o ∨
    ((∃ hi : i < dt.length,
        (dt[i]'hi).lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.exp 0) ∧
      ∃ b e e', u = .func S.exp [b, e'] ∧ Accessible S.exp (.func S.exp [b, e]) o)

private theorem Carried.chainEnd {o : Sig.GTerm} {i : Nat} {u : Sig.GTerm}
    (h : Carried S dt o i u) : ChainEnd S o u :=
  h.imp_right fun h => h.2

include C hR htr hn in
/-- **One deconstruction step of a chain keeps what it carries**: the step at `d` reads the `KD`
that the step at `i` concluded and carries, and concludes a `KD` it carries in turn. -/
private theorem carried_step {o : Sig.GTerm} {i k d kd : Nat} {u : Sig.GTerm}
    (hlt : i < d) (hc : dt.conclusion? i k = some (.KD u)) (hp : dt.premise? d kd = some (.KD u))
    (hd : d < dt.length) (hdec : (dt[d]'hd).lawfulRule.rule.isDeconstruction = true)
    (hu : Carried S dt o i u) :
    ∃ w, dt.conclusion? d 0 = some (.KD w) ∧ Carried S dt o d w := by
  have hst : dt[d]'hd ∈ dt := List.getElem_mem hd
  have hth : (dt[d]'hd).theory = registry.theory := registry.step_theory htr hd
  have hmem : (dt[d]'hd).lawfulRule ∈ registry.rules := by
    obtain ⟨_, hs⟩ := htr
    obtain ⟨_, _, _, htrans⟩ := hs.decompose hd
    exact htrans.rule_mem
  obtain ⟨⟨c, keys, ρ⟩, hds⟩ := Option.isSome_iff_exists.mp hdec
  obtain ⟨-, -, hconc, hkd, -, -⟩ := destruction?_spec hds
  -- what the step reads and concludes
  have hkdu : registry.theory.normTerm (c.eval (dt[d]'hd).valuation) = u := by
    obtain ⟨_, hp'⟩ := GDetailedTrace.premise?_eq_some.mp hp
    rw [← hth]
    exact ((GStep.kd_of_destruction hds u).1).mp (GStep.mem_premise_iff.mpr ⟨kd, hp'⟩)
  have hcw : dt.conclusion? d 0 =
      some (.KD (registry.theory.normTerm (ρ.eval (dt[d]'hd).valuation))) := by
    refine GDetailedTrace.conclusion?_eq_some.mpr ⟨hd, ?_⟩
    rw [← hth]
    simp [GStep.conclusion?, hconc, GFactPattern.evalT, (dt[d]'hd).theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms]
  refine ⟨_, hcw, ?_⟩
  -- the earlier step concluded `KD u`
  have hui : GFact.KD u ∈ (dt[i]'(Nat.lt_trans hlt hd)).conclusion := by
    obtain ⟨_, hc'⟩ := GDetailedTrace.conclusion?_eq_some.mp hc
    exact GStep.mem_conclusion_iff.mpr ⟨k, hc'⟩
  have hok := List.all_eq_true.mp hR _ hmem
  simp only [chainReaderOkB, hds, Bool.or_eq_true, Option.isSome_iff_exists] at hok
  rcases hok with ⟨⟨g, j⟩, hg⟩ | hsub
  · -- a deconstruction rule of a theory symbol: `d_exp_0` or `d_inv_0`
    obtain ⟨hgT, hj, hr⟩ := theoryDeconstruction?_eq_some hg
    have hadm := (hn.1 _ hst).2 g j hgT hj hr
    simp only [DeductionRequirements.tests, DHGroup.deduction, admits, Bool.and_eq_true,
      beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, hth] at hadm
    obtain ⟨rfl, hadm⟩ := hadm
    -- the `KD` premise is the first argument
    have hc0 : c = .metaVar ⟨0⟩ := by
      rw [hr] at hkd
      simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range] at hkd
      obtain ⟨k', -, hk'⟩ := hkd
      split at hk'
      · injection hk' with hk'
        rename_i hk0
        rw [← hk', hk0]
      · cases hk'
    subst hc0
    have hρ : ρ = .func g ((List.range (Sig.funArity g)).map fun k => .metaVar ⟨k⟩) := by
      rw [hr] at hconc
      simp only [AttackerRules.kdTheoryRule, List.cons.injEq, and_true,
        GFactPattern.KD.injEq] at hconc
      exact hconc.symm
    subst hρ
    rw [GTermPattern.eval_metaVar] at hkdu
    have hu_norm : registry.theory.normTerm u = u := by
      rw [← hkdu, registry.theory.normTerm_idempotent]
    rcases hadm with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · -- `d_exp_0`: the step before it was none
      rw [hkdu] at hx
      obtain ⟨q, w, rfl⟩ := isExp_iff.mp hx
      have hacc : Accessible S.exp (.func S.exp [q, w]) o := by
        rcases hu with hu | ⟨⟨hi, hri⟩, -⟩
        · exact hu
        · exfalso
          refine List.pairwise_iff_getElem.mp hn.2 i d hi hd hlt S.exp
            (by simp [DeductionRequirements.tests, DHGroup.deduction]) hri hr ?_
          rw [hth, hkdu]
          exact hui
      have hq : Accessible S.exp q o :=
        (Accessible.arg (f := S.exp) (args := [q, w]) (by simp) (.refl q)).trans hacc
      have h2 : List.range (Sig.funArity S.exp) = [0, 1] := by rw [C.ok.arity_exp]; rfl
      rw [h2]
      simp only [List.map_cons, List.map_nil, GTermPattern.eval_func, GTermPattern.eval_metaVar]
      rw [C.dh.exp_eq, hkdu]
      by_cases h1 : registry.theory.normTerm ((dt[d]'hd).valuation ⟨1⟩) = .func S.one []
      · rw [h1, DHMonoid.expTop_one]
        exact .inl hacc
      · rw [DHMonoid.expTop_exp h1]
        split
        · exact .inl hq
        · exact .inr ⟨⟨hd, hr⟩, q, w, _, rfl, hacc⟩
    · -- `d_inv_0`: it concludes the argument of the inverse it reads
      rw [hkdu] at hx
      obtain ⟨x, rfl⟩ := isInv_iff.mp hx
      have hacc : Accessible S.exp (.func S.inv [x]) o := by
        rcases hu with hu | ⟨-, b, e, e', heq, -⟩
        · exact hu
        · injection heq with hie
          exact absurd hie.symm S.exp_ne_inv
      have h1 : List.range (Sig.funArity S.inv) = [0] := by rw [C.ok.arity_inv]; rfl
      rw [h1]
      simp only [List.map_cons, List.map_nil, GTermPattern.eval_func, GTermPattern.eval_metaVar]
      rw [C.dh.inv_eq, hkdu, C.dh.ginv_inv_normal hu_norm]
      exact .inl ((Accessible.arg (f := S.inv) (args := [x]) (by simp [accArgs]) (.refl x)).trans
        hacc)
  · -- a destruction of the model: a term at an accessible position below an argument-wise head
    obtain ⟨⟨f, cs, rfl, hf⟩, hopen⟩ := openSubB_spec (T := registry.theory)
      (dt[d]'hd).valuation c hsub
    rw [hkdu] at hopen
    have hacc := accessible_of_open hopen
    rcases hu with hu | ⟨-, b, e, e', heq, -⟩
    · exact .inl (hacc.trans hu)
    · exfalso
      rw [GTermPattern.eval_func, registry.theory.argwise_sound f hf] at hkdu
      rw [← hkdu] at heq
      injection heq with hfe
      subst hfe
      rw [C.normal.not_argwise C.ok.exp] at hf
      cases hf

include C hR htr hn in
/-- **The closedness law for Diffie–Hellman chains.**  On a trace of a registry over the DH
group that meets normal deduction and whose destructions pass `chainReadersB`, a chain of
deconstruction steps from a conclusion `KD(o)` to a premise `KD(t)` ends at a chain end of `o`:
`t` sits at an accessible position of `o`, or is an exponentiation of the base of an
exponentiation at an accessible position of `o`. -/
theorem chainEnd_of_deconPath {π : Nat → Nat → Option (Nat × Nat)} {i k j l : Nat}
    (hpath : DeconPath dt π i k j l) {o t : Sig.GTerm}
    (ho : dt.conclusion? i k = some (.KD o)) (ht : dt.premise? j l = some (.KD t)) :
    ChainEnd S o t := by
  suffices key : ∀ {i k j l : Nat}, DeconPath dt π i k j l → ∀ {u : Sig.GTerm},
      dt.conclusion? i k = some (.KD u) → Carried S dt o i u →
        dt.premise? j l = some (.KD t) → ChainEnd S o t from
    key hpath ho (.inl (.refl _)) ht
  intro i k j l hpath
  induction hpath with
  | here _ _ hc hp =>
      intro u hu hcar ht'
      rw [hu] at hc
      cases hc
      rw [hp] at ht'
      cases ht'
      exact hcar.chainEnd
  | step hlt _ hc hp hd hdec _ ih =>
      intro u hu hcar ht'
      rw [hu] at hc
      cases hc
      obtain ⟨w, hw, hcw⟩ := carried_step C hR htr hn hlt hu hp hd hdec hcar
      exact ih hw hcw ht'

end Law

/-! ## The chain Boolean -/

section Reach

variable {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S)
  (hR : chainReadersB S registry C.normal.inT = true)
  (hL : (heads S).Law registry.theory)
  {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
  (hn : normalDeduction C.tests dt)

include C hR hL htr hn in
/-- **`chainMayReach` is sound**: on a trace of a registry over the DH group that meets normal
deduction, whose destructions pass `chainReadersB` and whose carrier has the law of the DH table
of heads, a chain from `KD` of the normal form of an instance of `o` ends at an application of
`g` only if `chainMayReach` accepts `o` and `g`, for every valuation that gives the
metavariables `atoms` names or public constants. -/
theorem chainMayReach_sound {atoms : List TermMetaId} {tv : Sig.TermValuation}
    (hat : ∀ m ∈ atoms, IsAtomNorm registry.theory (tv m)) {o : Sig.GTermPattern}
    {g : Sig.FunSym} (hno : chainMayReach registry.theory (heads S) atoms o g = false)
    {π : Nat → Nat → Option (Nat × Nat)} {i k j l : Nat} (hpath : DeconPath dt π i k j l)
    (ho : dt.conclusion? i k = some (.KD (registry.theory.normTerm (o.eval tv))))
    {bs : List Sig.GTerm} (ht : dt.premise? j l = some (.KD (.func g bs))) : False := by
  have hnot := mayOpen_sound hat hL g o hno
  rcases chainEnd_of_deconPath C hR htr hn hpath ho ht with h | ⟨b, e, e', heq, h⟩
  · exact hnot bs (open_of_accessible h)
  · injection heq with hg
    subst hg
    exact hnot _ (open_of_accessible h)

end Reach

end Tamalean.Theories.DHGroup
