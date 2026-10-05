import TamaleanCore.Proof.Invariants.ExposureCover
import TamaleanCore.Proof.Invariants.KnowledgeInvariant

/-!
# A forward invariant over every rule, checked once per model

The exposure analysis (`ExposureCover`) traces one honest name backwards through the sites of a
pattern.  Some secrecy facts are not about one name: `'g'^~x` is harmless while `~x` is secret,
and `('g'^~y)^~x` is secret while each exponent alone may be public.  Such facts are invariants
of what the attacker knows, proved here by a forward abstract interpretation over **every** rule
of a registry, attacker rules included:

* a `CoverDomain` gives abstract classes of terms, how a pattern evaluates from its
  metavariables' classes (`eval`), and what a premise's class says about its metavariables
  (`dec`);
* a `PosTable` gives a class to each protocol-fact position, the counterpart of a lineage
  invariant;
* `coverCheck` decides, rule by rule, that every conclusion's class lies below its fact's class,
  given what the rule's premises and side conditions say about its metavariables.

`invariant` then shows, by strong induction on the trace like `exposure_origin`, that every fact
of every reachable state satisfies the table.  The meaning of the classes (`Sound`) is the
domain's.  The honest names (`EphUse`) are those consumed by the rules listed in `names`; fresh
names consumed by other rules are discharged here, once, by fresh-name uniqueness.  A rule name
only selects rules: soundness does not depend on names being unique.

The table is data, computed by the untrusted `leastTable` and re-checked by `coverCheck`.
-/

namespace TamaleanCore.InvariantCover

open TamaleanCore

variable {Sig : GProtocolSignature} {A : Type}

structure CoverDomain (Sig : GProtocolSignature) (A : Type) where
  top : A
  bot : A
  le : A → A → Bool
  meet : A → A → A
  join : A → A → A
  know : A
  pubC : A
  frIn : A
  frOut : A
  eval : (TermMetaId → A) → Sig.GTermPattern → A
  dec : Sig.GTermPattern → A → List (TermMetaId × A)

abbrev PosTable (Sig : GProtocolSignature) (A : Type) := List ((Sig.FactSym × Nat) × A)

def PosTable.get (dflt : A) (P : PosTable Sig A) (s : Sig.FactSym) (j : Nat) : A :=
  match P.find? (fun e => decide (e.1 = (s, j))) with
  | some e => e.2
  | none => dflt

section Check
variable (D : CoverDomain Sig A) (names : List String) (P : PosTable Sig A)

def contribs (dflt : A) (R : GLawfulProtocolRule Sig) (m : TermMetaId) : List A :=
  (if GTermCondition.isConst (.metaVar m) ∈ R.rule.sideConditions then [D.pubC] else []) ++
  R.rule.premises.flatMap fun F => match F with
    | .Fr (.metaVar m') =>
        if m' = m then [if names.contains R.rule.name then D.frIn else D.frOut] else []
    | .Fr _ => []
    | .KU p | .KD p | .In p | .Out p =>
        ((D.dec p D.know).filter fun e => decide (e.1 = m)).map (·.2)
    | .ProtoFact s args =>
        ((args.zipIdx.flatMap fun (q, j) => D.dec q (P.get dflt s j)).filter
          fun e => decide (e.1 = m)).map (·.2)

def envOf (R : GLawfulProtocolRule Sig) (m : TermMetaId) : A :=
  (contribs D names P D.top R m).foldl D.meet D.top

def concCheck (env : TermMetaId → A) : GFactPattern Sig → Bool
  | .KU q | .KD q | .In q | .Out q => D.le (D.eval env q) D.know
  | .Fr _ => true
  | .ProtoFact s args => args.zipIdx.all fun (q, j) => D.le (D.eval env q) (P.get D.top s j)

def ruleCheck [DecidableEq A] (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.params.any (fun m => decide (envOf D names P R m = D.bot)) ||
  R.rule.conclusions.all (concCheck D P (envOf D names P R))

def coverCheck [DecidableEq A] (rules : List (GLawfulProtocolRule Sig)) : Bool :=
  rules.all (ruleCheck D names P)

end Check

/-! ## Computing a table (untrusted: `coverCheck` re-checks it) -/

section Fixpoint

variable [DecidableEq A] (D : CoverDomain Sig A) (names : List String)

/-- Join `a` into the class of the position `(s, j)`. -/
def bump (P : PosTable Sig A) (s : Sig.FactSym) (j : Nat) (a : A) : PosTable Sig A :=
  match P.find? (fun e => decide (e.1 = (s, j))) with
  | some _ => P.map fun e => if decide (e.1 = (s, j)) then (e.1, D.join e.2 a) else e
  | none => ((s, j), a) :: P

/-- One round over the rules: every protocol-fact conclusion evaluated under the current
table, whose unlisted positions read `bot`. -/
def lfpStep (rules : List (GLawfulProtocolRule Sig)) (P : PosTable Sig A) : PosTable Sig A :=
  rules.foldl (init := P) fun P' R =>
    let env := fun m => (contribs D names P D.bot R m).foldl D.meet D.top
    R.rule.conclusions.foldl (init := P') fun P'' F => match F with
      | .ProtoFact s args => args.zipIdx.foldl (init := P'') fun P3 (q, j) =>
          bump D P3 s j (D.eval env q)
      | _ => P''

/-- Iterate `lfpStep` until the classes stop changing. -/
def lfp (rules : List (GLawfulProtocolRule Sig)) : Nat → PosTable Sig A → PosTable Sig A
  | 0, P => P
  | n + 1, P =>
      let P' := lfpStep D names rules P
      if decide (P'.map (·.2) = P.map (·.2)) ∧ P'.length = P.length then P
      else lfp rules n P'

/-- The least table, without its `top` positions (an unlisted position reads `top`), in the
order the rules first reach them. -/
def leastTable (rules : List (GLawfulProtocolRule Sig)) (rounds : Nat := 20) :
    PosTable Sig A :=
  ((lfp D names rules rounds []).filter (fun e => !decide (e.2 = D.top))).reverse

end Fixpoint

/-! ## Meaning -/

/-- The meaning of a domain: `γ a t` for a normalized term `t`. -/
structure Sound (D : CoverDomain Sig A) (T : GTheory Sig) (γ : A → Sig.GTerm → Prop) : Prop where
  top : ∀ t, γ D.top t
  bot : ∀ t, ¬ γ D.bot t
  le : ∀ a b t, D.le a b = true → γ a t → γ b t
  meet : ∀ a b t, γ a t → γ b t → γ (D.meet a b) t
  pubC : ∀ t : Sig.GTerm, t.IsConst → γ D.pubC t
  eval : ∀ (env : TermMetaId → A) (ρ : Sig.TermValuation) (p : Sig.GTermPattern),
    (∀ m, γ (env m) (T.normTerm (ρ m))) → γ (D.eval env p) (T.normTerm (p.eval ρ))
  dec : ∀ (p : Sig.GTermPattern) (a : A) (ρ : Sig.TermValuation),
    γ a (T.normTerm (p.eval ρ)) → ∀ e ∈ D.dec p a, γ e.2 (T.normTerm (ρ e.1))

/-- `~n`'s `Fr` was consumed by a step of a rule named in `names`. -/
def EphUse (names : List String) (dt : GDetailedTrace Sig) (n : Nat) : Prop :=
  ∃ r, ∃ hr : r < dt.length, GFact.Fr (.fresh n : Sig.GTerm) ∈ filterLinear (dt[r]'hr).premise ∧
    names.contains (dt[r]'hr).lawfulRule.rule.name = true

/-- The invariant a table describes, on one ground fact. -/
def FactInv (D : CoverDomain Sig A) (γ : A → Sig.GTerm → Prop) (P : PosTable Sig A) :
    GFact Sig → Prop
  | .KU t | .KD t | .In t | .Out t => γ D.know t
  | .Fr _ => True
  | .ProtoFact s args => ∀ j a, args[j]? = some a → γ (P.get D.top s j) a

section Soundness

variable {D : CoverDomain Sig A} {names : List String} {P : PosTable Sig A}
  {T : GTheory Sig} {γ : A → Sig.GTerm → Prop}

theorem foldl_meet_sound (hγ : Sound D T γ) {t : Sig.GTerm} :
    ∀ (l : List A) (a : A), γ a t → (∀ b ∈ l, γ b t) → γ (l.foldl D.meet a) t
  | [], _, ha, _ => ha
  | b :: l, a, ha, hl => foldl_meet_sound hγ l (D.meet a b) (hγ.meet a b t ha (hl b (by simp)))
      (fun c hc => hl c (by simp [hc]))

theorem posTable_sound {s : Sig.FactSym} {args : List Sig.GTerm}
    (h : FactInv D γ P (.ProtoFact s args)) {q : Sig.GTerm} {j : Nat} (hq : args[j]? = some q) :
    γ (P.get D.top s j) q := h j q hq

/-- **Environment soundness**: every class the premises and side conditions give a
metavariable holds of its normalized value. -/
theorem envOf_sound (hγ : Sound D T γ) (step : GStep Sig) (hthy : step.theory = T)
    (hside : step.sideConditionsHold)
    (hprem : ∀ g ∈ step.premise, FactInv D γ P g)
    (hfr : ∀ m, GFactPattern.Fr (.metaVar m) ∈ step.lawfulRule.rule.premises →
      γ (if names.contains step.lawfulRule.rule.name then D.frIn else D.frOut)
        (T.normTerm (step.valuation m))) :
    ∀ m, γ (envOf D names P step.lawfulRule m) (T.normTerm (step.valuation m)) := by
  intro m
  set ρ := step.valuation
  set R := step.lawfulRule
  refine foldl_meet_sound hγ _ _ (hγ.top _) ?_
  intro b hb
  simp only [contribs, List.mem_append, List.mem_flatMap] at hb
  rcases hb with hb | ⟨F, hF, hb⟩
  · split at hb
    · rename_i hc
      simp only [List.mem_singleton] at hb
      subst hb
      have := hside _ hc
      rw [hthy] at this
      simpa [GTermCondition.evalT, GTermPattern.eval_metaVar] using hγ.pubC _ this
    · simp at hb
  · have hpremF : F.evalT T ρ ∈ step.premise := by
      rw [← hthy]; exact GStep.mem_premise.mpr ⟨F, hF, rfl⟩
    have hinv := hprem _ hpremF
    -- one clause per premise kind
    have hknow : ∀ p, (F = .KU p ∨ F = .KD p ∨ F = .In p ∨ F = .Out p) →
        γ D.know (T.normTerm (p.eval ρ)) := by
      intro p hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simpa [KnowledgeInvariant.evalT_KU, KnowledgeInvariant.evalT_KD,
          KnowledgeInvariant.evalT_In, KnowledgeInvariant.evalT_Out, FactInv] using hinv
    have hdecm : ∀ (p : Sig.GTermPattern) (a : A), γ a (T.normTerm (p.eval ρ)) →
        b ∈ ((D.dec p a).filter fun e => decide (e.1 = m)).map (·.2) →
        γ b (T.normTerm (ρ m)) := by
      intro p a hpa hmem
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hmem
      exact hγ.dec p a ρ hpa e he
    cases F with
    | Fr p =>
        cases p with
        | metaVar m' =>
            simp only at hb
            split at hb
            · rename_i hmm
              subst hmm
              simp only [List.mem_singleton] at hb
              subst hb
              exact hfr m' hF
            · simp at hb
        | concrete _ => simp at hb
        | func _ _ => simp at hb
    | KU p => exact hdecm p _ (hknow p (.inl rfl)) hb
    | KD p => exact hdecm p _ (hknow p (.inr (.inl rfl))) hb
    | In p => exact hdecm p _ (hknow p (.inr (.inr (.inl rfl)))) hb
    | Out p => exact hdecm p _ (hknow p (.inr (.inr (.inr rfl)))) hb
    | ProtoFact s args =>
        simp only [List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hb
        obtain ⟨e, ⟨⟨⟨q, j⟩, hqj, he⟩, rfl⟩, rfl⟩ := hb
        have hinv' : FactInv D γ P (.ProtoFact s (args.map fun p => T.normTerm (p.eval ρ))) := by
          simpa [KnowledgeInvariant.evalT_ProtoFact] using hinv
        have hq : args[j]? = some q := (List.mem_zipIdx_iff_getElem?.mp hqj)
        have hcls := posTable_sound hinv' (q := T.normTerm (q.eval ρ)) (j := j)
          (by simp [List.getElem?_map, hq])
        exact hγ.dec q _ ρ hcls e he

/-- **One step preserves the invariant**: a step of a checked rule, whose premises satisfy
it, concludes only facts that satisfy it. -/
theorem step_sound [DecidableEq A] (hγ : Sound D T γ) (step : GStep Sig) (hthy : step.theory = T)
    (hside : step.sideConditionsHold)
    (hprem : ∀ g ∈ step.premise, FactInv D γ P g)
    (hfr : ∀ m, GFactPattern.Fr (.metaVar m) ∈ step.lawfulRule.rule.premises →
      γ (if names.contains step.lawfulRule.rule.name then D.frIn else D.frOut)
        (T.normTerm (step.valuation m)))
    (hcheck : ruleCheck D names P step.lawfulRule = true) :
    ∀ f ∈ step.conclusion, FactInv D γ P f := by
  have henv := envOf_sound (names := names) hγ step hthy hside hprem hfr
  intro f hf
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hf
  simp only [ruleCheck, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hcheck
  rcases hcheck with ⟨m, -, hbot⟩ | hall
  · exfalso
    have := henv m
    rw [hbot] at this
    exact hγ.bot _ this
  have hc := hall F hF
  rw [hthy]
  cases F with
  | Fr _ => simp [KnowledgeInvariant.evalT_Fr, FactInv]
  | KU q =>
      simp only [KnowledgeInvariant.evalT_KU, FactInv]
      exact hγ.le _ _ _ hc (hγ.eval _ _ q henv)
  | KD q =>
      simp only [KnowledgeInvariant.evalT_KD, FactInv]
      exact hγ.le _ _ _ hc (hγ.eval _ _ q henv)
  | In q =>
      simp only [KnowledgeInvariant.evalT_In, FactInv]
      exact hγ.le _ _ _ hc (hγ.eval _ _ q henv)
  | Out q =>
      simp only [KnowledgeInvariant.evalT_Out, FactInv]
      exact hγ.le _ _ _ hc (hγ.eval _ _ q henv)
  | ProtoFact s args =>
      simp only [KnowledgeInvariant.evalT_ProtoFact, FactInv]
      intro j a ha
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      simp only [concCheck, List.all_eq_true] at hc
      exact hγ.le _ _ _ (hc (q, j) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hq)))
        (hγ.eval _ _ q henv)

/-- **The invariant**: with the cover check passing, every fact of every reachable state
satisfies the table's invariant.  The two freshness classes are discharged here, once, by the
registry's fresh-payload discipline and fresh-name uniqueness. -/
theorem invariant [DecidableEq A] (registry : GRuleRegistry Sig)
    (hcheck : coverCheck D names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hγ : Sound D registry.theory γ)
    (hin : ∀ n, EphUse names dt n → γ D.frIn (.fresh n))
    (hout : ∀ n, ¬ EphUse names dt n → γ D.frOut (.fresh n)) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      ∀ f ∈ s, FactInv D γ P f := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro s hpre f hf
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
  have hthy := registry.step_theory htr hp
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨s0, _s1, hpre0, htrans⟩ := hsteps.decompose hp
  have hprem : ∀ g ∈ (dt[p]'hp).premise, FactInv D γ P g :=
    fun g hg => ih p hpi hpre0 g (htrans.premise_avail g hg)
  refine step_sound hγ (dt[p]'hp) hthy hside hprem ?_
    (List.all_eq_true.mp hcheck _ hrule) f hconcl
  -- the freshness classes
  intro m hFm
  have hFr : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
      (dt[p]'hp).premise := by
    have := GStep.mem_premise.mpr ⟨_, hFm, rfl⟩
    rwa [hthy, KnowledgeInvariant.evalT_Fr, GTermPattern.eval_metaVar] at this
  have hfresh := reachable_Fr_isFresh registry hpayload hpre0 (htrans.premise_avail _ hFr)
  obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm ((dt[p]'hp).valuation m) = .fresh n := by
    revert hfresh
    cases registry.theory.normTerm ((dt[p]'hp).valuation m) with
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  have hlin : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[p]'hp).premise := by
    rw [hn] at hFr
    exact Multiset.mem_filter.mpr ⟨hFr, by simp [GFact.isPersistent]⟩
  rw [hn]
  split
  · rename_i hname
    exact hin n ⟨p, hp, hlin, hname⟩
  · rename_i hname
    refine hout n ?_
    rintro ⟨r, hr, hFr', hname'⟩
    have := fresh_consumed_unique hwf htr hfu hp hr hlin hFr'
    subst this
    exact hname hname'

end Soundness

/-! ## Honest names in a refutation context -/

section Context

open TamaleanCore.Refutation.Checker

/-- `?m`'s `Fr` is consumed at a slot whose rule is named in `names`. -/
def ephSlotN (names : List String) (ctx : Ctx Sig) (m : TermMetaId) : Bool :=
  ctx.any fun c => match c with
    | .frPremise (.metaVar m') s => decide (m' = m) && ctx.any (fun d => match d with
        | .ruleAt r s' => decide (s' = s) && names.contains r.rule.name
        | _ => false)
    | _ => false

theorem ephSlotN_sound {registry : GRuleRegistry Sig} (hpayload : registry.freshPayloadCheck = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {names : List String} {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {m : TermMetaId}
    (h : ephSlotN names ctx m = true) :
    ∃ n, registry.theory.normTerm (tv m) = .fresh n ∧ EphUse names dt n := by
  simp only [ephSlotN, List.any_eq_true] at h
  obtain ⟨c, hc, hcm⟩ := h
  split at hcm
  · rename_i m' s
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcm
    obtain ⟨rfl, d, hd, hdm⟩ := hcm
    split at hdm
    · rename_i r s'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdm
      obtain ⟨rfl, hr⟩ := hdm
      obtain ⟨hlt, hmem⟩ := henv _ hc
      obtain ⟨_, hrule⟩ := henv _ hd
      have hmem' : GFact.Fr (registry.theory.normTerm (tv m')) ∈
          filterLinear (dt[iv s']'hlt).premise := by
        simpa [KnowledgeInvariant.evalT_Fr] using hmem
      have hfresh : (registry.theory.normTerm (tv m')).IsFresh := by
        have htr' := htr
        obtain ⟨_final, hsteps⟩ := htr'
        obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hlt
        exact reachable_Fr_isFresh registry hpayload hpre0
          (htransition.premise_avail _ (Multiset.mem_filter.mp hmem').1)
      obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm (tv m') = .fresh n := by
        revert hfresh
        cases registry.theory.normTerm (tv m') with
        | fresh n => intro _; exact ⟨n, rfl⟩
        | const _ => intro h; simp [GTerm.IsFresh] at h
        | func _ _ => intro h; simp [GTerm.IsFresh] at h
      rw [hn] at hmem'
      exact ⟨n, hn, iv s', hlt, hmem', by rw [hrule]; exact hr⟩
    · simp at hdm
  · simp at hcm

end Context

/-! ## The open positions, read off the destructor rules -/

section DestructorOpen

variable {TSig : GTermSignature}

mutual
/-- The positions on the way from the root of `p` to the metavariable `x`. -/
def pathTo (x : TermMetaId) : GTermPattern TSig → List (TSig.FunSym × Nat × Nat)
  | .metaVar _ => []
  | .concrete _ => []
  | .func f ps => pathToL x f ps.length 0 ps
def pathToL (x : TermMetaId) (f : TSig.FunSym) (k : Nat) :
    Nat → List (GTermPattern TSig) → List (TSig.FunSym × Nat × Nat)
  | _, [] => []
  | i, p :: ps =>
      (if x ∈ p.metas then (f, i, k) :: pathTo x p else []) ++ pathToL x f k (i + 1) ps
end

/-- The positions on the way from the arguments of a destructor rule to its result variable
(nothing, for a rule whose result is not a variable). -/
def ruleOpenPositions (r : GRewriteRule TSig) : List (TSig.FunSym × Nat × Nat) :=
  match r.rhs with
  | .metaVar x => r.args.flatMap (pathTo x)
  | _ => []

/-- A position is open when a destructor rule reaches its result through it: the open-position
table a domain can use at argument-wise heads.  Untrusted for the domains here: a wrong table
makes the cover check fail, never unsound. -/
def destructorOpen (axs : List (GLawfulRewriteRule TSig)) : TSig.FunSym → Nat → Nat → Bool :=
  fun f i k => (axs.flatMap fun ax => ruleOpenPositions ax.rule).contains (f, i, k)

end DestructorOpen

end TamaleanCore.InvariantCover
