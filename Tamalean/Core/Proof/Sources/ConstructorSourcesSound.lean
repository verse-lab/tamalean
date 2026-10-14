import Tamalean.Engine.Proof.Sources.ConstructorSources
import Tamalean.Core.Proof.Sources.KeyedExtractionSound

/-!
# `KU` of a constructor application: the proofs

The simulation lemma, the soundness of the alignment, and the certificates of the sources of
`KU(f(args))`, with the sources whose data definitions keep a hypothesis about traces
(`compoundKUFlat_along`, `compoundKUSchemas`).  The code they are about is in
`ConstructorSources.lean`.
-/

namespace Tamalean.Core.DerivedSources.Keyed

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The full collecting walk

`collectPos` collects the variable positions the moves reach; a compound query can also be a
compound position, so `collectSub` collects every position: the pattern itself and, below the
arguments some move selects, their positions, each with the key patterns crossed to reach it
and its path. -/

/-- Membership intro for the argument walk: a collected position of a selected argument lifts,
prefixed with the selecting move's keys, at the path that selects the argument first. -/
theorem collectSubArgs_mem_lift {moves : List (KeyedMove Sig)} {g : Sig.FunSym} {n : Nat}
    {all : List Sig.GTermPattern} {m : KeyedMove Sig} (hm : m ∈ moves)
    (hh : m.head = g) (hn : m.arity = n) :
    ∀ {as : List Sig.GTermPattern} {i k : Nat} {a : Sig.GTermPattern},
      as[k]? = some a → m.index = i + k →
      ∀ {q : Reached Sig Sig.GTermPattern}, q ∈ collectSub moves a →
      ∃ j, (⟨q.1, m.keyIdxs.filterMap (fun j => all[j]?) ++ q.2, (j, m.index) :: q.path⟩ :
        Reached Sig Sig.GTermPattern) ∈ collectSubArgs moves g n all i as := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  intro as
  induction as with
  | nil => intro i k a hk _ _ _; simp at hk
  | cons b bs ih =>
      intro i k a hk hidx q hq
      rw [collectSubArgs]
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          refine ⟨j, List.mem_append_left _ (List.mem_flatMap.mpr ?_)⟩
          refine ⟨(m, j), List.mem_filter.mpr
            ⟨List.mk_mem_zipIdx_iff_getElem?.mpr hj, by simp [hh, hn, hidx]⟩, ?_⟩
          exact List.mem_map.mpr ⟨q, hq, by simp [hidx]⟩
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          obtain ⟨path, h⟩ := ih (i := i + 1) hk (by omega) hq
          exact ⟨path, List.mem_append_right _ h⟩

/-- The key patterns of the argument walk are arguments of the output pattern (see
`collectSub_keys_ok`). -/
private theorem collectSubArgs_keys_ok {moves : List (KeyedMove Sig)}
    {ok : Sig.GTermPattern → Bool} {g : Sig.FunSym} {n : Nat}
    {all : List Sig.GTermPattern} (hall : ∀ a ∈ all, ok a = true)
    (hrec : ∀ a ∈ all, ∀ q ∈ collectSub moves a, ∀ k ∈ q.2, ok k = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a ∈ all) →
      ∀ q ∈ collectSubArgs moves g n all i as, ∀ k ∈ q.2, ok k = true := by
  intro i as
  induction as generalizing i with
  | nil => intro _ q hq; rw [collectSubArgs] at hq; simp at hq
  | cons a as ih =>
      intro hsub q hq k hk
      rw [collectSubArgs, List.mem_append] at hq
      rcases hq with hq | hq
      · rw [List.mem_flatMap] at hq
        obtain ⟨m, _, hq'⟩ := hq
        rw [List.mem_map] at hq'
        obtain ⟨q', hq'mem, rfl⟩ := hq'
        simp only at hk
        rw [List.mem_append] at hk
        rcases hk with hk | hk
        · exact hall k (mem_of_mem_filterMap_getElem? hk)
        · exact hrec a (hsub a List.mem_cons_self) q' hq'mem k hk
      · exact ih (i + 1) (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) q hq k hk

/-- The key patterns the walk collects are arguments of the output pattern, so an
argument-closed class containing the output contains them all. -/
theorem collectSub_keys_ok {moves : List (KeyedMove Sig)} {ok : Sig.GTermPattern → Bool}
    (harg : ArgClosed ok) :
    ∀ op : Sig.GTermPattern, ok op = true →
      ∀ q ∈ collectSub moves op, ∀ k ∈ q.2, ok k = true := by
  intro op
  induction op using GTermPattern.inductionOn with
  | metaVar x =>
      intro _ q hq k hk
      rw [collectSub] at hq
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hk
  | concrete t =>
      intro _ q hq k hk
      rw [collectSub] at hq
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hk
  | func f args ih =>
      intro hok q hq k hk
      rw [collectSub, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp at hk
      · exact collectSubArgs_keys_ok (harg f args hok)
          (fun a ha => ih a ha (harg f args hok a ha)) 0 args (fun a ha => ha) q hq k hk

/-- **The simulation lemma for any target.**  A keyed ground chain out of an evaluated pattern
ends at a position the walk collects: the target is that position, evaluated, the accumulated
ground keys are the collected key patterns, evaluated, and every term on the position's path
(`pathTerms`), evaluated, is the target or a term the chain deconstructs, which meets `P`
(`ExtractableAbove`).  `chain_collect` is the special case of a fresh target, which can only be
a variable position.

Requires flat-keyed axioms (each ground step is a move), walk well-formedness (reachable
concretes are constants, so a chain never enters them) and atomic values at the variable
positions (so a chain never continues below a variable). -/
theorem chain_collectSub {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {v : Sig.TermValuation} {P : Sig.GTerm → Prop} :
    ∀ op : Sig.GTermPattern,
      posWF (keyedMovesOf (Sig := Sig) axioms) op = true →
      (∀ q ∈ collectSub (keyedMovesOf (Sig := Sig) axioms) op, ∀ x, q.1 = .metaVar x →
        ∀ g gargs, v x ≠ .func g gargs) →
      ∀ {c : Sig.GTerm} {keys : List Sig.GTerm}, ExtractableAbove registry P (op.eval v) c keys →
      ∃ q ∈ collectSub (keyedMovesOf (Sig := Sig) axioms) op,
        c = q.1.eval v ∧ keys = q.2.map (·.eval v) ∧
        (∀ a ∈ pathTerms op q.path, a.eval v = c ∨ P (a.eval v)) ∧
        ∀ θ, pathTerms (op.subst θ) q.path = (pathTerms op q.path).map (·.subst θ) := by
  intro op
  induction op using GTermPattern.inductionOn with
  | metaVar x =>
      intro _ hatom c keys hchain
      rcases hchain.head_cases with ⟨hc, hk⟩ | ⟨mid, ks₁, ks₂, -, hstep, _, rfl⟩
      · exact ⟨⟨.metaVar x, [], []⟩, by simp [collectSub], hc, by simp [hk],
          by simp [pathTerms, hc], fun _ => by simp [pathTerms]⟩
      · obtain ⟨m, _, pargs, hparent, _, _, _⟩ := extractStepKeys_move hrules hps hflat hstep
        exact absurd hparent (by
          simpa [GTermPattern.eval] using
            hatom ⟨.metaVar x, [], []⟩ (by simp [collectSub]) x rfl m.head pargs)
  | concrete t =>
      intro hwf _ c keys hchain
      rcases hchain.head_cases with ⟨hc, hk⟩ | ⟨mid, ks₁, ks₂, -, hstep, _, rfl⟩
      · exact ⟨⟨.concrete t, [], []⟩, by simp [collectSub], hc, by simp [hk],
          by simp [pathTerms, hc], fun _ => by simp [pathTerms]⟩
      · obtain ⟨m, _, pargs, hparent, _, _, _⟩ := extractStepKeys_move hrules hps hflat hstep
        cases t with
        | fresh n => simp [posWF] at hwf
        | const s => simp [GTermPattern.eval] at hparent
        | func g gargs => simp [posWF] at hwf
  | func f args ih =>
      intro hwf hatom c keys hchain
      rcases hchain.head_cases with ⟨hc, hk⟩ | ⟨mid, ks₁, ks₂, hPo, hstep, hrest, rfl⟩
      · exact ⟨⟨.func f args, [], []⟩, by simp [collectSub], hc, by simp [hk],
          by simp [pathTerms, hc], fun _ => by simp [pathTerms]⟩
      · obtain ⟨m, hmmem, pargs, hparent, hlen, hget, hks₁⟩ :=
          extractStepKeys_move hrules hps hflat hstep
        rw [GTermPattern.eval_func] at hparent
        obtain ⟨hhead, hpargs⟩ : m.head = f ∧ pargs = args.map (·.eval v) := by
          cases hparent; exact ⟨rfl, rfl⟩
        subst hpargs
        -- the selected pattern argument
        rw [List.getElem?_map] at hget
        obtain ⟨a, ha, hmid⟩ : ∃ a, args[m.index]? = some a ∧ mid = a.eval v := by
          rcases hh : args[m.index]? with _ | a
          · rw [hh] at hget; simp at hget
          · rw [hh] at hget
            simp only [Option.map_some, Option.some.injEq] at hget
            exact ⟨a, rfl, hget.symm⟩
        have hamem : a ∈ args := by
          obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ha
          exact heq ▸ args.getElem_mem hlt
        -- the step's pattern-level keys
        have hks₁' : ks₁ = (m.keyIdxs.filterMap (fun j => args[j]?)).map (·.eval v) := by
          rw [hks₁, filterMap_getElem?_map]
        have hlift : ∀ {q : Reached Sig Sig.GTermPattern},
            q ∈ collectSub (keyedMovesOf (Sig := Sig) axioms) a →
            ∃ j, (⟨q.1, m.keyIdxs.filterMap (fun j => args[j]?) ++ q.2,
              (j, m.index) :: q.path⟩ : Reached Sig Sig.GTermPattern) ∈
                collectSub (keyedMovesOf (Sig := Sig) axioms) (.func f args) := by
          intro q hq
          obtain ⟨j, h⟩ := collectSubArgs_mem_lift (n := args.length) (all := args) (i := 0)
            hmmem hhead (by simpa using hlen.symm) ha (by omega) hq
          rw [collectSub]
          exact ⟨j, List.mem_cons_of_mem _ h⟩
        -- descend
        rw [posWF] at hwf
        have hawf : posWF (keyedMovesOf (Sig := Sig) axioms) a = true :=
          posWFArgs_get hwf ha ⟨m, hmmem, hhead, by simpa using hlen.symm, by omega⟩
        have haatom : ∀ q ∈ collectSub (keyedMovesOf (Sig := Sig) axioms) a, ∀ x,
            q.1 = .metaVar x → ∀ g gargs, v x ≠ .func g gargs := by
          intro q hq x hx g gargs
          obtain ⟨j, hmem⟩ := hlift hq
          exact hatom _ hmem x hx g gargs
        rw [hmid] at hrest
        obtain ⟨q, hqmem, hcval, hks₂, habove, hsub⟩ := ih a hamem hawf haatom hrest
        obtain ⟨j, hmem⟩ := hlift hqmem
        refine ⟨⟨q.1, m.keyIdxs.filterMap (fun j => args[j]?) ++ q.2, (j, m.index) :: q.path⟩,
          hmem, hcval, ?_, ?_, ?_⟩
        · simp only [List.map_append]
          rw [← hks₁', ← hks₂]
        · intro b hb
          simp only [pathTerms, ha, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact Or.inr hPo
          · exact habove b hb
        · intro θ
          simp [pathTerms, ha, hsub θ]

/-! ## The cases -/

mutual

/-- **Alignment is sound**: when `p` evaluates at `val` to what `t` evaluates to at `tv`, every
binding `alignBind` adds holds: the bound variable's value is the bound subterm's. -/
theorem alignBind_eval {val tv : Sig.TermValuation} :
    ∀ (p t : Sig.GTermPattern) (σ : Bindings Sig), p.eval val = t.eval tv →
      (∀ b ∈ σ, val b.1 = b.2.eval tv) → ∀ b ∈ alignBind p t σ, val b.1 = b.2.eval tv
  | .metaVar x, t, σ, h, hσ, b, hb => by
      rw [alignBind] at hb
      split at hb
      · exact hσ b hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · simpa using h
        · exact hσ b hb
  | .concrete _, _, σ, _, hσ, b, hb => by rw [alignBind] at hb; exact hσ b hb
  | .func f ps, .func g ts, σ, h, hσ, b, hb => by
      rw [alignBind] at hb
      split at hb
      · simp only [GTermPattern.eval_func, GTerm.func.injEq] at h
        exact alignBindList_eval ps ts σ h.2 hσ b hb
      · exact hσ b hb
  | .func _ _, .metaVar _, σ, _, hσ, b, hb => by rw [alignBind] at hb; exact hσ b hb
  | .func _ _, .concrete _, σ, _, hσ, b, hb => by rw [alignBind] at hb; exact hσ b hb

theorem alignBindList_eval {val tv : Sig.TermValuation} :
    ∀ (ps ts : List Sig.GTermPattern) (σ : Bindings Sig),
      ps.map (·.eval val) = ts.map (·.eval tv) →
      (∀ b ∈ σ, val b.1 = b.2.eval tv) →
      ∀ b ∈ alignBindList ps ts σ, val b.1 = b.2.eval tv
  | p :: ps, t :: ts, σ, h, hσ, b, hb => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [alignBindList] at hb
      exact alignBindList_eval ps ts _ h.2 (alignBind_eval p t σ h.1 hσ) b hb
  | [], _, σ, _, hσ, b, hb => by rw [alignBindList] at hb; exact hσ b hb
  | _ :: _, [], σ, _, hσ, b, hb => by rw [alignBindList] at hb; exact hσ b hb

end

/-- **The equation of an extracted case holds** (`positionEq`): under a valuation `tvx` at which
the case's substitution composes to `val`, and which agrees with `tv` on the query's variables,
the position is the query, because the position evaluates at `val` to what the query evaluates
to at `tv`, normalized. -/
theorem positionEq_holds {T : GTheory Sig} {p t : Sig.GTermPattern}
    {σ' : TermMetaId → Sig.GTermPattern} {tvx val tv : Sig.TermValuation}
    (hcompose : ∀ id, T.normTerm ((σ' id).eval tvx) = val id)
    (hp : t.eval (fun m => T.normTerm (tv m)) = p.eval val)
    (hagree : ∀ m ∈ t.metas, tvx m = tv m) :
    ∀ e ∈ positionEq (p.subst σ') t, T.TermEq (e.1.eval tvx) (e.2.eval tvx) := by
  intro e he
  rw [positionEq] at he
  split at he
  · simp at he
  · obtain rfl := List.mem_singleton.mp he
    show T.normTerm ((p.subst σ').eval tvx) = T.normTerm (t.eval tvx)
    rw [GTermPattern.eval_subst, T.normTerm_eval_normalizeTv,
      GTermPattern.eval_congr p (fun id _ => hcompose id), ← hp,
      GTermPattern.eval_congr t hagree, T.normTerm_eval_normalizeTv t tv]

/-! ## Soundness -/

/-- **The extraction analysis for a compound query, at the law level.**  From `KD(f(args))` in
a reachable prefix at a bound `b` at or below the query slot, some extracted case is realized:
the `KD` came from a protocol output through a keyed chain (`kd_keyed_of_out_law`), the chain
ends at a collected position of the output's pattern (`chain_collectSub`), that position is not
a variable (it would hold an atom) and does not clash with the query, and the case built from
it evaluates, under the valuation extended by the producing step's, to the output and its
keys. -/
theorem compoundKD_analysis_law (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (harg : ArgClosed ok) (hpat : KeyedPatternsOK registry ok)
    (hwalk : outputsPosWalk registry axioms = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : subAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation} (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, Constraint.holds registry dt tv iv π c)
    {next : Supply} (hnext : next.Bounds ctx)
    (htmetas : ∀ id ∈ (GTermPattern.func f args : Sig.GTermPattern).metas,
      id.val < next.term)
    {querySlot : TimeMetaId} (hq' : querySlot.val < ctxSlotCeil ctx)
    {b : Nat} (hble : b ≤ iv querySlot)
    {state : GState Sig} (hpre : GSteps registry initialState (dt.take b) state)
    (hKD : GFact.KD ((GTermPattern.func f args : Sig.GTermPattern).eval
      fun m => registry.theory.normTerm (tv m)) ∈ state) :
    ∃ sourceCase ∈ compoundKDCases registry axioms (.func f args) next,
      CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  have hstd : registry.Standard := ⟨hpayload, axioms, ps, hrules, hps, hdecon⟩
  set t : Sig.GTermPattern := .func f args with ht
  set tvN : Sig.TermValuation := fun m => registry.theory.normTerm (tv m) with htvN
  -- the keyed provenance, at the analysis bound, then weakened below the query slot
  obtain ⟨o, keys, hOutb, hnormo, hchain, hkeysb⟩ :=
    kd_keyed_above_of_out_law hstd hlaw hpat.kd hpat.ku htr _ hpre hKD
  obtain ⟨j, hjlt, statej, hprej, hOmem⟩ := hOutb
  obtain ⟨p, hp, hpj, hconcl, hprule, _⟩ := fact_origin hprej hOmem
  have hconcl' : GFact.Out o ∈ (dt[p]'hp).conclusion := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms, hnormo] using hconcl
  obtain ⟨hPs, op, hopmem, hokop, hopeval⟩ :=
    out_producer_protocol_law hrules hlaw hpat.out hprule (registry.step_theory htr hp) hconcl'
  set val : Sig.TermValuation :=
    fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) with hval
  -- the chain, simulated on the output pattern
  rw [← hopeval] at hchain
  have hwfop : posWF (keyedMovesOf (Sig := Sig) axioms) op = true := by
    have h1 := List.all_eq_true.mp hwalk _ hprule
    have h2 := List.all_eq_true.mp h1 _ hopmem
    simpa using h2
  have hatomop : ∀ q ∈ collectSub (keyedMovesOf (Sig := Sig) axioms) op, ∀ x,
      q.1 = .metaVar x → ∀ g gargs, val x ≠ .func g gargs := by
    intro q hq x hx g gargs
    have h1 := List.all_eq_true.mp hatomOK _ hprule
    have h2 : (collectSub (keyedMovesOf (Sig := Sig) axioms) op).all
        (fun q => varAtomic (atomic (dt[p]'hp).lawfulRule.rule) q.1) = true := by
      simpa using List.all_eq_true.mp h1 _ hopmem
    have h3 := List.all_eq_true.mp h2 q hq
    rw [hx, varAtomic] at h3
    exact horacle htr p hp hprule x h3 g gargs
  obtain ⟨q, hqmem, hcval, hkeysval, hterms, hsub⟩ :=
    chain_collectSub hrules hps hflat op hwfop hatomop hchain
  have hokkeys : ∀ k ∈ q.2, ok k = true :=
    collectSub_keys_ok harg op hokop q hqmem
  -- the extraction's steps: a step before the query concludes the `KD` of each term of the path
  have hsteps : ∀ a ∈ pathTerms op q.path, ConcludedBefore dt (iv querySlot)
      (GFact.KD (a.eval val)) := by
    intro a ha
    rcases hterms a ha with h | h
    · rw [h]
      exact (concludedBefore_of_mem hpre hKD).mono hble
    · exact h.mono hble
  have hcs : ∀ θ, pathSteps (op.subst θ) (rulePath (moveRules registry axioms) q.path) =
      (pathTerms op q.path).map fun a => .KD (a.subst θ) := by
    intro θ
    rw [pathSteps, pathTerms_rulePath, hsub θ, List.map_map]
    rfl
  have hOut' : ReachableFactBefore registry dt (iv querySlot) (GFact.Out o) :=
    ⟨j, Nat.lt_of_lt_of_le hjlt hble, statej, hprej, hOmem⟩
  have hkeys : ∀ k ∈ keys, ReachableFactBefore registry dt (iv querySlot) (GFact.KU k) :=
    fun k hk => (hkeysb k hk).mono hble
  -- the reached position is the query: not a variable, and no clash
  have hnotvar : isVarPos q.1 = false := by
    rcases hq1 : q.1 with x | c | ⟨g, gargs⟩
    · exfalso
      rw [hq1, GTermPattern.eval_metaVar] at hcval
      exact hatomop q hqmem x hq1 f (args.map (·.eval tvN)) (by
        rw [← hcval, ht, GTermPattern.eval_func])
    · rfl
    · rfl
  have hnoclash : q.1.clash t = false := by
    by_contra hcl
    rw [Bool.not_eq_false] at hcl
    exact GTermPattern.clash_sound hcl val tvN hcval.symm
  -- the composed substitution normalizes to the producer's normalized valuation
  have hcompose : ∀ id,
      registry.theory.normTerm
        ((linkSubst (positionBind q.1 t) (next.term) id).eval
          (fun id2 => if next.term ≤ id2.val
            then val ⟨id2.val - next.term⟩ else tv id2))
      = val id := by
    intro id
    have hfresh : registry.theory.normTerm
        ((GTermPattern.metaVar ⟨id.val + next.term⟩ : Sig.GTermPattern).eval
          (fun id2 => if next.term ≤ id2.val
            then val ⟨id2.val - next.term⟩ else tv id2)) = val id := by
      simp only [GTermPattern.eval]
      rw [ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
      exact registry.theory.normTerm_idempotent _
    by_cases hsome : ((positionBind q.1 t).lookup id).isSome
    · simp only [linkSubst, ite_eq_left hsome]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      have hts : (positionBind q.1 t).toSubst id = w := by simp [Bindings.toSubst, hw]
      obtain ⟨hmem, hall⟩ := List.mem_filter.mp (lookup_mem hw)
      -- the bound pattern's variables are the query's, hence context variables
      have hwmetas : ∀ m ∈ w.metas, m.val < next.term := fun m hm =>
        htmetas m (by simpa using List.all_eq_true.mp hall m hm)
      rw [hts, GTermPattern.eval_congr w (tv₂ := tv)
        (fun m hm => by rw [ite_eq_right (by have := hwmetas m hm; omega)])]
      -- the alignment pins the producer's valuation on the position's variables
      have hagree : val id = w.eval tvN :=
        alignBind_eval q.1 t [] hcval.symm (by simp) (id, w) hmem
      rw [registry.theory.normTerm_eval_normalizeTv w tv, ← htvN, ← hagree, hval]
      exact registry.theory.normTerm_idempotent _
    · simp only [linkSubst, ite_eq_right hsome]
      exact hfresh
  -- the realized case is in the list
  refine ⟨{ description := "extracted from an output"
            ingredientFacts :=
              .Out (op.subst (linkSubst (positionBind q.1 t) (next.term)))
                :: q.2.map (fun k =>
                  .KU (k.subst (linkSubst (positionBind q.1 t) (next.term))))
            equations :=
              positionEq (q.1.subst (linkSubst (positionBind q.1 t) (next.term))) t
            derivation := some (.extractLift (rulePath (moveRules registry axioms) q.path))
            concluded := pathSteps (op.subst (linkSubst (positionBind q.1 t) (next.term)))
              (rulePath (moveRules registry axioms) q.path) },
    ?_, ?_⟩
  · rw [compoundKDCases]
    refine List.mem_flatMap.mpr ⟨(dt[p]'hp).lawfulRule, hprule, ?_⟩
    refine List.mem_flatMap.mpr ⟨.Out op, hopmem, ?_⟩
    dsimp only
    refine List.mem_filterMap.mpr ⟨q, hqmem, ?_⟩
    simp [positionCase, hnotvar, hnoclash]
  · exact realize_case_law hπ henv hnext hlaw hq' hcompose hokop hokkeys hopeval hkeysval hOut'
      hkeys _
      (positionEq_holds hcompose hcval
        (fun m hm => ite_eq_right (by have := htmetas m hm; omega))) _
      (pathTerms_ok harg q.path hokop) hsteps (hcs _)

/-- **The source of `KU(f(args))`, at the law level.**  The producing step is a construction
(the `construct` case), a coercion (an extracted case, by `compoundKD_analysis_law` at the step
that coerced), or `pub` / `gen_fresh`, which cannot conclude a compound term. -/
theorem compoundKU_sound_law (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (harg : ArgClosed ok) (hpat : KeyedPatternsOK registry ok)
    (hwalk : outputsPosWalk registry axioms = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : subAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hokq : ok (GTermPattern.func f args : Sig.GTermPattern) = true) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ {next : Supply} {ctx : Ctx Sig} {querySlot : TimeMetaId}, next.Bounds ctx →
      Constraint.factInState (GFactPattern.KU (.func f args)) querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ compoundKUCases registry axioms f args next,
        CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  intro dt htr _ next ctx querySlot hnext hknow hreal
  have hstd : registry.Standard := ⟨hpayload, axioms, ps, hrules, hps, hdecon⟩
  have hkuOK : KUPatternsOK registry ok := hpat.ku
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  have hq : querySlot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
  have htmetas : ∀ id ∈ (GTermPattern.func f args : Sig.GTermPattern).metas,
      id.val < next.term := fun id hid =>
    hnext.term_lt hknow (by simpa [Constraint.termMetas] using hid)
  have hokargs : ∀ a ∈ args, ok a = true := harg f args hokq
  obtain ⟨state, hpre, hKU⟩ := henv _ hknow
  have hKU' : GFact.KU ((GTermPattern.func f args : Sig.GTermPattern).eval
      fun m => registry.theory.normTerm (tv m)) ∈ state := by
    rw [hlaw.factEvalT tv (.KU (.func f args)) (by simpa using hokq)] at hKU
    simpa [GFactPattern.eval] using hKU
  rw [GTermPattern.eval_func] at hKU'
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU'
  have hstepTheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  have hevalT : ∀ G : GFactPattern Sig, okFact ok G = true →
      G.evalT (dt[p]'hp).theory (dt[p]'hp).valuation =
        G.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
    intro G hG
    rw [hstepTheory]
    exact hlaw.factEvalT _ G hG
  rcases ku_producer_classification hstd hrule hconcl with hco | hpub | hgf | ⟨g, hku⟩
  · -- coerce: the `KD` it lifted was extracted from an output
    obtain ⟨_final, hsteps⟩ := id htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hvalEq : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) =
        GTerm.func f (args.map fun a => a.eval fun m => registry.theory.normTerm (tv m)) := by
      rw [GStep.conclusion, hco] at hconcl
      have heq : GTerm.func f (args.map fun a =>
            a.eval fun m => registry.theory.normTerm (tv m)) =
          registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          hevalT (.KU AttackerRules.x) (by simpa using hlaw.metaVar AttackerRules.x_id),
          GFactPattern.eval] using hconcl
      exact heq.symm
    have hKDstate : GFact.KD ((GTermPattern.func f args : Sig.GTermPattern).eval
        fun m => registry.theory.normTerm (tv m)) ∈ state0 := by
      rw [GTermPattern.eval_func]
      apply htrans.premise_avail
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hco]; simp [AttackerRules.coerce]
      · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hvalEq] using
          hevalT (.KD AttackerRules.x) (by simpa using hlaw.metaVar AttackerRules.x_id)
    obtain ⟨sc, hsc, hreal'⟩ := compoundKD_analysis_law registry axioms ps hrules hps hdecon
      hpayload hflat hlaw harg hpat hwalk atomic hatomOK horacle f args htr hπ henv hnext htmetas
      hq (Nat.le_of_lt hpi) hpre0 hKDstate
    exact ⟨sc, List.mem_cons_of_mem _ hsc, hreal'⟩
  · -- pub: a compound term is not a constant
    exact absurd (AttackerRules.pub_concludes_const hp hpub hconcl hside)
      (by simp [GTerm.IsConst])
  · -- genFresh: a compound term is not fresh
    exfalso
    have hFrPrem := AttackerRules.genFresh_consumes_fresh hp hgf hconcl
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hFrState : GFact.Fr (GTerm.func f (args.map fun a =>
        a.eval fun m => registry.theory.normTerm (tv m))) ∈ state0 :=
      htrans.premise_avail _ (Multiset.mem_filter.mp hFrPrem).1
    have hIsFresh := reachable_Fr_isFresh registry hstd.1 hpre0 hFrState
    simp [GTerm.IsFresh] at hIsFresh
  · -- kuApply: construct from the parts
    have hkuConcl : (GFactPattern.KU (.func g ((List.range (Sig.funArity g)).map
        fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig)
        ∈ (dt[p]'hp).lawfulRule.rule.conclusions := by
      rw [hku]; simp [AttackerRules.kuApplyRule]
    have hokKU : okFact ok (GFactPattern.KU (.func g ((List.range (Sig.funArity g)).map
        fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig) = true := by
      simpa using hkuOK _ hrule _ (Or.inr hkuConcl)
    -- the step of `ku_f` logs the query's `KU`
    have hbuilt : ∀ b ∈ some (AttackerRules.kuApplyLawful Sig f,
        (GTermPattern.func f args : Sig.GTermPattern)),
        BuiltBefore dt (iv querySlot) b.1
          ((GActionPattern.KU b.2).evalT registry.theory tv) := by
      intro b hb
      cases hb
      have hlog := kuApply_logs hku hconcl
      have hconcl' := hconcl
      rw [GStep.conclusion, hku] at hconcl'
      simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton, hevalT _ hokKU, GFactPattern.eval, GTermPattern.eval_func] at hconcl'
      injection hconcl' with hfunc
      injection hfunc with hfg
      subst hfg
      refine ⟨p, hp, hpi, kuApply_lawful hstd hrule hku, ?_⟩
      have hn := hlaw.normTerm_eval tv _ hokq
      rw [GActionPattern.evalT, registry.theory.normAction_eq]
      simp only [GActionPattern.eval, GAction.mapTerms]
      rw [hn, GTermPattern.eval_func]
      exact hlog
    refine ⟨{ description := "construct",
              ingredientFacts := args.map GFactPattern.KU,
              derivation := some .construct,
              built := some (AttackerRules.kuApplyLawful Sig f, .func f args) },
      List.mem_cons_self, ?_⟩
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv hnext hq ?_ rfl
      (hbuilt := hbuilt)
    intro G hG
    rw [List.mem_map] at hG
    obtain ⟨a, ha, rfl⟩ := hG
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    rw [GStep.conclusion, hku] at hconcl
    simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, hevalT _ hokKU, GFactPattern.eval, GTermPattern.eval_func,
      GTermPattern.eval_metaVar, List.map_map, Function.comp_def] at hconcl
    injection hconcl with hfunc
    injection hfunc with hfg hargsEq
    subst hfg
    have hmem_v : (a.eval fun m => registry.theory.normTerm (tv m)) ∈
        (List.range (Sig.funArity f)).map
          (fun i => registry.theory.normTerm ((dt[p]'hp).valuation ⟨i⟩)) := by
      rw [← hargsEq]; exact List.mem_map_of_mem ha
    rw [List.mem_map] at hmem_v
    obtain ⟨i, hi, hiEq⟩ := hmem_v
    refine ⟨p, hpi, state0, hpre0, ?_⟩
    rw [GTheory.normFact_evalT, hlaw.factEvalT tv _ (by simpa using hokargs a ha)]
    refine htrans.premise_avail _ ?_
    rw [GStep.mem_premise]
    refine ⟨.KU (.metaVar ⟨i⟩), ?_, ?_⟩
    · rw [hku]
      simp only [AttackerRules.kuApplyRule]
      exact List.mem_map_of_mem (List.mem_map_of_mem hi)
    · simpa only [GFactPattern.eval, GTermPattern.eval_metaVar, hiEq] using
        hevalT (.KU (.metaVar ⟨i⟩)) (by simpa using hlaw.metaVar ⟨i⟩)

/-! ## The refinement, under the pattern-local gate -/

/-- **The source of `KU` of a constructor application** over a carrier that is argument-wise at
the symbols the derivation reads.  A query that is not a function application declines. -/
def compoundKUFlat_along (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (_hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (_hps : ps.all protoConcludesNoAttacker = true)
    (_hdecon : axioms.all axiomDeconWF = true)
    (_hpayload : registry.freshPayloadCheck = true)
    (_hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (_hal : ArgwiseAt registry.theory argwise)
    (_hwfout : outputsPosWFAlong registry axioms argwise = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (_hatomOK : subAtomicOK registry axioms atomic = true)
    (_horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (t : Sig.GTermPattern) (_hokt : t.argwiseAlong argwise = true) :
    RefinedSources registry (.KU t) where
  alternatives := fun next _ =>
    match t with
    | .func f args => some (compoundKUCases registry axioms f args next)
    | _ => none

/-- The certificate of `compoundKUFlat_along`. -/
theorem compoundKUFlat_along_sound (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hwfout : outputsPosWFAlong registry axioms argwise = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : subAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (compoundKUFlat_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle t hokt).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  rw [outputsPosWFAlong, Bool.and_eq_true, keyedGateAlong] at hwfout
  obtain ⟨hkeyed, hwalk⟩ := hwfout
  cases t with
  | metaVar _ => simp at hcases
  | concrete _ => simp at hcases
  | func f args =>
      simp only [Option.some.injEq] at hcases
      subst hcases
      exact compoundKU_sound_law registry axioms ps hrules hps hdecon hpayload hflat
        hal.patternLaw (argClosed_argwiseAlong argwise)
        (keyedPatternsOK_of_keyedPatternsB hkeyed) hwalk atomic hatomOK horacle f args hokt
        htr hfu hnext hknow hreal

/-- **One schema per constructor symbol**: `KU(f(?0, …, ?n-1))`, refined by
`compoundKUFlat_along` when the matched query is built from symbols the carrier is argument-wise
at, raw otherwise.  List it after any schema that should take precedence for one symbol, and
before a catch-all `KU(?0)` schema, which would otherwise shadow it.

The schemas are a last resort for the search (`SourceRefinement.lastResort`): a `KU` of a pair
or a hash is chased only where no other move applies, and at most `lastResortBound` times on a
path.  This is not Tamarin's ranking (see the module doc): it keeps the extracted cases, which
Tamarin has no counterpart of for a pair, out of proofs that do not need them.  Chased eagerly,
they lengthen MinimalPSK's injective agreement from 30 to 182 steps. -/
def compoundKUSchemas (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hwfout : outputsPosWFAlong registry axioms argwise = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : subAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt) :
    List (SourceRefinement registry) :=
  (Sig.funSymbols.filter (fun f => !Sig.isDestructor f)).map fun f =>
    { pattern := .KU (symbolPattern f)
      sourcesFor := fun σ =>
        let t := (symbolPattern f).subst σ.toSubst
        let raw := registry.rawSources (GFactPattern.KU t)
        if hokt : t.argwiseAlong argwise = true then
          { raw with
              refined := some (compoundKUFlat_along registry axioms ps hrules hps hdecon
                hpayload hflat hal hwfout atomic hatomOK horacle t hokt) }
        else raw
      lastResort := true }

/-- The certificate of `compoundKUSchemas`. -/
theorem compoundKUSchemas_sound (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hwfout : outputsPosWFAlong registry axioms argwise = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : subAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt) :
    ∀ r ∈ compoundKUSchemas registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle, r.Sound := by
  intro r hr σ
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
  refine registry.rawSources_dite_sound _ fun h => ?_
  exact compoundKUFlat_along_sound registry axioms ps hrules hps hdecon hpayload hflat hal hwfout
    atomic hatomOK horacle _ h

end Tamalean.Core.DerivedSources.Keyed
