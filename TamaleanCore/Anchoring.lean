import TamaleanCore.DerivedSources

/-!
# Deciding self-anchoring from the registry

`DerivedSources.SelfAnchored` is the obligation of the output-anchored `KD` refinement: no reachable
`Out(o)` **exposes** the queried term except by being it.  This file turns that into a `Bool`
check on the registry, plus a soundness theorem — so a protocol discharges self-anchoring by
`decide` rather than by a hand-written extraction argument.

## How it works

Extraction only ever descends through a destructor axiom's **carrier**.  For the common flat
carrier `g(x₁,…,xₙ)` with the rhs among the `xᵢ`, that is one **move**: from a `g`-applied term,
take argument `i`.  `safeBelow` then walks an output pattern through exactly those moves and
checks that nothing reachable is headed by the queried symbol.  Two things are deliberately
*not* walked, and they are what make realistic protocols pass:

* argument positions no move selects — a hash argument, or an encryption **key**;
* the output's own root, which may legitimately *be* the queried term.

## What is left to the protocol

A metavariable the walk does reach must be known to hold an **atom** (otherwise the attacker
could place a queried term there).  That is a sorting fact about the protocol, supplied here as
the `AtomicOracle` hypothesis; deriving it from the registry by a fixpoint over protocol-fact
argument positions is the natural next step.

Conservative by design (a failing check never means "not self-anchored"): a non-flat carrier, or a
compound `.concrete` subterm inside an output, makes the check return `false`.
-/

namespace TamaleanCore.Anchoring

open TamaleanCore TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## Extraction moves -/

/-- A **flat deconstruction move**: from a `head`-applied term of `arity` arguments, the
attacker extracts argument number `index`. -/
structure ExtractMove (Sig : GProtocolSignature) where
  head : Sig.FunSym
  arity : Nat
  index : Nat

/-- Is this ground term an atom (not a function application)? -/
def isAtomG (t : Sig.GTerm) : Bool :=
  match t with | .func _ _ => false | _ => true

/-- Position of the first carrier argument that *is* the metavariable `y`. -/
def argIdx (y : TermMetaId) : List Sig.GTermPattern → Option Nat
  | [] => none
  | a :: as => if a = GTermPattern.metaVar y then some 0 else (argIdx y as).map (· + 1)

theorem argIdx_get {y : TermMetaId} :
    ∀ {cargs : List Sig.GTermPattern} {i : Nat}, argIdx y cargs = some i →
      cargs[i]? = some (.metaVar y) := by
  intro cargs
  induction cargs with
  | nil => intro i h; simp [argIdx] at h
  | cons a as ih =>
      intro i h
      rw [argIdx] at h
      by_cases ha : a = GTermPattern.metaVar y
      · rw [if_pos ha] at h
        simp only [Option.some.injEq] at h
        subst h; simpa using ha
      · rw [if_neg ha] at h
        rcases hi : argIdx y as with _ | j
        · rw [hi] at h; simp at h
        · rw [hi] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simpa using ih hi

/-- The flat move of one rewrite axiom, when it has one: a single carrier `g(c₁,…,cₙ)` whose
rhs is a metavariable appearing among the `cᵢ`.  `none` for a carrier that hides its rhs below
a constructor (e.g. `unwrap(wrap(⟨x,y⟩)) → x`) — such an axiom makes the whole check decline
rather than under-approximate the attacker.  Note `adec(aenc(m, pk(sk)), sk) → m` *passes*
this check (its rhs `m` is a direct carrier argument): what `adec` hides is its **key**
(`sk` vs `pk(sk)`), which only the keyed variant (`Keyed.keyedMoveOf`) inspects — key-blind
anchoring does not care. -/
def moveOf (ax : GLawfulRewriteRule Sig.toGTermSignature) : Option (ExtractMove Sig) :=
  match ax.rule.args.filter (ax.rule.rhs.occursIn ·), ax.rule.rhs with
  | [.func g cargs], .metaVar y =>
      match argIdx y cargs with
      | some i => some { head := g, arity := cargs.length, index := i }
      | none => none
  | _, _ => none

/-- Every move the declared axioms provide. -/
def movesOf (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (ExtractMove Sig) :=
  axioms.filterMap moveOf

/-- **Every extraction step is one flat move.**  Bridges the semantic `ExtractStep` to the
syntactic move list the walk below consumes. -/
theorem extractStep_move {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true)
    {parent child : Sig.GTerm} (h : ExtractStep registry parent child) :
    ∃ m ∈ movesOf (Sig := Sig) axioms, ∃ pargs : List Sig.GTerm,
      parent = .func m.head pargs ∧ pargs.length = m.arity ∧ pargs[m.index]? = some child := by
  obtain ⟨ax, hax, carrier, tv, hfilter, hparent, hchild⟩ :=
    ExtractStep.axiom_inversion hrules hps h
  have hsome : (moveOf (Sig := Sig) ax).isSome = true := List.all_eq_true.mp hflat ax hax
  -- unfold `moveOf` against the shape forced by `hfilter`
  rw [moveOf.eq_def, hfilter] at hsome
  rcases carrier with _ | _ | ⟨g, cargs⟩
  · simp at hsome
  · simp at hsome
  · rcases hrhs : ax.rule.rhs with y | _ | _
    · rw [hrhs] at hsome
      dsimp only at hsome
      rcases hidx : argIdx (Sig := Sig) y cargs with _ | i
      · rw [hidx] at hsome; simp at hsome
      · have hmv : moveOf (Sig := Sig) ax
            = some { head := g, arity := cargs.length, index := i } := by
          rw [moveOf.eq_def, hfilter, hrhs]
          dsimp only
          rw [hidx]
        refine ⟨{ head := g, arity := cargs.length, index := i },
          List.mem_filterMap.mpr ⟨ax, hax, hmv⟩,
          cargs.map (·.eval tv), by rw [hparent]; simp, by simp, ?_⟩
        rw [List.getElem?_map, argIdx_get hidx, hchild, hrhs]
        simp [GTermPattern.eval]
    · rw [hrhs] at hsome; simp at hsome
    · rw [hrhs] at hsome; simp at hsome

/-! ## The walk -/

mutual

/-- `safeBelow moves atomic f p`: nothing the attacker can extract from `p` — `p` itself
included — is headed by `f`. -/
def safeBelow (moves : List (ExtractMove Sig)) (atomic : TermMetaId → Bool) (f : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar x => atomic x
  | .concrete c => isAtomG c
  | .func g args => !decide (g = f) && safeArgs moves atomic f g args.length 0 args

/-- The argument walk: only positions some move selects are descended into. -/
def safeArgs (moves : List (ExtractMove Sig)) (atomic : TermMetaId → Bool) (f : Sig.FunSym)
    (g : Sig.FunSym) (n i : Nat) : List Sig.GTermPattern → Bool
  | [] => true
  | a :: as =>
      (!moves.any (fun m => decide (m.head = g) && decide (m.arity = n) && decide (m.index = i))
        || safeBelow moves atomic f a)
      && safeArgs moves atomic f g n (i + 1) as

end

/-- The check for an **output** pattern: only what lies below the root must be unreachable —
the root may legitimately be the queried term. -/
def outSafe (moves : List (ExtractMove Sig)) (atomic : TermMetaId → Bool) (f : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar x => atomic x
  | .concrete c => isAtomG c
  | .func g args => safeArgs moves atomic f g args.length 0 args

/-- A selected argument position of a safe walk is itself safe. -/
private theorem safeArgs_get {moves : List (ExtractMove Sig)} {atomic : TermMetaId → Bool}
    {f g : Sig.FunSym} {n : Nat} :
    ∀ {as : List Sig.GTermPattern} {i k : Nat} {a : Sig.GTermPattern},
      safeArgs moves atomic f g n i as = true → as[k]? = some a →
      (∃ m ∈ moves, m.head = g ∧ m.arity = n ∧ m.index = i + k) →
      safeBelow moves atomic f a = true := by
  intro as
  induction as with
  | nil => intro i k a _ hk _; simp at hk
  | cons b bs ih =>
      intro i k a hsafe hk hm
      rw [safeArgs, Bool.and_eq_true] at hsafe
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          obtain ⟨m, hmem, hh, ha, hidx⟩ := hm
          have : moves.any (fun m => decide (m.head = g) && decide (m.arity = n) &&
              decide (m.index = i)) = true := by
            refine List.any_eq_true.mpr ⟨m, hmem, ?_⟩
            simp [hh, ha, hidx]
          rw [this] at hsafe
          simpa using hsafe.1
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          refine ih hsafe.2 hk ?_
          obtain ⟨m, hmem, hh, ha, hidx⟩ := hm
          exact ⟨m, hmem, hh, ha, by omega⟩

/-! ## Soundness of the walk -/

variable {registry : GRuleRegistry Sig}
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}

/-- The atomicity side condition, as used pointwise by the walk. -/
private def AtomicAt (atomic : TermMetaId → Bool) (ρ : Sig.TermValuation) : Prop :=
  ∀ x, atomic x = true → ∀ g gargs, ρ x ≠ .func g gargs

/-- A safe pattern never evaluates to an `f`-headed term. -/
private theorem safeBelow_not_head {moves : List (ExtractMove Sig)} {atomic : TermMetaId → Bool}
    {f : Sig.FunSym} {ρ : Sig.TermValuation} (hat : AtomicAt atomic ρ)
    {p : Sig.GTermPattern} (h : safeBelow moves atomic f p = true) :
    ∀ cargs, p.eval ρ ≠ .func f cargs := by
  intro cargs
  cases p with
  | metaVar x => rw [safeBelow] at h; simpa [GTermPattern.eval] using hat x h f cargs
  | concrete c =>
      rw [safeBelow] at h
      cases c with
      | fresh _ => simp [GTermPattern.eval]
      | const _ => simp [GTermPattern.eval]
      | func _ _ => simp [isAtomG] at h
  | func g args =>
      rw [safeBelow, Bool.and_eq_true] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      simp only [GTermPattern.eval_func, ne_eq, GTerm.func.injEq, not_and]
      intro hg; exact absurd hg h.1

/-- One extraction step out of a safe pattern lands on a safe pattern. -/
private theorem step_of_safe
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true)
    {atomic : TermMetaId → Bool} {f : Sig.FunSym} {ρ : Sig.TermValuation}
    (hat : AtomicAt atomic ρ) {p : Sig.GTermPattern}
    (hsafe : outSafe (movesOf (Sig := Sig) axioms) atomic f p = true)
    {child : Sig.GTerm} (h : ExtractStep registry (p.eval ρ) child) :
    ∃ q, safeBelow (movesOf (Sig := Sig) axioms) atomic f q = true ∧ child = q.eval ρ := by
  obtain ⟨m, hmem, pargs, hparent, hlen, hget⟩ := extractStep_move hrules hps hflat h
  cases p with
  | metaVar x =>
      rw [outSafe] at hsafe
      exact absurd hparent (by simpa [GTermPattern.eval] using hat x hsafe m.head pargs)
  | concrete c =>
      rw [outSafe] at hsafe
      cases c with
      | fresh _ => simp [GTermPattern.eval] at hparent
      | const _ => simp [GTermPattern.eval] at hparent
      | func _ _ => simp [isAtomG] at hsafe
  | func g args =>
      rw [outSafe] at hsafe
      rw [GTermPattern.eval_func] at hparent
      simp only [GTerm.func.injEq] at hparent
      obtain ⟨hhead, hargs⟩ := hparent
      subst hargs
      rw [List.getElem?_map] at hget
      obtain ⟨a, ha, hchild⟩ : ∃ a, args[m.index]? = some a ∧ child = a.eval ρ := by
        rcases hh : args[m.index]? with _ | a
        · rw [hh] at hget; simp at hget
        · rw [hh] at hget; simp only [Option.map_some, Option.some.injEq] at hget
          exact ⟨a, rfl, hget.symm⟩
      refine ⟨a, safeArgs_get hsafe ha ⟨m, hmem, hhead.symm, ?_, by omega⟩, hchild⟩
      simpa using hlen.symm

/-- The whole chain out of a safe pattern stays safe. -/
private theorem chain_of_safe
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true)
    {atomic : TermMetaId → Bool} {f : Sig.FunSym} {ρ : Sig.TermValuation}
    (hat : AtomicAt atomic ρ) {q : Sig.GTermPattern}
    (hsafe : safeBelow (movesOf (Sig := Sig) axioms) atomic f q = true)
    {c : Sig.GTerm} (h : Extractable registry (q.eval ρ) c) :
    ∃ q', safeBelow (movesOf (Sig := Sig) axioms) atomic f q' = true ∧ c = q'.eval ρ := by
  induction h with
  | refl => exact ⟨q, hsafe, rfl⟩
  | step _ hstep ih =>
      obtain ⟨q', hq', rfl⟩ := ih
      refine step_of_safe hrules hps hflat hat ?_ hstep
      cases q' with
      | metaVar x => rw [safeBelow] at hq'; rw [outSafe]; exact hq'
      | concrete c => rw [safeBelow] at hq'; rw [outSafe]; exact hq'
      | func g args =>
          rw [safeBelow, Bool.and_eq_true] at hq'
          rw [outSafe]; exact hq'.2

/-! ## The registry check -/

/-- The atomicity oracle: whenever a registered step fires, the metavariables its rule's
`atomic` flags evaluate to atoms.  This is the protocol's sorting information — for MinimalPSK,
"a registered PSK is a fresh name". -/
def AtomicOracle (registry : GRuleRegistry Sig)
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (dt : GDetailedTrace Sig) : Prop :=
  ∀ (p : Nat) (hp : p < dt.length), (dt[p]'hp).lawfulRule ∈ registry.rules →
    ∀ x, atomic (dt[p]'hp).lawfulRule.rule x = true →
      ∀ g gargs, (dt[p]'hp).valuation x ≠ .func g gargs

/-- Every `Out` conclusion in the registry passes the walk. -/
def outputsSafe (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (f : Sig.FunSym) : Bool :=
  registry.theory.syntacticMatching && registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op => outSafe (movesOf (Sig := Sig) axioms) (atomic lr.rule) f op
      | _ => true

/-- **The decision procedure for self-anchoring.**  If every declared axiom has a flat carrier and
every `Out` conclusion passes the walk, then the queried compound term is self-anchored — no reachable
output exposes it. -/
theorem selfAnchored_of_outputsSafe
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true)
    {atomic : GProtocolRule Sig → TermMetaId → Bool} {dt : GDetailedTrace Sig}
    (horacle : AtomicOracle registry atomic dt)
    {f : Sig.FunSym} {targs : List Sig.GTermPattern}
    (hcheck : outputsSafe registry axioms atomic f = true) :
    SelfAnchored registry dt (.func f targs) := by
  rw [outputsSafe, Bool.and_eq_true] at hcheck
  obtain ⟨hsyn, hcheck⟩ := hcheck
  intro tv b o hOut hchain
  -- locate the step that produced the output
  obtain ⟨i, _hi, state, hpre, hmem⟩ := hOut
  obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hmem
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hconcl
  have hpTake : p < (dt.take i).length := by simp [List.length_take]; omega
  have htheory : (dt[p]'hp).theory = registry.theory := by
    have hmemStep := hpre.step_theory (dt.take i)[p]
      (List.getElem_mem hpTake)
    simpa [List.getElem_take] using hmemStep
  obtain ⟨op, rfl, hoeq⟩ : ∃ op, fp = GFactPattern.Out op ∧ op.eval (dt[p]'hp).valuation = o := by
    cases fp with
    | Out op =>
        refine ⟨op, rfl, ?_⟩
        simpa [GFactPattern.evalT, GFactPattern.eval, htheory,
          registry.theory.normFact_eq, GFact.mapTerms,
          registry.theory.normTerm_eq_self_of_syntacticMatching hsyn] using hfpeval
    | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ =>
        simp [GFactPattern.evalT, GFactPattern.eval, htheory,
          registry.theory.normFact_eq, GFact.mapTerms] at hfpeval
  -- the walk accepted this output pattern
  have hsafe : outSafe (movesOf (Sig := Sig) axioms) (atomic (dt[p]'hp).lawfulRule.rule) f op
      = true := by
    have h1 := List.all_eq_true.mp hcheck _ hrule
    exact List.all_eq_true.mp h1 _ hfpmem
  have hat : AtomicAt (atomic (dt[p]'hp).lawfulRule.rule) (dt[p]'hp).valuation :=
    fun x hx g gargs => horacle p hp hrule x hx g gargs
  subst hoeq
  -- either the chain is empty, or its first step lands below the root and can never come back
  rcases hchain.head_cases with heq | ⟨mid, hstep, hrest⟩
  · exact heq.symm
  · obtain ⟨q, hq, rfl⟩ := step_of_safe hrules hps hflat hat hsafe hstep
    obtain ⟨q', hq', hfinal⟩ := chain_of_safe hrules hps hflat hat hq hrest
    rw [GTermPattern.eval_func] at hfinal
    exact absurd hfinal.symm (safeBelow_not_head hat hq' _)

end TamaleanCore.Anchoring
