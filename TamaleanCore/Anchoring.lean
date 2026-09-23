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
the oracle hypothesis — `AtomicOracleNorm`, stated on the *normal form* of the recorded
valuation, which is what a rule's `isFresh`/`isConst` side condition actually pins; deriving it
from the registry by a fixpoint over protocol-fact argument positions is the natural next step.

## Modulo a collapsing carrier

The walk is syntactic, but a reachable `Out(o)` pins only `o`'s normal form.  The check is
therefore gated (`outputsGateAlong`) on the carrier being argument-wise — `ArgwiseAt`, the
same law `DerivedSources.anchoredGateAlong` consumes — at exactly the symbols the proof reads
modulo the theory: every `KD` carrier, every `Out` conclusion, and the queried head.  Under
that gate the raw extraction chain is pushed down to normal forms, where the walk decides.
`syntacticMatching` remains the first disjunct, so the syntactic case reduces by iota and the
original statement (`selfAnchored_of_outputsSafe`, raw-valuation oracle) is a corollary.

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

/-! ## The registry check

Modulo a collapsing carrier a reachable `Out(o)` pins only `o`'s **normal form**, and the step
that produced it pins that normal form only through its `Out` pattern read at the step's
*normalized* valuation.  So the whole analysis runs downstairs, on normal forms: the raw chain
out of `o` is either empty — then `o` *is* the queried term — or it is normalized step by step
(`extractable_normTerm_law`) and the walk runs on `normTerm o`.  Three things are read modulo
the theory, and the pattern-local gate (`outputsGateAlong`) names exactly those:

* the `KD` carrier of every extraction step (`kdPatternsB`, shared with
  `DerivedSources.anchoredGateAlong`);
* the `Out` conclusion pattern of every rule (`outPatternsB`);
* the queried head `f` itself (`argwise f`) — nothing about the query's arguments, which is
  what keeps the decision a function of the head symbol alone.

The atomicity oracle is accordingly stated at the normalized valuation
(`AtomicOracleNorm`): a rule's `isFresh` side condition is checked on the normal form, so
`valuation x = sdec(senc(~n,k),k)` is a legal recording for a metavariable the rule flags
fresh — func-headed, with a fresh normal form.  The raw-valuation `AtomicOracle` is kept for
the syntactic case, where the two coincide. -/

/-- The atomicity oracle at the **raw** valuation: whenever a registered step fires, the
metavariables its rule's `atomic` flags evaluate to atoms.  This is the protocol's sorting
information — for MinimalPSK, "a registered PSK is a fresh name".  Dischargeable from the
rule's side conditions only under a syntactic carrier; see `AtomicOracleNorm`. -/
def AtomicOracle (registry : GRuleRegistry Sig)
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (dt : GDetailedTrace Sig) : Prop :=
  ∀ (p : Nat) (hp : p < dt.length), (dt[p]'hp).lawfulRule ∈ registry.rules →
    ∀ x, atomic (dt[p]'hp).lawfulRule.rule x = true →
      ∀ g gargs, (dt[p]'hp).valuation x ≠ .func g gargs

/-- The atomicity oracle at the **normalized** valuation: the flagged metavariables' normal
forms are atoms.  This is what an `isFresh`/`isConst` side condition delivers directly, since
side conditions are checked on the normal form (`GTermCondition.evalT`); no destructor-freeness
of the recorded valuation is needed. -/
def AtomicOracleNorm (registry : GRuleRegistry Sig)
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (dt : GDetailedTrace Sig) : Prop :=
  ∀ (p : Nat) (hp : p < dt.length), (dt[p]'hp).lawfulRule ∈ registry.rules →
    ∀ x, atomic (dt[p]'hp).lawfulRule.rule x = true →
      ∀ g gargs, registry.theory.normTerm ((dt[p]'hp).valuation x) ≠ .func g gargs

/-- Under a syntactic carrier the two oracles coincide. -/
theorem AtomicOracleNorm.of_syntacticMatching
    {atomic : GProtocolRule Sig → TermMetaId → Bool} {dt : GDetailedTrace Sig}
    (hsyn : registry.theory.syntacticMatching = true) (h : AtomicOracle registry atomic dt) :
    AtomicOracleNorm registry atomic dt := by
  intro p hp hrule x hx g gargs
  rw [registry.theory.normTerm_eq_self_of_syntacticMatching hsyn]
  exact h p hp hrule x hx g gargs

/-- **The walk over the registry**: every `Out` conclusion passes `outSafe`.  This is the part
of the check that says something about the *protocol*; the carrier-side gate is separate. -/
def outWalk (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (f : Sig.FunSym) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op => outSafe (movesOf (Sig := Sig) axioms) (atomic lr.rule) f op
      | _ => true

/-- Every `Out` conclusion in the registry passes the walk, under a syntactic carrier.  The
original check; `outputsSafeAlong` is its pattern-local widening. -/
def outputsSafe (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (f : Sig.FunSym) : Bool :=
  registry.theory.syntacticMatching && outWalk registry axioms atomic f

/-! ### The `Out` patterns the proof reads at the normalized valuation -/

/-- Every `Out` conclusion pattern of every rule of the registry is `ok` — the counterpart of
`DerivedSources.KDPatternsOK` for the patterns *this* proof reads modulo the theory. -/
def OutPatternsOK (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GFactPattern.Out p ∈ lr.rule.conclusions → ok p = true

/-- `OutPatternsOK`, decided on the registry. -/
def outPatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun
      | .Out p => ok p
      | _ => true

theorem outPatternsOK_of_outPatternsB {ok : Sig.GTermPattern → Bool}
    (h : outPatternsB registry ok = true) : OutPatternsOK registry ok := by
  intro lr hlr p hp
  simp only [outPatternsB, List.all_eq_true] at h
  exact h lr hlr (GFactPattern.Out p) hp

theorem outPatternsOK_trivial (registry : GRuleRegistry Sig) :
    OutPatternsOK registry (fun _ => true) :=
  fun _ _ _ _ => rfl

/-! ### Extraction commutes with normalization

An extraction step reads its carrier at some valuation; when every `KD` pattern the registry
carries is in the law's class, the same step reads it at the normalized valuation, so the
normal form of the parent extracts to the normal form of the child.  This is what lets the
raw chain out of a reachable output — of which only the normal form is pinned — be pushed
down to normal forms, where the walk decides. -/

theorem extractStep_normTerm_law {ok : Sig.GTermPattern → Bool}
    (hlaw : PatternLaw registry.theory ok) (hkd : KDPatternsOK registry ok)
    {parent child : Sig.GTerm} (h : ExtractStep registry parent child) :
    ExtractStep registry (registry.theory.normTerm parent) (registry.theory.normTerm child) := by
  obtain ⟨ρ, carrier, tv, ⟨lr, hlr, hlreq⟩, hfilter, hparent, hchild⟩ := h
  have hcin : carrier ∈ ρ.args ∧ ρ.rhs.occursIn carrier = true := by
    have hm : carrier ∈ ρ.args.filter (ρ.rhs.occursIn ·) := by rw [hfilter]; simp
    simpa [List.mem_filter] using hm
  have hcarrier : ok carrier = true := by
    refine hkd lr hlr carrier (Or.inl ?_)
    rw [hlreq]
    simp only [AttackerRules.kdApplyRule, List.mem_map]
    exact ⟨carrier, hcin.1, by rw [if_pos hcin.2]⟩
  have hrhs : ok ρ.rhs = true := by
    refine hkd lr hlr ρ.rhs (Or.inr ?_)
    rw [hlreq]; simp [AttackerRules.kdApplyRule]
  refine ⟨ρ, carrier, fun m => registry.theory.normTerm (tv m), ⟨lr, hlr, hlreq⟩, hfilter,
    ?_, ?_⟩
  · rw [hparent]; exact hlaw.normTerm_eval tv carrier hcarrier
  · rw [hchild]; exact hlaw.normTerm_eval tv ρ.rhs hrhs

theorem extractable_normTerm_law {ok : Sig.GTermPattern → Bool}
    (hlaw : PatternLaw registry.theory ok) (hkd : KDPatternsOK registry ok)
    {o c : Sig.GTerm} (h : Extractable registry o c) :
    Extractable registry (registry.theory.normTerm o) (registry.theory.normTerm c) := by
  induction h with
  | refl => exact .refl _
  | step _ hstep ih => exact ih.step (extractStep_normTerm_law hlaw hkd hstep)

/-! ### The decision procedure -/

/-- **The decision procedure for self-anchoring, at the law level.**  Every declared axiom has a
flat carrier, every `Out` conclusion passes the walk, and the carrier obeys a pattern law on a
class containing every `KD` pattern and every `Out` pattern of the registry and argument-wise at
the queried head: then the queried compound term is self-anchored.

The raw chain out of a reachable `o` is either empty — `o` is the queried term — or normalized
whole; `normTerm o` is the producing step's `Out` pattern at that step's normalized valuation,
where the walk (with the oracle stated there) shows the chain can never return to an
`f`-headed term, while the queried instance's normal form is `f`-headed. -/
theorem selfAnchored_of_outWalk_law
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (hkd : KDPatternsOK registry ok) (hout : OutPatternsOK registry ok)
    {atomic : GProtocolRule Sig → TermMetaId → Bool} {dt : GDetailedTrace Sig}
    (horacle : AtomicOracleNorm registry atomic dt)
    {f : Sig.FunSym}
    (hf : ∀ args : List Sig.GTerm,
      registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm))
    {targs : List Sig.GTermPattern}
    (hwalk : outWalk registry axioms atomic f = true) :
    SelfAnchored registry dt (.func f targs) := by
  intro tv b o hOut hchain
  -- locate the step that produced the output; it pins `o`'s normal form
  obtain ⟨i, _hi, state, hpre, hmem⟩ := hOut
  obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hmem
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hconcl
  have hpTake : p < (dt.take i).length := by simp [List.length_take]; omega
  have htheory : (dt[p]'hp).theory = registry.theory := by
    have hmemStep := hpre.step_theory (dt.take i)[p]
      (List.getElem_mem hpTake)
    simpa [List.getElem_take] using hmemStep
  -- the `Out` pattern, read at the step's normalized valuation
  obtain ⟨op, rfl, hoeq⟩ : ∃ op, fp = GFactPattern.Out op ∧
      op.eval (fun m => registry.theory.normTerm ((dt[p]'hp).valuation m))
        = registry.theory.normTerm o := by
    cases fp with
    | Out op =>
        refine ⟨op, rfl, ?_⟩
        rw [htheory, hlaw.factEvalT_Out _ (hout _ hrule op hfpmem)] at hfpeval
        simpa [GFactPattern.eval, registry.theory.normFact_eq, GFact.mapTerms] using hfpeval
    | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ =>
        simp [GFactPattern.evalT, GFactPattern.eval, htheory,
          registry.theory.normFact_eq, GFact.mapTerms] at hfpeval
  -- the walk accepted this output pattern
  have hsafe : outSafe (movesOf (Sig := Sig) axioms) (atomic (dt[p]'hp).lawfulRule.rule) f op
      = true := by
    have h1 := List.all_eq_true.mp hwalk _ hrule
    exact List.all_eq_true.mp h1 _ hfpmem
  have hat : AtomicAt (atomic (dt[p]'hp).lawfulRule.rule)
      (fun m => registry.theory.normTerm ((dt[p]'hp).valuation m)) :=
    fun x hx g gargs => horacle p hp hrule x hx g gargs
  -- either the raw chain is empty, or — pushed down to normal forms — its first step lands
  -- below the root and can never come back
  rcases hchain.head_cases with heq | ⟨mid, hstep, hrest⟩
  · exact heq.symm
  · have hstep' := extractStep_normTerm_law hlaw hkd hstep
    have hrest' := extractable_normTerm_law hlaw hkd hrest
    rw [← hoeq] at hstep'
    obtain ⟨q, hq, hmid⟩ := step_of_safe hrules hps hflat hat hsafe hstep'
    rw [hmid] at hrest'
    obtain ⟨q', hq', hfinal⟩ := chain_of_safe hrules hps hflat hat hq hrest'
    rw [GTermPattern.eval_func, hf] at hfinal
    exact absurd hfinal.symm (safeBelow_not_head hat hq' _)

/-- **The pattern-local gate for the decider.**  The old flag first (iota for the carriers that
used to pass); else the three things the proof reads modulo the theory are built from symbols
the carrier is argument-wise at: every `KD` pattern of the registry (the extraction carriers),
every `Out` pattern of the registry (the producing steps' conclusions), and the queried head. -/
def outputsGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool)
    (f : Sig.FunSym) : Bool :=
  registry.theory.syntacticMatching
    || (kdPatternsB registry (GTermPattern.argwiseAlong argwise)
        && outPatternsB registry (GTermPattern.argwiseAlong argwise)
        && argwise f)

/-- `outputsSafe` with its carrier-side conjunct widened to the pattern-local gate. -/
def outputsSafeAlong (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (f : Sig.FunSym)
    (argwise : Sig.FunSym → Bool) : Bool :=
  outputsGateAlong registry argwise f && outWalk registry axioms atomic f

theorem outputsGateAlong_of_syntacticMatching {argwise : Sig.FunSym → Bool} {f : Sig.FunSym}
    (h : registry.theory.syntacticMatching = true) : outputsGateAlong registry argwise f = true := by
  rw [outputsGateAlong, h]; rfl

theorem outputsSafeAlong_of_outputsSafe
    {atomic : GProtocolRule Sig → TermMetaId → Bool} {f : Sig.FunSym}
    {argwise : Sig.FunSym → Bool} (h : outputsSafe registry axioms atomic f = true) :
    outputsSafeAlong registry axioms atomic f argwise = true := by
  rw [outputsSafe, Bool.and_eq_true] at h
  rw [outputsSafeAlong, outputsGateAlong_of_syntacticMatching h.1, h.2]; rfl

/-- **The decision procedure for self-anchoring, pattern-locally.**  For a carrier argument-wise
at the symbols `argwise` admits — a certified rewrite theory at `argwise := R.isOpaque`
(`GTheory.ofRTheory_argwiseAt`) — the widened check plus the oracle at the normalized valuation
decide self-anchoring of every `f`-headed query. -/
theorem selfAnchored_of_outputsSafeAlong
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    {atomic : GProtocolRule Sig → TermMetaId → Bool} {dt : GDetailedTrace Sig}
    (horacle : AtomicOracleNorm registry atomic dt)
    {f : Sig.FunSym} {targs : List Sig.GTermPattern}
    (hcheck : outputsSafeAlong registry axioms atomic f argwise = true) :
    SelfAnchored registry dt (.func f targs) := by
  rw [outputsSafeAlong, Bool.and_eq_true] at hcheck
  obtain ⟨hgate, hwalk⟩ := hcheck
  simp only [outputsGateAlong, Bool.or_eq_true, Bool.and_eq_true] at hgate
  rcases hgate with hsyn | ⟨⟨hkd, hout⟩, hf⟩
  · have hfun : registry.theory.normTerm = id :=
      funext (registry.theory.syntacticMatching_sound hsyn)
    exact selfAnchored_of_outWalk_law hrules hps hflat (PatternLaw.ofSyntacticMatching hsyn)
      (kdPatternsOK_trivial registry) (outPatternsOK_trivial registry) horacle
      (fun args => by simp [hfun]) hwalk
  · exact selfAnchored_of_outWalk_law hrules hps hflat hal.patternLaw
      (kdPatternsOK_of_kdPatternsB hkd) (outPatternsOK_of_outPatternsB hout) horacle
      (hal.argwise f hf) hwalk

/-- **The decision procedure for self-anchoring under a syntactic carrier** — the original
statement, with the oracle at the raw valuation, as a corollary. -/
theorem selfAnchored_of_outputsSafe
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true)
    {atomic : GProtocolRule Sig → TermMetaId → Bool} {dt : GDetailedTrace Sig}
    (horacle : AtomicOracle registry atomic dt)
    {f : Sig.FunSym} {targs : List Sig.GTermPattern}
    (hcheck : outputsSafe registry axioms atomic f = true) :
    SelfAnchored registry dt (.func f targs) := by
  have hsyn : registry.theory.syntacticMatching = true :=
    (Bool.and_eq_true _ _ |>.mp hcheck).1
  have hfun : registry.theory.normTerm = id :=
    funext (registry.theory.syntacticMatching_sound hsyn)
  exact selfAnchored_of_outWalk_law hrules hps hflat (PatternLaw.ofSyntacticMatching hsyn)
    (kdPatternsOK_trivial registry) (outPatternsOK_trivial registry)
    (AtomicOracleNorm.of_syntacticMatching hsyn horacle)
    (fun args => by simp [hfun]) (Bool.and_eq_true _ _ |>.mp hcheck).2

end TamaleanCore.Anchoring
