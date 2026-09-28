import TamaleanCore.RefutationChecker
import TamaleanCore.LinearCollision
import TamaleanCore.PlanEncoding
import TamaleanCore.MatchModulo

/-!
# Refutation search (Phase A) — the untrusted plan synthesizer

Constructs a `Refutation.Plan` by searching **in the verified checker's own
state space**: the search state is a context `Ctx Sig`, the sole transition
function is `Checker.checkReduction` (which computes every successor context,
including all fresh metavariables and slots — the solver never invents them),
and the sole leaf test is the checker's own leaf closer `Checker.checkCloserT`.
Acceptance by `checkPlan` is therefore **by construction**: every emitted node
records a transition the checker itself performed.

The solver contributes only *choice*:
* a **move generator** proposing candidate `Reduction`s whose parameters are
  read off the context (observed actions, reachable facts, equations,
  formulas) — `chaseMoves` concatenates the per-family generators in priority
  order, so experimenting with the ranking is reordering those lines;
  `acceptedMoves` puts immediate wins first, then the nonce splits
  (`splitAtoms`, else `splitEq`), then the rest;
* **lemma reuse**: with lemmas seeded, a new instance of a guarded universal
  (`saturationMove?`) is taken before any other move, as Tamarin's simplifier
  instantiates its reuse lemmas before every proof step;
* a **driver**: a greedy pass first (Tamarin-style — commit to the first
  applicable candidate, only the checker's case splits branch), then a
  depth-bounded backtracking DFS with iterative deepening as fallback.

Being untrusted, nothing here carries a soundness obligation; the verified
`checkPlan`/`checkPlan_sound` re-checks whatever is emitted.
-/

namespace TamaleanCore.Refutation.Search

open TamaleanCore TamaleanCore.Refutation.Checker


variable {Sig : GProtocolSignature}

/-- The search's leaf test: the checker's own leaf closer, so every leaf the search
closes is one `checkPlan` accepts. -/
@[inline] def leafCloses (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  Checker.checkCloserF registry.theory.freshSafe ctx .contra
      registry.theory.constructorStructural
    || Checker.clashEquation registry ctx
    || Checker.openContra registry ctx
    || Checker.sortedClash registry ctx
    || Checker.atomDistinctClash registry ctx
    || Checker.timeGuardClash registry ctx
    || Checker.orderClash ctx

/-- **Tripwire.**  `leafCloses` is `checkCloserT` written out (calling `checkCloserT` itself
from the interpreted search measured 14% slower on MinimalPSK); if the checker's closer
changes, this stops being `rfl`. -/
example (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    leafCloses registry ctx = Checker.checkCloserT registry ctx .contra := rfl

/-! ## Context scans (read-only views of the constraint store) -/

/-- Observed actions `A @ slot`, in context order (newest first). -/
def observedList (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A s)) => some (A, s)
    | _ => none

/-- Reachable facts `factInState F slot`, in context order. -/
def factInStateList (ctx : Ctx Sig) : List (GFactPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .factInState F s => some (F, s)
    | _ => none

/-- Positive term equations `a = b`, in context order. -/
def eqTermList (ctx : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.mEq a b)) => some (a, b)
    | _ => none

/-- Formula constraints, in context order. -/
def formulaList (ctx : Ctx Sig) : List (NNFFormula Sig) :=
  ctx.filterMap fun c => match c with
    | .formula phi => some phi
    | _ => none

/-- Fresh-premise views `frPremise n slot`, in context order. -/
def frPremiseList (ctx : Ctx Sig) : List (Sig.GTermPattern × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .frPremise n s => some (n, s)
    | _ => none

/-- Is some rule identity recorded at `slot`? -/
def hasRuleAt (ctx : Ctx Sig) (slot : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .ruleAt _ s => s = slot
    | _ => false

/-- Keep only the first occurrence per key (the checker's scans always take
the frontmost match). -/
def dedupFirstAux [BEq α] (seen : List α) : List (α × β) → List (α × β)
  | [] => []
  | (a, b) :: rest =>
      if seen.contains a then dedupFirstAux seen rest
      else (a, b) :: dedupFirstAux (a :: seen) rest

def dedupFirst [BEq α] (l : List (α × β)) : List (α × β) :=
  dedupFirstAux [] l

/-! ## Per-path memos

Three move families produce always-fresh output (new slots / freshened
metas), so the generic progress guard cannot stop their repetition; they are
gated by memos instead. -/

/-- A fact's **skeleton**: every metavariable collapsed to one canonical hole,
so structurally-identical facts over different fresh metas (the attacker
regress `KU(?7), KU(?14), KU(?18), …`) share a key.  Concrete subterms are
kept, so different protocol facts stay distinct. -/
def factSkeleton (F : GFactPattern Sig) : GFactPattern Sig :=
  F.subst (fun _ => .metaVar ⟨0⟩)

structure Memo (Sig : GProtocolSignature) where
  /-- Exact `producer` facts already chased on this path.  Never chase the
  identical fact twice — a pure-waste repeat. -/
  chased : List (GFactPattern Sig) := []
  /-- Formulas already decomposed / opened. -/
  opened : List (NNFFormula Sig) := []
  /-- Instantiate seeded lemmas before any other move (`saturationMove?`); off in
  the last of the `searchPasses`, the search without lemmas. -/
  saturate : Bool := true
  /-- Formulas that instances of lemmas added, and the parts opening them added: their
  universals are instantiated too, and their disjunctions split by `deferSplit`'s rule. -/
  residuals : List (NNFFormula Sig) := []
  /-- Instances already taken on this path. -/
  applied : List (NNFFormula Sig × Bindings Sig × List (TimeMetaId × TimeMetaId)) := []
  /-- `KU t` facts at `#s` already logged on this path. -/
  kuLogged : List (Sig.GTermPattern × TimeMetaId) := []
  /-- `In t` facts at `#s` whose sending step was already added. -/
  inLogged : List (Sig.GTermPattern × TimeMetaId) := []
  /-- Logged `KU t` at `#j` already made reachable facts. -/
  kuFacts : List (Sig.GTermPattern × TimeMetaId) := []
  /-- Constraints that lemma instances added, and the steps on them added: moves on these rank
  after the goal's own. -/
  derived : List (Constraint Sig) := []
  /-- Apply only instances that do not branch, and keep the ranking of the search without
  lemmas (the second of the `searchPasses`). -/
  cautious : Bool := false
  /-- Saturation steps taken on this path; the first `freeSaturation` cost no fuel. -/
  saturationSteps : Nat := 0
  /-- Slots at which `inLog` added a sending step. -/
  inLogSlots : List TimeMetaId := []
  /-- Slots opened from existentials of lemma instances. -/
  derivedSlots : List TimeMetaId := []
  /-- Instances taken whose matched slots were all such slots. -/
  chainCount : Nat := 0
  /-- Instantiate the goal's own guarded universals, as Tamarin's `S_∀` does, and no seeded
  lemma: the last of the `searchPasses`. -/
  guards : Bool := false
  /-- Chases of last-resort schemas taken on this path (`lastResortBound`). -/
  lastResortChases : Nat := 0

/-- The memo a search starts from. -/
def Memo.empty (Sig : GProtocolSignature) : Memo Sig := {}

/-- Max times one fact-**skeleton** (metavariables erased) may be chased on a
single path.  The corpus never chases a skeleton more than twice per path
(e.g. `psk` for the accepted registration and the honest-replay
registration); beyond that is the attacker fresh-meta regress — the
loop-detection backstop that Tamarin's precomputed sources provide
implicitly. -/
def chaseBound : Nat := 2

/-- The bound for protocol state facts under a carrier whose constructors are not
structural (DH, xor).  Their producers are protocol rules, whose lineages end at
registration and `Fr`, so they do not regress; injective agreement over DH needs three
sessions of one role on a path (measured; a fourth only made the search chase more).  Under
constructor-structural carriers (free, or destructor equations only, such as MinimalPSK)
the corpus never needs more than `chaseBound`, and a higher bound only makes the search
chase more. -/
def protoChaseBound : Nat := 3

/-- May `F` still be chased, given the facts chased so far?  `wide` raises the bound for
protocol state facts to `protoChaseBound`. -/
def Memo.mayChase (memo : Memo Sig) (F : GFactPattern Sig) (wide : Bool := false) : Bool :=
  let bound := match F with
    | .ProtoFact _ _ => if wide then protoChaseBound else chaseBound
    | _ => chaseBound
  !memo.chased.contains F
    && (memo.chased.countP (fun G => factSkeleton G == factSkeleton F) < bound)

/-- The formulas a branch `c` of a step at `ctx` added. -/
def newFormulas (ctx c : Ctx Sig) : List (NNFFormula Sig) :=
  (c.take (c.length - ctx.length)).filterMap fun k => match k with
    | .formula ψ => some ψ
    | _ => none

/-- Record the opening of `phi` by `r`; the parts of a lemma's formula stay lemma formulas, and
a slot opened from one is recorded. -/
def Memo.opening (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (phi : NNFFormula Sig) (r : Reduction Sig) (opensSlot : Bool) : Memo Sig :=
  let memo := { memo with opened := phi :: memo.opened }
  if memo.residuals.contains phi then
    let kids := match checkReduction registry [] ctx r with
      | some cs => cs
      | none => []
    { memo with
      residuals := kids.flatMap (newFormulas ctx) ++ memo.residuals
      derivedSlots :=
        if opensSlot then ⟨ctxSlotCeil ctx⟩ :: memo.derivedSlots else memo.derivedSlots }
  else memo

/-- An instance matched at `ρ` is a link of a lemma chain: every matched slot was opened from,
or carries an action added by, an earlier instance. -/
def Memo.chainLink (memo : Memo Sig) (ρ : List (TimeMetaId × TimeMetaId)) : Bool :=
  !ρ.isEmpty && ρ.all fun b =>
    memo.derivedSlots.contains b.2 || memo.derived.any fun c => match c with
      | .formula (.atom true (.action _ s)) => s == b.2
      | _ => false

def Memo.updateBase (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig) :
    Reduction Sig → Memo Sig
  | .producer F => { memo with chased := F :: memo.chased }
  | .decomposeFormula phi => memo.opening registry ctx phi (.decomposeFormula phi) false
  | .openExistsAction phi => memo.opening registry ctx phi (.openExistsAction phi) true
  | .openExistsFormula phi => memo.opening registry ctx phi (.openExistsFormula phi) true
  | .openExistsMsg phi => memo.opening registry ctx phi (.openExistsMsg phi) false
  | .instantiate φ σ ρ =>
      let derived := memo.chainLink ρ
      let added := match checkInstantiateReduction registry ctx φ σ ρ with
        | some [c] => newFormulas ctx c
        | _ => []
      { memo with
        applied := (φ, σ, ρ) :: memo.applied
        residuals := added ++ memo.residuals
        chainCount := if derived then memo.chainCount + 1 else memo.chainCount }
  | .kuLog t s => { memo with kuLogged := (t, s) :: memo.kuLogged }
  | .inLog t s =>
      { memo with
        inLogged := (t, s) :: memo.inLogged
        inLogSlots := ⟨ctxSlotCeil ctx⟩ :: memo.inLogSlots }
  | .kuFact t j => { memo with kuFacts := (t, j) :: memo.kuFacts }
  | _ => memo

/-- Is an observation of `A` one that a lemma instance led to? -/
def Memo.derivedObs (memo : Memo Sig) (A : GActionPattern Sig) : Bool :=
  memo.derived.any fun c => match c with
    | .formula (.atom true (.action A' _)) => A' == A
    | _ => false

/-- Is a reachable `F` one that a lemma instance led to? -/
def Memo.derivedFact (memo : Memo Sig) (F : GFactPattern Sig) : Bool :=
  memo.derived.any fun c => match c with
    | .factInState F' _ => F' == F
    | _ => false

/-- The move works on what a lemma instance led to. -/
def Memo.derivedTarget (memo : Memo Sig) : Reduction Sig → Bool
  | .consumes A _ _ | .actionOrigin A | .actionOriginAt A _ => memo.derivedObs A
  | .producer F | .rewriteFact F _ _ => memo.derivedFact F
  | .kuFact t _ => memo.derivedObs (.KU t)
  | _ => false

/-- Does the schema that resolves `F` (the first whose pattern matches, as in
`GRuleRegistry.resolveSources`) ask to be chased last (`SourceRefinement.lastResort`)? -/
def chasedLast {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) : Bool :=
  match refs.find? (fun r => (matchFactPat r.pattern F []).isSome) with
  | some r => r.lastResort
  | none => false

/-- Record the move `r` taken at `ctx`: the per-path bookkeeping, and, when `r` is a lemma step
or works on what one led to, what it adds counts as lemma-derived too. -/
def Memo.update (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) : Memo Sig :=
  let memo' := memo.updateBase registry ctx r
  let memo' := match r with
    | .instantiate _ _ _ | .kuLog _ _ | .inLog _ _ | .decomposeTermEq _ _
    | .rewriteObserved _ _ _ =>
        { memo' with saturationSteps := memo'.saturationSteps + 1 }
    | .producer F =>
        if chasedLast refs F then { memo' with lastResortChases := memo'.lastResortChases + 1 }
        else memo'
    | _ => memo'
  let lemmaStep := match r with
    | .instantiate _ _ _ | .kuLog _ _ | .inLog _ _ => true
    | .decomposeFormula φ | .openExistsAction φ | .openExistsFormula φ | .openExistsMsg φ =>
        memo.residuals.contains φ
    | _ => false
  if lemmaStep || memo.derivedTarget r then
    let kids := (checkReduction registry refs ctx r).getD []
    { memo' with
      derived := kids.flatMap (fun c => c.take (c.length - ctx.length)) ++ memo'.derived }
  else memo'

/-! ## Move families

Pure enumeration: every proposed tuple is read off the context or the
registry; validity is always `checkReduction`'s to decide. -/

/-- `decomposeFormula` on ∧/∨, `openExistsAction` on `∃#i. A@#i`,
`openExistsFormula` on other time existentials, `openExistsMsg` on message existentials. -/
def formulaMoves (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  (formulaList ctx).filterMap fun phi =>
    if memo.opened.contains phi then none else
    match phi with
    | .and _ _ | .or _ _ => some (.decomposeFormula phi)
    | .exT bound (.atom true (.action A bodySlot)) =>
        if bodySlot = bound then
          -- context-derived gate (the memo's intent, robust to per-step invocation
          -- with a fresh memo, e.g. the interactive `chase`): an existential whose
          -- witness observation is already present is never worth reopening
          if ctx.any fun c => match c with
              | .formula (.atom true (.action A' _)) => A' == A
              | _ => false then none
          else some (.openExistsAction phi)
        else some (.openExistsFormula phi)
    | .exT _ _ => some (.openExistsFormula phi)
    | .exM _ _ _ => some (.openExistsMsg phi)
    | _ => none

/-! ## Reusing lemmas: instantiation before any other move

Tamarin instantiates every guarded universal of the constraint system whose guard matches, in
its simplifier, before it picks the next goal (`S_∀`).  The search does the same with the seeded
lemmas and with the universals their instances leave: at every node, before any other move, it
applies the first new, useful instance (`saturationMove?`), matching the whole guard at once
against the context's observations — also after substituting the context's definitions, and
counting a reachable `KU t` that is not yet logged as an observation (it is logged first,
`kuLog`), and an `In t` premise as the `K t` and `KU t` of the attacker step that sent it (added
first, `inLog`) — and then its equations, in order (`matchEqGuards`).  Under a carrier with AC
or rewrite equations, an observation is also matched modulo the theory, as Tamarin matches
modulo AC on normal forms (`matchActModE`), when it does not match syntactically or its
syntactic match leads nowhere; an instance is taken once, also when another matcher finds it at
bindings equal modulo the theory.  Instances whose matched
slots all come from earlier instances are bounded per path (`reuseChainBound`), so a lemma that
feeds itself cannot stall the search. -/

/-- A guarded universal `∀x̄ ∀#ī. ¬G₁@#i₁ ∨ … ∨ ¬Gₖ@#iₖ ∨ ¬E₁ ∨ … ∨ ¬Eₘ ∨ ψ`: its binders, its
action guards (the negated actions at bound slots), and its equation guards (the negated
message and time equalities `Eⱼ`, in order).  These are Tamarin's guards (`formulaToGuarded` in
`Theory/Constraint/System/Guarded.hs`): the actions and equalities among the conjuncts of a
universal's antecedent, or of the body of the existential whose negation it is. -/
structure Guarded (Sig : GProtocolSignature) where
  xs : List TermMetaId
  is : List TimeMetaId
  guards : List (GActionPattern Sig × TimeMetaId)
  eqs : List (FormulaAtom Sig) := []

/-- The binders `ugM`/`ugT` still unguarded once the equation guards are read, in order, after
the actions: an equation `s = t` one side of which mentions no unguarded binder guards the
binders of its other side; a time equality guards its other slot (`remainingUnguarded`, which
is Tamarin's). -/
def unguardedAfterEqs (ugM : List TermMetaId) (ugT : List TimeMetaId)
    (eqs : List (FormulaAtom Sig)) : List TermMetaId × List TimeMetaId :=
  (remainingUnguarded ugM (eqs.filterMap fun e => match e with
      | .mEq s t => some (s.metas, t.metas)
      | _ => none),
    remainingUnguarded ugT (eqs.filterMap fun e => match e with
      | .tEq i j => some ([i], [j])
      | _ => none))

/-- The negated equality a disjunct is, as an atom. -/
def negEqAtom? : NNFFormula Sig → Option (FormulaAtom Sig)
  | .atom false (.mEq s t) => some (.mEq s t)
  | .atom false (.tEq i j) => some (.tEq i j)
  | _ => none

/-- The equalities of `eqs`, in order, that guard a binder still unguarded (`ugM`/`ugT`) when
they are read, with the binders unguarded after them. -/
def bindingEqs (ugM : List TermMetaId) (ugT : List TimeMetaId) :
    List (FormulaAtom Sig) → List (FormulaAtom Sig) × List TermMetaId × List TimeMetaId
  | [] => ([], ugM, ugT)
  | e :: es =>
      let (ugM', ugT') := unguardedAfterEqs ugM ugT [e]
      if ugM'.length < ugM.length || ugT'.length < ugT.length then
        let (gs, ugM'', ugT'') := bindingEqs ugM' ugT' es
        (e :: gs, ugM'', ugT'')
      else bindingEqs ugM ugT es

/-- The guarded universal a context formula is, if it is one: it has a binder, and every binder
occurs in an action guard or is fixed by an equation guard (Tamarin's guardedness), so a match
of the actions and then of the equations fixes all of them.

Every negated action at a bound slot among the body's disjuncts is a guard.  An equality is one
when it is on the antecedent's side, the left of the body's disjunction (`TraceFormula.toNNF`
turns `A ⇒ C` into `¬A ∨ C`), or elsewhere among the disjuncts when it fixes a binder the
guards before it leave unguarded.  Negation normal form cannot tell `A ⇒ ¬E` from `¬(A ∧ E)`,
which Tamarin guards differently: the first by `A` alone, with `¬E` a consequence, the second by
`A` and `E`, as it guards every negated existential (a negated goal's, or one in a lemma's
consequence) by all the actions and equalities of its body.  An equality that fixes a binder has
only the second reading, since without it the first is unguarded, and it is a guard; any other
is a consequence and stays a disjunct of the instance, which is sound in either reading. -/
def guardedOf (φ : NNFFormula Sig) : Option (Guarded Sig) :=
  let (xs, is, body) := φ.peelAll
  if xs.isEmpty && is.isEmpty then none else
  let guards := body.disjuncts.filterMap fun d => match d with
    | .atom false (.action G i) => if is.contains i then some (G, i) else none
    | _ => none
  let (ante, rest) := match body with
    | .or l r => (l.disjuncts, r.disjuncts)
    | d => ([d], [])
  let ugM := xs.filter fun x => !guards.any fun (G, _) => G.metas.contains x
  let ugT := is.filter fun i => !guards.any fun (_, j) => j == i
  let anteEqs := ante.filterMap negEqAtom?
  let (ugM, ugT) := unguardedAfterEqs ugM ugT anteEqs
  let (restEqs, ugM, ugT) := bindingEqs ugM ugT (rest.filterMap negEqAtom?)
  let eqs := anteEqs ++ restEqs
  if guards.isEmpty && eqs.isEmpty then none
  else if ugM.isEmpty && ugT.isEmpty then some ⟨xs, is, guards, eqs⟩ else none

/-- A seeded lemma: a closed formula guarded by actions. -/
def isSeededLemma (φ : NNFFormula Sig) : Bool :=
  φ.closed && (guardedOf φ).any (!·.guards.isEmpty)

/-- The context holds a seeded lemma. -/
def hasSeededLemma (ctx : Ctx Sig) : Bool :=
  (formulaList ctx).any isSeededLemma

/-- Where an observation a guard can match comes from: the context, or a step still to be
added — logging a reachable `KU t` at `#s` (`kuLog`), or sending a reachable `In t` at `#s`
(`inLog`, which logs `K t` and makes `KU t` available). -/
inductive ObsSrc (Sig : GProtocolSignature) where
  | real
  | ku (t : Sig.GTermPattern) (s : TimeMetaId)
  | sent (t : Sig.GTermPattern) (s : TimeMetaId)
  deriving BEq

/-- What a guard can match: every observed action, also after substituting the context's
definitions; every reachable `KU t` not yet logged; and the `K t`, `KU t` of every reachable
`In t` not yet sent (Tamarin adds the attacker's sending step as soon as an `In` premise
appears).  The flag marks the entries to match modulo the theory: one per observation, the one
with the definitions substituted. -/
def reuseObs (ctx : Ctx Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) :
    List (GActionPattern Sig × TimeMetaId × ObsSrc Sig × Bool) :=
  let obs := observedList ctx
  let real := obs.flatMap fun (A, s) =>
    let A' := resolveAct defs n A
    if A' = A then [(A, s, ObsSrc.real, true)] else [(A, s, .real, false), (A', s, .real, true)]
  let loggedKU := obs.filterMap fun (A, _) => match A with
    | .KU t => some t
    | _ => none
  let loggedK := obs.filterMap fun (A, _) => match A with
    | .K t => some t
    | _ => none
  let virt := (factInStateList ctx).flatMap fun (F, s) => match F with
    | .KU t =>
        if loggedKU.contains t then [] else [(GActionPattern.KU t, s, ObsSrc.ku t s, true)]
    | .In t =>
        if loggedK.contains t then []
        else [(GActionPattern.K t, s, ObsSrc.sent t s, true),
          (GActionPattern.KU t, s, ObsSrc.sent t s, true)]
    | _ => []
  real ++ virt

/-- The first match of the guards `gs`, extending `σ`/`ρ`, that `p` accepts; `virt` collects
the observations still to be added that it uses.  An observation is matched syntactically, and,
when that leads to no match of the whole guard and the observation has a normal form (computed
at first use), by `modE` against its normal form, skipping the matchers that `same` equates with
the syntactic one already tried. -/
def findGuardMatch {α : Type}
    (obs : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig))))
    (modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig))
    (same : Bindings Sig → Bindings Sig → Bool)
    (p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α) :
    List (GActionPattern Sig × TimeMetaId) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      List (ObsSrc Sig) → Option α
  | [], σ, ρ, virt => p σ ρ virt
  | (G, i) :: gs, σ, ρ, virt =>
      obs.findSome? fun (A, s, src, An) =>
        if !G.sameHead A || !(ρ.all fun b => b.1 != i || b.2 == s) then none else
        let next := fun σ' =>
          findGuardMatch obs modE same p gs σ' (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ)
            (match src with | .real => virt | _ => src :: virt)
        let syn := matchActionPat G A σ
        match syn.bind next with
        | some r => some r
        | none => An.bind fun An =>
            ((modE G An.get σ).filter fun σ' => !(syn.any (same · σ'))).findSome? next

/-- Every extension of a match `σ`/`ρ` of the action guards to the equation guards, read in
order, as Tamarin's `impliedFormulas` (`Theory/Constraint/System.hs`) extends it
(`candidateSubsts`): once one side of `s = t` has no unbound binder, the other side is matched
against its value, syntactically, as it stands or with the context's definitions substituted,
and, under a carrier matched modulo the theory (`modE`), modulo AC on normal forms
(`matchModAC`, as the action guards are matched by `matchActModE`), skipping the matchers that
equal a syntactic one modulo the theory.  Once one side of `#i = #j` is fixed, the other is
bound to the same slot.  An equation both sides of which are fixed is left to the checker, which
drops the negated guard only when the context proves the equation (`refutedIn`).  The matchers
are enumerated in order, so the caller backtracks over them; like the action guards' matching
modulo the theory, this one can miss matchers (`matchModAC`), never admit one the checker would
not accept. -/
def matchEqGuards (T : GTheory Sig) (acs : Thunk (List Sig.FunSym)) (modE : Bool)
    (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (xs : List TermMetaId) (is : List TimeMetaId) :
    List (FormulaAtom Sig) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      List (Bindings Sig × List (TimeMetaId × TimeMetaId))
  | [], σ, ρ => [(σ, ρ)]
  | .mEq s t :: es, σ, ρ =>
      let unfixed := fun (p : Sig.GTermPattern) =>
        p.metas.any fun y => xs.contains y && (σ.lookup y).isNone
      if !unfixed s && !unfixed t then matchEqGuards T acs modE defs n xs is es σ ρ
      else if unfixed s && unfixed t then []
      else
        let (pat, fixed) := if unfixed s then (s, t) else (t, s)
        let q := fixed.subst σ.toSubst
        let syn := ((matchTermPat pat q σ).toList
          ++ (matchTermPat pat (resolveN defs n q) σ).toList).eraseDups
        let viaE : List (Bindings Sig) :=
          if !modE then [] else
          let vars := xs.filter fun x => (σ.lookup x).isNone
          let p := normPat T (resolveN defs n (pat.subst σ.toSubst))
          (matchModAC acs.get vars (fun p q => decide (p = q) || openEq T p q) (patSize p) p
            (normPat T (resolveN defs n q)) σ).filter fun σ' =>
              !syn.any (sameBindingsModE T defs n · σ')
        (syn ++ viaE).flatMap fun σ' => matchEqGuards T acs modE defs n xs is es σ' ρ
  | .tEq i j :: es, σ, ρ =>
      let fixed := fun (k : TimeMetaId) => !is.contains k || ρ.any (·.1 == k)
      if fixed i && fixed j then matchEqGuards T acs modE defs n xs is es σ ρ
      else if fixed i then matchEqGuards T acs modE defs n xs is es σ ((j, lookupSlot ρ i) :: ρ)
      else if fixed j then matchEqGuards T acs modE defs n xs is es σ ((i, lookupSlot ρ j) :: ρ)
      else []
  | _ :: es, σ, ρ => matchEqGuards T acs modE defs n xs is es σ ρ

/-- A disjunct the context already makes true (the dual of `refutedIn`, for the search only):
an instance with one says nothing new. -/
def validIn (registry : GRuleRegistry Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (n : Nat) (ctx : Ctx Sig) : NNFFormula Sig → Bool
  | .tt => true
  | .atom true (.tEq i j) => decide (i = j)
  | .atom true (.mEq p q) =>
      decide (p = q) || decide (resolveN defs n p = resolveN defs n q) ||
        (registry.theory.openSubst &&
          openEq registry.theory (resolveN defs n p) (resolveN defs n q))
  | .atom true (.tLt i j) => before ctx i j
  | .atom false (.tLt i j) => decide (i = j) || before ctx j i
  | .atom b a => ctx.any fun c => match c with
      | .formula (.atom b' a') => (b' == b) && atomEquiv registry.theory defs n a a'
      | _ => false
  | _ => false

/-- An instance is useful when the checker accepts it, every guard is refuted (its residual is
the lemma's consequence alone), and it adds something: it closes the branch, or adds a formula
the context neither holds nor already makes true.  With `cautious`, only instances that do not
branch.  An action guard is refuted when its instance is not left in the residual; an equation
guard when the checker refutes its instance (`refutedIn`, as `instantiateE` does). -/
def usefulInstance (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (φ : NNFFormula Sig) (g : Guarded Sig) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId)) : Bool :=
  match checkInstantiateReduction registry ctx φ σ ρ with
  | some [] => true
  | some [c] =>
      match c.head? with
      | some (.formula ψ) =>
          let σs := instSubst g.xs σ
          let ρs := instSlots g.is ρ
          let defs := ctxDefs registry.theory ctx
          let n := defs.length + 1
          let ds := ψ.disjuncts
          !ctx.contains (.formula ψ) && !ds.any (validIn registry defs n ctx)
            && (!memo.cautious || ds.length ≤ 1)
            && (g.guards.all fun (G, i) =>
              !ds.contains (.atom false (.action (G.subst σs) (ρs i))))
            && g.eqs.all fun a =>
              refutedIn registry defs n ctx ((NNFFormula.atom false a).subst σs ρs)
      | _ => false
  | _ => false

/-- How many instances a path may take whose every matched slot comes from an earlier instance
(opened from its existential, or carrying an action it added): bounds chains of lemmas that
feed themselves. -/
def reuseChainBound : Nat := 2

/-- Saturation steps a path takes without spending search fuel. -/
def freeSaturation : Nat := 16

/-- **The saturation move**: once a lemma is seeded, the first new, useful instance of a guarded
universal of the context, or the `kuLog`/`inLog` a match needs first. -/
def saturationMove? (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig) :
    Option (Reduction Sig) :=
  if !memo.saturate then none else
  -- with a lemma seeded, every guarded universal of the context is instantiated, as Tamarin's
  -- `S_∀` treats all of them: the goal's, the lemmas', and the ones instances leave; in the pass
  -- that asks for it (`Memo.guards`), the goal's and the ones their instances leave, and no lemma
  if !memo.guards && !hasSeededLemma ctx then none else
  let clauses := (formulaList ctx).filterMap fun φ =>
    if memo.guards && isSeededLemma φ then none else (guardedOf φ).map (φ, ·)
  -- only observations some guard could match are worth resolving
  let heads := clauses.flatMap fun (_, g) => g.guards.map (·.1)
  let candidate := fun (A : GActionPattern Sig) => heads.any (·.sameHead A)
  -- a universal guarded by equations alone needs no observation
  let anyCandidate := clauses.any (·.2.guards.isEmpty)
    || (observedList ctx).any (fun (A, _) => candidate A)
    || (factInStateList ctx).any fun (F, _) => match F with
      | .KU t => candidate (.KU t)
      | .In t => candidate (.K t) || candidate (.KU t)
      | _ => false
  if !anyCandidate then none else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  -- where the checker compares open terms modulo the theory and terms are not kept in normal
  -- form (a carrier with AC or rewrite equations), a guard is also matched modulo the theory
  let T := registry.theory
  let modE := T.openSubst && !T.constructorStructural
  let acs : Thunk (List Sig.FunSym) := Thunk.mk fun _ => acSymbols T
  let obs := ((reuseObs ctx defs n).filter fun (A, _, _, _) => candidate A).map
    fun (A, s, src, e) => (A, s, src,
      if modE && e then some (Thunk.mk fun _ => normActPat T (resolveAct defs n A)) else none)
  clauses.findSome? fun (φ, g) =>
        let free := ((g.guards.flatMap (fun (G, _) => G.metas)
          ++ g.eqs.flatMap (·.toTrace.termMetas)).filter fun y => !g.xs.contains y).eraseDups
        -- an instance already taken, also at bindings equal modulo the theory
        let taken := fun (σx : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)) =>
          memo.applied.any fun (φ', σ', ρ') =>
            decide (φ' = φ ∧ ρ' = ρ)
              && (decide (σ' = σx) || (modE && sameBindingsModE T defs n σ' σx))
        findGuardMatch obs (fun G An σ => matchActModE T acs.get defs n g.xs G An σ)
          (sameBindingsModE T defs n) (fun σ ρ virt =>
          (matchEqGuards T acs modE defs n g.xs g.is g.eqs σ ρ).findSome? fun (σ, ρ) =>
          match virt with
          | .ku t s :: _ =>
              if memo.kuLogged.contains (t, s) then none
              else if (checkKuLogReduction registry ctx t s).isSome then some (.kuLog t s)
              else none
          | .sent t s :: _ =>
              if memo.inLogged.contains (t, s) then none
              else if (checkInLogReduction registry ctx t s).isSome then some (.inLog t s)
              else none
          | _ =>
              let σx := σ.filter fun b => g.xs.contains b.1
              if taken σx ρ then none
              else if memo.chainLink ρ && reuseChainBound ≤ memo.chainCount then none
              else if usefulInstance registry ctx memo φ g σx ρ then some (.instantiate φ σx ρ)
              else none)
          g.guards (free.map fun y => (y, .metaVar y)) [] []

/-- A branch closes within `k` steps of opening its head formula's existentials and
conjunctions: the lookahead that decides whether a lemma's disjunction is split at once. -/
def closesSoon (registry : GRuleRegistry Sig) : Nat → Ctx Sig → Bool
  | 0, ctx => leafCloses registry ctx
  | k + 1, ctx =>
      leafCloses registry ctx ||
        match ctx.head? with
        | some (.formula φ) =>
            let step : Option (Reduction Sig) := match φ with
              | .and _ _ => some (.decomposeFormula φ)
              | .exT _ _ => some (.openExistsFormula φ)
              | .exM _ _ _ => some (.openExistsMsg φ)
              | _ => none
            match step with
            | some r =>
                match checkReduction registry [] ctx r with
                | some [c] => closesSoon registry k c
                | some [] => true
                | _ => false
            | none => false
        | _ => false

/-- A split of a lemma's disjunction with more than one branch surviving the lookahead waits
until after the protocol moves; the others are split at once, as Tamarin splits them. -/
def deferSplit (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig) :
    Reduction Sig → Bool
  | .decomposeFormula (.or a b) =>
      memo.residuals.contains (.or a b) &&
        match checkReduction registry [] ctx (.decomposeFormula (.or a b)) with
        | some cs => 1 < (cs.filter fun c => !closesSoon registry 3 c).length
        | none => false
  | _ => false

/-- The pattern of an origin move on `KU`. -/
def kuOriginOf : Reduction Sig → Option Sig.GTermPattern
  | .actionOrigin (.KU p) | .actionOriginAt (.KU p) _ | .kuFact p _ => some p
  | _ => none

/-- Tamarin never solves `KU` of a message variable that nothing constrains: with lemmas in
play, such origin moves are dropped, and the other `KU` origins go last. -/
def kuDiscipline (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (moves : List (Reduction Sig)) :
    List (Reduction Sig) × List (Reduction Sig) :=
  if moves.all fun r => (kuOriginOf r).isNone then (moves, []) else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let unconstrained := fun (p : Sig.GTermPattern) => match resolveN defs n p with
    | .metaVar m => !fresh.contains m
    | _ => false
  let kept := moves.filter fun r => match kuOriginOf r with
    | some p => !unconstrained p
    | none => true
  kept.partition fun r => (kuOriginOf r).isNone

/-- `freshUnique n` whenever two distinct steps hold a fresh premise on the
same nonce pattern. -/
def freshUniqueMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let frs := frPremiseList ctx
  ((frs.map (·.1)).eraseDups).filterMap fun n =>
    match (frs.filter fun (n', _) => n' == n).map (·.2) with
    | s :: rest => if rest.any (· ≠ s) then some (.freshUnique n) else none
    | [] => none

/-- `conclusionEq F G s t` for two distinct recorded conclusions of one shape at steps the
context identifies (the same slot, or `#s = #t`), one orientation per unordered pair.  The
single-conclusion gate is the checker's. -/
def conclusionEqMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let concls := ctx.filterMap fun c => match c with
    | .conclusionAt F s => some (F, s)
    | _ => none
  let teqs := ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq s t)) => some (s, t)
    | _ => none
  let slotEq : TimeMetaId → TimeMetaId → Bool := fun s t =>
    s = t || teqs.contains (s, t) || teqs.contains (t, s)
  (concls.zipIdx).flatMap fun ((F, s), i) =>
    (concls.zipIdx).filterMap fun ((G, t), j) =>
      if i < j && slotEq s t && F ≠ G && (sourceFactEquations F G).isSome then
        some (.conclusionEq F G s t)
      else none

/-- `freshUniqueMoves`, with the nonce patterns compared as the checker's `sameNonce` does:
after substituting the context's definitions, under a carrier whose constructors are not
structural. -/
def freshUniqueMovesE (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if registry.theory.constructorStructural then freshUniqueMoves ctx else
  let defs := ctxDefs registry.theory ctx
  let k := defs.length + 1
  let frs := (frPremiseList ctx).map fun (n, s) => (resolveN defs k n, n, s)
  ((frs.map (·.1)).eraseDups).filterMap fun r =>
    match frs.filter (fun x => x.1 == r) with
    | (_, n, s) :: rest => if rest.any (fun x => x.2.2 ≠ s) then some (.freshUnique n) else none
    | [] => none

/-- `stepActionEq A₁ A₂` for distinct observed actions at the same (or
`tEq`-linked) slots with a rule identity present, one orientation per
unordered pair.  The uniqueness gate is the checker's. -/
def stepActionEqMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let obs := observedList ctx
  -- the context's slot equations and rule slots, read once (not once per pair)
  let teqs := ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq s t)) => some (s, t)
    | _ => none
  let ruled := ctx.filterMap fun c => match c with
    | .ruleAt _ s => some s
    | _ => none
  let slotEq : TimeMetaId → TimeMetaId → Bool := fun s t =>
    s = t || teqs.contains (s, t) || teqs.contains (t, s)
  (obs.zipIdx).flatMap fun ((A₁, s), i) =>
    (obs.zipIdx).filterMap fun ((A₂, t), j) =>
      if i < j && slotEq s t && (ruled.contains s || ruled.contains t) && A₁ ≠ A₂ then
        some (.stepActionEq A₁ A₂)
      else none

/-- `decomposeTermEq` on equations between same-headed, same-arity function
applications. -/
def decomposeTermEqMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  (eqTermList ctx).filterMap fun (l, r) =>
    match l, r with
    | .func f as, .func g bs =>
        if f = g && as.length == bs.length then some (.decomposeTermEq l r)
        else none
    | _, _ => none

/-- `rewriteObserved A src dst`, restricted to metaVar→metaVar oriented
toward the LOWER meta id (the antecedent side) — this both matches the
corpus and well-founds rewriting. -/
def rewriteObservedMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let obs := observedList ctx
  let eqs := eqTermList ctx
  obs.flatMap fun (A, _) =>
    eqs.filterMap fun (a, b) =>
      match a, b with
      | .metaVar i, .metaVar j =>
          if i.val = j.val then none
          else
            let (src, dst) : Sig.GTermPattern × Sig.GTermPattern :=
              if j.val < i.val then (a, b) else (b, a)
            if A.replaceP src dst ≠ A then some (.rewriteObserved A src dst)
            else none
      | _, _ => none

/-- `rewriteFact F src dst`, oriented from an open metavariable toward a
structured term (or toward the lower id for two metavariables).  This is the
bridge from a theory-aware origin equation such as `?m = exp(g,x)` to the
canonical fact query `KU(exp(g,x))`, on which source refinements operate. -/
def rewriteFactMoves (ctx : Ctx Sig) (renames : Bool := true) : List (Reduction Sig) :=
  let facts := factInStateList ctx
  let eqs := eqTermList ctx
  facts.flatMap fun (F, _) =>
    eqs.filterMap fun (a, b) =>
      let oriented : Option (Sig.GTermPattern × Sig.GTermPattern) :=
        match a, b with
        | .metaVar i, .metaVar j =>
            if i.val = j.val || !renames then none
            else if j.val < i.val then some (a, b) else some (b, a)
        | .metaVar _, _ => some (a, b)
        | _, .metaVar _ => some (b, a)
        | _, _ => none
      match oriented with
      | some (src, dst) =>
          if F.replaceP src dst ≠ F then some (.rewriteFact F src dst) else none
      | none => none

/-- `chainUnique` for an action observed at two distinct slots: the chain
certificate comes from the existing untrusted lineage search. -/
def chainUniqueMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let obs := observedList ctx
  let collidable := (obs.filterMap fun (A, s) =>
    if obs.any fun (A', t) => A' == A && t ≠ s then some A else none).eraseDups
  collidable.filterMap fun A =>
    let off := max (metaCeil A.metas) (ctxTermCeil ctx)
    (findChainCollision registry A A off 8).map fun (mval, idxs) =>
      .chainUnique A (.metaVar ⟨mval⟩) (buildChain registry A off idxs) off

/-- `consumes A L off` for each observed action and each premise of a
registry rule whose action matches it; premises with hidden parameters are
freshened past `off` and rejected by the checker's ceiling gate. -/
def consumesMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  (observedList ctx).flatMap fun (A, _) =>
    let off := max (metaCeil A.metas) (ctxTermCeil ctx)
    registry.rules.flatMap fun lr =>
      (lr.rule.actions.filterMap fun ap => matchActionPat ap A []).flatMap fun σ =>
        lr.rule.premises.map fun fp =>
          .consumes A (fp.subst (σ.toSubstOffset off)) off

/-- `actionOrigin A` for observed actions whose slot carries no rule identity
yet (the gate doubles as the anti-loop guard).  `actionOrigin A` reaches only the newest
observation of `A`; an older observation of the same pattern at another slot gets
`actionOriginAt A slot`. -/
def actionOriginMoves (ctx : Ctx Sig) (memo : Memo Sig := {}) : List (Reduction Sig) :=
  let obs := observedList ctx
  let newest := dedupFirst obs
  -- a logged `KU t` with no step yet is solved as Tamarin solves it, through the sources of the
  -- reachable `KU t` (`kuFact`), not by enumerating the attacker's rules that log `KU`
  -- (once per logged `KU t`: already done when the context holds a reachable `KU t` after it)
  let reached := fun (t : Sig.GTermPattern) (j : TimeMetaId) => ctx.any fun c => match c with
    | .factInState (.KU t') p => t' == t && ctx.contains (Constraint.ltIdx j p)
    | _ => false
  let origin := fun (A : GActionPattern Sig) (s : TimeMetaId) (r : Reduction Sig) =>
    match A with
    | .KU t =>
        if memo.kuFacts.contains (t, s) || reached t s then none else some (Reduction.kuFact t s)
    | _ => some r
  (newest.filterMap fun (A, s) =>
    if hasRuleAt ctx s then none else origin A s (.actionOrigin A))
  ++ (obs.filterMap fun (A, s) =>
    if hasRuleAt ctx s || newest.contains (A, s) then none
    else origin A s (.actionOriginAt A s))

/-- Is `F` attacker knowledge (`KU`/`KD`)?  These are the derivations that
regress without bound, so they may be chased **only** through a source
refinement (the sound finite abstraction). -/
def isAttackerFact : GFactPattern Sig → Bool
  | .KU _ | .KD _ => true
  | _ => false

/-- Does the resolved source set carry a refinement for `F` **that engages in this
context**?  Pattern-level matching is not enough: a catch-all schema (`.KU (mv 0)`)
matches every attacker fact but may *decline* the concrete context (guard-based
`alternatives` returning `none`), in which case the checker falls back to the raw
producer split — exactly the unbounded regress this gate exists to prevent.  So the
gate consults `alternatives ctx`, mirroring `checkProducerReduction`. -/
def hasRefinement (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (F : GFactPattern Sig) :
    Bool :=
  match (registry.resolveSources refs F).refined with
  | some r => (r.alternatives ctx).isSome
  | none => false

/-- Does the context already pin a rule instance that could produce the fact
occurrence `F` at `slot` — an edge `p < slot` whose step is a rule with a
conclusion matching `F`?  This is Tamarin's *solved premise* (a premise with an
incoming edge), read off the context rather than off a search path.

It is a **display** notion, deliberately not a search gate: `ltIdx` edges are
also introduced by reductions other than the producer split, so a rule that
merely happens to be ordered before `slot` and could conclude a same-shaped
fact reads as a producer here.  Suppressing a move on that basis would deny the
search a step it needs; suppressing a *listing* only hides an entry the user
can still type.  The applicable-steps list uses it; `producerMoves` does not.

The judgement is per **occurrence**, never per fact: a second protocol session
contributes its own facts at its own slots, and solving one session's premise
must not retire the other's — a fact stays chasable while any occurrence of it
is still open. -/
def hasProducerAt (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom true (.tLt p s)) =>
        s = slot && ctx.any fun c' => match c' with
          | .ruleAt R q =>
              q = p && R.rule.conclusions.any fun fp =>
                !fp.clash F && (matchFactPat fp F []).isSome
          | _ => false
    | _ => false

/-- `producer F` frontmost-first over unchased reachable facts.  Attacker
facts are chased only when a refinement abstracts them; a fact-skeleton is
chased at most `chaseBound` times per path (loop backstop); `.Fr` facts are
demoted last (their producer is the attacker's `fr`, which logs nothing).  Facts whose
schema is a last resort are left to `lastResortMoves`. -/
def producerMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig) :=
  let facts := dedupFirst (factInStateList ctx)
  let allowed := facts.filter fun (F, _) =>
    memo.mayChase F (wide := !registry.theory.constructorStructural)
      && (!isAttackerFact F || hasRefinement registry refs ctx F)
      && !chasedLast refs F
  let (frFacts, rest) := allowed.partition fun (F, _) =>
    match F with | .Fr _ => true | _ => false
  -- under a carrier with equations, solve protocol state facts first (Tamarin's ranking): they
  -- pin the sessions and their nonces' sorts, which the equation splits need, before the
  -- search follows network inputs into further sessions
  let rest := if registry.theory.constructorStructural then rest
    else (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => true | _ => false)
      ++ (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => false | _ => true)
  (rest ++ frFacts).map fun (F, _) => .producer F

/-- The most chases of last-resort schemas one path takes. -/
def lastResortBound : Nat := 1

/-- `producer F` for the facts whose schema is a last resort (`SourceRefinement.lastResort`),
frontmost-first, at most `lastResortBound` per path: `acceptedMoves` proposes them only at a
node where no other move is accepted, and the closing suffix never takes them.  So a search
that succeeds without them takes exactly the steps it took before they existed, and one that
fails pays for them only where it would otherwise be stuck.

A `KU` of a constructor application whose arguments are all message variables nothing
constrains is not chased: Tamarin never solves `KU` of such a variable, and splitting the
application would leave only those. -/
def lastResortMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig) :=
  if lastResortBound ≤ memo.lastResortChases then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let unconstrained := fun (p : Sig.GTermPattern) => match resolveN defs n p with
    | .metaVar m => !fresh.contains m
    | _ => false
  let worth := fun (F : GFactPattern Sig) => match F with
    | .KU (.func _ args) => args.any fun a => !unconstrained a
    | _ => true
  ((dedupFirst (factInStateList ctx)).filter fun (F, _) =>
    chasedLast refs F && worth F
      && memo.mayChase F (wide := !registry.theory.constructorStructural)
      && hasRefinement registry refs ctx F).map fun (F, _) => .producer F

/-- Rename every metavariable of `F` except `keep` to a fresh one at `off` and above: the
chain top that `consumerCollide` matches consumed facts against. -/
def generalizeExcept (keep : TermMetaId) (off : Nat) (F : GFactPattern Sig) : GFactPattern Sig :=
  let others := (F.metas.filter (· ≠ keep)).eraseDups
  F.subst fun m =>
    if m = keep then .metaVar m
    else match others.findIdx? (· == m) with
      | some i => .metaVar ⟨off + i⟩
      | none => .metaVar m

/-- `consumerCollide` for two consumed (`premiseAt`) instances of one linear fact, at
distinct slots, whose lineage bottoms at a fresh name they share.  Skipped for
constructor-structural carriers (free, or destructor equations only), where `chainUnique`
reads the nonce off the actions directly. -/
def consumerCollideMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if registry.theory.constructorStructural then [] else
  let prems := ctx.filterMap fun c => match c with
    | .premiseAt F s => if F.isLinear then some (F, s) else none
    | _ => none
  let off := ctxTermCeil ctx
  -- the two consumed facts must already share a metavariable at one argument position:
  -- the collision needs a common nonce, and this keeps the chain search off most nodes
  let args : GFactPattern Sig → List Sig.GTermPattern := fun F => match F with
    | .ProtoFact _ as => as
    | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  let sharesMeta := fun (F G : GFactPattern Sig) =>
    (List.zip (args F) (args G)).any fun (p, q) => match p, q with
      | .metaVar a, .metaVar b => a == b
      | _, _ => false
  let found := prems.filterMap fun (F, s) =>
    if prems.any (fun (G, t) => t ≠ s && G.sameHead F && sharesMeta F G) then
      (factChainToFr registry F off 8).map fun (mval, tail) =>
        let top := generalizeExcept ⟨mval⟩ off F
        ((mval, top), Reduction.consumerCollide (.metaVar ⟨mval⟩)
          (top :: buildChainF registry off top tail) off)
    else none
  (dedupFirst found).map (·.2)

/-- `splitEq a b` for two fresh-sorted metavariables of an equation the open comparison
cannot settle, not yet known equal or distinct: a binary counterpart of Tamarin's split on
the unifiers of an equation between terms over nonces (used when `splitAtoms` has too
many nonces).  Only an equation whose sides are fully resolved to fresh names qualifies,
so a split happens once both sides are known.  Skipped for constructor-structural
carriers (free, or destructor equations only), where equations decompose instead. -/
def splitEqMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if !registry.theory.openSubst || registry.theory.constructorStructural then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let neqs := negEqs ctx
  let decided := fun (a b : TermMetaId) =>
    decide (resolveN defs n (.metaVar a) = resolveN defs n (.metaVar b))
      || knownDistinct defs n neqs a b
  let pairs := (ctxEqPairs registry.theory ctx).flatMap fun (l, r) =>
    let l' := resolveN defs n l
    let r' := resolveN defs n r
    let ms := (l'.metas ++ r'.metas).eraseDups
    if openEq registry.theory l' r' || !(ms.all (fresh.contains ·))
        || l'.freshCeil != 0 || r'.freshCeil != 0 then []
    else ms.flatMap fun a => (ms.filter (fun b => a.val < b.val && !decided a b)).map
      fun b => (a, b)
  pairs.eraseDups.map fun (a, b) => .splitEq a b

/-- The most nonces `splitAtoms` splits an equation on (its cases grow as the Bell numbers;
beyond this the binary `splitEq` takes over). -/
def maxSplitAtoms : Nat := 6

/-- `splitAtoms l r` for each equation of the context whose sides, after substituting the
definitions, are over fresh-sorted metavariables only (at most `maxSplitAtoms`) and still
differ under the open comparison. -/
def splitAtomsMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if !registry.theory.openSubst || registry.theory.constructorStructural then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let eqs := (ctxEqPairs registry.theory ctx).filter fun (l, r) =>
    let l' := resolveN defs n l
    let r' := resolveN defs n r
    let ms := (l'.metas ++ r'.metas).eraseDups
    !(openEq registry.theory l' r' || !(ms.all (fresh.contains ·))
        || decide (maxSplitAtoms < ms.length) || l'.freshCeil != 0 || r'.freshCeil != 0)
  eqs.eraseDups.map fun (l, r) => .splitAtoms l r

/-- The **chase** moves, in priority order.  **The ranking is this
concatenation** — reorder the lines to experiment.  The saturation families
(`freshUnique`/`chainUnique`/`stepActionEq`/`decomposeTermEq`/
`rewriteObserved`) are NOT chase moves: applied blindly they feed each other
(each rewrite spawns new pair-equations spawning new rewrites), so they live
exclusively in the closing-suffix pipeline below, mirroring the hand plans'
discipline.  With lemmas seeded, the ranking is refined: formula moves, then moves on the goal's
own constraints, then the remaining `KU` origins, then moves on what lemma instances added, then
the lemma disjunctions `deferSplit` holds back.  The chases of last-resort schemas are not
among them (`lastResortMoves`). -/
def chaseMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig) :=
  -- with lemmas in play: a lemma's disjunction that genuinely branches waits, and origin
  -- moves on `KU` follow Tamarin's discipline (`deferSplit`, `kuDiscipline`)
  let lemmaMode := memo.saturate && !memo.cautious && (memo.guards || hasSeededLemma ctx)
  let (late, early) :=
    if lemmaMode then (formulaMoves ctx memo).partition (deferSplit registry ctx memo)
    else ([], formulaMoves ctx memo)
  let (origins, kuOrigins) :=
    if lemmaMode then kuDiscipline registry ctx (actionOriginMoves ctx memo)
    else (actionOriginMoves ctx memo, [])
  let main :=
    consumesMoves registry ctx
    ++ origins
    -- under a carrier with equations the leaf closers substitute equations themselves, so a
    -- renaming copy of a fact would only be chased again
    ++ rewriteFactMoves ctx (renames := registry.theory.constructorStructural)
    ++ producerMoves registry refs ctx memo
  -- an `In t` whose sending step `inLog` added is not chased again, nor is that step's `K t`
  let main := main.filter fun r => match r with
    | .producer (.In t) => !memo.inLogged.any (·.1 == t)
    | .actionOriginAt (.K _) s => !memo.inLogSlots.contains s
    | .actionOrigin (.K t) =>
        !(observedList ctx).any fun (A, s) => A == .K t && memo.inLogSlots.contains s
    | _ => true
  -- moves on what a lemma instance led to come after the goal's own
  let (derivedMoves, goalMoves) :=
    if lemmaMode then main.partition memo.derivedTarget else ([], main)
  early ++ goalMoves ++ kuOrigins ++ derivedMoves ++ late

/-- The context has taken no step yet: it holds the goal's own constraints (observations,
formulas, term conditions) and nothing a protocol or attacker step added. -/
def beforeFirstStep (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => match c with
    | .formula _ | .termCondition _ => true
    | _ => false

/-- **The goal's equations, solved first.**  Before the first step, the equations of the
context — its antecedent's `s = t`, and those the negated consequent or a lemma instance adds —
are applied to its observations, as Tamarin's simplifier solves the equations of a constraint
system by unification and substitutes the unifier before it solves any goal: an equation
between same-headed constructor applications is decomposed (`decomposeTermEq`), and an
observation is rewritten along an equation that defines a metavariable (one of `ctxDefs`,
which are acyclic), toward the definition (`rewriteObserved`).  A context without equations,
or past its first step, has none of these moves. -/
def equationMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if !beforeFirstStep ctx then [] else
  let eqs := eqTermList ctx
  if eqs.isEmpty then [] else
  let defs := ctxDefs registry.theory ctx
  let rewrites := (observedList ctx).flatMap fun (A, _) =>
    eqs.filterMap fun (a, b) =>
      let defines := fun (p q : Sig.GTermPattern) => match p with
        | .metaVar m => defs.contains (m, q)
        | _ => false
      let oriented : Option (Sig.GTermPattern × Sig.GTermPattern) :=
        if defines a b then some (a, b) else if defines b a then some (b, a) else none
      match oriented with
      | some (src, dst) =>
          if A.replaceP src dst ≠ A then some (.rewriteObserved A src dst) else none
      | none => none
  decomposeTermEqMoves ctx ++ rewrites

/-! ## Driver -/

/-- Progress guard: at least one successor contributes a constraint not
already in the context.  Sound because every checker branch has the shape
`newStuff ++ ctx`. -/
def progresses (ctx : Ctx Sig) (ctxs : List (Ctx Sig)) : Bool :=
  ctxs.any fun c => (c.take (c.length - ctx.length)).any (· ∉ ctx)

/-- Apply each (single-case) move once, in order, keeping those the checker
accepts with progress.  Returns the final context and the applied moves. -/
def applyPhase (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (moves : List (Reduction Sig)) : Ctx Sig × List (Reduction Sig) :=
  moves.foldl (init := (ctx, [])) fun (cur, acc) r =>
    match checkReduction registry refs cur r with
    | some [next] => if progresses cur [next] then (next, acc ++ [r]) else (cur, acc)
    | _ => (cur, acc)

/-- Iterate a phase, recomputing its candidates each round (bounded by `fuel`).
Used for observation rewriting: a chain `Running(?10,?8) → Running(?0,?8) →
Running(?0,?1)` needs the once-rewritten observation as the next round's
candidate.  Termination is structural (`fuel`); the rewrites themselves are
oriented toward strictly lower metavariable ids, so a small fuel suffices. -/
def applyPhaseIter (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    (gen : Ctx Sig → List (Reduction Sig)) :
    Nat → Ctx Sig → Ctx Sig × List (Reduction Sig)
  | 0, ctx => (ctx, [])
  | fuel + 1, ctx =>
      match applyPhase registry refs ctx (gen ctx) with
      | (c, []) => (c, [])
      | (c, ms) =>
          let (c', ms') := applyPhaseIter registry refs gen fuel c
          (c', ms ++ ms')

/-! The closing-suffix pipeline: a reveal-escape chase followed by three
saturation phases.

Phase 0 (**reveal escape**) applies every *single-branch* producer move —
notably `psk → registerPsk`, which surfaces the second protocol registration
whose fresh premise `freshUnique` needs to collide with the antecedent's.
`applyPhase` keeps only single-successor moves, so branching producers
(`Out`, `KU`/`KD`) are skipped and this stays a linear, terminating pass over
finite protocol-fact producers.

Phases 1–3 then saturate the bookkeeping families — collisions first (adding
the `eqIdx` links), then step-action / term-equation decomposition (adding the
`eqTerm`s), then observation rewriting (toward antecedent metas).  Each phase's
candidates are computed once from its entry context, so rewritten copies can
never breed further saturation.  Commits only if the leaf closer fires at the end.
The syntactic closer is monotone in the context; the open-equality disjunct reads
definitions oldest first, so added constraints only add definitions, and the final check
suffices in practice (a miss only costs this shortcut, never soundness). -/

/-- Assemble a pruned linear chain from the applied suffix moves: walk them again,
stopping at the first context the leaf closer discharges.  If the syntactic closer
discharges it, branch pruning drops it and that reduce node carries **no** sub-plan (the
checker infers the closure); otherwise it carries one explicit `.close` leaf.
Kernel-reducible (structural). -/
def buildSuffixChain (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Ctx Sig → List (Reduction Sig) → Option (Plan Sig)
  | _, [] => none
  | ctx, r :: rest =>
    match checkReduction registry refs ctx r with
    | some [next] =>
        -- a branch the pruning closer discharges is dropped by `checkReductionPruned`;
        -- one only the full leaf closer discharges keeps an explicit leaf
        if checkCloserF registry.theory.freshSafe next .contra
            registry.theory.constructorStructural then some (.reduce r [])
        -- (the syntactic disjunct of `leafCloses` is false here, so this is the theory-aware
        -- rest; `leafCloses` is pinned to the checker's closer by the tripwire above)
        else if leafCloses registry next then
          some (.reduce r [.close .contra])
        else (buildSuffixChain registry refs next rest).map (fun p => .reduce r [p])
    | _ => none

def tryCloseSuffix (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) :
    Option (Plan Sig) :=
  let (ctx0, ms0) := applyPhase registry refs ctx (producerMoves registry refs ctx {})
  let (ctx1a, ms1a) := applyPhase registry refs ctx0
    (freshUniqueMovesE registry ctx0 ++ chainUniqueMoves registry ctx0
      ++ consumerCollideMoves registry ctx0)
  -- steps the collisions identified are merged: their recorded conclusions are one fact
  let (ctx1, ms1b) := applyPhase registry refs ctx1a (conclusionEqMoves ctx1a)
  let ms1 := ms1a ++ ms1b
  let (ctx2, ms2) := applyPhaseIter registry refs
    (fun c => stepActionEqMoves c ++ decomposeTermEqMoves c) 4 ctx1
  -- under a carrier with equations the leaf closers compare actions after substituting the
  -- definitions, so renaming observations along equations adds nothing
  let (ctx3, ms3) := if registry.theory.constructorStructural
    then applyPhaseIter registry refs rewriteObservedMoves 4 ctx2 else (ctx2, [])
  if leafCloses registry ctx3 then
    let ms := ms0 ++ ms1 ++ ms2 ++ ms3
    if ms.isEmpty then some (.close .contra)
    else buildSuffixChain registry refs ctx ms
  else none

/-! ## Search outcome

The search returns an actionable error rather than a bare failure: a stuck
node whose only remaining chase target is an **unabstracted attacker fact**
(a `KU`/`KD` with no source refinement) reports `missingSource F`, telling the
user exactly which pattern needs a refinement added to make progress. -/

inductive SearchError (Sig : GProtocolSignature) where
  /-- No refinement abstracts this attacker fact; add a source for it. -/
  | missingSource (F : GFactPattern Sig)
  /-- Search ran out of depth / applicable moves (no missing-source witness). -/
  | exhausted
  deriving Inhabited

/-- The report of a failed search; `raise` says how to run it again with more fuel. -/
def SearchError.message (fuel : Nat) (raise : String) : SearchError Sig → String
  | .missingSource F =>
      s!"no source refinement engages for the attacker fact {F} — add one (or extend the \
context so its guard fires) and pass it via `using`"
  | .exhausted =>
      s!"search exhausted at the fuel bound {fuel} — no accepted move at some node, or the \
bound ran out; raise it ({raise}) or continue by hand"

/-- Prefer the actionable `missingSource` over `exhausted` when combining
sibling failures. -/
def SearchError.pick : SearchError Sig → SearchError Sig → SearchError Sig
  | .missingSource F, _ => .missingSource F
  | _, e => e

/-- Diagnose a stuck node: an attacker fact in the context with no refinement
is the actionable blocker; otherwise the branch is genuinely exhausted. -/
def stuckReason (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : SearchError Sig :=
  match (factInStateList ctx).find? fun (F, _) =>
      isAttackerFact F && !hasRefinement registry refs ctx F with
  | some (F, _) => .missingSource F
  | none => .exhausted

/-- Accepted chase moves at `ctx`: those `checkReduction` admits with
progress, paired with their successor contexts, in ranking order.  Before the first step, a
move that applies the goal's equations (`equationMoves`) is returned first and alone; then a
saturation move (`saturationMove?`).  The chases of last-resort schemas come only when nothing
else is accepted. -/
def acceptedMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig × List (Ctx Sig)) :=
  -- the goal's equations first, and alone: Tamarin solves them before any goal
  let solved := (equationMoves registry ctx).findSome? fun r =>
    match checkReductionPruned registry refs ctx r with
    | some [] => some [(r, [])]
    | some ctxs => if progresses ctx ctxs then some [(r, ctxs)] else none
    | none => none
  match solved with
  | some m => m
  | none =>
  -- a matching lemma first, and alone: instantiation does not branch (Tamarin's simplifier)
  let saturated := (saturationMove? registry ctx memo).bind fun r =>
    (checkReductionPruned registry refs ctx r).map fun ctxs => [(r, ctxs)]
  match saturated with
  | some m => m
  | none =>
  let accept := fun r =>
    match checkReductionPruned registry refs ctx r with
    | some [] => some (r, [])   -- every branch closes syntactically: an immediate win
    | some ctxs => if progresses ctx ctxs then some (r, ctxs) else none
    | none => none
  let all := (chaseMoves registry refs ctx memo).filterMap accept
  let wins := all.filter (·.2.isEmpty)
  if !wins.isEmpty then wins ++ all.filter (fun m => !m.2.isEmpty)
  else
    -- an equation fully resolved to nonces is split before chasing further facts: on all
    -- the ways to identify its nonces at once, or pairwise when it has too many
    let splits := match (splitAtomsMoves registry ctx).filterMap accept with
      | [] => (splitEqMoves registry ctx).filterMap accept
      | s => s
    match splits ++ all with
    | [] => (lastResortMoves registry refs ctx memo).filterMap accept
    | ms => ms

/-- Fold sibling branch results (AND): all must succeed; the first failure
propagates, preferring `missingSource`. -/
def combineBranches :
    List (Except (SearchError Sig) (Plan Sig)) → Except (SearchError Sig) (List (Plan Sig))
  | [] => .ok []
  | r :: rs =>
      match r, combineBranches rs with
      | .ok p, .ok ps => .ok (p :: ps)
      | .error e, .ok _ => .error e
      | .ok _, .error e => .error e
      | .error e, .error e' => .error (e.pick e')

/-- Backtracking driver: try every applicable chase move in ranking order,
preferring an actionable `missingSource` when all fail. -/
partial def goDFS (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Nat → Ctx Sig → Memo Sig → Except (SearchError Sig) (Plan Sig)
  | 0, ctx, _ => .error (stuckReason registry refs ctx)
  | depth + 1, ctx, memo =>
    if leafCloses registry ctx then .ok (.close .contra)
    else match tryCloseSuffix registry refs ctx with
      | some suffix => .ok suffix
      | none =>
        let rec tryMoves :
            List (Reduction Sig × List (Ctx Sig)) → Except (SearchError Sig) (Plan Sig)
          | [] => .error (stuckReason registry refs ctx)
          | (r, ctxs) :: rest =>
              match combineBranches (ctxs.map fun c =>
                  goDFS registry refs depth c (Memo.update registry refs ctx memo r)) with
              | .ok subs => .ok (.reduce r subs)
              | .error e =>
                  match tryMoves rest with
                  | .ok p => .ok p
                  | .error e' => .error (e.pick e')
        tryMoves (acceptedMoves registry refs ctx memo)

/-! ## Kernel-reducible greedy — the `check?` engine -/

/-- A saturation step (a lemma instance, the `kuLog`/`inLog` a match needs first, or a step
applying the goal's equations, `equationMoves`) that costs no search fuel: one of the first
`freeSaturation` on the path.  Instantiating a lemma and solving an equation are
simplification, as in Tamarin's simplifier, not proof steps.  (A search takes `decomposeTermEq`
and `rewriteObserved` only from `equationMoves`; the closing suffix builds its own.) -/
def Memo.freeStep (memo : Memo Sig) : Reduction Sig → Bool
  | .instantiate _ _ _ | .kuLog _ _ | .inLog _ _ | .decomposeTermEq _ _
  | .rewriteObserved _ _ _ => memo.saturationSteps < freeSaturation
  | _ => false

/-- The greedy loop of `goGreedyKernel`.  `fuel` bounds the proof steps on a path, and the first
`freeSaturation` saturation steps cost none (`Memo.freeStep`), as in `goGreedyMin`; `budget`
bounds every step, so the recursion is structural on it and the whole search kernel-reduces.
Started at `fuel + freeSaturation` it never binds before `fuel` does. -/
def goGreedyKernelB (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Nat → Nat → Ctx Sig → Memo Sig → Except (SearchError Sig) (Plan Sig)
  | budget, fuel, ctx, memo =>
    if leafCloses registry ctx then .ok (.close .contra)
    else match tryCloseSuffix registry refs ctx with
      | some suffix => .ok suffix
      | none =>
        match budget, fuel with
        | 0, _ | _, 0 => .error (stuckReason registry refs ctx)
        | budget + 1, fuel + 1 =>
          match acceptedMoves registry refs ctx memo with
          | [] => .error (stuckReason registry refs ctx)
          | (r, ctxs) :: _ =>
              let memo' := Memo.update registry refs ctx memo r
              let fuel' := if memo.freeStep r then fuel + 1 else fuel
              (combineBranches (ctxs.map fun c =>
                goGreedyKernelB registry refs budget fuel' c memo')).map (.reduce r)
  termination_by structural b _ _ _ => b

/-- `goGreedy` as a **total, structurally recursive** definition, so the whole search
kernel-reduces: `check?` evaluates it via `Kernel.whnf` on the reflected goal context and hands
the emitted plan straight to the verified checker.  The chain search is fueled, so the full
closing suffix — `chainUnique` collisions included — is covered.  (Recursion through `List.map`
on the structurally smaller budget: the same shape as the kernel-reducing fuel checkers.) -/
def goGreedyKernel (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) (memo : Memo Sig) :
    Except (SearchError Sig) (Plan Sig) :=
  goGreedyKernelB registry refs (fuel + freeSaturation) fuel ctx memo

/-! ## The search's passes

With a lemma seeded, the search runs in up to four passes: with every useful instance of the
lemmas and of the goal's own guarded universals; with only the instances that do not branch,
and the ranking of the search without lemmas; with no instance at all; and with the instances of
the goal's own universals but no lemma's (`Memo.guards`).  A misleading lemma thus cannot cost a
plan the search finds without it.  With no lemma seeded, the search runs the first and the last
of these, which are then the search without instances and the one with the goal's: the negated
consequent of a property whose existentials bind several messages, or one that rules out a `KU`
action, closes only through such an instance (the second after the `kuLog` its guard needs), as
it does in Tamarin, whose `S_∀` instantiates every guarded universal.  A later pass runs only
when the earlier ones fail, so every plan an earlier pass finds is unchanged.

`synthPlanE` (behind `certify`) runs the passes with `goGreedyMin`; `goGreedyKernelPasses`
(behind `check?`, `check!` and `refute!`) with `goGreedyKernel`. -/

/-- The memos of the search's passes, in order: the one list every driver runs. -/
def searchPasses (ctx : Ctx Sig) : List (Memo Sig) :=
  if hasSeededLemma ctx then
    [{}, { cautious := true }, { saturate := false }, { guards := true }]
  else [{}, { guards := true }]

/-- The memo of pass `i` (from `0`) of `searchPasses`. -/
def passMemo (ctx : Ctx Sig) (i : Nat) : Memo Sig := (searchPasses ctx).getD i {}

/-- Run `search` on the passes in order: the first plan found, with the index of its pass, or
the failure to report, the first pass's, or a missing source a later pass found. -/
def firstPass (search : Memo Sig → Except (SearchError Sig) (Plan Sig)) :
    List (Memo Sig) → Except (SearchError Sig) (Nat × Plan Sig)
  | [] => .error .exhausted
  | memo :: rest =>
      match search memo with
      | .ok plan => .ok (0, plan)
      | .error e =>
          match firstPass search rest with
          | .ok (i, plan) => .ok (i + 1, plan)
          | .error e' => .error (e.pick e')

/-- `goGreedyKernel` on the search's passes (`searchPasses`), run compiled: by `check!`'s
`synthPlan`, and by `check?`'s precheck, which hands the kernel only the pass that succeeds. -/
def goGreedyKernelPasses (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) :
    Except (SearchError Sig) (Nat × Plan Sig) :=
  firstPass (goGreedyKernel registry refs fuel ctx) (searchPasses ctx)

/-- The message a failed `check?` or `check!` search reports. -/
def searchErrorMessage (fuel : Nat) (e : SearchError Sig) : String :=
  e.message fuel s!"`check? {fuel * 2}` / `check! {fuel * 2}`"

/-- `check?`'s compiled precheck: the pass whose `goGreedyKernel` search finds a plan (an index
into `searchPasses`), or the failure to report.  The kernel then runs that pass alone. -/
def synthPass (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) : Except String Nat :=
  match goGreedyKernelPasses registry refs fuel ctx with
  | .ok (i, _) => .ok i
  | .error e => .error (searchErrorMessage fuel e)

/-- Render a `goGreedyKernelPasses` outcome (`""` = success), through the **compiler**: a clean
fast error report for `check!` and `refute!`. -/
def synthOutcome (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) : String :=
  match synthPass registry refs fuel ctx with
  | .ok _ => ""
  | .error msg => msg

/-- The synthesized plan as a **closed term** (a failed search degrades to a plan the
checker rejects, so `check!`'s acceptance proof fails cleanly rather than silently).
`check!` never evaluates this in the kernel: it appears symbolically in the proof term
and `native_decide` discharges its `checkPlan` acceptance with compiled code. -/
def synthPlan (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) : Plan Sig :=
  match goGreedyKernelPasses registry refs fuel ctx with
  | .ok (_, p) => p
  | .error _ => .close .contra

/-- Synthesize a refutation plan for a seeded context: greedy pass first,
then iterative-deepening backtracking as fallback.  On failure returns the
most actionable reason (a missing source, if any). -/
def synthesize (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (seed : Ctx Sig)
    (maxDepth : Nat := 26) : Except (SearchError Sig) (Plan Sig) :=
  match goGreedyKernel registry refs maxDepth seed {} with
  | .ok plan => .ok plan
  | .error greedyErr =>
      match (List.range (maxDepth + 1)).findSome? fun d =>
          if d < 3 then none
          else match goDFS registry refs d seed {} with
            | .ok plan => some (.ok plan)
            | .error (.missingSource F) => some (.error (.missingSource F))
            | .error .exhausted => none with
      | some result => result
      | none => .error greedyErr

/-! ## Debug aids (test-file only) -/

mutual
/-- Node count of a plan. -/
def planSize : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => 1 + planSizeList cases
def planSizeList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => planSize p + planSizeList ps
end

mutual
/-- Depth of a plan. -/
def planDepth : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => 1 + planDepthList cases
def planDepthList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => max (planDepth p) (planDepthList ps)
end

/-- One-word tag per reduction, for compact plan rendering. -/
def reductionTag : Reduction Sig → String
  | .producer _ => "producer"
  | .consumes _ _ _ => "consumes"
  | .actionOrigin _ => "actionOrigin"
  | .freshUnique _ => "freshUnique"
  | .openExistsAction _ => "openExistsAction"
  | .decomposeFormula _ => "decomposeFormula"
  | .stepActionEq _ _ => "stepActionEq"
  | .rewriteObserved _ _ _ => "rewriteObserved"
  | .rewriteFact _ _ _ => "rewriteFact"
  | .decomposeTermEq _ _ => "decomposeTermEq"
  | .openExistsFormula _ => "openExistsFormula"
  | .chainUnique _ _ _ _ => "chainUnique"
  | .actionOriginAt _ _ => "actionOriginAt"
  | .splitEq _ _ => "splitEq"
  | .consumerCollide _ _ _ => "consumerCollide"
  | .splitAtoms _ _ => "splitAtoms"
  | .conclusionEq _ _ _ _ => "conclusionEq"
  | .instantiate _ _ _ => "instantiate"
  | .openExistsMsg _ => "openExistsMsg"
  | .kuLog _ _ => "kuLog"
  | .kuFact _ _ => "kuFact"
  | .inLog _ _ => "inLog"

mutual
/-- Compact structural rendering: reduction tags with nested branch lists. -/
def planRender : Plan Sig → String
  | .close _ => "•"
  | .reduce r [sub] => s!"{reductionTag r} → {planRender sub}"
  | .reduce r cases => s!"{reductionTag r} [{planRenderList cases}]"
def planRenderList : List (Plan Sig) → String
  | [] => ""
  | [p] => planRender p
  | p :: ps => s!"{planRender p} | {planRenderList ps}"
end

mutual
/-- The tags of a plan's steps, in pre-order. -/
def planTags : Plan Sig → List String
  | .close _ => []
  | .reduce r cases => reductionTag r :: planTagsList cases
def planTagsList : List (Plan Sig) → List String
  | [] => []
  | p :: ps => planTags p ++ planTagsList ps
end



/-! ## Emitting a minimal plan

The greedy driver commits to the first applicable move at every node, and the
closing suffix applies every saturation move that sticks.  Both overshoot: on
nonce secrecy the plan comes out at 217 nodes where 61 suffice, and the kernel's
cost grows steeply with plan length.  Rather than shrink the result afterwards,
the two places that *create* the slack decide it as they build:

* a step whose continuation already checks without it is not emitted at all —
  at any position in a chain, tail first, so dropping one exposes the next
  (`minimizeChain`);
* the greedy driver applies that to every node as it returns, and because
  children are finished first a single bottom-up pass reaches the fixpoint
  (`goGreedyMin`).

Measured on this corpus: nonce secrecy 217 nodes → 61, injective agreement
51 → 24 (the hand-written plan has 27 nodes), which is exactly what a separate
post-hoc minimizer finds — but produced directly, in one pass.

Both tests are the *verified* checker run on the candidate, so this is choice,
not trust: whatever is emitted is checked again.  These live apart from
`goGreedyKernel`, which `check?` reduces **in the kernel** and must stay as lean
as possible. -/

/-- Drop every step a linear chain does not need — at any position, not just at
the head: the tail is minimized first, then this step is tested against the
minimized tail.  The tail is not minimized again once the step is dropped: a tail
step needed with the step's constraints present is still needed without them (the
checker only accepts more with more constraints), so that pass would find nothing,
and repeating it after each drop made the cost grow with every dropped step.
(`goGreedyMin` applies `dropStep` at every node; a suffix chain is assembled by
`buildSuffixChain` and needs this.) -/
partial def minimizeChain (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : Plan Sig → Plan Sig
  | .reduce r [sub] =>
      match checkReductionPruned registry refs ctx r with
      | some [next] =>
          let sub' := minimizeChain registry refs next sub
          if checkPlan registry refs ctx sub' then sub' else .reduce r [sub']
      | _ => .reduce r [sub]
  | p => p

/-- `tryCloseSuffix`, emitting only the moves the closure needs. -/
def tryCloseSuffixMin (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : Option (Plan Sig) :=
  let (ctx0, ms0) := applyPhase registry refs ctx (producerMoves registry refs ctx {})
  let (ctx1a, ms1a) := applyPhase registry refs ctx0
    (freshUniqueMovesE registry ctx0 ++ chainUniqueMoves registry ctx0
      ++ consumerCollideMoves registry ctx0)
  -- steps the collisions identified are merged: their recorded conclusions are one fact
  let (ctx1, ms1b) := applyPhase registry refs ctx1a (conclusionEqMoves ctx1a)
  let ms1 := ms1a ++ ms1b
  let (ctx2, ms2) := applyPhaseIter registry refs
    (fun c => stepActionEqMoves c ++ decomposeTermEqMoves c) 4 ctx1
  -- under a carrier with equations the leaf closers compare actions after substituting the
  -- definitions, so renaming observations along equations adds nothing
  let (ctx3, ms3) := if registry.theory.constructorStructural
    then applyPhaseIter registry refs rewriteObservedMoves 4 ctx2 else (ctx2, [])
  if leafCloses registry ctx3 then
    let ms := ms0 ++ ms1 ++ ms2 ++ ms3
    if ms.isEmpty then some (.close .contra)
    else (buildSuffixChain registry refs ctx ms).map (minimizeChain registry refs ctx)
  else none

/-- Drop a single-branch step whose continuation checks without it.  One test per node:
the continuation is already minimal where it stands, so re-minimizing it here (as
`minimizeChain` does for a closing suffix) would re-check the same subtree once per
ancestor, which on a deep plan costs more than the search. -/
def dropStep (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : Plan Sig → Plan Sig
  | .reduce r [sub] => if checkPlan registry refs ctx sub then sub else .reduce r [sub]
  | p => p

/-- The greedy search, emitting a minimal plan: same choices as
`goGreedyKernel`, but steps its own continuation does not need are dropped as
the node returns. -/
partial def goGreedyMin (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Nat → Ctx Sig → Memo Sig → Except (SearchError Sig) (Plan Sig)
  | fuel, ctx, memo =>
    if leafCloses registry ctx then .ok (.close .contra)
    else match tryCloseSuffixMin registry refs ctx with
      | some suffix => .ok suffix
      | none =>
        match fuel with
        | 0 => .error (stuckReason registry refs ctx)
        | fuel + 1 =>
          match acceptedMoves registry refs ctx memo with
          | [] => .error (stuckReason registry refs ctx)
          | (r, ctxs) :: _ =>
            let memo' := Memo.update registry refs ctx memo r
            -- instantiating a lemma is simplification, not a proof step: the first
            -- `freeSaturation` on a path cost no fuel
            let fuel' := if memo.freeStep r then fuel + 1 else fuel
            match combineBranches (ctxs.map fun c =>
                goGreedyMin registry refs fuel' c memo') with
            | .error e => .error e
            | .ok subs => .ok (dropStep registry refs ctx (.reduce r subs))

/-- The plan `certify` transports out of the kernel's world, found by the search's passes
(`searchPasses`), with the pass that found it.  Seeded lemmas are instantiated as soon as their
guards match, as Tamarin does.  The greedy search never backtracks, so if that search fails, it
runs again with only the instances that do not branch, and then without lemmas' instances: a
misleading lemma cannot cost a plan the search finds without it.  It can cost plan size: every
useful instance is taken, and one that the proof turns out not to need stays in the plan when
later steps open what it added (MinimalPSK's agreement plans grow by a fifth to a quarter with
unneeded lemmas seeded).

When every pass fails, the failure reported is theirs, the most actionable first
(`firstPass`, `SearchError.pick`): no further search runs to explain it. -/
def synthPlanE (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) :
    Except (SearchError Sig) (Nat × Plan Sig) :=
  firstPass (goGreedyMin registry refs fuel ctx) (searchPasses ctx)

/-- `synthPlanE`'s plan, minimal and encoded, with its pass. -/
def synthPlanDataPass (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) :
    Option (Nat × Checker.PlanD) :=
  match synthPlanE registry refs fuel ctx with
  | .ok (i, plan) => (Checker.encodePlan registry plan).map (i, ·)
  | .error _ => none

/-- `synthPlanDataPass` without the pass. -/
def synthPlanData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) :
    Option Checker.PlanD :=
  (synthPlanDataPass registry refs fuel ctx).map (·.2)

/-- The plan `synthPlanE` finds, if any. -/
def synthPlan? (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) :
    Option (Plan Sig) :=
  (synthPlanE registry refs fuel ctx).toOption.map (·.2)

/-- `synthPlanE`, encoded for transport out of the elaborator with its pass, or the report of its
failure; `raise` says how to run it again with more fuel. -/
def synthPlanReport (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) (raise : String) :
    Except String (Nat × Checker.PlanD) :=
  match synthPlanE registry refs fuel ctx with
  | .ok (i, plan) =>
      match Checker.encodePlan registry plan with
      | some d => .ok (i, d)
      | none => .error "the synthesized plan could not be encoded"
  | .error e => .error (e.message fuel raise)

end TamaleanCore.Refutation.Search
