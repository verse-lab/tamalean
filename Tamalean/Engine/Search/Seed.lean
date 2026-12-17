module

public import Tamalean.Engine.Proof.Checker.LemmaReuse

/-!
# The seed of a lemma

`certify` refutes a lemma `φ` from a seeded context: the observations of `φ`'s antecedent, its
other conjuncts, and the negation of its consequent.  The tactic builds that context from the goal
by reflection (`reflectSeed`, in `RefutationTactic.lean`): it unfolds the interpreter in the goal
with `simp`, introduces the lemma's universal prefix and its antecedent, and reads the propositions
it gets back into formulas.  `seedOf φ` computes the same context from the formula `φ` alone, so
that the statements about `certify` can start from the lemma and not from an arbitrary context
(`Tamalean/Metatheory/Search/SeedSound.lean` proves that a trace realizes `seedOf φ` exactly when it
violates `φ`).

`seedOf` follows the reflection step by step:

* **The goal as `simp` leaves it** (`simpGoal`).  `simp` turns an equation whose two sides are one
  expression into `True`, and drops `True` from a conjunction and from the left of an implication.
* **The prefix** (`peelPrefix`): the leading universals over messages (`allM .msg`) and time points
  (`allT`), up to the first implication, or a negation, whose left side is the antecedent.
* **The antecedent** is split into its conjuncts.  Its observations (`action`) are seeded first,
  each at the slot of its time point.  Its time equalities between two time points of the prefix
  are solved by substitution, as Tamarin solves an equation between temporal variables
  (`solveTimeEqs`): of the two time points, the one an earlier observation has is kept.
* **The slots**: one for each distinct time point of the observations, in order; then, when another
  conjunct mentions a time point at all, one for each other time point of the prefix that is left
  after the substitution, in the order of the prefix.  (Each valuation lookup in the unfolded goal
  is a chain of `if`s through every time point of the prefix, so the reflection finds all of them
  in such a conjunct.)
* **The variables**: the prefix's message variables are the metas `⟨0⟩, ⟨1⟩, …`, in order, and
  its time points the slots; a quantifier inside a formula gets the next meta or slot, numbered
  by its depth (`reflectFormula`).  A ground term becomes the pattern of its names and applications
  (`GTerm.toPattern`).
* **The seed**: the observations, then the other conjuncts, each in negation normal form with its
  time equalities oriented (`canonTEqAll`), then the negated consequent in negation normal form.

A formula of another shape (no antecedent after the prefix) gets the seed of its negation as one
formula.  The reflection fails on such a goal, so `certify` never uses that seed.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Seed

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Term patterns, as the reflection reads them back -/

mutual

/-- **A pattern with its variables renamed**: a variable bound in `σ` becomes its pattern there
(the newest binding first), and a variable not bound stays. -/
def renamePat (σ : List (TermMetaId × Sig.GTermPattern)) : Sig.GTermPattern → Sig.GTermPattern
  | .metaVar m => (σ.lookup m).getD (.metaVar m)
  | .fresh n => .fresh n
  | .const c => .const c
  | .func f ps => .func f (renamePats σ ps)

/-- `renamePat` on each pattern of a list. -/
def renamePats (σ : List (TermMetaId × Sig.GTermPattern)) :
    List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | p :: ps => renamePat σ p :: renamePats σ ps

end

/-- `renamePat` on the terms of an action. -/
def renameAction (σ : List (TermMetaId × Sig.GTermPattern)) :
    GActionPattern Sig.toGActionSignature → GActionPattern Sig.toGActionSignature
  | .Fresh t => .Fresh (renamePat σ t)
  | .K t => .K (renamePat σ t)
  | .KU t => .KU (renamePat σ t)
  | .ProtoAction a ps => .ProtoAction a (renamePats σ ps)

/-! ## The goal as `simp` leaves it -/

/-- A conjunction as `simp` leaves it: `True ∧ p` and `p ∧ True` are `p`. -/
def andGoal : TraceFormula Sig → TraceFormula Sig → TraceFormula Sig
  | .tt, b => b
  | a, .tt => a
  | a, b => .and a b

/-- An implication as `simp` leaves it: `True → p` is `p`. -/
def impGoal : TraceFormula Sig → TraceFormula Sig → TraceFormula Sig
  | .tt, b => b
  | a, b => .imp a b

/-- **The formula as `simp` leaves the goal it states** when the tactic unfolds the interpreter
(`unfoldInterpreter`).  `simp` turns an equation into `True` where its two sides are one
expression: a message equation whose two sides read back as one pattern, and a time equation
whose two sides are one time point.  `simp` also drops `True` from a conjunction and from the left
of an implication (`true_and`, `and_true`, `true_implies`). -/
def simpGoal : TraceFormula Sig → TraceFormula Sig
  | .mEq a b => if renamePat [] a = renamePat [] b then .tt else .mEq a b
  | .tEq i j => if i = j then .tt else .tEq i j
  | .neg a => .neg (simpGoal a)
  | .and a b => andGoal (simpGoal a) (simpGoal b)
  | .or a b => .or (simpGoal a) (simpGoal b)
  | .imp a b => impGoal (simpGoal a) (simpGoal b)
  | .allM s x b => .allM s x (simpGoal b)
  | .exM s x b => .exM s x (simpGoal b)
  | .allT i b => .allT i (simpGoal b)
  | .exT i b => .exT i (simpGoal b)
  | φ => φ

/-! ## Reflecting a formula -/

/-- The slot a time point stands for in `ρ` (the newest binding first); a time point not bound
keeps its own number. -/
def slotOf (ρ : List (TimeMetaId × TimeMetaId)) (i : TimeMetaId) : TimeMetaId :=
  (ρ.lookup i).getD i

/-- **A formula with its variables renamed, as the reflection reads it back**
(`reflectFormula`): a free message variable becomes its pattern in `σ`, a free time point its
slot in `ρ`, and a quantifier binds the next meta `⟨m⟩` or the next slot `⟨n⟩`. -/
def reflectFormula (σ : List (TermMetaId × Sig.GTermPattern)) (ρ : List (TimeMetaId × TimeMetaId))
    (m n : Nat) : TraceFormula Sig → TraceFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .action A i => .action (renameAction σ A) (slotOf ρ i)
  | .tLt i j => .tLt (slotOf ρ i) (slotOf ρ j)
  | .tEq i j => .tEq (slotOf ρ i) (slotOf ρ j)
  | .mEq a b => .mEq (renamePat σ a) (renamePat σ b)
  | .neg a => .neg (reflectFormula σ ρ m n a)
  | .and a b => .and (reflectFormula σ ρ m n a) (reflectFormula σ ρ m n b)
  | .or a b => .or (reflectFormula σ ρ m n a) (reflectFormula σ ρ m n b)
  | .imp a b => .imp (reflectFormula σ ρ m n a) (reflectFormula σ ρ m n b)
  | .allM s x b => .allM s ⟨m⟩ (reflectFormula ((x, .metaVar ⟨m⟩) :: σ) ρ (m + 1) n b)
  | .exM s x b => .exM s ⟨m⟩ (reflectFormula ((x, .metaVar ⟨m⟩) :: σ) ρ (m + 1) n b)
  | .allT i b => .allT ⟨n⟩ (reflectFormula σ ((i, ⟨n⟩) :: ρ) m (n + 1) b)
  | .exT i b => .exT ⟨n⟩ (reflectFormula σ ((i, ⟨n⟩) :: ρ) m (n + 1) b)

/-- The formula mentions a time point: it has an action, an ordering or a time equation. -/
def mentionsTime : TraceFormula Sig → Bool
  | .action _ _ | .tLt _ _ | .tEq _ _ => true
  | .tt | .ff | .mEq _ _ => false
  | .neg a | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => mentionsTime a
  | .and a b | .or a b | .imp a b => mentionsTime a || mentionsTime b

/-- The free time points of a formula, those of its atoms that no quantifier of theirs binds. -/
def freeTimes : TraceFormula Sig → List TimeMetaId
  | .action _ i => [i]
  | .tLt i j | .tEq i j => [i, j]
  | .tt | .ff | .mEq _ _ => []
  | .neg a | .allM _ _ a | .exM _ _ a => freeTimes a
  | .allT i a | .exT i a => (freeTimes a).filter (· ≠ i)
  | .and a b | .or a b | .imp a b => freeTimes a ++ freeTimes b

/-! ## The lemma's prefix and antecedent -/

/-- A binder of the lemma's universal prefix. -/
inductive Binder where
  /-- A message variable (`allM .msg`). -/
  | msg (x : TermMetaId)
  /-- A time point (`allT`). -/
  | time (i : TimeMetaId)
  deriving DecidableEq

/-- **The lemma's universal prefix and its body**: the leading universals over messages and time
points, which the tactic introduces before the antecedent (`introPrefixAndAntecedent`).  A
universal over fresh or public names stops it: its sort is a hypothesis of the unfolded goal. -/
def peelPrefix : TraceFormula Sig → List Binder × TraceFormula Sig
  | .allM .msg x b => let r := peelPrefix b; (.msg x :: r.1, r.2)
  | .allT i b => let r := peelPrefix b; (.time i :: r.1, r.2)
  | φ => ([], φ)

/-- **The antecedent and the consequent of the body**: the left and the right side of an
implication; a negation `¬ a` unfolds to `a → False`. -/
def antecedent? : TraceFormula Sig → Option (TraceFormula Sig × TraceFormula Sig)
  | .imp a b => some (a, b)
  | .neg a => some (a, .ff)
  | _ => none

/-- The conjuncts of a formula, from left to right (`splitAntecedent`). -/
def conjuncts : TraceFormula Sig → List (TraceFormula Sig)
  | .and a b => conjuncts a ++ conjuncts b
  | φ => [φ]

/-- The message variables of a prefix, in order. -/
def msgBinders : List Binder → List TermMetaId
  | [] => []
  | .msg x :: bs => x :: msgBinders bs
  | .time _ :: bs => msgBinders bs

/-- The time points of a prefix, in order. -/
def timeBinders : List Binder → List TimeMetaId
  | [] => []
  | .msg _ :: bs => timeBinders bs
  | .time i :: bs => i :: timeBinders bs

/-- The formula with the universals of the prefix `bs` around `body`: the inverse of
`peelPrefix` (`peelPrefix_spec`). -/
def closeAll : List Binder → TraceFormula Sig → TraceFormula Sig
  | [], b => b
  | .msg x :: bs, b => .allM .msg x (closeAll bs b)
  | .time i :: bs, b => .allT i (closeAll bs b)

/-- **The position of the binder that `x` names among the binders `xs`**: the last one with that
id, which binds the others' occurrences; the number of binders when none does (a free
variable). -/
def lastPos {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | y :: ys, x => if x ∈ ys then lastPos ys x + 1 else if x = y then 0 else ys.length + 1

/-- A position after the substitutions `al`, applied in order: each `(t, r)` replaces `t` by
`r`. -/
def applySubst (al : List (Nat × Nat)) (p : Nat) : Nat :=
  al.foldl (fun p e => if p = e.1 then e.2 else p) p

/-- **The rank of a position among the observations' time points** after the substitutions: the
index of the first observation at it, or the number of observations. -/
def obsRank (al : List (Nat × Nat)) (obs : List Nat) (p : Nat) : Nat :=
  ((obs.map (applySubst al)).findIdx? (· = p)).getD obs.length

/-- **One conjunct of the antecedent, for `solveTimeEqs`.**  A time equation `#a = #b` between two
time points of the prefix `ts`, whose positions the substitutions `acc.1` still keep apart, adds one
more substitution: it replaces the position of the higher rank among the observations' time points
`obs` (`obsRank`) by the other, and of two positions of one rank the second.  The step drops a
time equation whose positions the substitutions already make one, and keeps any other conjunct,
after those of `acc.2`. -/
def solveStep (ts : List TimeMetaId) (obs : List Nat)
    (acc : List (Nat × Nat) × List (TraceFormula Sig)) (c : TraceFormula Sig) :
    List (Nat × Nat) × List (TraceFormula Sig) :=
  match c with
  | .tEq i j =>
      if lastPos ts i < ts.length ∧ lastPos ts j < ts.length then
        let a := applySubst acc.1 (lastPos ts i)
        let b := applySubst acc.1 (lastPos ts j)
        if a = b then acc
        else if obsRank acc.1 obs b < obsRank acc.1 obs a then (acc.1 ++ [(a, b)], acc.2)
        else (acc.1 ++ [(b, a)], acc.2)
      else (acc.1, acc.2 ++ [c])
  | _ => (acc.1, acc.2 ++ [c])

/-- **The antecedent's time equations, solved by substitution** (`timeAliases`), as Tamarin solves
an equation between temporal variables, one conjunct after the other (`solveStep`).  Returns the
substitutions, in order, and the other conjuncts. -/
def solveTimeEqs (ts : List TimeMetaId) (obs : List Nat) (cs : List (TraceFormula Sig)) :
    List (Nat × Nat) × List (TraceFormula Sig) :=
  cs.foldl (solveStep ts obs) ([], [])

/-- `l` with `x` appended, unless it has it. -/
def pushNew (l : List Nat) (x : Nat) : List Nat := if x ∈ l then l else l ++ [x]

/-- **The slots, as positions of the prefix's time points**: the observations' time points after
the substitutions, each once, in order (`prepareAntecedent`); then, when another conjunct
mentions a time point, every time point of the prefix that the substitutions keep, in order
(`extendTimepoints`); then every such time point the consequent mentions.  (The reflection fails
where the consequent mentions a time point without a slot, so that last part only completes the
seed of a lemma `certify` refuses.) -/
def slotPositions (n : Nat) (al : List (Nat × Nat)) (obs : List Nat) (others : List Bool)
    (conseq : List Nat) : List Nat :=
  let kept := (List.range n).filter fun p => applySubst al p = p
  let s₁ := (obs.map (applySubst al)).foldl pushNew []
  let s₂ := if others.any id then kept.foldl pushNew s₁ else s₁
  (conseq.map (applySubst al)).filter (kept.contains ·) |>.foldl pushNew s₂

/-- The message variables of the prefix, each as the meta of its position (`lastPos`). -/
def msgEnv (xs : List TermMetaId) : List (TermMetaId × Sig.GTermPattern) :=
  xs.map fun x => (x, GTermPattern.metaVar ⟨lastPos xs x⟩)

/-- The slot of the prefix's time point at position `p`: the index of its position after the
substitutions `al` among the slots. -/
def slotAt (al : List (Nat × Nat)) (slots : List Nat) (p : Nat) : TimeMetaId :=
  ⟨slots.idxOf (applySubst al p)⟩

/-- The time points of the prefix, each as the slot of its position (`lastPos`) after the
substitutions. -/
def timeEnv (ts : List TimeMetaId) (al : List (Nat × Nat)) (slots : List Nat) :
    List (TimeMetaId × TimeMetaId) :=
  ts.map fun i => (i, slotAt al slots (lastPos ts i))

/-- The observation `A @ #i` of the antecedent, as `A` and `i`, if the conjunct is one. -/
def observation? : TraceFormula Sig → Option (GActionPattern Sig.toGActionSignature × TimeMetaId)
  | .action A i => some (A, i)
  | _ => none

/-- **The seed of a body `hyp ==> conseq` under the prefix `bs`**: the observations of `hyp`, its
other conjuncts and the negated consequent, the prefix's variables renamed as the reflection
numbers them. -/
def seedOfParts (bs : List Binder) (hyp conseq : TraceFormula Sig) : Ctx Sig :=
  let xs := msgBinders bs
  let ts := timeBinders bs
  let obs := (conjuncts hyp).filterMap observation?
  let obsPos := obs.map fun o => lastPos ts o.2
  let solved := solveTimeEqs ts obsPos ((conjuncts hyp).filter fun c => (observation? c).isNone)
  let al := solved.1
  let others := solved.2
  let slots := slotPositions ts.length al obsPos (others.map mentionsTime)
    ((freeTimes conseq).map (lastPos ts))
  let σ := msgEnv xs
  let ρ := timeEnv ts al slots
  obs.map (fun o => Constraint.observed (renameAction σ o.1) (slotAt al slots (lastPos ts o.2))) ++
    others.map (fun c => .formula (canonTEqAll ((reflectFormula σ ρ xs.length slots.length c).toNNF
      true))) ++
    [.formula ((reflectFormula σ ρ xs.length slots.length conseq).toNNF false)]

/-- **The seed of the lemma `φ`**: the context `certify` refutes `φ` from, the observations of its
antecedent, its other conjuncts and its negated consequent, as the tactic reflects them from the
goal (`reflectSeed`).  A formula with no antecedent after its prefix, which the tactic refuses,
gets its negation as one formula. -/
def seedOf (φ : TraceFormula Sig) : Ctx Sig :=
  match antecedent? (peelPrefix (simpGoal φ)).2 with
  | some (hyp, conseq) => seedOfParts (peelPrefix (simpGoal φ)).1 hyp conseq
  | none => [.formula ((reflectFormula [] [] 0 0 (simpGoal φ)).toNNF false)]

/-- **The lemmas seeded into a context**, as `certify` seeds them (`seedLemmasCore`): each lemma
the context does not hold yet (`ReusableLemma.seededIn`), in order, as a formula in front, its
variables moved above the context's (`ReusableLemma.seeded`). -/
def seedLemmas {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (lemmas : List (ReusableLemma registry))
    (ctx : Ctx Sig) : Ctx Sig :=
  lemmas.foldl (fun ctx L => if L.seededIn ctx then ctx
    else .formula (L.seeded (ctxTermCeil ctx) (ctxSlotCeil ctx)) :: ctx) ctx

/-- **The seed of the lemma `φ` with the reused lemmas `lemmas` seeded into it**, as `certify`
seeds them; `certify` searches from its normal form under the registry's theory (`Ctx.toNormal`),
as it writes every context a search starts from (`normalizeLeafGoal`). -/
def certifySeed {registry : GRuleRegistry Sig} [RegistryCarrier registry] (φ : TraceFormula Sig)
    (lemmas : List (ReusableLemma registry)) : Ctx Sig :=
  seedLemmas lemmas (seedOf φ)

end Tamalean.Engine.Refutation.Seed
