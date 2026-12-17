module

public import Tamalean.Engine.Search.Reachable
public import Tamalean.Engine.Search.Guarded
public import Tamalean.Engine.Search.RefutationGraph
public import Tamalean.Engine.Normalized.ArgwiseBound

/-!
# The warning `certify` gives a lemma outside the completeness statements

The completeness statements (`Metatheory/Search/Completeness.lean`, `LemmaScope`, and
`Metatheory/Search/CompletenessInduction.lean`, `CasesScope`) say that `certify` ends with a proof, an
attack, or out of fuel, for a model of their scope and a lemma that passes checks of its own:
the lemma is closed, the witness evaluator decides its negation, it is guarded as Tamarin asks,
and the context the search starts from, its seed in normal form, passes the checks of
`Ctx.seedScopeB`.  `certify` evaluates these checks on the lemma and on the seed it searches from
before it searches, and where one fails it warns, once: the warning names the condition and
where it fails, and, for a universal that binds a variable below a symbol at which the theory is
not argument-wise (`Ctx.guardsArgwiseB`), the order of its guards that meets the condition, where
one does.  Where the search then ends without a verdict at a leaf with no move, its report points
back to the warning.

Of the model's part of the scope, `certify` checks one condition on its rules, which no other
check of the frontend reads: every rule but `fr` builds the terms of its conclusions from what its
premises keep (`modelIssues`, `ModelScope.bound`), as Tamarin's check of a rule's variables asks.
It reads them through the union of the criteria's data where they have one (multiset union), as
Tamarin's abstraction of the premises does; the statements, which ask for data without a union
(`CriteriaScope.unions`), read the condition without one.  The rest of the model's part (its
carrier, criteria and sources) is not checked here.

Each condition is decided by the check the statements read; the functions here only word what
fails and where, as `diagnose` words why a trace is no attack.  The list of issues is empty
exactly when the checks pass (`seedIssues_eq_nil_iff`, `lemmaIssues_eq_nil_iff`,
`modelIssues_eq_nil_iff`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Graph (Printer)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Printing -/

/-- A variable a quantifier binds, as the reports print it. -/
def binderText : Seed.Binder → String
  | .msg x => s!"?{x.val}"
  | .time i => s!"#{i.val}"

/-- Names in backquotes, as a list in English: `` `a` ``, `` `a` and `b` ``,
`` `a`, `b` and `c` ``. -/
def andList (names : List String) : String :=
  match names.reverse with
  | [] => ""
  | [a] => s!"`{a}`"
  | last :: rest => ", ".intercalate (rest.reverse.map (s!"`{·}`")) ++ s!" and `{last}`"

/-- The block of quantifiers of one kind at the head of the formula: their variables, and the
formula after them. -/
def peelBlock (all : Bool) : NNFFormula Sig → List String × NNFFormula Sig
  | φ@(.allM _ x b) =>
      if all then let (vs, r) := peelBlock all b; (s!"?{x.val}" :: vs, r) else ([], φ)
  | φ@(.allT i b) =>
      if all then let (vs, r) := peelBlock all b; (s!"#{i.val}" :: vs, r) else ([], φ)
  | φ@(.exM _ x b) =>
      if all then ([], φ) else let (vs, r) := peelBlock all b; (s!"?{x.val}" :: vs, r)
  | φ@(.exT i b) =>
      if all then ([], φ) else let (vs, r) := peelBlock all b; (s!"#{i.val}" :: vs, r)
  | φ => ([], φ)

/-- `s` in parentheses where `p`. -/
def parenIf (p : Bool) (s : String) : String := if p then s!"({s})" else s

/-- **A formula, compactly**: a block of quantifiers of one kind as one quantifier, and no
parentheses inside a chain of one connective.  `∧` binds tighter than `∨`, and a quantifier reaches
as far right as it can. -/
partial def showFormula (φ : NNFFormula Sig) : String := go 0 φ
where
  /-- `φ` at the precedence `p`: `0` where a quantifier may stand, `1` inside a disjunction,
  `2` inside a conjunction. -/
  go (p : Nat) : NNFFormula Sig → String
    | .tt => "⊤"
    | .ff => "⊥"
    | .atom b a => Printer.plain.atom b a
    | .or a b => parenIf (p > 1) s!"{go 1 a} ∨ {go 1 b}"
    | .and a b => parenIf (p > 2) s!"{go 2 a} ∧ {go 2 b}"
    | φ@(.allM ..) | φ@(.allT ..) =>
        let (vs, body) := peelBlock true φ
        parenIf (p > 0) s!"∀ {" ".intercalate vs}. {go 0 body}"
    | φ@(.exM ..) | φ@(.exT ..) =>
        let (vs, body) := peelBlock false φ
        parenIf (p > 0) s!"∃ {" ".intercalate vs}. {go 0 body}"

/-- How the warning names a symbol at which the theory is not argument-wise: the builtins' by
what they are, every other one by its name. -/
def symbolText (f : String) : String :=
  match f with
  | "mult" => "the product `mult`"
  | "exp" => "the exponentiation `exp`"
  | "inv" => "the inverse `inv`"
  | "xor" => "the exclusive or `xor`"
  | "mun" => "multiset union `mun`"
  | f => s!"`{f}`"

/-! ## Where a check fails

Each finder mirrors the traversal of its check and returns the first place, in that order, where
the check fails. -/

/-- The patterns of an atom. -/
def atomPatterns : FormulaAtom Sig → List Sig.GTermPattern
  | .action A _ => A.termArgs
  | .mEq a b => [a, b]
  | .tLt _ _ | .tEq _ _ => []

/-- The atoms of a formula, with their signs, in order. -/
def formulaAtoms : NNFFormula Sig → List (Bool × FormulaAtom Sig)
  | .tt | .ff => []
  | .atom b a => [(b, a)]
  | .and a b | .or a b => formulaAtoms a ++ formulaAtoms b
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => formulaAtoms b

mutual
/-- The first destructor symbol the pattern applies. -/
def destructorIn : Sig.GTermPattern → Option Sig.FunSym
  | .metaVar _ | .fresh _ | .const _ => none
  | .func f ps => if Sig.isDestructor f then some f else destructorInList ps
/-- `destructorIn` of the first pattern of the list that applies one. -/
def destructorInList : List Sig.GTermPattern → Option Sig.FunSym
  | [] => none
  | p :: ps => (destructorIn p).orElse fun _ => destructorInList ps
end

mutual
/-- The first public name of the pattern with a prime (`unprimedName`). -/
def primedIn : Sig.GTermPattern → Option String
  | .metaVar _ | .fresh _ => none
  | .const c => if unprimedName c then none else some c
  | .func _ ps => primedInList ps
/-- `primedIn` of the first pattern of the list that has one. -/
def primedInList : List Sig.GTermPattern → Option String
  | [] => none
  | p :: ps => (primedIn p).orElse fun _ => primedInList ps
end

/-- The first universal of the formula, at the head of a prefix of universals, that the check
does not decide (`universalDecided`), as `universalsDecided` reads them. -/
def undecidedUniversal : Bool → NNFFormula Sig → Option (NNFFormula Sig)
  | _, .tt | _, .ff | _, .atom _ _ => none
  | _, .and a b | _, .or a b =>
      (undecidedUniversal false a).orElse fun _ => undecidedUniversal false b
  | _, .exM _ _ b | _, .exT _ b => undecidedUniversal false b
  | inPrefix, φ@(.allM _ _ b) | inPrefix, φ@(.allT _ b) =>
      if !inPrefix && !universalDecided φ then some φ else undecidedUniversal true b

/-- The first existential of the formula without the guards the witness evaluator reads, with
its variable, as `existentialsDecided` reads them. -/
def unguardedExistential (T : GTheory Sig) : NNFFormula Sig → Option (NNFFormula Sig × String)
  | .tt | .ff | .atom _ _ => none
  | .and a b | .or a b =>
      (unguardedExistential T a).orElse fun _ => unguardedExistential T b
  | .allM _ _ b | .allT _ b => unguardedExistential T b
  | φ@(.exM _ x b) =>
      if (TraceEval.posGuards T x [] b).isNone then some (φ, s!"?{x.val}")
      else unguardedExistential T b
  | φ@(.exT i b) =>
      if (TraceEval.posTimeGuards i [] b).isNone then some (φ, s!"#{i.val}")
      else unguardedExistential T b

/-- The first universal of the formula without the guards the witness evaluator reads, with its
variable, as `universalsEvaluated` reads them. -/
def unevaluatedUniversal (T : GTheory Sig) : NNFFormula Sig → Option (NNFFormula Sig × String)
  | .tt | .ff | .atom _ _ => none
  | .and a b | .or a b =>
      (unevaluatedUniversal T a).orElse fun _ => unevaluatedUniversal T b
  | .exM _ _ b | .exT _ b => unevaluatedUniversal T b
  | φ@(.allM _ x b) =>
      if (TraceEval.negGuards T x [] b).isNone then some (φ, s!"?{x.val}")
      else unevaluatedUniversal T b
  | φ@(.allT i b) =>
      if (TraceEval.negTimeGuards i [] b).isNone then some (φ, s!"#{i.val}")
      else unevaluatedUniversal T b

/-- The first quantifier of the formula without the guards the witness evaluator reads, with its
variable, as `TraceEval.decidesB` reads them. -/
def undecidedQuantifier (T : GTheory Sig) : NNFFormula Sig → Option (NNFFormula Sig × String)
  | .tt | .ff | .atom _ _ => none
  | .and a b | .or a b =>
      (undecidedQuantifier T a).orElse fun _ => undecidedQuantifier T b
  | φ@(.exM _ x b) =>
      if (TraceEval.posGuards T x [] b).isNone then some (φ, s!"?{x.val}")
      else undecidedQuantifier T b
  | φ@(.allM _ x b) =>
      if (TraceEval.negGuards T x [] b).isNone then some (φ, s!"?{x.val}")
      else undecidedQuantifier T b
  | φ@(.exT i b) =>
      if (TraceEval.posTimeGuards i [] b).isNone then some (φ, s!"#{i.val}")
      else undecidedQuantifier T b
  | φ@(.allT i b) =>
      if (TraceEval.negTimeGuards i [] b).isNone then some (φ, s!"#{i.val}")
      else undecidedQuantifier T b

/-- The first quantifier of the formula whose variable its body does not mention, with the
variable, as `NNFFormula.bindersOccur` reads them. -/
def idleBinder : NNFFormula Sig → Option (NNFFormula Sig × String)
  | .tt | .ff | .atom _ _ => none
  | .and a b | .or a b => (idleBinder a).orElse fun _ => idleBinder b
  | φ@(.allM _ x b) | φ@(.exM _ x b) =>
      if !b.freeTermMetas.contains x then some (φ, s!"?{x.val}") else idleBinder b
  | φ@(.allT i b) | φ@(.exT i b) =>
      if !b.freeTimeMetas.contains i then some (φ, s!"#{i.val}") else idleBinder b

/-! ### Guards that bind below a symbol at which the theory is not argument-wise -/

mutual
/-- **The first application, below symbols at which `arg` holds, of a symbol at which it fails
and that has a variable of `vars` below it**: the symbol, and those variables, without
repetitions.  It is `none` exactly where `varsArgwise arg vars` holds of the pattern. -/
def belowGate (arg : Sig.FunSym → Bool) (vars : List TermMetaId) :
    Sig.GTermPattern → Option (Sig.FunSym × List TermMetaId)
  | .metaVar _ | .fresh _ | .const _ => none
  | .func f ps =>
      if arg f then belowGateList arg vars ps
      else
        let vs := ((GTermPattern.func f ps).metas.filter vars.contains).eraseDups
        if vs.isEmpty then none else some (f, vs)
/-- `belowGate` of the first pattern of the list that has one. -/
def belowGateList (arg : Sig.FunSym → Bool) (vars : List TermMetaId) :
    List Sig.GTermPattern → Option (Sig.FunSym × List TermMetaId)
  | [] => none
  | p :: ps => (belowGate arg vars p).orElse fun _ => belowGateList arg vars ps
end

/-- What a guard that binds a binder below such a symbol says: the guard, as the lemma writes
it, the symbol, and the binders. -/
structure GateFailure (Sig : GProtocolSignature) where
  /-- The guard: an action, or an equation. -/
  guard : String
  /-- The action guard, where the guard is one, and its place among the action guards. -/
  action? : Option (Nat × GActionPattern Sig × TimeMetaId)
  sym : Sig.FunSym
  binders : List TermMetaId

/-- **The first action guard that binds a binder below a symbol at which `arg` fails**, in the
order the saturation matches them, as `actsArgwise` reads them, counting from `k`. -/
def actsGateFailure (arg : Sig.FunSym → Bool) (xs : List TermMetaId) :
    List (GActionPattern Sig × TimeMetaId) → List TermMetaId → Nat → Option (GateFailure Sig)
  | [], _, _ => none
  | (G, i) :: gs, B, k =>
      match belowGateList arg (xs.filter fun x => !B.contains x) G.termArgs with
      | some (f, vs) =>
          some { guard := Printer.plain.act G, action? := some (k, G, i), sym := f, binders := vs }
      | none => actsGateFailure arg xs gs (B ++ G.metas.filter xs.contains) (k + 1)

/-- The first equation guard of one pass that binds a binder below a symbol at which `arg`
fails, as `eqsArgwisePass` reads them. -/
def eqsPassGateFailure (arg : Sig.FunSym → Bool) (xs : List TermMetaId) (is : List TimeMetaId) :
    List (FormulaAtom Sig) → List TermMetaId → List TimeMetaId → Option (GateFailure Sig)
  | [], _, _ => none
  | e :: es, B, S =>
      match eqArgwise? arg xs is B S e with
      | none => eqsPassGateFailure arg xs is es B S
      | some (true, B', S') => eqsPassGateFailure arg xs is es B' S'
      | some (false, B', S') =>
          let unbound := xs.filter fun x => !B.contains x
          let side := fun (p : Sig.GTermPattern) => belowGate arg unbound p
          let found := match e with
            | .mEq s t => (side s).orElse fun _ => side t
            | _ => none
          match found with
          | some (f, vs) =>
              some { guard := Printer.plain.atom true e, action? := none, sym := f, binders := vs }
          | none => eqsPassGateFailure arg xs is es B' S'

/-- The first equation guard that binds a binder below a symbol at which `arg` fails, in the
saturation's passes, as `eqsArgwise` reads them. -/
def eqsGateFailure (arg : Sig.FunSym → Bool) (xs : List TermMetaId) (is : List TimeMetaId) :
    Nat → List (FormulaAtom Sig) → List TermMetaId → List TimeMetaId → Option (GateFailure Sig)
  | 0, _, _, _ => none
  | fuel + 1, es, B, S =>
      (eqsPassGateFailure arg xs is es B S).orElse fun _ =>
        let r := eqsArgwisePass arg xs is es B S
        if r.2.1.isEmpty || !decide (r.2.1.length < es.length) then none
        else eqsGateFailure arg xs is fuel r.2.1 r.2.2.1 r.2.2.2

/-- **Where the guarded universal binds a binder below a symbol at which `arg` fails**
(`Guarded.argwiseB`): its first action guard that does, else its first equation guard. -/
def Guarded.gateFailure (arg : Sig.FunSym → Bool) (g : Guarded Sig) : Option (GateFailure Sig) :=
  (actsGateFailure arg g.xs g.guards [] 0).orElse fun _ =>
    eqsGateFailure arg g.xs g.is (g.eqs.length + 1) g.eqs
      (actsArgwise arg g.xs g.guards []).2 (g.guards.map (·.2))

/-- **An order of the action guards in which each binds its binders at argument-wise positions**,
found greedily: at each step the first guard left, in the written order, all of whose binders not
bound yet sit below symbols at which `arg` holds only.  A guard that passes still passes once more
binders are bound, so the greedy order is found wherever such an order exists. -/
def argwiseOrder (arg : Sig.FunSym → Bool) (xs : List TermMetaId) :
    Nat → List (GActionPattern Sig × TimeMetaId) → List TermMetaId →
      Option (List (GActionPattern Sig × TimeMetaId))
  | _, [], _ => some []
  | 0, _ :: _, _ => none
  | fuel + 1, gs, B =>
      match gs.find? fun (G, _) =>
          G.termArgs.all (varsArgwise arg (xs.filter fun x => !B.contains x)) with
      | none => none
      | some g => (argwiseOrder arg xs fuel (gs.erase g) (B ++ g.1.metas.filter xs.contains)).map
          (g :: ·)

/-- **The guards of the disjunction in another order**: its disjuncts that are action guards
(`isGuard`), in the order the disjunction has them, replaced in turn by `rs`; every other
disjunct, and the shape of the disjunction, kept. -/
def replaceGuards (isGuard : NNFFormula Sig → Bool) :
    NNFFormula Sig → List (NNFFormula Sig) → NNFFormula Sig × List (NNFFormula Sig)
  | .or a b, rs =>
      let (a', rs) := replaceGuards isGuard a rs
      let (b', rs) := replaceGuards isGuard b rs
      (.or a' b', rs)
  | φ, r :: rs => if isGuard φ then (r, rs) else (φ, r :: rs)
  | φ, [] => (φ, [])

/-- The formula with `f` applied after its prefix of universals, as `NNFFormula.peelAll` reads
the prefix. -/
def mapAfterPrefix (f : NNFFormula Sig → NNFFormula Sig) : NNFFormula Sig → NNFFormula Sig
  | .allM .msg x b => .allM .msg x (mapAfterPrefix f b)
  | .allT i b => .allT i (mapAfterPrefix f b)
  | φ => f φ

/-- **The universal `φ` with its action guards in the order `order`** (`guardedOf`): the
negated actions at its time points, in the order its body has them, replaced in turn. -/
def withGuardOrder (φ : NNFFormula Sig) (is : List TimeMetaId)
    (order : List (GActionPattern Sig × TimeMetaId)) : NNFFormula Sig :=
  let isGuard := fun (d : NNFFormula Sig) => match d with
    | .atom false (.action _ i) => is.contains i
    | _ => false
  mapAfterPrefix (fun body =>
    (replaceGuards isGuard body (order.map fun (G, i) => .atom false (.action G i))).1) φ

/-- **The order of a universal's action guards that the warning proposes**: the guards that
the greedy order (`argwiseOrder`) puts before the first guard that fails, moved to just before
it, where that order meets the condition; else the greedy order; `none` where there is none. -/
def proposedOrder (arg : Sig.FunSym → Bool) (g : Guarded Sig) (k : Nat) :
    Option (List (GActionPattern Sig × TimeMetaId)) :=
  (argwiseOrder arg g.xs g.guards.length g.guards []).map fun greedy =>
    match g.guards[k]? with
    | none => greedy
    | some F =>
        let later := g.guards.drop (k + 1)
        let moved := (greedy.takeWhile (· != F)).filter later.contains
        let order := g.guards.take k ++ moved ++ [F] ++ later.filter (!moved.contains ·)
        if (actsArgwise arg g.xs order []).1 then order else greedy

/-- The universals of the formula that fail `Guarded.argwiseB`, at the heads of their prefixes,
in every part a reduction can open, as `guardsArgwiseIn` reads them: each with its guards. -/
def argwiseFailures (arg : Sig.FunSym → Bool) : Bool → NNFFormula Sig →
    List (NNFFormula Sig × Guarded Sig)
  | _, .tt | _, .ff | _, .atom _ _ => []
  | _, .and a b | _, .or a b => argwiseFailures arg false a ++ argwiseFailures arg false b
  | _, .exM _ _ b | _, .exT _ b => argwiseFailures arg false b
  | inPrefix, φ@(.allM _ _ b) | inPrefix, φ@(.allT _ b) =>
      let here := if inPrefix then [] else match guardedOf φ with
        | some g => if g.argwiseB arg then [] else [(φ, g)]
        | none => []
      here ++ argwiseFailures arg true b

/-- **The universal `φ` with its action guards in the proposed order** (`proposedOrder`), where it
fails `Guarded.argwiseB` and its first failing guard is an action guard with such an order. -/
def reorderHead (arg : Sig.FunSym → Bool) (φ : NNFFormula Sig) : NNFFormula Sig :=
  match guardedOf φ with
  | some g =>
      if g.argwiseB arg then φ
      else match (g.gateFailure arg).bind (·.action?) with
        | some (k, _, _) => match proposedOrder arg g k with
            | some order => withGuardOrder φ g.is order
            | none => φ
        | none => φ
  | none => φ

/-- **The formula with the action guards of each universal that fails `Guarded.argwiseB` in the
proposed order** (`reorderHead`), as `guardsArgwiseIn` reads the universals: at the head of each
prefix of universals, after the formula below it.  The rewriting of a universal moves atoms among
the disjuncts of its body only, so its guards are the same before the formula below it is
rewritten and after. -/
def reorderGuards (arg : Sig.FunSym → Bool) : Bool → NNFFormula Sig → NNFFormula Sig
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .atom b a => .atom b a
  | _, .and a b => .and (reorderGuards arg false a) (reorderGuards arg false b)
  | _, .or a b => .or (reorderGuards arg false a) (reorderGuards arg false b)
  | _, .exM s x b => .exM s x (reorderGuards arg false b)
  | _, .exT i b => .exT i (reorderGuards arg false b)
  | inPrefix, .allM s x b =>
      let φ := NNFFormula.allM s x (reorderGuards arg true b)
      if inPrefix then φ else reorderHead arg φ
  | inPrefix, .allT i b =>
      let φ := NNFFormula.allT i (reorderGuards arg true b)
      if inPrefix then φ else reorderHead arg φ

/-! ## The issues -/

/-- **One condition of the completeness statements that a lemma fails**, worded for the warning:
what fails and where (`what`), which the report of a search that ends without a verdict repeats,
and what follows from it and what to do (`more`). -/
structure ScopeIssue where
  what : String
  more : String := ""
  deriving Inhabited

/-- `l`, or `[g]` where `l` is empty: so that a condition that fails gives an issue even where
its finder finds nothing. -/
def orGeneric {α : Type} (l : List α) (g : α) : List α := if l.isEmpty then [g] else l

/-- No issue where the check `b` passes, and `l` where it fails. -/
def issueIf {α : Type} (b : Bool) (l : List α) : List α := if b then [] else l

theorem orGeneric_ne_nil {α : Type} (l : List α) (g : α) : orGeneric l g ≠ [] := by
  unfold orGeneric
  split
  · exact List.cons_ne_nil _ _
  · rename_i h
    simpa using h

theorem issueIf_orGeneric_eq_nil {α : Type} (b : Bool) (l : List α) (g : α) :
    issueIf b (orGeneric l g) = [] ↔ b = true := by
  cases b
  · simp [issueIf, orGeneric_ne_nil]
  · simp [issueIf]

/-- Where a formula of the seed comes from: a reused lemma (`seeded`), an induction hypothesis
(`hyps`), or the lemma's negation, with its restrictions. -/
def formulaOrigin (seeded hyps : List (NNFFormula Sig)) (φ : NNFFormula Sig) : String :=
  if seeded.contains φ then "of a reused lemma"
  else if hyps.contains φ then "of an induction hypothesis"
  else "of the lemma's negation"

/-- The formulas of the context. -/
def ctxFormulas (ctx : Ctx Sig) : List (NNFFormula Sig) :=
  ctx.filterMap fun c => match c with
    | .formula φ => some φ
    | _ => none

/-- The first formula of the context on which `find` finds something, with what it finds. -/
def firstInFormulas {α : Type} (ctx : Ctx Sig) (find : NNFFormula Sig → Option α) :
    Option (NNFFormula Sig × α) :=
  (ctxFormulas ctx).findSome? fun φ => (find φ).map (φ, ·)

/-- The atom of the first formula of the context, with the formula, on which the atom-wise check
`p` fails. -/
def atomFailing (ctx : Ctx Sig) (p : NNFFormula Sig → Bool) :
    Option (NNFFormula Sig × Bool × FormulaAtom Sig) :=
  firstInFormulas ctx fun φ => (formulaAtoms φ).find? fun (b, a) => !p (.atom b a)

/-- **The issues of the universals of the seed `ctx` that bind a variable below a symbol at which
the theory `T` is not argument-wise** (`Ctx.guardsArgwiseB`): one per universal, with the order
of its action guards that meets the condition, where the seed with every such universal in its
proposed order (`reorderGuards`) passes the check itself.  That order puts the lemma inside where
the seed so written passes every check of `Ctx.seedScopeB` and `othersInside` says that the lemma
passes the conditions not read on the seed. -/
def argwiseIssues (T : GTheory Sig) (seeded hyps : List (NNFFormula Sig)) (othersInside : Bool)
    (ctx : Ctx Sig) : List ScopeIssue :=
  let arg := argwiseGate T
  let reordered : Ctx Sig := ctx.map fun c => match c with
    | .formula φ => Constraint.formula (reorderGuards arg false φ)
    | c => c
  let fixed := reordered.guardsArgwiseB T
  let effect := if othersInside && reordered.seedScopeB T then "puts the lemma inside"
    else "meets this condition"
  let showActs := fun (gs : List (GActionPattern Sig × TimeMetaId)) =>
    andList (gs.map fun (G, _) => Printer.plain.act G)
  (ctxFormulas ctx).flatMap fun φ => (argwiseFailures arg false φ).filterMap fun (u, g) =>
    (g.gateFailure arg).map fun gf =>
      let names := gf.binders.map fun x => s!"?{x.val}"
      let them := if names.length == 1 then "it" else "them"
      let sym := symbolText (Sig.funName gf.sym)
      let what := s!"the universal `{showFormula u}` {formulaOrigin seeded hyps φ} binds \
        {andList names} below {sym} in `{gf.guard}`, the first of its guards that \
        {if gf.action?.isSome then "mentions" else "binds"} {them}"
      let why := s!"the search matches a universal's guards one at a time, in this order, and a \
        match below {sym} can bind {andList names} to other values than a later guard needs"
      let inReused := if seeded.contains φ then " in the reused lemma" else ""
      let fix : String := if !fixed then "" else
        match gf.action? with
        | none => ""
        | some (k, F, i) => match proposedOrder arg g k with
          | none => ""
          | some order =>
              let later := g.guards.drop (k + 1)
              let moved := (order.takeWhile (· != (F, i))).filter later.contains
              if !moved.isEmpty && order == g.guards.take k ++ moved ++ [(F, i)] ++
                  later.filter (!moved.contains ·) then
                s!".  Writing {showActs moved} before `{Printer.plain.act F}`{inReused} {effect}"
              else
                s!".  Writing its action guards in the order {showActs order}{inReused} {effect}"
      { what, more := why ++ fix }

/-- **The issues of the seed's part of the scope** (`Ctx.seedScopeB`), on the seed `ctx` in
normal form with the theory `T`, each decided by its own check: `seeded` and `hyps` are the
formulas that a reused lemma and an induction hypothesis put into it, which the warning names
apart, and `othersInside` says that the lemma passes the conditions not read on the seed. -/
def seedIssues (T : GTheory Sig) (seeded hyps : List (NNFFormula Sig)) (othersInside : Bool)
    (ctx : Ctx Sig) : List ScopeIssue :=
  let origin := formulaOrigin seeded hyps
  issueIf ctx.formulasAndLastB (orGeneric [] {
      what := "the context the search starts from has a constraint other than formulas and the \
        last position of an induction's step case" })
  ++ issueIf ctx.constructorOnlyB (orGeneric
      ((atomFailing ctx NNFFormula.constructorOnly).toList.map fun (φ, b, a) =>
        let sym := match (atomPatterns a).findSome? destructorIn with
          | some f => s!" `{Sig.funName f}`"
          | none => ""
        { what := s!"the atom `{Printer.plain.atom b a}` {origin φ} applies the \
            destructor{sym}" })
      { what := "a constraint of the context the search starts from applies a destructor" })
  ++ issueIf ctx.guardedUniversalsB (orGeneric
      ((firstInFormulas ctx (undecidedUniversal false)).toList.map fun (φ, u) =>
        match guardedOf u with
        | some _ =>
            { what := s!"the universal `{showFormula u}` {origin φ} is guarded by the built-in \
                `Fresh`",
              more := "the trace built from a solved leaf starts with `fr` steps, which log \
                that action at steps the leaf does not show" }
        | none =>
            { what := s!"the universal `{showFormula u}` {origin φ} has no guard: no action or \
                equation among its negated disjuncts binds every variable it quantifies" })
      { what := "a universal of the context the search starts from has no guard, or is guarded \
          by the built-in `Fresh`" })
  ++ issueIf (ctx.guardedExistentialsB T) (orGeneric
      ((firstInFormulas ctx (unguardedExistential T)).toList.map fun (φ, (e, x)) =>
        { what := s!"the witness evaluator reads no guard of `{x}` in the existential \
            `{showFormula e}` {origin φ}",
          more := s!"it needs an action in which `{x}` occurs, or an equation whose other side \
            is fixed further out" })
      { what := "an existential of the context the search starts from has no guard the witness \
          evaluator reads" })
  ++ issueIf (ctx.decidedUniversalsB T) (orGeneric
      ((firstInFormulas ctx (unevaluatedUniversal T)).toList.map fun (φ, (u, x)) =>
        { what := s!"the witness evaluator reads no guard of `{x}` in the universal \
            `{showFormula u}` {origin φ}",
          more := s!"it needs an action in which `{x}` occurs below no symbol at which the \
            theory is not argument-wise, or an equation whose other side is fixed further out" })
      { what := "a universal of the context the search starts from has no guard the witness \
          evaluator reads" })
  ++ issueIf (ctx.guardsArgwiseB T) (orGeneric (argwiseIssues T seeded hyps othersInside ctx)
      { what := "a universal of the context the search starts from binds a variable below a \
          symbol at which the theory is not argument-wise, in the guard that binds it" })
  ++ issueIf ctx.bindersOccurB (orGeneric
      ((firstInFormulas ctx idleBinder).toList.map fun (φ, (q, x)) =>
        { what := s!"the quantifier over `{x}` in `{showFormula q}` {origin φ} binds a variable \
            its body does not mention" })
      { what := "a quantifier of the context the search starts from binds a variable its body \
          does not mention" })
  ++ issueIf ctx.unprimedNamesB (orGeneric
      (((ctx.flatMap SolvedForm.constraintArgs).findSome? primedIn).toList.map fun c =>
        { what := s!"the public name `'{c}'` has a prime",
          more := "no quoted name of Tamarin has one, and the trace built from a solved leaf \
            names its open public variables with primes" })
      { what := "a public name of the context the search starts from has a prime" })
  ++ issueIf ctx.wellFormedB (orGeneric
      ((atomFailing ctx NNFFormula.wellFormed).toList.map fun (φ, b, a) =>
        { what := s!"the atom `{Printer.plain.atom b a}` {origin φ} applies a symbol to another \
            number of arguments than its arity" })
      { what := "a constraint of the context the search starts from applies a symbol to another \
          number of arguments than its arity" })

/-- **The seed's issues are none exactly where it passes the checks** of the seed's part of the
scope (`Ctx.seedScopeB`): the warning is given exactly for a seed outside. -/
theorem seedIssues_eq_nil_iff (T : GTheory Sig) (seeded hyps : List (NNFFormula Sig))
    (othersInside : Bool) (ctx : Ctx Sig) :
    seedIssues T seeded hyps othersInside ctx = [] ↔ ctx.seedScopeB T = true := by
  simp only [seedIssues, List.append_eq_nil_iff, issueIf_orGeneric_eq_nil, Ctx.seedScopeB,
    Bool.and_eq_true, and_assoc]

/-! ### The lemma's own conditions -/

/-- Why the block of quantifiers with the variables `vs` is not guarded by the top-level conjuncts
of `φ` (`Seed.blockGuardedB`): it binds a variable twice, or no guard guards some of them. -/
def blockWhy (vs : List Seed.Binder) (φ : TraceFormula Sig) : Option String :=
  if Seed.blockGuardedB vs φ then none
  else if !decide vs.Nodup then
    some s!"the block of quantifiers over {andList (vs.map binderText)} binds a variable twice"
  else
    let ug := remainingUnguarded
      (vs.filter fun v => !((Seed.conjuncts φ).flatMap Seed.actionVars).contains v)
      ((Seed.conjuncts φ).filterMap Seed.eqSides?)
    some s!"no action or equation among the conjuncts after the block of quantifiers over \
      {andList (vs.map binderText)} guards {andList (ug.map binderText)}"

mutual

/-- **Why the formula is not guarded as Tamarin asks of a lemma** (`TraceFormula.guardedB`): the
first block of quantifiers whose guards do not guard its variables, or whose universals are not
followed by an implication, as that check reads them. -/
def guardedWhy : TraceFormula Sig → Option String
  | .tt | .ff | .action _ _ | .tLt _ _ | .tEq _ _ | .mEq _ _ => none
  | .neg a => guardedWhy a
  | .and a b | .or a b | .imp a b => (guardedWhy a).orElse fun _ => guardedWhy b
  | .allM _ x b => allBlockWhy [.msg x] b
  | .allT i b => allBlockWhy [.time i] b
  | .exM _ x b => exBlockWhy [.msg x] b
  | .exT i b => exBlockWhy [.time i] b

/-- `guardedWhy` of a block of universals with the variables `vs` so far (`Seed.allBlockB`). -/
def allBlockWhy (vs : List Seed.Binder) : TraceFormula Sig → Option String
  | .allM _ x b => allBlockWhy (vs ++ [.msg x]) b
  | .allT i b => allBlockWhy (vs ++ [.time i]) b
  | .imp a b => ((blockWhy vs a).orElse fun _ => restWhy a).orElse fun _ => guardedWhy b
  | _ => some s!"the block of universals over {andList (vs.map binderText)} is not followed by \
      an implication"

/-- `guardedWhy` of a block of existentials with the variables `vs` so far
(`Seed.exBlockB`). -/
def exBlockWhy (vs : List Seed.Binder) : TraceFormula Sig → Option String
  | .exM _ x b => exBlockWhy (vs ++ [.msg x]) b
  | .exT i b => exBlockWhy (vs ++ [.time i]) b
  | φ@(.and a b) => ((blockWhy vs φ).orElse fun _ => restWhy a).orElse fun _ => restWhy b
  | φ@.tt | φ@.ff | φ@(.action _ _) | φ@(.tLt _ _) | φ@(.tEq _ _) | φ@(.mEq _ _) =>
      blockWhy vs φ
  | φ@(.neg a) => (blockWhy vs φ).orElse fun _ => guardedWhy a
  | φ@(.or a b) | φ@(.imp a b) =>
      ((blockWhy vs φ).orElse fun _ => guardedWhy a).orElse fun _ => guardedWhy b
  | φ@(.allM _ x b) => (blockWhy vs φ).orElse fun _ => allBlockWhy [.msg x] b
  | φ@(.allT i b) => (blockWhy vs φ).orElse fun _ => allBlockWhy [.time i] b

/-- `guardedWhy` of the conjuncts that are no guards (`Seed.restGuardedB`). -/
def restWhy : TraceFormula Sig → Option String
  | .and a b => (restWhy a).orElse fun _ => restWhy b
  | .action _ _ | .tEq _ _ | .mEq _ _ => none
  | .tt | .ff | .tLt _ _ => none
  | .neg a => guardedWhy a
  | .or a b | .imp a b => (guardedWhy a).orElse fun _ => guardedWhy b
  | .allM _ x b => allBlockWhy [.msg x] b
  | .allT i b => allBlockWhy [.time i] b
  | .exM _ x b => exBlockWhy [.msg x] b
  | .exT i b => exBlockWhy [.time i] b

end

/-- **The issue of the witness evaluator on the lemma's negation** (`TraceEval.decidesB`), which
both `LemmaScope` and `CasesScope` ask. -/
def negationIssues (T : GTheory Sig) (φ : TraceFormula Sig) : List ScopeIssue :=
  issueIf (TraceEval.decidesB T (φ.toNNF false)) (orGeneric
    ((undecidedQuantifier T (φ.toNNF false)).toList.map fun (q, x) =>
      { what := s!"the witness evaluator does not decide its negation: it reads no guard of \
          `{x}` in `{showFormula q}`" })
    { what := "the witness evaluator does not decide its negation" })

/-- **The issues of the lemma's own conditions** (`LemmaScope`): it is closed, the witness
evaluator decides its negation, and it is guarded as Tamarin asks of a lemma. -/
def lemmaIssues (T : GTheory Sig) (φ : TraceFormula Sig) : List ScopeIssue :=
  let free := ((φ.toNNF true).freeTermMetas.eraseDups.map fun x => s!"?{x.val}") ++
    ((φ.toNNF true).freeTimeMetas.eraseDups.map fun i => s!"#{i.val}")
  issueIf (φ.toNNF true).closed (orGeneric [{
      what := s!"its formula is not closed: {andList free} \
        {if free.length == 1 then "occurs" else "occur"} free in it" }]
      { what := "its formula is not closed" })
  ++ negationIssues T φ
  ++ issueIf φ.guardedB (orGeneric ((guardedWhy φ).toList.map fun why =>
      { what := s!"it is not guarded as Tamarin asks of a lemma: {why}" })
      { what := "it is not guarded as Tamarin asks of a lemma" })

/-- **The lemma's issues are none exactly where it passes its own conditions** of `LemmaScope`. -/
theorem lemmaIssues_eq_nil_iff (T : GTheory Sig) (φ : TraceFormula Sig) :
    lemmaIssues T φ = [] ↔ (φ.toNNF true).closed = true ∧
      TraceEval.decidesB T (φ.toNNF false) = true ∧ φ.guardedB = true := by
  simp only [lemmaIssues, negationIssues, List.append_eq_nil_iff, issueIf_orGeneric_eq_nil,
    and_assoc]

/-! ## The model -/

/-- **The rules of the model outside the scope**: those but `fr` that conclude a variable or a
fresh name no premise keeps below the symbols where the theory is argument-wise, or below its
union `union` (`GRuleRegistry.argwiseBoundB`).  `[] --> [Out(~x)]` is one: the attacker receives a
name no step drew. -/
def modelIssues (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (union : Option Sig.FunSym := none) :
    List ScopeIssue :=
  issueIf (registry.argwiseBoundB union) <| orGeneric
    ((registry.rules.filter fun lr =>
        !(lr.rule.argwiseBound (registry.theory.keptAt union) ||
          decide (lr = TextbookAttacker.fr Sig))).map fun lr =>
      { what := s!"the rule `{lr.rule.name}` concludes a variable or a fresh name that no premise \
          has below symbols at which the theory is argument-wise"
        more := "as Tamarin's check of a rule's variables asks, every variable of a conclusion \
          but a public one (`$x`) occurs in a premise, and there below such symbols only" })
    { what := "a rule concludes a variable or a fresh name that no premise has below symbols at \
        which the theory is argument-wise" }

theorem modelIssues_eq_nil_iff (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (union : Option Sig.FunSym) :
    modelIssues registry union = [] ↔ registry.argwiseBoundB union = true :=
  issueIf_orGeneric_eq_nil _ _ _

/-! ## The messages -/

/-- **The warning `certify` logs before it searches, and the note its report adds** where the
search ends without a verdict at a leaf with no move, for the lemma `name` (`the lemma `l``, or a
step case of it) with the issues `issues`: `[]` where there is none, so that the lemma is inside
the completeness statements' conditions on it. -/
def scopeMessages (name : String) (issues : List ScopeIssue) : List String :=
  if issues.isEmpty then [] else
  let line := fun (i : ScopeIssue) =>
    s!"- {i.what}{if i.more.isEmpty then "" else s!": {i.more}"}."
  [s!"certify: {name} is outside the completeness statements, which say that `certify` ends \
      with a proof, an attack, or out of fuel:\n" ++ "\n".intercalate (issues.map line) ++
      "\nSo `certify` may end without a verdict on it.  Any verdict it gives is still checked by \
      the kernel.",
    s!"{name} is outside the completeness statements, as the warning before the search says: \
      {(issues.head?.map (·.what)).getD ""}\
      {if issues.length > 1 then s!" (and {issues.length - 1} more, which the warning lists)"
        else ""}"]

/-- **What `certify` checks of a lemma or a step case** whose seed in normal form is `ctx`, over
the theory `T`: the lemma's own conditions, where its formula `φ?` was read (`lemmaIssues` for a
lemma, `negationIssues` alone for a step case of an induction, whose other conditions the
induction's entry refuses a lemma for), and those of the seed (`seedIssues`), whose formulas
`seeded` and `hyps` a reused lemma and an induction hypothesis put into it. -/
def certifyScopeIssues (T : GTheory Sig) (φ? : Option (TraceFormula Sig)) (stepCase : Bool)
    (seeded hyps : List (NNFFormula Sig)) (ctx : Ctx Sig) : List ScopeIssue :=
  let own := match φ? with
    | some φ => if stepCase then negationIssues T φ else lemmaIssues T φ
    | none => []
  own ++ seedIssues T seeded hyps own.isEmpty ctx

/-- The issues as strings, for the tactic, which reads them back compiled (`ScopeIssue.decode`):
each issue's `what`, then its `more`. -/
def ScopeIssue.encode : List ScopeIssue → List String
  | [] => []
  | i :: is => i.what :: i.more :: encode is

/-- The issues `ScopeIssue.encode` wrote. -/
def ScopeIssue.decode : List String → List ScopeIssue
  | w :: m :: rest => { what := w, more := m } :: decode rest
  | _ => []

end Tamalean.Engine.Refutation.Search
