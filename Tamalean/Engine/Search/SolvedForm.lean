module

public import Tamalean.Engine.Syntax.Evaluated
public import Tamalean.Engine.Search.RefutationSearch
public import Tamalean.Engine.Search.WitnessDiagnosis
public import Tamalean.Engine.Normalized.ConstraintEval

/-!
# Attack extraction: what a trace from a leaf is made of

A search that fails ends in leaves it could not close.  A leaf is a set of constraints, and a
trace that realizes it and violates the lemma is an attack.  The construction reads such a trace
off the leaf's constraint graph (`Layout.lean`), as a witness (`Witness.StepD`), which the
witness check (`Witness.check`) then decides.  This module has what the construction and the
solved check (`SolvedCheck.lean`) share:

* **The criteria on a witness.**  `Witness.nonRedundantB` decides the built-in redundancy criteria
  on a witness: pairing, fresh names, the merges, and deconstruction before construction, each
  when the criteria's data (`CriteriaData`) says the criteria include it.  Its soundness is
  `Builtin.nonRedundant_of_nonRedundantB` (`SolvedFormSound.lean`).  A statement over every trace
  needs none of it; a statement over non-redundant traces does.  It decides no criterion that
  belongs to an equational builtin, normal construction or union elements (it does not read the
  data's union symbols), so `certify` proves no statement by a trace over the non-redundant
  traces of a model with such a criterion, and calls no trace an attack on one stated over those
  of a model over multiset union.
* **The certificate** of a leaf: the instances of its steps, its nodes'
  (`Certificate.withNodes`).
* **The valuation** of a leaf (`valuation`): a variable goes to what the context's definitions
  resolve it to (`ctxDefs`, `resolveN`).  A variable they leave open goes to a new fresh name
  when it is fresh-sorted or unsorted, and to a new public name when it is public-sorted
  (`openNames`).  The fresh names lie above every fresh name of the context and the rules.  The
  public names are `A'`, `B'`, …, `AA'`, … in the order of the variables (`publicName`): no
  quoted name of Tamarin contains a prime, so they are distinct from every name a model or a
  lemma read from Tamarin's syntax mentions.  A message variable nothing constrains is thus a
  name of the attacker's own, as in Tamarin (Schmidt's thesis, Theorem 3.36), which he generates
  with `fr` and `gen_fresh` when he needs it.
* **The classes of the slots** (`classReps`, the classes of the context's time equalities) and
  **their order** (`layoutOrder`): depth-first over the context's orderings, a linear extension
  of them when they have no cycle (`layoutOrder_follows`, in
  `Tamalean/Core/Search/LayoutSound.lean`).

Whether a leaf is *solved* is `SolvedCheck.lean`'s to say; what `certify` asks of the two, the
search's plan, or an attack built from one of its open leaves, or the report of its failure, is
at the end of `SearchGoals.lean` (`certifyData`).
-/

@[expose] public section

namespace Tamalean.Core.Witness

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The redundancy criteria, decided on a witness -/

/-- What the criteria read of a step: its rule, its conclusions and its label. -/
structure StepView (Sig : GProtocolSignature) where
  rule : GLawfulProtocolRule Sig
  conclusions : List (GFact Sig)
  label : List (GAction Sig)

/-- The steps of a witness, as the criteria read them. -/
def views (registry : GRuleRegistry Sig) (w : List (StepD Sig)) : List (StepView Sig) :=
  (instances registry w).map fun p =>
    ⟨p.1, conclusionsOf registry.theory p.1 p.2,
      p.1.rule.actions.map (·.evalT registry.theory p.2)⟩

/-- `t` is an application of one of the heads, with its arity. -/
def transparentB (heads : List (Sig.FunSym × Nat)) : Sig.GTerm → Bool
  | .func f args => heads.contains (f, args.length)
  | _ => false

/-- **Pairing**: the step is no `coerce` of a transparent application. -/
def noTransparentCoerceB (heads : List (Sig.FunSym × Nat)) (v : StepView Sig) : Bool :=
  !decide (v.rule = AttackerRules.coerce Sig) || v.conclusions.all fun f => match f with
    | .KU t => !transparentB heads t
    | _ => true

/-- **Fresh names**: the step concludes no `KD` of a term without a fresh name. -/
def kdHasFreshNameB (v : StepView Sig) : Bool :=
  v.conclusions.all fun f => match f with
    | .KD t => !t.freshFree
    | _ => true

/-- The fact is a `KU`. -/
def isKUFact : GFact Sig → Bool
  | .KU _ => true
  | _ => false

/-- The fact is a `KD`. -/
def isKDFact : GFact Sig → Bool
  | .KD _ => true
  | _ => false

/-- The step derives the fact `f`, one of its conclusions: it concludes nothing else and logs
only `KU`. -/
def derivesB (v : StepView Sig) (f : GFact Sig) : Bool :=
  v.conclusions.all (fun g => decide (g = f)) && v.label.all (·.isKU)

/-- **The merges**: the step `b`, after `a`, derives no fact `P` selects that `a` concluded. -/
def mergedPairB (P : GFact Sig → Bool) (a b : StepView Sig) : Bool :=
  b.conclusions.all fun f => !(P f && derivesB b f) || !a.conclusions.contains f

/-- **Deconstruction before construction**: the step `b`, after `a`, concludes no `KD t` when `a`
concluded `KU t`, and concludes `KU t` after `a`'s `KD t` only as a `coerce`, or for a transparent
`t`. -/
def deconstructionFirstPairB (heads : List (Sig.FunSym × Nat)) (a b : StepView Sig) : Bool :=
  a.conclusions.all fun f => match f with
    | .KU t => !b.conclusions.contains (.KD t)
    | .KD t => !b.conclusions.contains (.KU t) || decide (b.rule = AttackerRules.coerce Sig) ||
        transparentB heads t
    | _ => true

/-- Every element is related to every later one. -/
def pairwiseOrderedB {α : Type} (rel : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (rel a) && pairwiseOrderedB rel as

/-- **The built-in redundancy criteria, decided on a witness**: no `coerce` of an application of
a head of `D.transparent`; and, each when `D` says the criteria include it, no `KD` of a term
without a fresh name (`D.freshNames`), no `KU` and no `KD` fact derived twice (`D.kuUnique`,
`D.kdUnique`), and deconstruction before construction (`D.kdBeforeKu`). -/
def nonRedundantB (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Bool :=
  let vs := views registry w
  vs.all (noTransparentCoerceB D.transparent) &&
    (!D.freshNames || vs.all kdHasFreshNameB) &&
    (!D.kuUnique || pairwiseOrderedB (mergedPairB isKUFact) vs) &&
    (!D.kdUnique || pairwiseOrderedB (mergedPairB isKDFact) vs) &&
    (!D.kdBeforeKu || pairwiseOrderedB (deconstructionFirstPairB D.transparent) vs)

/-- **The built-in criteria on single steps, decided on a witness** (the first two conjuncts of
`nonRedundantB`): no `coerce` of an application of a transparent head, and, under fresh names,
no `KD` of a term without a fresh name. -/
def stepLocalB (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Bool :=
  let vs := views registry w
  vs.all (noTransparentCoerceB D.transparent) && (!D.freshNames || vs.all kdHasFreshNameB)

/-- **The built-in criteria between two steps, decided on a witness** (the last three conjuncts
of `nonRedundantB`): no `KU` and no `KD` fact derived twice, and deconstruction before
construction. -/
def betweenStepsB (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Bool :=
  let vs := views registry w
  (!D.kuUnique || pairwiseOrderedB (mergedPairB isKUFact) vs) &&
    (!D.kdUnique || pairwiseOrderedB (mergedPairB isKDFact) vs) &&
    (!D.kdBeforeKu || pairwiseOrderedB (deconstructionFirstPairB D.transparent) vs)

/-- The built-in criteria on a witness are those on single steps and those between steps. -/
theorem nonRedundantB_eq (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (w : List (StepD Sig)) :
    nonRedundantB registry D w = (stepLocalB registry D w && betweenStepsB registry D w) := by
  simp only [nonRedundantB, stepLocalB, betweenStepsB, Bool.and_assoc]

/-- The first pair of steps, with their positions, that `rel` does not relate. -/
def firstUnordered {α : Type} (rel : α → α → Bool) (l : List α) : Option (Nat × Nat) :=
  l.zipIdx.findSome? fun (a, i) =>
    ((l.zipIdx.drop (i + 1)).find? fun (b, _) => !rel a b).map fun (_, j) => (i, j)

/-- **Why a witness is redundant**: the first criterion of `nonRedundantB` it fails, with the
steps; `none` when it passes.  Untrusted: it words messages. -/
def redundancy? (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Option String :=
  let vs := views registry w
  let name := fun (i : Nat) => match vs[i]? with
    | some v => s!"step {natNumeral i} ({v.rule.name})"
    | none => s!"step {natNumeral i}"
  let concl := fun (i : Nat) => match vs[i]? with
    | some v => joinSep ", " (v.conclusions.map toString)
    | none => ""
  match vs.findIdx? (!noTransparentCoerceB D.transparent ·) with
  | some i => some s!"{name i} coerces a transparent application: {concl i}"
  | none =>
  match if D.freshNames then vs.findIdx? (!kdHasFreshNameB ·) else none with
  | some i => some s!"{name i} concludes {concl i}, a term without a fresh name"
  | none =>
  match if D.kuUnique then firstUnordered (mergedPairB isKUFact) vs else none with
  | some (i, j) => some s!"{name j} derives {concl j}, which {name i} concluded"
  | none =>
  match if D.kdUnique then firstUnordered (mergedPairB isKDFact) vs else none with
  | some (i, j) => some s!"{name j} derives {concl j}, which {name i} concluded"
  | none =>
  match if D.kdBeforeKu then firstUnordered (deconstructionFirstPairB D.transparent) vs
    else none with
  | some (i, j) => some s!"{name j} concludes {concl j} after {name i} concluded {concl i}: \
      deconstruction comes before construction"
  | none => none

end Tamalean.Core.Witness

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The certificate -/

/-- **A step's rule instance**: the rule of the step at `slot`, and the patterns its parameters
`⟨0⟩, ⟨1⟩, …` stand for in the context. -/
structure Node (Sig : GProtocolSignature) where
  slot : TimeMetaId
  rule : GLawfulProtocolRule Sig
  params : List Sig.GTermPattern

/-- **The certificate of a leaf**: the instances of its steps. -/
structure Certificate (Sig : GProtocolSignature) where
  nodes : List (Node Sig) := []

/-- The patterns of a rule's parameters `⟨0⟩, ⟨1⟩, …` under `subst`. -/
def paramPatterns (lr : GLawfulProtocolRule Sig) (subst : TermMetaId → Sig.GTermPattern) :
    List Sig.GTermPattern :=
  (List.range (metaCeil (lr.rule.params ++ lr.rule.metas))).map fun k => subst ⟨k⟩

/-- **The certificate with the instances the context's nodes give**: a node (`Constraint.node`)
is a step's rule and its instance, so each is a node of the certificate, oldest first (a context
grows at its head), after those the certificate has.  Every step a reduction adds is a node, so
the instances of a leaf's steps are its nodes'.  The conditions of the solved check and the
construction read every other fact of a node through the context's expansion (`readCtx`), and
its instance from here. -/
def Certificate.withNodes (cert : Certificate Sig) (ctx : Ctx Sig) : Certificate Sig :=
  { cert with
    nodes := cert.nodes ++ (ctx.filterMap fun c => match c with
      | .node s n => some ⟨s, n.rule, paramPatterns n.rule n.σ⟩
      | _ => none).reverse }

/-- **The certificate of an open leaf**: none of its own; the instances of its steps are its
nodes' (`Certificate.withNodes`). -/
def certificate (_registry : GRuleRegistry Sig)
    (_leaf : OpenLeaf Sig) : Except String (Certificate Sig) :=
  .ok {}

/-! ## The valuation -/

/-- The public names of a term. -/
def termConsts {TSig : GTermSignature} : GTerm TSig → List String
  | .fresh _ => []
  | .const c => [c]
  | .func _ args => args.attach.flatMap fun ⟨a, _⟩ => termConsts a

/-- The public names of a pattern. -/
def patConsts {TSig : GTermSignature} : GTermPattern TSig → List String
  | .metaVar _ | .fresh _ => []
  | .const c => [c]
  | .func _ args => args.attach.flatMap fun ⟨a, _⟩ => patConsts a

/-- The term patterns of a fact pattern. -/
def factArgs : GFactPattern Sig → List Sig.GTermPattern
  | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  | .ProtoFact _ args => args

/-- The term patterns of an action pattern. -/
def actionArgs : GActionPattern Sig → List Sig.GTermPattern
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

/-- The term patterns of a formula. -/
def formulaArgs : NNFFormula Sig → List Sig.GTermPattern
  | .tt | .ff => []
  | .atom _ (.action A _) => actionArgs A
  | .atom _ (.mEq a b) => [a, b]
  | .atom _ _ => []
  | .and a b | .or a b => formulaArgs a ++ formulaArgs b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => formulaArgs a

/-- The term patterns of a constraint. -/
def constraintArgs : Constraint Sig → List Sig.GTermPattern
  | .formula φ => formulaArgs φ
  | .termCondition (.isFresh t) | .termCondition (.isConst t) => [t]
  | .node _ n => n.rule.rule.params.map n.σ
  | .edge _ _ _ _ | .chain _ _ _ _ => []
  | .irreducible p | .irreducibleAC p => [p]

/-- The term patterns of a rule. -/
def ruleArgs (lr : GLawfulProtocolRule Sig) : List Sig.GTermPattern :=
  lr.rule.premises.flatMap factArgs ++ lr.rule.actions.flatMap actionArgs
    ++ lr.rule.conclusions.flatMap factArgs

/-- The letter `A` moved on by `k`: `A`, …, `Z` for `k` below 26. -/
def columnLetter (k : Nat) : Char := Char.ofNat (65 + k)

/-- **The letters of the column name of `n`**, in the order of a spreadsheet's columns: `A`, …,
`Z`, `AA`, `AB`, …, `ZZ`, `AAA`, … (bijective base 26: the letters `A` to `Z` stand for the
digits 1 to 26).  The function recurses on `fuel`, of which `n + 1` is enough, so that the kernel
can evaluate it. -/
def columnLetters : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n =>
      if n < 26 then [columnLetter n]
      else columnLetters fuel (n / 26 - 1) ++ [columnLetter (n % 26)]

/-- **The name the construction gives the `i`-th open public variable**: the column name of `i`
followed by a prime, `A'`, …, `Z'`, `AA'`, `AB'`, ….  No quoted name of Tamarin contains a prime,
since its lexer reads `'…'` up to the next prime or newline, and the `.spthy` reader scans the same
way; so a name the construction gives is none that a model or a lemma read from a file mentions.
Two indices get two names (`SolvedForm.publicName_injective`), and each has a prime, which the
test `unprimedName` reads (`Tamalean/Engine/Syntax/Names.lean`). -/
def publicName (i : Nat) : String :=
  String.ofList (columnLetters (i + 1) i ++ ['\''])

/-- **The names of the variables a leaf's definitions leave open**: a public name if the context
sorts the variable public (`publicVars`), a fresh name otherwise.  The fresh name of `?m` is
`~(b + m)`, with `b` above every fresh name of the context and the rules.  The construction gives
it the leaf itself (`valuation registry X`), not its expansion, so that `b` is above the fresh
names of the nodes' instances too, whose facts the expansion does not list; the definitions and
the public variables are the expansion's either way.  The `i`-th variable the
context sorts public, in the order of `publicVars`, gets the `i`-th primed name (`publicName`):
`A'`, `B'`, and so on.  The names are not tested against those of the context and the rules: they
are distinct from every name without a prime, which is every name a model and a lemma read from
Tamarin's syntax can mention, and which the scope of the completeness statements asks of the rules
and the seed (`Search.ModelScope.names`, `Search.SeedScope.names`). -/
def openNames (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Sig.TermValuation :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let pats := ctx.flatMap constraintArgs ++ registry.rules.flatMap ruleArgs
  let base := pats.foldl (fun b p => max b p.freshCeil) 0
  let pub := publicVars defs n ctx
  fun m =>
    match pub.idxOf? m.val with
    | some i => .const (publicName i)
    | none => .fresh (base + m.val)

/-- **The valuation of a leaf**: a metavariable goes to what the context's definitions resolve
it to, and a variable they leave open to a name of its own (`openNames`). -/
def valuation (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Sig.TermValuation :=
  let defs := ctxDefs registry.theory ctx
  let θ := openNames registry ctx
  fun m => (resolveN defs (defs.length + 1) (.metaVar m)).eval θ


/-! ## The slots: classes and order

The classes are the checker's (`slotClasses`, `classRep`, in `SlotClasses.lean`), whose cycle
closer reads the same orderings between them (`classOrderings`). -/

/-- The pattern of a rule's parameter `m` at the instance `n`. -/
def Node.inst (n : Node Sig) (m : TermMetaId) : Sig.GTermPattern :=
  n.params.getD m.val (.metaVar m)

/-- **The slots a constraint names**: the free slots of a formula (`NNFFormula.freeTimeMetas`),
and the slots of a step, a fact, an edge or a chain.  The slots a formula binds are none. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.freeSlots : Constraint Sig → List TimeMetaId
  | .formula φ => φ.freeTimeMetas
  | c => c.timeMetas

/-- **The classes of the slots of a context**, each as the least slot of the class in the table
`cls` (`slotClasses`), in order: one for every slot a constraint of the context names
(`Constraint.freeSlots`). -/
def classReps (ctx : Ctx Sig) (cls : List (Nat × Nat)) : List Nat :=
  sortLE ((ctx.flatMap Constraint.freeSlots).map fun t => classRep cls t.val).eraseDups

/-- The orderings of a context, between classes, each once. -/
def classEdges (ctx : Ctx Sig) : List (Nat × Nat) :=
  (classOrderings ctx).eraseDups

/-- Depth-first, the class `r` after the classes ordered before it. -/
def visit (edges : List (Nat × Nat)) : Nat → Nat → List Nat → List Nat
  | 0, _, order => order
  | fuel + 1, r, order =>
      if order.contains r then order
      else
        let before := sortLE ((edges.filter (·.2 == r)).map (·.1))
        let order := before.foldl (fun order p => visit edges fuel p order) order
        if order.contains r then order else order ++ [r]

/-- **The order of the classes**: depth-first from those nothing comes after, least slot first,
each after the classes the context orders before it.  A linear extension of the orderings when
they have no cycle (`layoutOrder_follows`, in `Tamalean/Core/Search/LayoutSound.lean`). -/
def layoutOrder (reps : List Nat) (edges : List (Nat × Nat)) : List Nat :=
  let sinks := reps.filter fun r => !edges.any (·.1 == r)
  (sinks ++ reps).foldl (fun order r => visit edges (reps.length + 1) r order) []

/-! ## Steps, as the criteria read them -/

/-- The step `st` of the rule `r` as the criteria read it (`views`): its rule, its conclusions
and its label. -/
def stepView (T : GTheory Sig) (r : GLawfulProtocolRule Sig) (st : StepD Sig) : StepView Sig :=
  ⟨r, conclusionsOf T r st.valuation, r.rule.actions.map (·.evalT T st.valuation)⟩

/-- The step at position `k` of the witness `w`, with its rule. -/
def stepRuleAt? (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (k : Nat) :
    Option (GLawfulProtocolRule Sig × StepD Sig) :=
  w[k]?.bind fun st => registry.rules[st.rule]?.map (·, st)

/-- The nesting bound of the reading of a `KU` (`kuStanding`): no leaf of the corpus comes near
it. -/
def ensureFuel : Nat := 64

end Tamalean.Core.Refutation.SolvedForm
