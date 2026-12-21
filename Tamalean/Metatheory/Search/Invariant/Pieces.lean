module

import Tamalean.Metatheory.Search.ReachedSound
public import Tamalean.Engine.Search.Reachable
import Tamalean.Metatheory.Normalized.DeconChain
import Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import Tamalean.Metatheory.Proof.Checker.KdChainsSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
public import Tamalean.Metatheory.Proof.Checker.SubstituteSlotSound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
public import Tamalean.Metatheory.Normalized.Nesting
public import Tamalean.Metatheory.Theory.VariantsSound
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# The invariants of the contexts the checker reaches, piece by piece

Every invariant of the contexts the checker reaches (`Reached`) says that each constraint of a
context is good in it, where goodness only grows with the context, and constrains only some kinds
of constraints (`LocalInv`).  Every case of a reduction in the scope is a few **pieces** in front
of the context (`Piece`): a part of a formula, equations, time atoms, a step of a rule with its
premises exploited, an edge, a chain, a case of a graph source, and a few more.  Each piece is
its construction data, the arguments of the function the checker builds it with (`Piece.denote`),
and what the checker read them off (`Piece.Fits`): the formula of the context it is a part of, the
premise or action a rule's pattern was unified with, the chain it continues.  The reduction that
rewrites the whole context, the substitution of a definition, is an exception (`Rewritten`), and
the four reductions of an equational theory that drop a constraint and put in front what implies
it are the other (`Replaced`).

The checker writes what a case adds, and what a substitution changes, in normal form, so a case
is the case of its pieces or of the substitution with each constraint as it is or in normal form
(`Respelled`).  So an invariant is kept by every reduction, over every carrier, once it is kept by
every piece (`Piece.Keeps`), by the substitution of a definition (`LocalInv.Rewrites`), by the
replacements (`LocalInv.Replaces`) and respelled (`LocalInv.Respells`): `ReductionCase.holds`, and
`Reached.holds` in `Replacements.lean`; `Decompositions.lean` has the
lemma per reduction that each of its cases is so (the reduction's decomposition), and
`Replacements.lean` those of the replacements.  A piece that writes no constraint of the kinds an invariant
constrains keeps it for free (`Piece.keeps_of_framed`, the frame rule): the kinds are the
categories (`Category`), and a piece writes the categories `Piece.cats` lists
(`Piece.cats_spec`).  An invariant that reads only the graph of a context, its nodes' slots and
rules, its edges and chains, is kept by the substitution for free too
(`LocalInv.Rewrites.of_shape`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Categories -/

/-- **A kind of constraint**: equations, negated or not; actions, observed or negated; orderings and
equalities of time points; every other formula; sort conditions; nodes; edges; chains;
normal-form conditions; and the last position.  Atoms are apart from
the other formulas: no binder and no universal is an atom. -/
inductive Category where
  | equation | action | time | formula | sort | node | edge | chain | normal | last | solved
  deriving DecidableEq, Repr

/-- Every category. -/
def Category.all : List Category :=
  [.equation, .action, .time, .formula, .sort, .node, .edge, .chain, .normal, .last, .solved]

theorem Category.mem_all (k : Category) : k ∈ Category.all := by
  cases k <;> simp [Category.all]

/-- The category of a constraint. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.cat : Constraint Sig → Category
  | .formula (.atom _ (.mEq _ _)) => .equation
  | .formula (.atom _ (.action _ _)) => .action
  | .formula (.atom _ (.tLt _ _)) | .formula (.atom _ (.tEq _ _)) => .time
  | .formula _ => .formula
  | .termCondition _ => .sort
  | .node _ _ => .node
  | .edge _ _ _ _ => .edge
  | .chain _ _ _ _ => .chain
  | .irreducible _ | .irreducibleAC _ => .normal
  | .last _ => .last
  | .solved _ => .solved

theorem cat_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).cat = .equation ∨ (Constraint.formula φ).cat = .action ∨
      (Constraint.formula φ).cat = .time ∨ (Constraint.formula φ).cat = .formula := by
  cases φ with
  | atom b a => cases a <;> simp [Constraint.cat]
  | _ => simp [Constraint.cat]

theorem cat_atom (b : Bool) (a : FormulaAtom Sig) :
    (Constraint.formula (.atom b a)).cat = .equation ∨
      (Constraint.formula (.atom b a)).cat = .action ∨
      (Constraint.formula (.atom b a)).cat = .time := by
  cases a <;> simp [Constraint.cat]

/-- A formula is an equation, an action, a time atom or another formula. -/
theorem formula_cats (φ : NNFFormula Sig) (k : Category) (hk : (Constraint.formula φ).cat = k) :
    (k == .equation || k == .action || k == .time || k == .formula) = true := by
  subst hk
  rcases cat_formula φ with h | h | h | h <;> simp [h]

/-! ## An invariant -/

/-- **An invariant of the contexts the checker reaches**: every constraint of a context is good in
the context (`Holds`).  Goodness only grows with the context, and a constraint outside the
categories the invariant constrains is good. -/
structure LocalInv (Sig : GProtocolSignature) where
  /-- The constraint is good in the context. -/
  Good : Ctx Sig → Constraint Sig → Prop
  /-- Goodness only grows with the context. -/
  mono : ∀ {C C' : Ctx Sig} {c : Constraint Sig}, Good C c → C ⊆ C' → Good C' c
  /-- The categories the invariant constrains. -/
  cats : Category → Bool
  /-- A constraint of another category is good. -/
  off : ∀ {C : Ctx Sig} {c : Constraint Sig}, cats c.cat = false → Good C c

/-- **The invariant holds of the context**: each of its constraints is good in it. -/
def LocalInv.Holds (I : LocalInv Sig) (ctx : Ctx Sig) : Prop := ∀ c ∈ ctx, I.Good ctx c

/-- **Constraints that are good in the context with them keep the invariant.** -/
theorem LocalInv.holds_append (I : LocalInv Sig) {X ctx : Ctx Sig} (h : I.Holds ctx)
    (hX : ∀ d ∈ X, I.Good (X ++ ctx) d) : I.Holds (X ++ ctx) := fun c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · exact hX c hc
  · exact I.mono (h c hc) fun _ hd => List.mem_append_right _ hd

/-- **The conjunction of two invariants**: both goodnesses, in the categories of either. -/
def LocalInv.and (I J : LocalInv Sig) : LocalInv Sig where
  Good C c := I.Good C c ∧ J.Good C c
  mono h hC := ⟨I.mono h.1 hC, J.mono h.2 hC⟩
  cats k := I.cats k || J.cats k
  off h := by
    simp only [Bool.or_eq_false_iff] at h
    exact ⟨I.off h.1, J.off h.2⟩

theorem LocalInv.holds_and {I J : LocalInv Sig} {ctx : Ctx Sig} :
    (I.and J).Holds ctx ↔ I.Holds ctx ∧ J.Holds ctx :=
  ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
    fun h c hc => ⟨h.1 c hc, h.2 c hc⟩⟩

/-- **An invariant of nodes**: a node `n` at `#s` is good in `C` where `P C s n`, which only grows
with the context.  It constrains nodes. -/
def LocalInv.ofNodes (P : Ctx Sig → TimeMetaId → Node Sig → Prop)
    (mono : ∀ {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}, P C s n → C ⊆ C' → P C' s n) :
    LocalInv Sig where
  Good C c := ∀ s n, c = .node s n → P C s n
  mono h hC s n hc := mono (h s n hc) hC
  cats k := k == .node
  off {_ c} h s n hc := by subst hc; simp [Constraint.cat] at h

/-- **An invariant of formulas**: a formula is good where it passes the test `ok`, whatever the
context, and every atom passes it.  It constrains formulas, which are apart from atoms. -/
def LocalInv.ofFormulas (ok : NNFFormula Sig → Bool) (hatom : ∀ b a, ok (.atom b a) = true) :
    LocalInv Sig where
  Good _ c := ∀ φ, c = .formula φ → ok φ = true
  mono h _ := h
  cats k := k == .formula
  off {_ c} h φ hc := by
    subst hc
    cases φ with
    | atom b a => exact hatom b a
    | _ => simp [Constraint.cat] at h

/-! ## Pieces -/

/-- **The existential `φ` holds wherever `C` says what its instance needs**: under every valuation
that realizes the formulas of `C` less nested than `φ` and the sort conditions of `C`.  What the
record of an opened existential (`Constraint.solved`) stands for: its opening put the instance and
the witness's sort into the context, and every reduction keeps what they say. -/
def SolvedBy (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (C : Ctx Sig) (φ : NNFFormula Sig) : Prop :=
  ∀ (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
    (∀ ψ, Constraint.formula ψ ∈ C → ψ.nesting < φ.nesting →
      ψ.evalT registry.theory dt tv iv) →
    (∀ d, Constraint.termCondition d ∈ C → d.evalT registry.theory tv) →
    φ.evalT registry.theory dt tv iv

theorem SolvedBy.mono {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {C C' : Ctx Sig} {φ : NNFFormula Sig}
    (h : SolvedBy registry C φ) (hC : C ⊆ C') : SolvedBy registry C' φ :=
  fun dt tv iv hf hs => h dt tv iv (fun ψ hψ hn => hf ψ (hC hψ) hn) fun d hd => hs d (hC hd)

/-- **`ψ` is a conjunct or a disjunct of `φ`.** -/
inductive PartOf : NNFFormula Sig → NNFFormula Sig → Prop
  | andL {a b : NNFFormula Sig} : PartOf a (.and a b)
  | andR {a b : NNFFormula Sig} : PartOf b (.and a b)
  | orL {a b : NNFFormula Sig} : PartOf a (.or a b)
  | orR {a b : NNFFormula Sig} : PartOf b (.or a b)

/-- **The pieces a case is built of**, each as the data the checker builds it from. -/
inductive Piece (Sig : GProtocolSignature) where
  /-- The conjunct or disjunct `ψ` of the context's formula `φ`. -/
  | part (φ ψ : NNFFormula Sig)
  /-- The body of the context's `∃#bound. body`, with `#bound` renamed to the new slot `#p`
  (`openExistsGeneral`). -/
  | openSlot (bound : TimeMetaId) (body : NNFFormula Sig) (p : TimeMetaId)
  /-- The atom `a` of sign `b` of the conjunction `body` of the context's `∃#bound. body`, with
  `#bound` renamed to the new slot `#p` (`conjSignedAtoms`). -/
  | openAtom (bound : TimeMetaId) (body : NNFFormula Sig) (p : TimeMetaId) (b : Bool)
      (a : FormulaAtom Sig)
  /-- The body of the context's `∃x:s. body`, with `x` renamed to the new `?k`, and the sort of
  `?k` (`sortConditions`). -/
  | openMsg (s : VarSort) (x : TermMetaId) (body : NNFFormula Sig) (k : TermMetaId)
  /-- The residual `ψ` of the context's formula `φ` instantiated at the plan's bindings `σ` and
  `ρ` (`instantiateE`), which pass the tests of the scope (`Reached`). -/
  | inst (φ : NNFFormula Sig) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
      (ψ : NNFFormula Sig)
  /-- The equations of the pairs `E`, or with `b = false` their negations. -/
  | eqs (b : Bool) (E : List (Sig.GTermPattern × Sig.GTermPattern))
  /-- `#i` before `#j`. -/
  | before (i j : TimeMetaId)
  /-- `#i` and `#j` are one time point (`Constraint.eqIdx`). -/
  | same (i j : TimeMetaId)
  /-- The context's action `A` at `#p`, with `src` rewritten into `dst`. -/
  | rewritten (A : GActionPattern Sig) (src dst : Sig.GTermPattern) (p : TimeMetaId)
  /-- `KU t` logged at the new slot `#p`, before `#j`. -/
  | logged (t : Sig.GTermPattern) (p j : TimeMetaId)
  /-- A step of the rule `lr` at `#p` for a goal: the node of the instance the unification `u` of
  one of the rule's patterns with the goal gives, renamed above `off`, with its side conditions and
  actions, the equations the unification kept (`unifiedRuleBody`), and its premises exploited at
  slots from `base` (`withExploit`). -/
  | step (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat) (p : TimeMetaId) (base : Nat)
  /-- A step of the rule `lr` at `#d`, recorded as its node (`stepRecord`), at the instance the
  unification `u` gives, renamed above `off`, its premises exploited at slots from
  `base`, and the equations the unification kept. -/
  | recorded (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat) (d : TimeMetaId)
      (base : Nat)
  /-- A step of `coerce` at `#j` that turns the `KD` of `t` into its `KU` (`coerceAtSlot`). -/
  | coerce (t : Sig.GTermPattern) (j : TimeMetaId)
  /-- The edge from conclusion `k` of `#s` to premise `l` of `#t`. -/
  | edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
  /-- The chain from the conclusion of `#d` to premise `l` of `#t`. -/
  | chain (d t : TimeMetaId) (l : Nat)
  /-- The case `leaf` of the graph source `g` at the use `u`, renamed above the supply `next`,
  without the goal's constraints (`GraphSource.caseAt`): an entry of a source table as a graph
  source (`SourceEntry.toGraphSource`), or any other source. -/
  | imported (g : GraphSource Sig) (next : Supply) (u : EntryUse Sig) (leaf : Ctx Sig)
  /-- The record that the context's existential `φ` is opened (`Constraint.solved`), next to its
  instance. -/
  | solved (φ : NNFFormula Sig)
  /-- The normal-form condition `c`: of a variant's case (`Reduction.variants`), or of a
  construction node's conclusion (`Reduction.constructionNormal`). -/
  | normal (c : Constraint Sig)

/-- **The constraints of a piece**, as the checker builds them from its data. -/
def Piece.denote (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] :
    Piece Sig → Ctx Sig
  | .part _ ψ => [.formula ψ]
  | .openSlot bound body p =>
      [.formula (body.subst (fun y => .metaVar y) fun j => if j = bound then p else j)]
  | .openAtom bound _ p b a => [.formula (.atom b (a.renameSlot bound p))]
  | .openMsg s x body k => .formula (body.subst (openMsgSubst x k) id) :: sortConditions s k
  | .inst _ _ _ ψ => [.formula ψ]
  | .eqs b E => E.map fun e => .formula (.atom b (.mEq e.1 e.2))
  | .before i j => [Constraint.ltIdx i j]
  | .same i j => [Constraint.eqIdx i j]
  | .rewritten A src dst p => [Constraint.observed (A.replaceP src dst) p]
  | .logged t p j => [Constraint.observed (.KU t) p, Constraint.ltIdx p j]
  | .step lr u off p base => withExploit registry (unifiedRuleBody lr u off p) base
  | .recorded lr u off d base =>
      withExploit registry (stepRecord lr (u.1.toSubstOffset off) d) base ++ u.equations off
  | .coerce t j => [.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => t)]
  | .edge s k t l => [.edge s k t l]
  | .chain d t l => [.chain d 0 t l]
  | .imported g next u leaf => (g.kept leaf).map (g.renameAt next u)
  | .solved φ => [.solved φ]
  | .normal c => [c]

/-- **The condition the checker marks a construction node's conclusion with is a normal-form
condition.** -/
theorem constructionNormalAt?_cat {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {syms symsAC : List Sig.FunSym}
    {ctx : Ctx Sig} {s : TimeMetaId} {c : Constraint Sig}
    (h : constructionNormalAt? registry syms symsAC ctx s = some c) : c.cat = .normal := by
  unfold constructionNormalAt? at h
  obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at hd
  all_goals cases hd
  unfold constructionCondition
  split <;> rfl

/-- **The categories a piece writes** (`Piece.cats_spec`). -/
def Piece.cats : Piece Sig → Category → Bool
  | .part _ _, k | .openSlot _ _ _, k | .inst _ _ _ _, k =>
      k == .equation || k == .action || k == .time || k == .formula
  | .openAtom _ _ _ _ _, k => k == .equation || k == .action || k == .time
  | .openMsg _ _ _ _, k => k == .equation || k == .action || k == .time || k == .formula ||
      k == .sort
  | .eqs _ _, k => k == .equation
  | .before _ _, k | .same _ _, k => k == .time
  | .rewritten _ _ _ _, k => k == .action
  | .logged _ _ _, k => k == .action || k == .time
  | .step _ _ _ _ _, k => k == .node || k == .sort || k == .action || k == .time ||
      k == .equation || k == .edge
  | .recorded _ _ _ _ _, k => k == .node || k == .sort || k == .action || k == .time ||
      k == .equation || k == .edge
  | .coerce _ _, k => k == .node
  | .edge _ _ _ _, k => k == .edge
  | .chain _ _ _, k => k == .chain
  | .imported _ _ _ _, _ => true
  | .solved _, k => k == .solved
  | .normal _, k => k == .normal

/-! ## What the checker read a piece's data off -/

/-- The pattern `t` after the definitions of the context `ctx` (`ctxDefs`), as the checker reads
patterns that it compares or decomposes. -/
def afterDefs (T : GTheory Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern) : Sig.GTermPattern :=
  resolveN (ctxDefs T ctx) ((ctxDefs T ctx).length + 1) t

/-- **The context logs `KU w` at `#j`**: as it is, or after the definitions of the context's
expansion, as the eager splitting and the ordering of a `KD` before a `KU` read it. -/
def KULoggedAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (w : Sig.GTermPattern)
    (j : TimeMetaId) : Prop :=
  Constraint.observed (.KU w) j ∈ ctx.expand ∨
    logsKUAfter (afterDefs registry.theory ctx.expand) ctx.expand
      (afterDefs registry.theory ctx.expand w) j = true

/-- **A split by the variants of an application, as the checker reads it** in the context `ctx`
(`checkVariantsReduction`): `l` is a side of an equation of the context with `r`, or `r` itself;
the two pass the shape tests of the scope, as `Reached` asks of the data; `l` resolves after the
context's definitions to `f(args)`; and `V` is the table of `f`'s variants. -/
def VariantSplit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (l r : Sig.GTermPattern)
    (f : Sig.FunSym) (args : List Sig.GTermPattern) (V : SymbolVariants Sig.toGTermSignature) :
    Prop :=
  (l = r ∨ (l, r) ∈ ctxEqPairs registry.theory ctx ∨ (r, l) ∈ ctxEqPairs registry.theory ctx) ∧
    (Reduction.variants l r).dataPasses ShapeTest.scope = true ∧
    resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l =
      .func f args ∧
    variantsOf registry.theory f args.length = some V

/-- **The equations of a variant's case**, with new metavariables from `k` on: of the arguments
with the variant's argument patterns, those that are not one pattern, and its side equations. -/
def variantEqs (T : GTheory Sig) (k : Nat) (args : List Sig.GTermPattern)
    (c : Variant Sig.toGTermSignature) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  (args.zip (c.args.map (·.subst (variantSubst T k c.args args)))).filter
      (fun ap => !decide (ap.1 = ap.2)) ++
    c.eqs.map fun e => (e.1.subst (variantSubst T k c.args args),
      e.2.subst (variantSubst T k c.args args))

/-- **Where the pairs of equations come from**, in the context `ctx`. -/
inductive EqsFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    Bool → List (Sig.GTermPattern × Sig.GTermPattern) → Prop
  /-- The arguments of the two sides of the context's equation `l = r`, two applications of one
  symbol as they are or after the context's definitions (`decomposeTermEq`). -/
  | args {l r : Sig.GTermPattern} {f : Sig.FunSym} {as bs : List Sig.GTermPattern} :
      (Constraint.eqTerm l r ∈ ctx ∨ Constraint.eqTerm r l ∈ ctx) →
      (l = .func f as ∧ r = .func f bs ∨
        afterDefs registry.theory ctx l = .func f as ∧
          afterDefs registry.theory ctx r = .func f bs) →
      EqsFrom registry ctx true (as.zip bs)
  /-- The context's equation `l = r` after its definitions (`decomposeResolved`). -/
  | resolved {l r : Sig.GTermPattern} :
      (Constraint.eqTerm l r ∈ ctx ∨ Constraint.eqTerm r l ∈ ctx) →
      EqsFrom registry ctx true
        [(afterDefs registry.theory ctx l, afterDefs registry.theory ctx r)]
  /-- The equations of a case of the split of the context's equation `l = r`, after its
  definitions, at a union (`splitAtoms`, `unionSplit`). -/
  | union {l r : Sig.GTermPattern} {fresh pub : List TermMetaId}
      {Es : List (List (Sig.GTermPattern × Sig.GTermPattern))}
      {E : List (Sig.GTermPattern × Sig.GTermPattern)} :
      (l, r) ∈ ctxEqPairs registry.theory ctx →
      unionSplit registry.theory fresh pub (afterDefs registry.theory ctx l)
        (afterDefs registry.theory ctx r) = some Es → E ∈ Es → EqsFrom registry ctx true E
  /-- Pairs of metavariables (`splitEq`, `splitAtoms`). -/
  | names {b : Bool} {E : List (Sig.GTermPattern × Sig.GTermPattern)} :
      (∀ e ∈ E, (∃ x, e.1 = .metaVar x) ∧ ∃ y, e.2 = .metaVar y) → EqsFrom registry ctx b E
  /-- The arguments at one position of the premises of two nodes of the context
  (`injectiveMono`, at a constant position of an injective fact). -/
  | premiseArgs {i j : TimeMetaId} {l l' p : Nat} {n m : Node Sig} {P Q : GFactPattern Sig}
      {s t : Sig.GTermPattern} :
      n ∈ nodesAt ctx i → n.premise? l = some P → m ∈ nodesAt ctx j → m.premise? l' = some Q →
      P.argAt p = some s → Q.argAt p = some t → EqsFrom registry ctx true [(s, t)]
  /-- The parameters of the pairs of nodes the context records at `#s` and `#t` (`nodeEq`). -/
  | params {s t : TimeMetaId} :
      EqsFrom registry ctx true
        ((nodePairs ctx s t).flatMap fun p => p.1.paramEquations p.2).eraseDups
  /-- The arguments of an action `a` of the first node at `#s` and of the action `A` the context
  observes there, those that differ (`solveAction` at a node). -/
  | actions {s : TimeMetaId} {n : Node Sig} {a A : GActionPattern Sig}
      {E : List (Sig.GTermPattern × Sig.GTermPattern)} :
      (nodesAt ctx s).head? = some n → a ∈ n.actionsN registry.theory →
      Constraint.observed A s ∈ ctx.expand →
      actionArgEquations a A = some E → EqsFrom registry ctx true (E.filter fun e => e.1 != e.2)
  /-- The parts of the `KD` conclusion `a` at the start and the `KD` premise `w` at the end of
  the context's chain after its definitions (`unifyParts`), where the chain ends. -/
  | ends {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} {a w : Sig.GTermPattern}
      {E : List (Sig.GTermPattern × Sig.GTermPattern)} :
      Constraint.chain s k t l ∈ ctx →
      ((nodesAt ctx s).head?).bind (·.conclusionN? registry.theory k) = some (.KD a) →
      ((nodesAt ctx t).head?).bind (·.premiseN? registry.theory l) = some (.KD w) →
      unifyParts registry.theory (afterDefs registry.theory ctx a)
        (afterDefs registry.theory ctx w) = some E →
      EqsFrom registry ctx true E
  /-- The arguments of two patterns the context says are normal forms, applications of one
  symbol (`irreducibleEq`). -/
  | irreducible {f : Sig.FunSym} {as bs : List Sig.GTermPattern} :
      Constraint.irreducible (.func f as) ∈ ctx → Constraint.irreducible (.func f bs) ∈ ctx →
      EqsFrom registry ctx true (as.zip bs)
  /-- The equations of the case `c` of a split by variants (`variantEqs`). -/
  | variant {l r : Sig.GTermPattern} {f : Sig.FunSym} {args : List Sig.GTermPattern}
      {V : SymbolVariants Sig.toGTermSignature} {c : Variant Sig.toGTermSignature} {k : Nat} :
      VariantSplit registry ctx l r f args V → c ∈ V.cases →
      EqsFrom registry ctx true (variantEqs registry.theory k args c)
  /-- The equation of the result of the case `c` of a split by variants with the other side. -/
  | variantResult {l r : Sig.GTermPattern} {f : Sig.FunSym} {args : List Sig.GTermPattern}
      {V : SymbolVariants Sig.toGTermSignature} {c : Variant Sig.toGTermSignature} {k : Nat} :
      VariantSplit registry ctx l r f args V → c ∈ V.cases →
      EqsFrom registry ctx true [(c.result.subst (variantSubst registry.theory k c.args args), r)]
  /-- Two atoms `u` and `v` of the sides of the context's equation `l = r` after its definitions,
  in a group the carrier records (`groupAtomsOf`): their equation, or the equations of their
  arguments where both are applications of one symbol (`atomEquations`), or with `b = false`
  their negated equation (`splitGroupAtoms`). -/
  | groupAtoms {l r u v : Sig.GTermPattern} {b : Bool}
      {E : List (Sig.GTermPattern × Sig.GTermPattern)} :
      (Constraint.eqTerm l r ∈ ctx ∨ Constraint.eqTerm r l ∈ ctx) →
      groupAtomsOf registry.theory (afterDefs registry.theory ctx l)
        (afterDefs registry.theory ctx r) u v = true →
      (E = [(u, v)] ∨ ∃ f as bs, u = .func f as ∧ v = .func f bs ∧ E = as.zip bs) →
      EqsFrom registry ctx b E
  /-- The definition of `?x` by a new metavariable `?k` times `s`, by the operation `f` of a group
  the carrier records, where the data of the change of variables pass the shape tests of the scope
  (`changeVar`). -/
  | changeVar {x k : TermMetaId} {f : Sig.FunSym} {s : Sig.GTermPattern} :
      (Reduction.changeVar x f s).dataPasses ShapeTest.scope = true →
      EqsFrom registry ctx true [(.metaVar x, .func f [.metaVar k, s])]

/-- **Where a normal-form condition of a piece comes from**, in the context `ctx`: a normal-form
pattern of the case `c` of a split by variants.  The condition on a construction node's conclusion
is no piece: its reduction is a case of its own (`Marked`), which the search takes only in a plan
that closes the leaf. -/
inductive NormalFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Constraint Sig → Prop
  | variant {l r : Sig.GTermPattern} {f : Sig.FunSym} {args : List Sig.GTermPattern}
      {V : SymbolVariants Sig.toGTermSignature} {c : Variant Sig.toGTermSignature} {k : Nat}
      {p : Sig.GTermPattern} :
      VariantSplit registry ctx l r f args V → c ∈ V.cases → p ∈ c.normal →
      NormalFrom registry ctx (.irreducible (p.subst (variantSubst registry.theory k c.args args)))

/-- **The goal a step of a rule is for**, in the context `ctx` with the supply `next`: premise `l`
of the first node at `#t`, which conclusion `k` of the rule is unified with, at the new slot
`#p` (`solvePremise`); or the action `A` the context observes at `#p`, a slot without a node,
which an action of the rule is unified with (`solveAction`). -/
inductive StepGoal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat) (p : TimeMetaId) (base : Nat) :
    Prop
  | premise {t : TimeMetaId} {l k : Nat} {n : Node Sig} {P fp : GFactPattern Sig} :
      (nodesAt ctx t).head? = some n → n.premiseN? registry.theory l = some P →
      lr.rule.conclusions[k]? = some fp →
      unifyFact registry.theory (sortedParams lr) fp P = some u →
      off = max (metaCeil P.metas) next.term → p = ⟨next.slot⟩ → base = next.slot + 1 →
      StepGoal registry next ctx lr u off p base
  | action {A ap : GActionPattern Sig} :
      Constraint.observed A p ∈ ctx.expand → (nodesAt ctx p).head? = none →
      ap ∈ lr.rule.actions → unifyAction registry.theory (sortedParams lr) ap A = some u →
      off = max (metaCeil A.metas) next.term → base = next.slot →
      StepGoal registry next ctx lr u off p base

/-- **How a chain step unified a `KD` premise `carrier` of its rule `lr` with the chain's start
`w`**: as the plain checker does (`unifyTerm`), or, in the chain step over non-redundant traces at
a union deconstruction, whose premise is `x₀ ++ x₁`, in one of the ways that take an element out
of the start (`takeOutUnifiers`, whose metavariables are below `bound`, the supply's). -/
def ChainUnifies (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (bound : Nat)
    (lr : GLawfulProtocolRule Sig) (carrier w : Sig.GTermPattern) (u : Unified Sig) : Prop :=
  unifyTerm registry.theory (sortedParams lr) carrier w ([], []) = some u ∨
    ∃ un, carrier = .func un [.metaVar ⟨0⟩, .metaVar ⟨1⟩] ∧
      u ∈ takeOutUnifiers registry un ctx.expand bound w

/-- **Where an edge comes from**, in the context `ctx`, as part of the case `C`. -/
inductive EdgeFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx C : Ctx Sig) :
    TimeMetaId → Nat → TimeMetaId → Nat → Prop
  /-- Conclusion `k` of the new step of `lr` at `#p` provides premise `l` of the first node at
  `#t`, by the unification `u` of the two facts; the step and the unification's equations are in
  the case (`solvePremise`). -/
  | provides {lr : GLawfulProtocolRule Sig} {u : Unified Sig} {off : Nat} {p t : TimeMetaId}
      {k l : Nat} {n : Node Sig} {P fp : GFactPattern Sig} :
      (nodesAt ctx t).head? = some n → n.premiseN? registry.theory l = some P →
      lr.rule.conclusions[k]? = some fp →
      unifyFact registry.theory (sortedParams lr) fp P = some u →
      Constraint.node p (Node.ofSubst lr (u.1.toSubstOffset off)) ∈ C → u.equations off ⊆ C →
      EdgeFrom registry ctx C p k t l
  /-- The context's chain from conclusion `k` of `#s` to premise `l` of `#t` ends there; the
  equations between the parts of its two `KD`s are in the case (`chainStep`). -/
  | ends {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} {a w : Sig.GTermPattern}
      {E : List (Sig.GTermPattern × Sig.GTermPattern)} :
      Constraint.chain s k t l ∈ ctx →
      ((nodesAt ctx s).head?).bind (·.conclusionN? registry.theory k) = some (.KD a) →
      ((nodesAt ctx t).head?).bind (·.premiseN? registry.theory l) = some (.KD w) →
      unifyParts registry.theory (afterDefs registry.theory ctx a)
        (afterDefs registry.theory ctx w) = some E →
      E.map (fun e => Constraint.eqTerm e.1 e.2) ⊆ C →
      EdgeFrom registry ctx C s k t l
  /-- The context's chain from conclusion `k` of `#s` goes on into the `KD` premise `kd` of the
  new step of the deconstruction rule `lr` at `#d`, by the unification `u` of that premise with
  the chain's `KD` after the context's definitions (`ChainUnifies`); the step and the
  unification's equations are in the case (`chainStep`). -/
  | unfolds {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} {a : Sig.GTermPattern}
      {lr : GLawfulProtocolRule Sig} {u : Unified Sig} {off : Nat} {d : TimeMetaId} {kd : Nat}
      {carrier : Sig.GTermPattern} :
      Constraint.chain s k t l ∈ ctx →
      ((nodesAt ctx s).head?).bind (·.conclusionN? registry.theory k) = some (.KD a) →
      lr.rule.premises[kd]? = some (.KD carrier) →
      ChainUnifies registry ctx off lr carrier (afterDefs registry.theory ctx a) u →
      Constraint.node d (Node.ofSubst lr (u.1.toSubstOffset off)) ∈ C →
      u.equations off ⊆ C →
      EdgeFrom registry ctx C s k d kd

/-- **What the checker read a piece's data off**, in the context `ctx` with the supply `next` and
the graph sources `sources`, as a piece of the case `C`.  Of the three pieces that add the step a
case is for, it also says what the case adds with it: a step of a rule without actions comes with
the edge from it (`solvePremise`), a recorded step with the chain from its conclusion, and a chain
with the node of its start (`stepRecord`).  A step a goal adds is of no rule that
concludes a `KD`, where the evidence says that only `irecv` and the deconstruction rules conclude
one: `solveAction` adds steps of rules with actions, and `solvePremise` solves a `KD` premise by a
chain then (`kdPremiseBranch`). -/
def Piece.Fits (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx C : Ctx Sig) : Piece Sig → Prop
  | .part φ ψ => Constraint.formula φ ∈ ctx ∧ PartOf ψ φ
  | .openSlot bound body p => Constraint.formula (.exT bound body) ∈ ctx ∧ p = ⟨next.slot⟩ ∧
      body.captureFree (fun y => .metaVar y) (fun j => if j = bound then p else j) = true
  | .openAtom bound body p b a => Constraint.formula (.exT bound body) ∈ ctx ∧
      p = ⟨next.slot⟩ ∧ (b, a) ∈ (conjSignedAtoms body).getD []
  | .openMsg s x body k => Constraint.formula (.exM s x body) ∈ ctx ∧ k = ⟨next.term⟩ ∧
      body.captureFree (openMsgSubst x k) id = true
  | .inst φ σ ρ ψ => Constraint.formula φ ∈ ctx ∧
      instantiateE registry (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        ctx.expand φ σ ρ = some ψ ∧ (Reduction.instantiate φ σ ρ).dataPasses ShapeTest.scope = true
  | .eqs b E => EqsFrom registry ctx b E
  | .before _ _ | .same _ _ => True
  | .rewritten A src dst p => Constraint.observed A p ∈ ctx.expand ∧
      (Constraint.eqTerm src dst ∈ ctx ∨ Constraint.eqTerm dst src ∈ ctx)
  | .logged t p j => next.slot ≤ p.val ∧ ∃ w, KULoggedAt registry ctx w j ∧
      ((∃ f as, w = .func f as ∧ t ∈ as) ∨ (∃ u, t ∈ unionPatternParts u w) ∨
        ∃ G : SymbolGroup Sig.toGTermSignature, t ∈ G.atomsP w)
  | .step lr u off p base => lr ∈ registry.rules ∧ StepGoal registry next ctx lr u off p base ∧
      (lr.rule.actions = [] → ∃ k t l, Constraint.edge p k t l ∈ C) ∧
      (‹RegistryEvidence registry›.kdFromOutputs = true →
        DeconstructionFirst.concludesKD lr.rule = false)
  | .recorded lr u off d base => d = ⟨next.slot⟩ ∧ base = next.slot + 1 ∧ off = next.term ∧
      (lr = AttackerRules.irecv Sig ∧ u = ([], []) ∨
        lr ∈ registry.rules ∧ lr.rule.isDeconstruction = true ∧
          ∃ (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) (a : Sig.GTermPattern) (kd : Nat)
              (carrier : Sig.GTermPattern), Constraint.chain s k t l ∈ ctx ∧
            ((nodesAt ctx s).head?).bind (·.conclusionN? registry.theory k) = some (.KD a) ∧
            lr.rule.premises[kd]? = some (GFactPattern.KD carrier) ∧
            ChainUnifies registry ctx off lr carrier (afterDefs registry.theory ctx a) u) ∧
      ∃ t l, Constraint.chain d 0 t l ∈ C
  | .coerce t j => KULoggedAt registry ctx t j
  | .edge s k t l => EdgeFrom registry ctx C s k t l
  | .chain d t l =>
      (∃ lr θ, Constraint.node d (Node.ofSubst lr θ) ∈ C ∧
        (lr = AttackerRules.irecv Sig ∨ lr.rule.isDeconstruction = true)) ∧
      ∃ n w, (nodesAt ctx t).head? = some n ∧
        n.premiseN? registry.theory l = some (GFactPattern.KD w)
  | .imported g n u leaf => n = next ∧ g ∈ sources ∧ ∃ cs, g.cases u ctx = some cs ∧
      leaf ∈ cs ∧ g.appliesAt registry next ctx u cs = true ∧ ∃ A s, g.useAtAction? A s = some u
  | .solved φ => Constraint.formula φ ∈ ctx ∧ 0 < φ.nesting ∧ SolvedBy registry C φ
  | .normal c => NormalFrom registry ctx c

/-! ## The categories a piece writes -/

theorem cat_exploitAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {s : TimeMetaId} {base : Nat} {P : GFactPattern Sig} {l : Nat} {c : Constraint Sig}
    (hc : c ∈ exploitAt registry s base P l) :
    c.cat = .node ∨ c.cat = .sort ∨ c.cat = .action ∨ c.cat = .time ∨ c.cat = .edge := by
  unfold exploitAt at hc
  cases P with
  | KU t =>
      simp only at hc
      split at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp [Constraint.cat, Constraint.observed, Constraint.ltIdx]
      · cases hc
  | In t =>
      simp only at hc
      split at hc
      · simp only [nodeBody, List.cons_append, List.append_assoc, List.mem_cons,
          List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | rfl | rfl | rfl <;>
          simp [Constraint.cat, Constraint.observed, Constraint.ltIdx]
      · cases hc
  | Fr t =>
      simp only at hc
      split at hc
      · simp only [nodeBody, List.cons_append, List.append_assoc, List.mem_cons,
          List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | rfl <;>
          simp [Constraint.cat, Constraint.observed]
      · cases hc
  | _ => simp at hc

/-- A constraint a body with its node's premises exploited adds is the body's, or a node, a sort
condition, an action, a time atom or an edge. -/
theorem cat_withExploit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {body : Ctx Sig} {base : Nat} {c : Constraint Sig} (hc : c ∈ withExploit registry body base) :
    c ∈ body ∨ c.cat = .node ∨ c.cat = .sort ∨ c.cat = .action ∨ c.cat = .time ∨
      c.cat = .edge := by
  unfold withExploit at hc
  split at hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact .inl hc
    · simp only [exploitPremises, List.mem_flatMap] at hc
      obtain ⟨⟨P, l⟩, -, hc⟩ := hc
      exact .inr (cat_exploitAt registry hc)
  · exact .inl hc

theorem cat_unifiedEquations {u : Unified Sig} {off : Nat} {c : Constraint Sig}
    (hc : c ∈ u.equations off) : c.cat = .equation := by
  simp only [Unified.equations, List.mem_filterMap] at hc
  obtain ⟨e, -, he⟩ := hc
  split at he
  · cases he
  · cases he; rfl

/-- **Every constraint of a piece that fits is in a category the piece writes.** -/
theorem Piece.cats_spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx C : Ctx Sig} :
    ∀ {p : Piece Sig}, p.Fits registry sources next ctx C →
      ∀ d ∈ p.denote registry, p.cats d.cat = true
  | .part _ _, _, d, hd | .openSlot _ _ _, _, d, hd | .inst _ _ _ _, _, d, hd => by
      simp only [Piece.denote, List.mem_singleton] at hd; subst hd
      exact formula_cats _ _ rfl
  | .openAtom bound _ p b a, _, d, hd => by
      simp only [Piece.denote, List.mem_singleton] at hd; subst hd
      rcases cat_atom b (a.renameSlot bound p) with h | h | h <;> simp [Piece.cats, h]
  | .openMsg s _ _ _, _, d, hd => by
      simp only [Piece.denote, List.mem_cons] at hd
      rcases hd with rfl | hd
      · simp only [Piece.cats, formula_cats _ _ rfl, Bool.true_or]
      · unfold sortConditions at hd
        cases s <;> simp at hd <;> subst hd <;> simp [Piece.cats, Constraint.cat]
  | .eqs _ _, _, d, hd => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hd
      simp [Piece.cats, Constraint.cat]
  | .before _ _, _, d, hd => by
      simp only [Piece.denote, List.mem_singleton] at hd; subst hd
      simp [Piece.cats, Constraint.cat, Constraint.ltIdx]
  | .same i j, _, d, hd => by
      simp only [Piece.denote, List.mem_singleton] at hd; subst hd
      unfold Constraint.eqIdx; split <;> simp [Piece.cats, Constraint.cat]
  | .rewritten _ _ _ _, _, d, hd => by
      simp only [Piece.denote, List.mem_singleton] at hd; subst hd
      simp [Piece.cats, Constraint.cat, Constraint.observed]
  | .logged _ _ _, _, d, hd => by
      simp only [Piece.denote, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [Piece.cats, Constraint.cat, Constraint.observed,
        Constraint.ltIdx]
  | .step lr u off p base, _, d, hd => by
      have hd : d ∈ withExploit registry (unifiedRuleBody lr u off p) base := hd
      rcases cat_withExploit registry hd with hd | h | h | h | h | h
      · simp only [unifiedRuleBody, matchedRuleBody, List.cons_append, List.mem_cons,
          List.mem_append, List.mem_map] at hd
        rcases hd with rfl | (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | hd
        · simp [Piece.cats, Constraint.cat]
        · simp [Piece.cats, Constraint.cat]
        · simp [Piece.cats, Constraint.cat, Constraint.observed]
        · simp [Piece.cats, cat_unifiedEquations hd]
      all_goals simp [Piece.cats, h]
  | .recorded lr u off d base, _, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · rcases cat_withExploit registry hc with hc | h | h | h | h | h
        · rw [stepRecord, List.mem_singleton] at hc
          subst hc
          simp [Piece.cats, Constraint.cat]
        all_goals simp [Piece.cats, h]
      · simp [Piece.cats, cat_unifiedEquations hc]
  | .coerce _ _, _, d, hd | .edge _ _ _ _, _, d, hd | .chain _ _ _, _, d, hd => by
      simp only [Piece.denote, List.mem_singleton] at hd; subst hd
      simp [Piece.cats, Constraint.cat]
  | .imported _ _ _ _, _, _, _ => rfl
  | .solved _, _, d, hd => by
      simp only [Piece.denote, List.mem_singleton] at hd; subst hd
      simp [Piece.cats, Constraint.cat]
  | .normal _, hf, d, hd => by
      simp only [Piece.denote, List.mem_singleton] at hd; subst hd
      simp only [Piece.cats, beq_iff_eq]
      cases hf with
      | variant => rfl

/-! ## The nodes a piece adds -/

/-- **The node `n` at `#s` exploits a premise, in `X`**: a node of `isend` or of `fr` at one
pattern, with its side conditions and actions (`nodeBody`) in `X` (`exploitAt`). -/
def ExploitNode (X : Ctx Sig) (s : TimeMetaId) (n : Node Sig) : Prop :=
  ∃ t, (n = ⟨AttackerRules.isend Sig, [t]⟩ ∨ n = ⟨TextbookAttacker.fr Sig, [t]⟩) ∧ nodeBody n s ⊆ X

/-- **A rule that concludes a `KD`, where the evidence says that only `irecv` and the
deconstruction rules conclude one, logs nothing and concludes one `KD`.** -/
theorem kd_rule_of_kdFromOutputs {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (hkd : E.kdFromOutputs = true) {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules)
    (h : DeconstructionFirst.concludesKD lr.rule = true) :
    lr.rule.actions = [] ∧ ∃ ρ, lr.rule.conclusions = [.KD ρ] := by
  rcases E.kdFromOutputs_sound hkd lr hlr h with rfl | hd
  · exact ⟨rfl, _, rfl⟩
  · unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at hd
    split at hd
    · rename_i hcond
      split at hd
      · rename_i ρ c hconc _
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
        exact ⟨hcond.1.1, ρ, hconc⟩
      · simp at hd
    · simp at hd

/-- **A node of a body with its node's premises exploited** is the body's, or exploits a
premise. -/
theorem node_mem_withExploit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {body : Ctx Sig} {base : Nat} {s : TimeMetaId} {n : Node Sig}
    (h : Constraint.node s n ∈ withExploit registry body base) :
    Constraint.node s n ∈ body ∨ ExploitNode (withExploit registry body base) s n := by
  unfold withExploit at h ⊢
  split at h
  · rename_i s₀ n₀ rest
    rcases List.mem_append.mp h with h | h
    · exact .inl h
    · refine .inr ?_
      obtain ⟨⟨P, l⟩, hPl, h⟩ := List.mem_flatMap.mp h
      have hsub : exploitAt registry s₀ base P l ⊆ (.node s₀ n₀ :: rest) ++
          exploitPremises registry n₀ s₀ base := fun c hc =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨(P, l), hPl, hc⟩)
      unfold exploitAt at h hsub
      cases P with
      | KU t =>
          simp only at h
          split at h
          · simp [Constraint.observed, Constraint.ltIdx] at h
          · cases h
      | In t =>
          simp only at h hsub
          split at h
          · rename_i hev
            simp only [hev, ↓reduceIte] at hsub
            simp only [nodeBody, List.cons_append, List.append_assoc, List.mem_cons,
              Constraint.node.injEq, List.mem_append, List.mem_map, reduceCtorEq, and_false,
              exists_false, Constraint.observed, Constraint.ltIdx, List.not_mem_nil,
              or_false] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨t, .inl rfl, fun c hc => hsub (List.mem_append_left _ hc)⟩
          · cases h
      | Fr t =>
          simp only at h hsub
          split at h
          · rename_i hev
            simp only [hev, ↓reduceIte] at hsub
            simp only [nodeBody, List.cons_append, List.append_assoc, List.mem_cons,
              Constraint.node.injEq, List.mem_append, List.mem_map, reduceCtorEq, and_false,
              exists_false, Constraint.observed, List.not_mem_nil, or_false] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨t, .inr rfl, fun c hc => hsub (List.mem_append_left _ hc)⟩
          · cases h
      | _ => cases h
  · exact .inl h

/-- **A node a step adds** is the node of the instance of its rule, at its slot, or exploits a
premise. -/
theorem Piece.node_mem_step (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {lr : GLawfulProtocolRule Sig} {u : Unified Sig} {off : Nat} {p : TimeMetaId} {base : Nat}
    {s : TimeMetaId} {n : Node Sig}
    (h : Constraint.node s n ∈ (Piece.step lr u off p base).denote registry) :
    s = p ∧ n = Node.ofSubst lr (u.1.toSubstOffset off) ∨
      ExploitNode ((Piece.step lr u off p base).denote registry) s n := by
  have h : Constraint.node s n ∈ withExploit registry (unifiedRuleBody lr u off p) base := h
  rcases node_mem_withExploit registry h with h | h
  · refine .inl ?_
    simp only [unifiedRuleBody, matchedRuleBody, Unified.equations, List.cons_append,
      List.mem_cons, Constraint.node.injEq, List.mem_append, List.mem_map, List.mem_filterMap,
      reduceCtorEq, and_false, exists_false, Constraint.observed, false_or] at h
    rcases h with h | ⟨e, -, he⟩
    · exact h
    · split at he <;> cases he
  · exact .inr h

/-- **A node a recorded step adds** is the node of the instance of its rule, at its slot, or
exploits a premise. -/
theorem Piece.node_mem_recorded (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {lr : GLawfulProtocolRule Sig} {u : Unified Sig} {off : Nat} {d : TimeMetaId} {base : Nat}
    {s : TimeMetaId} {n : Node Sig}
    (h : Constraint.node s n ∈ (Piece.recorded lr u off d base).denote registry) :
    s = d ∧ n = Node.ofSubst lr (u.1.toSubstOffset off) ∨
      ExploitNode ((Piece.recorded lr u off d base).denote registry) s n := by
  have h : Constraint.node s n ∈ withExploit registry (stepRecord lr (u.1.toSubstOffset off) d)
      base ++ u.equations off := h
  rcases List.mem_append.mp h with h | h
  · rcases node_mem_withExploit registry h with h | ⟨t, ht, hsub⟩
    · refine .inl ?_
      simp only [stepRecord, List.mem_singleton, Constraint.node.injEq] at h
      exact h
    · exact .inr ⟨t, ht, fun c hc => List.mem_append_left _ (hsub hc)⟩
  · have := cat_unifiedEquations h
    simp [Constraint.cat] at this

/-- Renaming makes a node of a node, at the renamed slot, with the instance of its rule at the
renamed patterns, and no other constraint one. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.rename_eq_node
    {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId} {c : Constraint Sig}
    {s : TimeMetaId} {n₁ : Node Sig} (h : c.rename σ ρ = .node s n₁) :
    ∃ s₀ n, c = .node s₀ n ∧ ρ s₀ = s ∧ n₁ = Node.ofSubst n.rule fun m => (n.σ m).subst σ := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.node.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- **A node of a case of a graph source** is a node of its leaf, rebuilt as the instance of its
rule at the renamed patterns. -/
theorem Piece.node_mem_imported (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} {next : Supply} {u : EntryUse Sig} {leaf : Ctx Sig} {s : TimeMetaId}
    {n : Node Sig} (h : Constraint.node s n ∈ (Piece.imported g next u leaf).denote registry) :
    ∃ s₀ n₀ θ, Constraint.node s₀ n₀ ∈ leaf ∧ n = Node.ofSubst n₀.rule θ := by
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
  obtain ⟨s₀, n₀, rfl, -, rfl⟩ := Constraint.rename_eq_node hce
  exact ⟨s₀, n₀, _, (List.mem_filter.mp hc).1, rfl⟩

/-! ## The obligations of an invariant -/

/-- **A piece keeps the invariant**: where it fits, in a context the invariant holds of, every
constraint it adds is good in a case that has the context and the piece. -/
def Piece.Keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (I : LocalInv Sig) (p : Piece Sig) : Prop :=
  ∀ {next : Supply} {ctx C : Ctx Sig}, p.Fits registry sources next ctx C → I.Holds ctx →
    ctx ⊆ C → p.denote registry ⊆ C → ∀ d ∈ p.denote registry, I.Good C d

/-- **The piece writes no category the invariant constrains**, decided category by category. -/
def Piece.framed (p : Piece Sig) (cats : Category → Bool) : Bool :=
  Category.all.all fun k => !(p.cats k && cats k)

/-- **The frame rule**: a piece that writes no category an invariant constrains keeps it. -/
theorem Piece.keeps_of_framed (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) {I : LocalInv Sig} {p : Piece Sig}
    (h : p.framed I.cats = true) : p.Keeps registry sources I := fun hf _ _ _ d hd => by
  refine I.off ?_
  have hk := List.all_eq_true.mp h d.cat (Category.mem_all _)
  rw [Piece.cats_spec registry hf d hd] at hk
  simpa using hk

/-- **A conjunction is kept by a piece that keeps both invariants**: each obligation of the
conjunction is the two invariants' obligations. -/
theorem Piece.Keeps.and {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {I J : LocalInv Sig} {p : Piece Sig}
    (hI : p.Keeps registry sources I) (hJ : p.Keeps registry sources J) :
    p.Keeps registry sources (I.and J) := fun hf h hctx hp d hd =>
  ⟨hI hf (LocalInv.holds_and.mp h).1 hctx hp d hd, hJ hf (LocalInv.holds_and.mp h).2 hctx hp d hd⟩

/-- **The cases of graph sources keep the invariant, each with its source's goal behind it**,
and the goals have no constraint but formulas, sort conditions and normal-form conditions, which
a case leaves out (`Piece.imported`), so that a case leaves out none of a leaf's nodes, edges and
chains.  A case
is a fragment that may read its goal: the action the goal logs, say, which its step at the
goal's slot logs too.  The empty list is so. -/
def LocalInv.OnSources (I : LocalInv Sig) (sources : List (GraphSource Sig)) : Prop :=
  ∀ g ∈ sources, g.goal.formulasSortsAndNormalB = true ∧
    ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs, I.Holds (leaf ++ g.goal)

theorem LocalInv.OnSources.left {I J : LocalInv Sig} {sources : List (GraphSource Sig)}
    (h : (I.and J).OnSources sources) : I.OnSources sources :=
  fun g hg => ⟨(h g hg).1, fun u ctx cs hcs leaf hl =>
    (LocalInv.holds_and.mp ((h g hg).2 u ctx cs hcs leaf hl)).1⟩

theorem LocalInv.OnSources.right {I J : LocalInv Sig} {sources : List (GraphSource Sig)}
    (h : (I.and J).OnSources sources) : J.OnSources sources :=
  fun g hg => ⟨(h g hg).1, fun u ctx cs hcs leaf hl =>
    (LocalInv.holds_and.mp ((h g hg).2 u ctx cs hcs leaf hl)).2⟩

/-! ## A case of pieces -/

/-- **A case built of pieces**: its context is the pieces `ps` in front of the context, each
fitting, written in normal form (`Supply.case`).  Its supply is the one `Supply.case` raises above
the pieces, or the one a graph source gives its case (`GraphSource.caseSupply`): the invariants
read the context. -/
def Decomposed (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (c : Supply × Ctx Sig) :
    Prop :=
  ∃ ps : List (Piece Sig),
    c.2 = (next.case registry.theory (ps.flatMap (·.denote registry)) ctx).2 ∧
    ∀ p ∈ ps, p.Fits registry sources next ctx (ps.flatMap (·.denote registry) ++ ctx)

theorem Decomposed.case {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} (ps : List (Piece Sig))
    (hps : ∀ p ∈ ps, p.Fits registry sources next ctx
      (ps.flatMap (·.denote registry) ++ ctx)) :
    Decomposed registry sources next ctx
      (next.case registry.theory (ps.flatMap (·.denote registry)) ctx) :=
  ⟨ps, rfl, hps⟩

/-! ## Constraints written in normal form

The checker writes what a case adds in normal form (`Supply.case`), and a constraint a
substitution changes (`Constraint.substituteNormal`), as Tamarin keeps the terms of its constraint
systems normal (`substSystem`, `Theory/Constraint/Solver/Reduction.hs`).  So a case is the case as
the pieces and the substitution give it, with some of its constraints respelled: each as it is or
in its normal form (`Respelled`).  An invariant has one obligation for that (`LocalInv.Respells`),
whatever the carrier; over a carrier whose constructors have no equations the normal form of a
constraint is the constraint (`Constraint.toNormal_of_structural`), and the obligation says
nothing.  No context need be in normal form: a constraint of the context the case keeps as it is
is respelled as itself. -/

/-- **`C'` is `C` respelled**: every constraint of either has a counterpart in the other that is
it as it is or in normal form (`Constraint.toNormal`).  A case of a reduction is the case as its
pieces or the substitution give it, so respelled (`Respelled.case`, `Respelled.substitute`). -/
structure Respelled (T : GTheory Sig) (C C' : Ctx Sig) : Prop where
  /-- Each constraint of `C` is in `C'`, as it is or in normal form. -/
  fwd : ∀ c ∈ C, ∃ c' ∈ C', c' = c ∨ c' = c.toNormal T
  /-- Each constraint of `C'` is one of `C`, as it is or in normal form. -/
  bwd : ∀ c' ∈ C', ∃ c ∈ C, c' = c ∨ c' = c.toNormal T

theorem Respelled.append {T : GTheory Sig} {A A' B B' : Ctx Sig} (hA : Respelled T A A')
    (hB : Respelled T B B') : Respelled T (A ++ B) (A' ++ B') where
  fwd c hc := by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c', hc', h⟩ := hA.fwd c hc
      exact ⟨c', List.mem_append_left _ hc', h⟩
    · obtain ⟨c', hc', h⟩ := hB.fwd c hc
      exact ⟨c', List.mem_append_right _ hc', h⟩
  bwd c' hc' := by
    rcases List.mem_append.mp hc' with hc' | hc'
    · obtain ⟨c, hc, h⟩ := hA.bwd c' hc'
      exact ⟨c, List.mem_append_left _ hc, h⟩
    · obtain ⟨c, hc, h⟩ := hB.bwd c' hc'
      exact ⟨c, List.mem_append_right _ hc, h⟩

/-- **Two maps of a list, the second as the first or in normal form, respell it.** -/
theorem Respelled.map {T : GTheory Sig} (L : Ctx Sig) {f g : Constraint Sig → Constraint Sig}
    (h : ∀ c ∈ L, g c = f c ∨ g c = (f c).toNormal T) : Respelled T (L.map f) (L.map g) where
  fwd c hc := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact ⟨g d, List.mem_map_of_mem hd, h d hd⟩
  bwd c' hc' := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
    exact ⟨f d, List.mem_map_of_mem hd, h d hd⟩

theorem Respelled.refl (T : GTheory Sig) (C : Ctx Sig) : Respelled T C C :=
  ⟨fun c hc => ⟨c, hc, .inl rfl⟩, fun c hc => ⟨c, hc, .inl rfl⟩⟩

/-- **A case that puts `X` in front of `ctx`, as the checker writes it, respells `X ++ ctx`**:
what it adds in normal form (`Supply.case`), the context as it is. -/
theorem Respelled.case (T : GTheory Sig) (next : Supply) (X ctx : Ctx Sig) :
    Respelled T (X ++ ctx) (next.case T X ctx).2 := by
  have h := (Respelled.map (T := T) X (f := id) (g := Constraint.toNormal T)
    fun _ _ => .inr rfl).append (Respelled.refl T ctx)
  rwa [List.map_id] at h

/-- **A constraint with `?x` replaced by `t`, as the checker writes it, is the substitution as it
is or in normal form** (`Constraint.substituteNormal`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.substituteNormal_respells
    (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) (c : Constraint Sig) :
    c.substituteNormal T x t = c.substitute T x t ∨
      c.substituteNormal T x t = (c.substitute T x t).toNormal T := by
  unfold Constraint.substituteNormal
  split
  · rename_i hm
    simp only [Bool.not_eq_true'] at hm
    exact .inl (Constraint.substitute_of_not_mentions T hm).symm
  split
  · rename_i hc'
    exact .inl (Constraint.substitute_of_substitute?_none hc').symm
  · rename_i c' hc'
    rw [Constraint.substitute_of_substitute?_some hc']
    split
    · exact .inl rfl
    · exact .inr rfl

/-- **A substitution, as the checker writes it, respells the substitution as it is**: the
definition in front in normal form, each substituted constraint as it is or in normal form. -/
theorem Respelled.substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (X ctx : Ctx Sig) :
    Respelled T (X ++ ctx.map (Constraint.substitute T x t))
      (X.map (Constraint.toNormal T) ++ ctx.map (Constraint.substituteNormal T x t)) := by
  have h := (Respelled.map (T := T) X (f := id) (g := Constraint.toNormal T)
    fun _ _ => .inr rfl).append
      (Respelled.map (T := T) ctx fun c _ => Constraint.substituteNormal_respells T x t c)
  rwa [List.map_id] at h

/-- **The obligation of an invariant for constraints written in normal form**: a context it holds
of keeps it respelled. -/
structure LocalInv.Respells (T : GTheory Sig) (I : LocalInv Sig) : Prop where
  /-- A context that keeps the invariant keeps it respelled. -/
  respell : ∀ {C C' : Ctx Sig}, Respelled T C C' → I.Holds C → I.Holds C'

theorem LocalInv.Respells.and {T : GTheory Sig} {I J : LocalInv Sig} (hI : I.Respells T)
    (hJ : J.Respells T) : (I.and J).Respells T :=
  ⟨fun hC h => LocalInv.holds_and.mpr
    ⟨hI.respell hC (LocalInv.holds_and.mp h).1, hJ.respell hC (LocalInv.holds_and.mp h).2⟩⟩

/-- **A case built of pieces that keep the invariant keeps it**, written in normal form, where
the invariant is kept respelled. -/
theorem Decomposed.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {I : LocalInv Sig}
    (hk : ∀ p : Piece Sig, p.Keeps registry sources I) (hn : I.Respells registry.theory)
    {next : Supply} {ctx : Ctx Sig}
    {c : Supply × Ctx Sig} (hd : Decomposed registry sources next ctx c) (h : I.Holds ctx) :
    I.Holds c.2 := by
  obtain ⟨ps, hc, hfit⟩ := hd
  rw [hc]
  refine hn.respell (Respelled.case _ next _ ctx) (I.holds_append h fun d hd => ?_)
  obtain ⟨p, hp, hdp⟩ := List.mem_flatMap.mp hd
  exact hk p (hfit p hp) h (fun e he => List.mem_append_right _ he)
    (fun e he => List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, he⟩)) d hdp

/-! ## The marking of a construction node -/

/-- **A case that marks a construction node irreducible** (`Reduction.constructionNormal`): the
condition the checker writes at the node of a construction rule the context records at a slot
(`constructionNormalAt?`), for symbols the criteria's data name, in front of the context, over a
carrier with a table of variants or a group.  Not a piece: an invariant that a leaf the search
reaches keeps need not be kept by it, since the search takes it only in a plan that closes the
leaf, and has a node's condition at a leaf it leaves open only at the head of a table's
normal-form pattern, where the reduction that inserts the node adds it (`MarkedAtTable`,
`SearchReachable.holds`). -/
def Marked (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) (c : Supply × Ctx Sig) :
    Prop :=
  ∃ (syms symsAC : List Sig.FunSym) (s : TimeMetaId) (d : Constraint Sig),
    (registry.theory.variants.isEmpty && registry.theory.groups.isEmpty) = false ∧
      constructionNormalAt? registry syms symsAC ctx s = some d ∧
      c = next.case registry.theory [d] ctx

/-- **The obligation of an invariant for the marking of a construction node.** -/
structure LocalInv.Marks (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (I : LocalInv Sig) : Prop where
  /-- The condition of a construction node is good in front of a context that keeps the
  invariant. -/
  mark : ∀ {syms symsAC : List Sig.FunSym} {ctx : Ctx Sig} {s : TimeMetaId} {d : Constraint Sig},
    (registry.theory.variants.isEmpty && registry.theory.groups.isEmpty) = false →
    constructionNormalAt? registry syms symsAC ctx s = some d → I.Holds ctx → I.Good (d :: ctx) d

/-- **A marking keeps an invariant that is kept respelled and whose obligation it meets.** -/
theorem Marked.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I : LocalInv Sig} (hm : I.Marks registry)
    (hn : I.Respells registry.theory) {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : Marked registry next ctx c) (hI : I.Holds ctx) : I.Holds c.2 := by
  obtain ⟨syms, symsAC, s, d, hgv, hd, rfl⟩ := h
  refine hn.respell (Respelled.case _ next [d] ctx) (I.holds_append hI fun e he => ?_)
  rw [List.mem_singleton.mp he]
  exact hm.mark hgv hd hI

/-- **An invariant that constrains no normal-form condition is kept by a marking.** -/
theorem LocalInv.Marks.of_cats {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I : LocalInv Sig}
    (h : I.cats .normal = false) : I.Marks registry :=
  ⟨fun _ hd _ => I.off (by rw [constructionNormalAt?_cat hd]; exact h)⟩

theorem LocalInv.Marks.and {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I J : LocalInv Sig}
    (hI : I.Marks registry) (hJ : J.Marks registry) : (I.and J).Marks registry :=
  ⟨fun hgv hd h => ⟨hI.mark hgv hd (LocalInv.holds_and.mp h).1,
    hJ.mark hgv hd (LocalInv.holds_and.mp h).2⟩⟩

/-- **A case with the normal-form condition of a construction node at a table's head in front**:
the condition `constructionNormal` adds at a slot of the context, for the symbols `syms`,
`irreducible (g(args))` at a symbol that heads a normal-form pattern of one of the carrier's tables
(`GTheory.tableNormalHeadB`), in front of the context, as `solveAction` and `solvePremise` add it
to a case where they insert the node (`withConstructionNormal`).  A marking (`MarkedAtTable.marked`)
at the one kind and head a split by variants writes too. -/
def MarkedAtTable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (c : Supply × Ctx Sig) : Prop :=
  ∃ (syms : List Sig.FunSym) (s : TimeMetaId) (g : Sig.FunSym) (args : List Sig.GTermPattern),
    registry.theory.tableNormalHeadB g = true ∧
      constructionNormalAt? registry syms [] ctx s = some (.irreducible (.func g args)) ∧
      c = next.case registry.theory [.irreducible (.func g args)] ctx

/-- A carrier with a symbol that heads a normal-form pattern of one of its tables has a table. -/
theorem variants_ne_nil_of_tableNormalHeadB {T : GTheory Sig} {g : Sig.FunSym}
    (h : T.tableNormalHeadB g = true) : T.variants.isEmpty = false := by
  cases hv : T.variants with
  | nil => simp [GTheory.tableNormalHeadB, hv] at h
  | cons _ _ => rfl

/-- **The condition at a table's head is a marking.** -/
theorem MarkedAtTable.marked {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig}
    {c : Supply × Ctx Sig} (h : MarkedAtTable registry next ctx c) : Marked registry next ctx c := by
  obtain ⟨syms, s, g, args, hg, hd, rfl⟩ := h
  exact ⟨syms, [], s, _, by simp [variants_ne_nil_of_tableNormalHeadB hg], hd, rfl⟩

/-- **The obligation of an invariant for the normal-form condition of a construction node at a
table's head**: `irreducible (g(args))`, at a symbol `g` that heads a normal-form pattern of one of
the carrier's tables (`GTheory.tableNormalHeadB`), is good in front of a context that keeps the
invariant, whatever the node. -/
def LocalInv.MarksAtTables (T : GTheory Sig) (I : LocalInv Sig) : Prop :=
  ∀ {ctx : Ctx Sig} {g : Sig.FunSym} {args : List Sig.GTermPattern}, T.tableNormalHeadB g = true →
    I.Holds ctx → I.Good (.irreducible (.func g args) :: ctx) (.irreducible (.func g args))

/-- **A condition at a table's head keeps an invariant that is kept respelled and whose obligation
it meets.** -/
theorem MarkedAtTable.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I : LocalInv Sig}
    (hm : I.MarksAtTables registry.theory) (hn : I.Respells registry.theory) {next : Supply}
    {ctx : Ctx Sig} {c : Supply × Ctx Sig} (h : MarkedAtTable registry next ctx c)
    (hI : I.Holds ctx) : I.Holds c.2 := by
  obtain ⟨-, -, g, args, hg, -, rfl⟩ := h
  refine hn.respell (Respelled.case _ next [_] ctx) (I.holds_append hI fun e he => ?_)
  rw [List.mem_singleton.mp he]
  exact hm hg hI

/-- **An invariant that constrains no normal-form condition meets the obligation at a table's
head.** -/
theorem LocalInv.MarksAtTables.of_cats {T : GTheory Sig} {I : LocalInv Sig}
    (h : I.cats .normal = false) : I.MarksAtTables T :=
  fun _ _ => I.off h

/-! ## The rewrite of the whole context -/

/-- **A definition the checker substitutes**: `?x` does not occur in `t`, and the context records
the equation of `?x` with `t`, in either orientation, and nothing is put in front; or the context
has it below symbols at which the carrier normalizes argument-wise (`ctxEqPairs`), and the case
states it in front (`X`). -/
def SubstituteFits (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (X : Ctx Sig) : Prop :=
  x ∉ t.metas ∧
    ((Constraint.eqTerm (.metaVar x) t ∈ ctx ∨ Constraint.eqTerm t (.metaVar x) ∈ ctx) ∧ X = [] ∨
      ((.metaVar x, t) ∈ ctxEqPairs registry.theory ctx ∨
        (t, .metaVar x) ∈ ctxEqPairs registry.theory ctx) ∧
        X = [Constraint.eqTerm (.metaVar x) t])

/-- **A case that rewrites the whole context `ctx`**: a definition of the context substituted
into every constraint, with the definition in front where the context has it only below symbols,
as the checker writes them: what it puts in front in normal form (`Supply.case`), and each
constraint the substitution changes in normal form (`Constraint.substituteNormal`); then without
the defining equation where nothing else reads `?x` (`dropDefinition`).  It respells the
substitution as it is (`Respelled.substitute`), which the obligation is stated for
(`LocalInv.Rewrites`).  Or a slot `t` the context equates with `s` renamed to `s` in every
constraint but the equation, the copies the renaming makes dropped (`substituteSlotCtx`): the
context with each constraint as the case writes it (`slotMap`), up to copies, which the
obligation is stated for; then without the equation of `s` and `t` where no other constraint
names `t` (`dropSlotEquation`). -/
inductive Rewritten (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Ctx Sig → Prop
  | substitute {x : TermMetaId} {t : Sig.GTermPattern} {X : Ctx Sig} :
      SubstituteFits registry ctx x t X →
      Rewritten registry ctx (dropDefinition x t (X.map (Constraint.toNormal registry.theory) ++
        ctx.map (Constraint.substituteNormal registry.theory x t)))
  | renameSlot {s t : TimeMetaId} :
      ctx.any (isSlotEquation s t) = true →
        Rewritten registry ctx (dropSlotEquation s t (substituteSlotCtx s t ctx))

/-- **The defining equation of `?x` with `t` may be dropped from `C`**: `?x` does not occur in
`t`, and no constraint of `C` but the equation has `?x` among the metavariables of its meaning
(`Constraint.termMetas`), as `dropDefinition` asks (`dropDefinition_cases`). -/
def DropFits (x : TermMetaId) (t : Sig.GTermPattern) (C : Ctx Sig) : Prop :=
  x ∉ t.metas ∧ ∀ c ∈ C, isSubstEquation x t c = false → x ∉ c.termMetas

/-- **The equation of `s` and `t` may be dropped from `C`**: no constraint of `C` but the equation
names `t` (`Constraint.mentionsSlot`), as `dropSlotEquation` asks (`dropSlotEquation_cases`). -/
def SlotDropFits (s t : TimeMetaId) (C : Ctx Sig) : Prop :=
  ∀ c ∈ C, isSlotEquation s t c = false → c.mentionsSlot t = false

/-- **The obligations of an invariant for the rewrite of the whole context.** -/
structure LocalInv.Rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (I : LocalInv Sig) : Prop where
  /-- A definition substituted, with the definition in front or not. -/
  substitute : ∀ {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} {X : Ctx Sig},
    SubstituteFits registry ctx x t X → I.Holds ctx →
      I.Holds (X ++ ctx.map (Constraint.substitute registry.theory x t))
  /-- A slot renamed to one the context equates it with, each constraint as the case writes it. -/
  renameSlot : ∀ {ctx : Ctx Sig} {s t : TimeMetaId}, ctx.any (isSlotEquation s t) = true →
    I.Holds ctx → I.Holds (ctx.map (slotMap s t))
  /-- The defining equation dropped, where nothing else reads its metavariable. -/
  drop : ∀ {C : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern},
    DropFits x t C → I.Holds C → I.Holds (C.filter fun c => !isSubstEquation x t c)
  /-- The equation of two slots dropped, where nothing else names the renamed one. -/
  dropSlot : ∀ {C : Ctx Sig} {s t : TimeMetaId},
    SlotDropFits s t C → I.Holds C → I.Holds (C.filter fun c => !isSlotEquation s t c)

/-- **A dropped definition keeps an invariant that holds where its obligation holds.** -/
theorem LocalInv.holds_dropDefinition {I : LocalInv Sig}
    (hd : ∀ {C : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern},
      DropFits x t C → I.Holds C → I.Holds (C.filter fun c => !isSubstEquation x t c))
    {x : TermMetaId} {t : Sig.GTermPattern} (hx : x ∉ t.metas) {C : Ctx Sig} (h : I.Holds C) :
    I.Holds (dropDefinition x t C) := by
  rcases dropDefinition_cases x t C with he | ⟨he, hrest⟩
  · rwa [he]
  · rw [he]
    exact hd ⟨hx, hrest⟩ h

/-- **A dropped equation of two slots keeps an invariant that holds where its obligation
holds.** -/
theorem LocalInv.holds_dropSlotEquation {I : LocalInv Sig}
    (hd : ∀ {C : Ctx Sig} {s t : TimeMetaId},
      SlotDropFits s t C → I.Holds C → I.Holds (C.filter fun c => !isSlotEquation s t c))
    {s t : TimeMetaId} {C : Ctx Sig} (h : I.Holds C) : I.Holds (dropSlotEquation s t C) := by
  rcases dropSlotEquation_cases s t C with he | ⟨he, hrest⟩
  · rwa [he]
  · rw [he]
    exact hd hrest h

theorem Rewritten.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry] {I : LocalInv Sig}
    (hr : I.Rewrites registry) (hn : I.Respells registry.theory) {ctx C : Ctx Sig}
    (h : Rewritten registry ctx C) (hI : I.Holds ctx) : I.Holds C := by
  cases h with
  | substitute hf =>
      exact LocalInv.holds_dropDefinition hr.drop hf.1
        (hn.respell (Respelled.substitute _ _ _ _ ctx) (hr.substitute hf hI))
  | renameSlot he =>
      -- the renamed context has the constraints of the context as it writes them, each once at
      -- least; then the equation goes where nothing else names `t`
      exact LocalInv.holds_dropSlotEquation hr.dropSlot
        fun c hc => I.mono (hr.renameSlot he hI c (substituteSlotCtx_subset.1 hc))
          substituteSlotCtx_subset.2

/-! ### Invariants that read no equation -/

/-- **The goodness of the invariant reads no equation of the context**, of terms or of time
points: a constraint good in `C` is good in every context with the constraints of `C` but its
equations of terms and its equations of slots. -/
def LocalInv.ReadsNoEquation (I : LocalInv Sig) : Prop :=
  ∀ {C C' : Ctx Sig} {c : Constraint Sig}, I.Good C c →
    (∀ d ∈ C, d.cat ≠ .equation → (∀ a b, d ≠ .formula (.atom true (.tEq a b))) → d ∈ C') →
      I.Good C' c

/-- A defining equation is an equation. -/
theorem cat_of_isSubstEquation {x : TermMetaId} {t : Sig.GTermPattern} {c : Constraint Sig}
    (h : isSubstEquation x t c = true) : c.cat = .equation := by
  simp only [isSubstEquation, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl <;> rfl

/-- **An invariant whose goodness reads no equation is kept by dropping a definition**: what the
drop removes is an equation. -/
theorem LocalInv.ReadsNoEquation.drop {I : LocalInv Sig} (hI : I.ReadsNoEquation)
    {C : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} (h : I.Holds C) :
    I.Holds (C.filter fun c => !isSubstEquation x t c) := fun c hc =>
  hI (h c (List.mem_filter.mp hc).1) fun d hd hcat _ => List.mem_filter.mpr ⟨hd, by
    cases he : isSubstEquation x t d
    · rfl
    · exact absurd (cat_of_isSubstEquation he) hcat⟩

/-- An equation of two slots is one. -/
theorem eq_tEq_of_isSlotEquation {s t : TimeMetaId} {c : Constraint Sig}
    (h : isSlotEquation s t c = true) : ∃ a b, c = .formula (.atom true (.tEq a b)) := by
  simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- **An invariant whose goodness reads no equation is kept by dropping the equation of two
slots.** -/
theorem LocalInv.ReadsNoEquation.dropSlot {I : LocalInv Sig} (hI : I.ReadsNoEquation)
    {C : Ctx Sig} {s t : TimeMetaId} (h : I.Holds C) :
    I.Holds (C.filter fun c => !isSlotEquation s t c) := fun c hc =>
  hI (h c (List.mem_filter.mp hc).1) fun d hd _ hd' => List.mem_filter.mpr ⟨hd, by
    cases he : isSlotEquation s t d
    · rfl
    · obtain ⟨a, b, rfl⟩ := eq_tEq_of_isSlotEquation he
      exact absurd rfl (hd' a b)⟩

/-- **An invariant whose goodness reads no context reads no equation.** -/
theorem LocalInv.ReadsNoEquation.of_const {I : LocalInv Sig}
    (h : ∀ {C C' : Ctx Sig} {c : Constraint Sig}, I.Good C c → I.Good C' c) :
    I.ReadsNoEquation := fun hc _ => h hc

/-- A constraint of the context that is no equation of slots stays where the equation of two
slots goes. -/
theorem mem_filter_dropSlot {s t : TimeMetaId} {C : Ctx Sig} {c : Constraint Sig} (hc : c ∈ C)
    (h : ∀ a b, c ≠ .formula (.atom true (.tEq a b))) :
    c ∈ C.filter fun c => !isSlotEquation s t c :=
  List.mem_filter.mpr ⟨hc, by
    cases he : isSlotEquation s t c
    · rfl
    · obtain ⟨a, b, rfl⟩ := eq_tEq_of_isSlotEquation he
      exact absurd rfl (h a b)⟩

/-- **An invariant whose goodness reads no context is kept by dropping a definition.** -/
theorem LocalInv.drop_of_const {I : LocalInv Sig}
    (hc : ∀ {C C' : Ctx Sig} {c : Constraint Sig}, I.Good C c → I.Good C' c) {C : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} (h : I.Holds C) :
    I.Holds (C.filter fun c => !isSubstEquation x t c) :=
  LocalInv.ReadsNoEquation.drop (LocalInv.ReadsNoEquation.of_const hc) h

/-- **An invariant whose goodness reads no context is kept by dropping the equation of two
slots.** -/
theorem LocalInv.dropSlot_of_const {I : LocalInv Sig}
    (hc : ∀ {C C' : Ctx Sig} {c : Constraint Sig}, I.Good C c → I.Good C' c) {C : Ctx Sig}
    {s t : TimeMetaId} (h : I.Holds C) :
    I.Holds (C.filter fun c => !isSlotEquation s t c) :=
  LocalInv.ReadsNoEquation.dropSlot (LocalInv.ReadsNoEquation.of_const hc) h

theorem LocalInv.ReadsNoEquation.ofFormulas {ok : NNFFormula Sig → Bool}
    {hatom : ∀ b a, ok (.atom b a) = true} : (LocalInv.ofFormulas ok hatom).ReadsNoEquation :=
  LocalInv.ReadsNoEquation.of_const fun h => h

/-- **The obligations of `J` for the rewrite, in a context that `I` holds of too**: for an
invariant that the rewrite keeps only where another holds.  `I` and `J` then run as one conjunction
(`LocalInv.Rewrites.andWhere`). -/
structure LocalInv.RewritesWhere (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (J I : LocalInv Sig) : Prop where
  /-- A definition substituted, with the definition in front or not. -/
  substitute : ∀ {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} {X : Ctx Sig},
    SubstituteFits registry ctx x t X → I.Holds ctx → J.Holds ctx →
      J.Holds (X ++ ctx.map (Constraint.substitute registry.theory x t))
  /-- A slot renamed to one the context equates it with. -/
  renameSlot : ∀ {ctx : Ctx Sig} {s t : TimeMetaId}, ctx.any (isSlotEquation s t) = true →
    I.Holds ctx → J.Holds ctx → J.Holds (ctx.map (slotMap s t))
  /-- The defining equation dropped, where nothing else reads its metavariable. -/
  drop : ∀ {C : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern},
    DropFits x t C → I.Holds C → J.Holds C → J.Holds (C.filter fun c => !isSubstEquation x t c)
  /-- The equation of two slots dropped, where nothing else names the renamed one. -/
  dropSlot : ∀ {C : Ctx Sig} {s t : TimeMetaId},
    SlotDropFits s t C → I.Holds C → J.Holds C → J.Holds (C.filter fun c => !isSlotEquation s t c)

theorem LocalInv.Rewrites.rewritesWhere {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I J : LocalInv Sig}
    (hJ : J.Rewrites registry) : J.RewritesWhere registry I where
  substitute hf _ h := hJ.substitute hf h
  renameSlot he _ h := hJ.renameSlot he h
  drop hf _ h := hJ.drop hf h
  dropSlot hf _ h := hJ.dropSlot hf h

theorem LocalInv.RewritesWhere.and {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I J K : LocalInv Sig}
    (hJ : J.RewritesWhere registry I) (hK : K.RewritesWhere registry I) :
    (J.and K).RewritesWhere registry I where
  substitute hf hI h := LocalInv.holds_and.mpr
    ⟨hJ.substitute hf hI (LocalInv.holds_and.mp h).1,
      hK.substitute hf hI (LocalInv.holds_and.mp h).2⟩
  renameSlot he hI h := LocalInv.holds_and.mpr
    ⟨hJ.renameSlot he hI (LocalInv.holds_and.mp h).1,
      hK.renameSlot he hI (LocalInv.holds_and.mp h).2⟩
  drop hf hI h := LocalInv.holds_and.mpr
    ⟨hJ.drop hf hI (LocalInv.holds_and.mp h).1, hK.drop hf hI (LocalInv.holds_and.mp h).2⟩
  dropSlot hf hI h := LocalInv.holds_and.mpr
    ⟨hJ.dropSlot hf hI (LocalInv.holds_and.mp h).1, hK.dropSlot hf hI (LocalInv.holds_and.mp h).2⟩

/-- **An invariant and one that the rewrite keeps where it holds are kept as one conjunction.** -/
theorem LocalInv.Rewrites.andWhere {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I J : LocalInv Sig}
    (hI : I.Rewrites registry) (hJ : J.RewritesWhere registry I) : (I.and J).Rewrites registry where
  substitute hf h := LocalInv.holds_and.mpr
    ⟨hI.substitute hf (LocalInv.holds_and.mp h).1,
      hJ.substitute hf (LocalInv.holds_and.mp h).1 (LocalInv.holds_and.mp h).2⟩
  renameSlot he h := LocalInv.holds_and.mpr
    ⟨hI.renameSlot he (LocalInv.holds_and.mp h).1,
      hJ.renameSlot he (LocalInv.holds_and.mp h).1 (LocalInv.holds_and.mp h).2⟩
  drop hf h := LocalInv.holds_and.mpr
    ⟨hI.drop hf (LocalInv.holds_and.mp h).1,
      hJ.drop hf (LocalInv.holds_and.mp h).1 (LocalInv.holds_and.mp h).2⟩
  dropSlot hf h := LocalInv.holds_and.mpr
    ⟨hI.dropSlot hf (LocalInv.holds_and.mp h).1,
      hJ.dropSlot hf (LocalInv.holds_and.mp h).1 (LocalInv.holds_and.mp h).2⟩

/-! ### The frame rule for the rewrite -/

/-- **A map of constraints that keeps the graph**: it keeps every edge and chain and makes no
other constraint one, and it keeps the slot and the rule of every node and makes no other
constraint a node.  The substitution is such a map (`shapeKept_substitute`). -/
structure ShapeKept (f : Constraint Sig → Constraint Sig) : Prop where
  edge : ∀ c s k t l, f c = .edge s k t l ↔ c = .edge s k t l
  chain : ∀ c s k t l, f c = .chain s k t l ↔ c = .chain s k t l
  node : ∀ s n, ∃ n', f (.node s n) = .node s n' ∧ n'.rule = n.rule
  node_of : ∀ c s n', f c = .node s n' → ∃ n, c = .node s n ∧ n'.rule = n.rule

/-- **The invariant reads only the graph**: a map that keeps the graph keeps goodness. -/
def LocalInv.KeptByShape (I : LocalInv Sig) : Prop :=
  ∀ f : Constraint Sig → Constraint Sig, ShapeKept f →
    ∀ {C : Ctx Sig} {c : Constraint Sig}, I.Good C c → I.Good (C.map f) (f c)

theorem LocalInv.holds_map {I : LocalInv Sig} (hI : I.KeptByShape)
    {f : Constraint Sig → Constraint Sig} (hf : ShapeKept f) {ctx : Ctx Sig}
    (h : I.Holds ctx) : I.Holds (ctx.map f) := fun _ hc => by
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  exact hI f hf (h c hc')

/-- Substituting a definition makes no other constraint a chain. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.substitute_eq_chain {T : GTheory Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {c : Constraint Sig} {s : TimeMetaId} {k : Nat}
    {u : TimeMetaId} {l : Nat} (h : c.substitute T x t = .chain s k u l) : c = .chain s k u l := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq] at h
  · exact h ▸ rfl
  · split at h <;> cases h
  · split at h <;> cases h

/-- Substituting a definition makes no other constraint an edge. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.substitute_eq_edge {T : GTheory Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {c : Constraint Sig} {s : TimeMetaId} {k : Nat}
    {u : TimeMetaId} {l : Nat} (h : c.substitute T x t = .edge s k u l) : c = .edge s k u l := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq] at h
  · exact h ▸ rfl
  · split at h <;> cases h
  · split at h <;> cases h

/-- Substituting a definition makes a node of a node, at its slot, with its instance substituted,
and no other constraint one. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.substitute_eq_node {T : GTheory Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {c : Constraint Sig} {s : TimeMetaId} {n' : Node Sig}
    (h : c.substitute T x t = .node s n') : ∃ n, c = .node s n ∧ n' = n.subst (substAt x t) := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq, Constraint.node.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  · split at h <;> cases h
  · split at h <;> cases h

theorem shapeKept_substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    ShapeKept (Constraint.substitute T x t) where
  edge _ _ _ _ _ := ⟨Constraint.substitute_eq_edge, by rintro rfl; rfl⟩
  chain _ _ _ _ _ := ⟨Constraint.substitute_eq_chain, by rintro rfl; rfl⟩
  node _ _ := ⟨_, rfl, rfl⟩
  node_of _ _ _ h := by
    obtain ⟨n, rfl, rfl⟩ := Constraint.substitute_eq_node h
    exact ⟨n, rfl, rfl⟩

/-- **A last position stays one, and the map makes no other constraint one.** -/
theorem _root_.Tamalean.Metatheory.Refutation.Checker.isLast_slotMap (s t : TimeMetaId)
    (c : Constraint Sig) : (slotMap s t c).isLast = c.isLast := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h | h <;> simp [h, Constraint.isLast]
  | _ => simp [Constraint.isLast]

/-- **The map keeps a constraint's kind.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.cat_slotMap (s t : TimeMetaId)
    (c : Constraint Sig) : (slotMap s t c).cat = c.cat := by
  cases c with
  | formula φ =>
      rcases slotMap_formula_cases s t φ with h | ⟨-, h⟩ <;> rw [h]
      cases φ with
      | atom b a => cases a <;> rfl
      | _ => rfl
  | _ => simp [Constraint.cat]

/-- **The map keeps a normal-form condition as it is.** -/
theorem _root_.Tamalean.Metatheory.Refutation.Checker.slotMap_of_normal {s t : TimeMetaId}
    {c : Constraint Sig} (h : c.cat = .normal) : slotMap s t c = c := by
  cases c with
  | irreducible p => exact slotMap_irreducible s t p
  | irreducibleAC p => exact slotMap_irreducibleAC s t p
  | formula φ => rcases cat_formula φ with h' | h' | h' | h' <;> rw [h'] at h <;> cases h
  | _ => cases h

/-- **The invariant reads the graph up to its slots**: renaming a slot to another, each constraint
as the case of `substituteSlot` writes it (`slotMap`), keeps goodness.  An invariant that reads
only the nodes' slots and rules, the edges and the chains has it: the renaming renames a node's
slot, keeping its instance, and the two ends of an edge and of a chain alike. -/
def LocalInv.KeptBySlots (I : LocalInv Sig) : Prop :=
  ∀ (s t : TimeMetaId) {C : Ctx Sig} {c : Constraint Sig}, I.Good C c →
    I.Good (C.map (slotMap s t)) (slotMap s t c)

theorem LocalInv.holds_map_slots {I : LocalInv Sig} (hI : I.KeptBySlots) (s t : TimeMetaId)
    {ctx : Ctx Sig} (h : I.Holds ctx) : I.Holds (ctx.map (slotMap s t)) := fun _ hc => by
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  exact hI s t (h c hc')

/-- **An invariant of normal-form conditions alone, whose goodness reads no context, reads the graph
up to its slots**: the map keeps a normal-form condition and makes no other constraint one. -/
theorem LocalInv.keptBySlots_of_normal {I : LocalInv Sig}
    (hcats : ∀ k, I.cats k = true → k = .normal)
    (hctx : ∀ {C C' : Ctx Sig} {c : Constraint Sig}, I.Good C c → I.Good C' c) :
    I.KeptBySlots := fun s t C c h => by
  by_cases hn : c.cat = .normal
  · rw [slotMap_of_normal hn]
    exact hctx h
  · refine I.off ?_
    rw [Constraint.cat_slotMap]
    cases hk : I.cats c.cat
    · rfl
    · exact absurd (hcats _ hk) hn

/-- **The frame rule for the rewrite**: an invariant that reads only the graph and constrains no
equation is kept by the substitution, and one that reads it up to its slots by the renaming of a
slot. -/
theorem LocalInv.Rewrites.of_shape {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I : LocalInv Sig}
    (hI : I.KeptByShape) (hS : I.KeptBySlots) (heq : I.cats .equation = false)
    (hr : I.ReadsNoEquation) :
    I.Rewrites registry where
  substitute {ctx x t X} hf h := by
    refine I.holds_append (I.holds_map hI (shapeKept_substitute _ x t) h) fun d hd => I.off ?_
    rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · cases hd
    · rw [List.mem_singleton.mp hd]
      exact heq
  renameSlot {_ s t} _ h := I.holds_map_slots hS s t h
  drop _ h := hr.drop h
  dropSlot _ h := hr.dropSlot h

/-! ## Invariants of formulas -/

/-- **Every piece keeps an invariant of formulas** whose test passes to a conjunct and a disjunct,
to the body of an existential, through a capture-free substitution, and to the residual of an
instance, with graph sources whose cases keep it: a part, an opened body and the residual of an
instance come from formulas of the context; a case of a graph source renames a leaf's formulas,
which the checker asks to be capture-free (`GraphSource.casesSafe`); every other piece adds atoms
and no other formula. -/
theorem LocalInv.ofFormulas_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {ok : NNFFormula Sig → Bool}
    {hatom : ∀ b a, ok (.atom b a) = true}
    (hpart : ∀ {φ ψ : NNFFormula Sig}, PartOf ψ φ → ok φ = true → ok ψ = true)
    (hexT : ∀ {i : TimeMetaId} {b : NNFFormula Sig}, ok (.exT i b) = true → ok b = true)
    (hexM : ∀ {s : VarSort} {x : TermMetaId} {b : NNFFormula Sig}, ok (.exM s x b) = true →
      ok b = true)
    (hsubst : ∀ {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
      {ρ : TimeMetaId → TimeMetaId}, φ.captureFree σ ρ = true → ok φ = true →
        ok (φ.subst σ ρ) = true)
    (hinst : ∀ {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
      {φ ψ : NNFFormula Sig} {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)},
      instantiateE registry defs n ctx φ σ ρ = some ψ → ok φ = true → ok ψ = true)
    (ht : (LocalInv.ofFormulas ok hatom).OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources (.ofFormulas ok hatom) := by
  intro p
  cases p
  case part φ ψ =>
    rintro _ _ _ ⟨hφ, hp⟩ h _ _ c hc χ rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.formula.injEq] at hc
    subst hc
    exact hpart hp (h _ hφ φ rfl)
  case openSlot bound body p =>
    rintro _ _ _ ⟨hφ, -, hcf⟩ h _ _ c hc χ rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.formula.injEq] at hc
    subst hc
    exact hsubst hcf (hexT (h _ hφ _ rfl))
  case openMsg s x body k =>
    rintro _ _ _ ⟨hφ, -, hcf⟩ h _ _ c hc χ rfl
    simp only [Piece.denote, List.mem_cons] at hc
    rcases hc with hc | hc
    · simp only [Constraint.formula.injEq] at hc
      subst hc
      exact hsubst hcf (hexM (h _ hφ _ rfl))
    · unfold sortConditions at hc
      cases s <;> simp at hc
  case inst φ σ ρ ψ =>
    rintro _ _ _ ⟨hφ, hψ, -⟩ h _ _ c hc χ rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.formula.injEq] at hc
    subst hc
    exact hinst hψ (h _ hφ φ rfl)
  case imported g n u leaf =>
    rintro _ _ _ ⟨rfl, hg, cs, hcs, hleaf, happ, -⟩ _ _ _ c hc χ hχ
    obtain ⟨d, hdk, rfl⟩ := List.mem_map.mp hc
    have hd := (List.mem_filter.mp hdk).1
    simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
    have hs := GraphSource.renameSafe_of_casesSafe happ.2 hleaf hdk
    cases d with
    | formula φ =>
        simp only [GraphSource.renameAt, Constraint.rename, Constraint.formula.injEq] at hχ
        subst hχ
        exact hsubst hs ((ht g hg).2 _ _ cs hcs leaf hleaf _ (List.mem_append_left _ hd) φ rfl)
    | _ => simp [GraphSource.renameAt, Constraint.rename] at hχ
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The substitution keeps an invariant of formulas, where `I` holds**, whose test passes
through a capture-free substitution: the substitution of a definition substitutes into a formula
only where it is capture-free (`Checker.substFormula`), and adds an equation. -/
theorem LocalInv.ofFormulas_rewritesWhere (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {I : LocalInv Sig}
    {ok : NNFFormula Sig → Bool} {hatom : ∀ b a, ok (.atom b a) = true}
    (hsubst : ∀ {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
      {ρ : TimeMetaId → TimeMetaId}, φ.captureFree σ ρ = true → ok φ = true →
        ok (φ.subst σ ρ) = true) :
    (LocalInv.ofFormulas ok hatom).RewritesWhere registry I where
  substitute {ctx x t X} hf _ h := by
    refine LocalInv.holds_append _ (fun c hc χ hχ => ?_) fun d hd χ hχ => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have h₀ := h _ hc₀
      cases c₀ with
      | formula φ =>
          simp only [Constraint.substitute, Constraint.formula.injEq] at hχ
          subst hχ
          unfold substFormula
          split
          · exact h₀ φ rfl
          · split
            · exact hsubst ‹_› (h₀ φ rfl)
            · exact h₀ φ rfl
      | irreducible p | irreducibleAC p =>
          simp only [Constraint.substitute] at hχ
          split at hχ <;> cases hχ
      | _ => simp [Constraint.substitute] at hχ
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd] at hχ
        cases hχ
        exact hatom _ _
  renameSlot {ctx s t} _ _ h := fun c hc χ hχ => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨φ, rfl⟩ := slotMap_eq_formula hχ
    have h₀ := h _ hc₀ φ rfl
    rcases slotMap_formula_cases s t φ with h' | ⟨hcf, h'⟩ <;> rw [h'] at hχ <;> cases hχ
    · exact h₀
    · exact hsubst hcf h₀
  drop _ _ h := LocalInv.ReadsNoEquation.ofFormulas.drop h
  dropSlot _ _ h := LocalInv.ReadsNoEquation.ofFormulas.dropSlot h

/-! ## Contexts without a graph -/

/-- The constraint is no node, no edge and no chain: a formula, a sort condition, a normal-form
condition or a last position. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.withoutGraph : Constraint Sig → Bool
  | .node _ _ | .edge _ _ _ _ | .chain _ _ _ _ => false
  | _ => true

/-- **The context has no node, no edge and no chain**: a seed (`Ctx.formulasSortsAndLastB`), or
the goal of a source table's entry (`Ctx.formulasSortsAndNormalB`), which may say that an
application is irreducible. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.withoutGraphB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.withoutGraph

theorem withoutGraphB_of_formulasSortsAndLastB {ctx : Ctx Sig}
    (h : ctx.formulasSortsAndLastB = true) : ctx.withoutGraphB = true :=
  List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormulaSortOrLast, Constraint.isFormulaOrSort,
      Constraint.isLast, Constraint.withoutGraph]

theorem withoutGraphB_of_formulasSortsAndNormalB {ctx : Ctx Sig}
    (h : ctx.formulasSortsAndNormalB = true) : ctx.withoutGraphB = true :=
  List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormulaSortOrNormal, Constraint.withoutGraph]

/-! ## Normal-form conditions as the checker writes them -/

/-- **The pattern is an application whose arguments have normal-form instances under normal
values** (`evalNormal`): each a metavariable, a name, or an application at an argument-wise symbol
of such patterns.  So is the pattern of every normal-form condition the checker writes
(`Invariant.normalConditions`). -/
def appliedNormalB (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .func _ args => args.all (evalNormal T)
  | _ => false

/-- **A normal-form condition as the checker writes one**, or a constraint of another kind: an
`irreducible p` or an `irreducibleAC p` whose pattern is an application whose arguments have
normal-form instances under normal values (`appliedNormalB`), over a carrier with a table of
variants or a group.  The variants' cases write such conditions, the marking of a construction
node, and the cases of graph sources, renamed as the check at the use admits
(`Constraint.renameSafe`); the substitution keeps them so (`Invariant.normalConditions`). -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.normalShapedB (T : GTheory Sig) :
    Constraint Sig → Bool
  | .irreducible p | .irreducibleAC p =>
      (!T.variants.isEmpty || !T.groups.isEmpty) && appliedNormalB T p
  | _ => true

/-- A constraint that is no normal-form condition is written as the checker writes one. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.normalShapedB_of_cat
    (T : GTheory Sig) {c : Constraint Sig} (h : c.cat ≠ .normal) : c.normalShapedB T = true := by
  cases c <;> first | rfl | exact absurd rfl h

/-- The normal form of a constraint leaves a normal-form condition as it is. -/
@[simp] theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.normalShapedB_toNormal
    (T : GTheory Sig) (c : Constraint Sig) :
    (c.toNormal T).normalShapedB T = c.normalShapedB T := by
  unfold Constraint.toNormal
  split
  · rfl
  · cases c <;> rfl

/-- **A substitution keeps a pattern's instance a normal form under normal values** where it gives
each of the pattern's metavariables such a pattern (`evalNormal`). -/
theorem evalNormal_subst (T : GTheory Sig) {σ : TermMetaId → Sig.GTermPattern} :
    ∀ a : Sig.GTermPattern, evalNormal T a = true →
      (∀ m ∈ a.metas, evalNormal T (σ m) = true) → evalNormal T (a.subst σ) = true := by
  intro a
  induction a using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact h m (by simp)
  | fresh _ | const _ => intro h _; exact h
  | func f args ih =>
      intro h hσ
      rw [evalNormal_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.subst_func, evalNormal_func, Bool.and_eq_true, List.all_eq_true]
      refine ⟨h.1, fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ih a ha (h.2 a ha) fun m hm =>
        hσ m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)

/-- **What a substitution gives a metavariable of a pattern whose instance is a normal form under
normal values has one too** (`evalNormal`): the metavariable stands below argument-wise symbols
only. -/
theorem evalNormal_of_subst (T : GTheory Sig) {σ : TermMetaId → Sig.GTermPattern} :
    ∀ a : Sig.GTermPattern, evalNormal T (a.subst σ) = true →
      ∀ m ∈ a.metas, evalNormal T (σ m) = true := by
  intro a
  induction a using GTermPattern.inductionOn with
  | metaVar m =>
      intro h m' hm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      exact h
  | fresh _ | const _ => intro _ m hm; simp at hm
  | func f args ih =>
      intro h m hm
      rw [GTermPattern.subst_func, evalNormal_func, Bool.and_eq_true, List.all_eq_true] at h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      exact ih a ha (h.2 _ (List.mem_map_of_mem ha)) m hma

/-- **A split instantiates a variant's metavariables with patterns whose instances are normal
forms under normal values** (`variantSubst`): an argument that has one, or a new metavariable. -/
theorem evalNormal_variantSubst (T : GTheory Sig) (k : Nat) (cargs args : List Sig.GTermPattern)
    (m : TermMetaId) : evalNormal T (variantSubst T k cargs args m) = true := by
  unfold variantSubst
  split
  · rename_i pa hpa
    have := List.find?_some hpa
    simp only [Bool.and_eq_true] at this
    exact this.2
  · rfl

/-- **A substitution keeps an application whose arguments have normal-form instances under
normal values one** where it gives each of its metavariables a pattern with such instances. -/
theorem appliedNormalB_subst (T : GTheory Sig) {σ : TermMetaId → Sig.GTermPattern}
    {p : Sig.GTermPattern} (hp : appliedNormalB T p = true)
    (hσ : ∀ m ∈ p.metas, evalNormal T (σ m) = true) : appliedNormalB T (p.subst σ) = true := by
  cases p with
  | func f args =>
      simp only [appliedNormalB, List.all_eq_true, GTermPattern.subst_func, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hp ⊢
      exact fun a ha => evalNormal_subst T a (hp a ha) fun m hm =>
        hσ m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)
  | _ => simp [appliedNormalB] at hp

/-- **What a substitution gives a metavariable of an application whose arguments have
normal-form instances under normal values has one too.** -/
theorem evalNormal_of_appliedNormalB_subst (T : GTheory Sig) {σ : TermMetaId → Sig.GTermPattern}
    {p : Sig.GTermPattern} (hp₀ : appliedNormalB T p = true)
    (hp : appliedNormalB T (p.subst σ) = true) :
    ∀ m ∈ p.metas, evalNormal T (σ m) = true := by
  cases p with
  | func f args =>
      intro m hm
      simp only [appliedNormalB, List.all_eq_true, GTermPattern.subst_func, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hp
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      exact evalNormal_of_subst T a (hp a ha) m hma
  | _ => simp [appliedNormalB] at hp₀

/-- **Every normal-form pattern of the carrier's tables of variants is an application whose
arguments have normal-form instances under normal values** (`appliedNormalB`). -/
def TablesNormalApplied (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, ∀ p ∈ c.normal,
    appliedNormalB registry.theory p = true

/-- **An argument pattern whose instances are normal forms at normal values**: one built of
metavariables, names and applications at which the carrier is argument-wise (`evalNormal`), or a
closed pattern that is its own normal form (Diffie–Hellman's `one` and `DH-neutral`). -/
def argNormalB (T : GTheory Sig) (p : Sig.GTermPattern) : Bool :=
  evalNormal T p || (p.metas.isEmpty &&
    decide (T.normTerm (p.eval fun _ => .const "") = p.eval fun _ => .const ""))

/-- **The argument patterns of a case, as the closer of irreducible applications reads them**
(`rewritingVariant`): the case is not marked as one that may keep the application
(`Variant.mayKeep`), no fresh name in any, and each one of the case's normal-form patterns at a
symbol where the carrier is not argument-wise and that has a table the search splits on
(`splitVariantsOf`), or one whose instances are normal forms at normal values (`argNormalB`).  Diffie–Hellman's cases of `exp`: `exp(?0, ?1)`, a normal-form pattern;
`?0`, `one`, `DH-neutral`.  A ground equation's cases: its argument patterns, of constructors,
and metavariables. -/
def caseArgsB (T : GTheory Sig) (c : Variant Sig.toGTermSignature) : Bool :=
  !c.mayKeep && c.args.all fun p => p.freshFree &&
    if c.normal.contains p then
      (match p with
        | .func g qs => !T.argwise g && (splitVariantsOf T g qs.length).isSome
        | _ => false)
    else argNormalB T p

/-- **The argument patterns of every case of the carrier's tables are as the closer of
irreducible applications reads them** (`caseArgsB`).  Every carrier of the frontend has it by
construction where its ground equations' argument patterns are closed or mention no head of a
ground right-hand side (`TablesArgsNormal.withDestructors`); the kernel decides it otherwise
(`TablesArgsNormal.of_decide`). -/
def TablesArgsNormal (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, caseArgsB registry.theory c = true

/-- **No case of the carrier's tables may keep the application** (`Variant.mayKeep`) where their
argument patterns are as the closer reads them. -/
theorem TablesArgsNormal.noKeep {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (h : TablesArgsNormal registry) :
    ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false := fun V hV c hc => by
  have hc := h V hV c hc
  unfold caseArgsB at hc
  simpa using ((Bool.and_eq_true _ _).mp hc).1

/-- **The check of the argument patterns of the carrier's tables** (`TablesArgsNormal`), as one
test. -/
def _root_.Tamalean.Engine.GTheory.tablesArgsNormalB (T : GTheory Sig) : Bool :=
  T.variants.all fun V => V.cases.all (caseArgsB T)

/-- **A carrier that passes the check has its tables' argument patterns as the closer reads
them**: the kernel decides the check for a model whose carrier the proof by construction does not
cover (`TablesArgsNormal.withDestructors`). -/
theorem TablesArgsNormal.of_decide {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (h : registry.theory.tablesArgsNormalB = true) : TablesArgsNormal registry := by
  simp only [GTheory.tablesArgsNormalB, List.all_eq_true] at h
  exact h

/-- **A pattern that passes `argNormalB` has normal-form instances under normal values.** -/
theorem argNormalB_sound (T : GTheory Sig) {nv : Sig.TermValuation}
    (hnv : ∀ x, T.normTerm (nv x) = nv x) {p : Sig.GTermPattern} (hp : argNormalB T p = true) :
    T.normTerm (p.eval nv) = p.eval nv := by
  simp only [argNormalB, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff,
    decide_eq_true_eq] at hp
  rcases hp with hp | ⟨hm, hn⟩
  · exact evalNormal_sound T hnv p hp
  · have he : p.eval nv = p.eval fun _ => .const "" :=
      GTermPattern.eval_congr p fun m h => by rw [hm] at h; cases h
    rw [he]
    exact hn

/-- **A variant's normal-form condition, as a split writes it, is written as the checker writes
one** (`Constraint.normalShapedB`), where the table's normal-form patterns are applications whose
arguments have normal-form instances under normal values (`TablesNormalApplied`): the split
instantiates the variant's metavariables with such patterns (`evalNormal_variantSubst`). -/
theorem variantCondition_normalShapedB {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hN : TablesNormalApplied registry) {f : Sig.FunSym} {n : Nat}
    {V : SymbolVariants Sig.toGTermSignature} (hV : variantsOf registry.theory f n = some V)
    {c : Variant Sig.toGTermSignature} (hc : c ∈ V.cases) {p : Sig.GTermPattern}
    (hp : p ∈ c.normal) (k : Nat) (cargs args : List Sig.GTermPattern) :
    (Constraint.irreducible (p.subst (variantSubst registry.theory k cargs args))).normalShapedB
      registry.theory = true := by
  have hVmem := List.mem_of_find?_eq_some hV
  have hne : registry.theory.variants.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hVmem)
  simp only [Constraint.normalShapedB, hne, Bool.not_false, Bool.true_or, Bool.true_and]
  exact appliedNormalB_subst _ (hN V hVmem c hc p hp) fun m _ => evalNormal_variantSubst _ _ _ _ m

/-! ## The replacements

A reduction of an equational theory can drop a constraint of its context and put in front what
implies it: `solveFor` replaces an equation of a group by the definition it solves for, `root`
one by its root,
`defVariants` a definition and `sortVariants` a sort condition by the cases of a table of
variants, and `nameTerm` a sort condition on a group term by the condition on a new metavariable
with the equation of the term with it.  Such a case is no piece in front of its context and no rewrite of it.  It is a third
kind of case, a replacement (`Replaced`): it drops only equations and sort conditions, adds only
equations, sort conditions and normal-form conditions, and implies under every solution, and on
every trace, what it drops (`ReplaceFits`).  An invariant has one obligation for it
(`LocalInv.Replaces`), free for one that reads no equation and no sort condition of its context
and constrains none of the kinds a replacement adds (`LocalInv.replaces_of_frame`). -/

/-- **The constraint is no normal-form condition, or one at an instance of a normal-form pattern
of a case of a table of the carrier**, as a split by variants writes it: never a condition up to
the arrangement of AC factors. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.FromTable (T : GTheory Sig) :
    Constraint Sig → Prop
  | .irreducible q => ∃ V ∈ T.variants, ∃ c ∈ V.cases, ∃ p ∈ c.normal,
      ∃ θ : TermMetaId → Sig.GTermPattern, q = p.subst θ
  | .irreducibleAC _ => False
  | _ => True

/-- The normal form of a constraint leaves a normal-form condition as it is. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.FromTable.toNormal {T : GTheory Sig} {c : Constraint Sig}
    (h : c.FromTable T) : (c.toNormal T).FromTable T := by
  unfold Constraint.toNormal
  split
  · exact h
  · cases c <;> exact h

/-- **A case that keeps the constraints `keep` takes of the context `ctx` and puts `X` in
front**, as the checker builds it, fits its context: what it drops are equations and sort
conditions; what it adds are equations, sort conditions and normal-form conditions, which pass the
shape tests of the scope where the context does; every solution of its equations modulo the
theory solves those of the context, and gives a sort condition it drops the normal form of one it
keeps or adds; the normal-form conditions it adds are written as the checker writes them; and on
every trace a realization of it realizes what it drops. -/
structure ReplaceFits (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx X : Ctx Sig)
    (keep : Constraint Sig → Bool) : Prop where
  /-- It drops only equations and sort conditions. -/
  dropped : ∀ c ∈ ctx, keep c = false → c.cat = .equation ∨ c.cat = .sort
  /-- An equation it drops is a positive one, which its equations imply (`solves`). -/
  positive : ∀ c ∈ ctx, keep c = false → c.cat = .equation →
    ∃ a b, c = .formula (.atom true (.mEq a b))
  /-- It adds only equations, sort conditions and normal-form conditions. -/
  added : ∀ c ∈ X, c.cat = .equation ∨ c.cat = .sort ∨ c.cat = .normal
  /-- What it adds passes the shape tests of the scope where the context does. -/
  shape : Passes ShapeTest.scope ctx → Passes ShapeTest.scope X
  /-- Every solution of its equations modulo the theory solves those of the context. -/
  solves : ∀ θ : Sig.TermValuation,
    (∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ X ++ ctx.filter keep →
      a.evalT registry.theory θ = b.evalT registry.theory θ) →
    ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      a.evalT registry.theory θ = b.evalT registry.theory θ
  /-- Every sort condition it drops is one it keeps or adds, under every solution of its
  equations modulo the theory: of the same kind, on a pattern to which every solution gives the
  normal form of the dropped one's term. -/
  sortsKept : ∀ d, Constraint.termCondition d ∈ ctx → keep (.termCondition d) = false →
    ∃ q, Constraint.termCondition (sortOn d q) ∈ X ++ ctx.filter keep ∧
      ∀ θ : Sig.TermValuation, (∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈
          X ++ ctx.filter keep → a.evalT registry.theory θ = b.evalT registry.theory θ) →
        (condPattern d).evalT registry.theory θ = q.evalT registry.theory θ
  /-- Every normal-form condition it adds is one as the checker writes it
  (`Constraint.normalShapedB`): on an application whose arguments have normal-form instances
  under normal values, over a carrier with a table of variants or a group. -/
  normal : ∀ c ∈ X, c.normalShapedB registry.theory = true
  /-- Every normal-form condition it adds is at an instance of a normal-form pattern of a case of a
  table (`Constraint.FromTable`), as the variants' splits write them. -/
  tabled : ∀ c ∈ X, c.FromTable registry.theory
  /-- On every trace, a realization of it, its last positions aside, realizes what it drops: the
  trace read off a solved leaf realizes the leaf but its last position
  (`Reached.holds_seed_withoutLast`). -/
  realizes : ∀ {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)},
    (∀ d ∈ X ++ ctx.filter keep, d.isLast = false → d.holds registry dt tv iv π) →
      ∀ d ∈ ctx, keep d = false → d.holds registry dt tv iv π

/-- **A case that replaces constraints of its context** (`ReplaceFits`), as the checker writes
it: what it adds in normal form (`Supply.case`). -/
def Replaced (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx C : Ctx Sig) : Prop :=
  ∃ X keep, C = X ++ ctx.filter keep ∧ ReplaceFits registry ctx X keep ∧
    ∀ c ∈ X, c.toNormal registry.theory = c

/-- **The obligation of an invariant for a replacement.** -/
structure LocalInv.Replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (I : LocalInv Sig) : Prop where
  /-- A replacement of constraints of a context that keeps the invariant keeps it. -/
  replace : ∀ {ctx X : Ctx Sig} {keep : Constraint Sig → Bool}, ReplaceFits registry ctx X keep →
    I.Holds ctx → I.Holds (X ++ ctx.filter keep)

theorem Replaced.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry] {I : LocalInv Sig}
    (hp : I.Replaces registry) {ctx C : Ctx Sig} (h : Replaced registry ctx C)
    (hI : I.Holds ctx) : I.Holds C := by
  obtain ⟨X, keep, rfl, hf, -⟩ := h
  exact hp.replace hf hI

theorem LocalInv.Replaces.and {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I J : LocalInv Sig}
    (hI : I.Replaces registry) (hJ : J.Replaces registry) : (I.and J).Replaces registry :=
  ⟨fun hf h => LocalInv.holds_and.mpr
    ⟨hI.replace hf (LocalInv.holds_and.mp h).1, hJ.replace hf (LocalInv.holds_and.mp h).2⟩⟩

/-- **A replacement keeps every constraint of its context but equations and sort conditions.** -/
theorem ReplaceFits.keeps_others {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx X : Ctx Sig}
    {keep : Constraint Sig → Bool} (hf : ReplaceFits registry ctx X keep) {d : Constraint Sig}
    (hd : d ∈ ctx) (he : d.cat ≠ .equation) (hs : d.cat ≠ .sort) : d ∈ X ++ ctx.filter keep := by
  refine List.mem_append_right _ (List.mem_filter.mpr ⟨hd, ?_⟩)
  cases hk : keep d
  · rcases hf.dropped d hd hk with h | h
    · exact absurd h he
    · exact absurd h hs
  · rfl

/-- **The frame rule for a replacement**: an invariant whose goodness reads no equation and no
sort condition of its context, and which constrains no equation, sort condition and normal-form
condition, is kept by every replacement. -/
theorem LocalInv.replaces_of_frame (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {I : LocalInv Sig}
    (hcats : I.cats .equation = false ∧ I.cats .sort = false ∧ I.cats .normal = false)
    (hframe : ∀ {C C' : Ctx Sig} {c : Constraint Sig}, I.Good C c →
      (∀ d ∈ C, d.cat ≠ .equation → d.cat ≠ .sort → d ∈ C') → I.Good C' c) :
    I.Replaces registry := ⟨fun hf h c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · refine I.off ?_
    rcases hf.added c hc with h' | h' | h' <;> rw [h']
    exacts [hcats.1, hcats.2.1, hcats.2.2]
  · exact hframe (h c (List.mem_filter.mp hc).1) fun d hd he hs => hf.keeps_others hd he hs⟩

/-- **A replacement keeps an invariant of formulas**: what it drops and adds are no formulas
but atoms, and a formula's goodness reads no context. -/
theorem LocalInv.ofFormulas_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {ok : NNFFormula Sig → Bool}
    {hatom : ∀ b a, ok (.atom b a) = true} : (LocalInv.ofFormulas ok hatom).Replaces registry :=
  LocalInv.replaces_of_frame registry ⟨rfl, rfl, rfl⟩ fun h _ => h

/-! ## Every case of a reduction -/

/-- **A case of a reduction in the scope**: pieces in front of the context, a rewrite of the
whole context, or a replacement of some of its constraints. -/
def ReductionCase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (c : Supply × Ctx Sig) :
    Prop :=
  Decomposed registry sources next ctx c ∨ Rewritten registry ctx c.2 ∨ Replaced registry ctx c.2

/-- **A case of a reduction keeps every invariant that its pieces, the substitution and the
replacements keep, and that is kept respelled**, the case written in normal form, over every
carrier. -/
theorem ReductionCase.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {I : LocalInv Sig}
    (hk : ∀ p : Piece Sig, p.Keeps registry sources I) (hr : I.Rewrites registry)
    (hp : I.Replaces registry) (hn : I.Respells registry.theory) {next : Supply}
    {ctx : Ctx Sig} {c : Supply × Ctx Sig} (h : ReductionCase registry sources next ctx c)
    (hI : I.Holds ctx) : I.Holds c.2 := by
  rcases h with hd | hw | hw
  · exact hd.holds hk hn hI
  · exact hw.holds hr hn hI
  · exact hw.holds hp hI

/-! ## Invariants that hold over some carriers only -/

/-- **The invariant `I` where `p` holds**: a constraint is good where `p` makes it good in `I`.
For an invariant a theory's reductions break, which the scope's carriers keep. -/
def LocalInv.onlyIf (p : Prop) (I : LocalInv Sig) : LocalInv Sig where
  Good C c := p → I.Good C c
  mono h hC hp := I.mono (h hp) hC
  cats := I.cats
  off h _ := I.off h

theorem LocalInv.holds_onlyIf {p : Prop} {I : LocalInv Sig} {ctx : Ctx Sig} :
    (I.onlyIf p).Holds ctx ↔ (p → I.Holds ctx) :=
  ⟨fun h hp c hc => h c hc hp, fun h c hc hp => h hp c hc⟩

theorem Piece.Keeps.onlyIf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {I : LocalInv Sig} {p : Prop} {q : Piece Sig}
    (h : p → q.Keeps registry sources I) : q.Keeps registry sources (I.onlyIf p) :=
  fun hf hI hctx hq d hd hp => h hp hf (LocalInv.holds_onlyIf.mp hI hp) hctx hq d hd

theorem LocalInv.OnSources.ofOnlyIf {I : LocalInv Sig} {p : Prop}
    {sources : List (GraphSource Sig)} (h : (I.onlyIf p).OnSources sources) (hp : p) :
    I.OnSources sources :=
  fun g hg => ⟨(h g hg).1, fun u ctx cs hcs leaf hl =>
    LocalInv.holds_onlyIf.mp ((h g hg).2 u ctx cs hcs leaf hl) hp⟩

theorem LocalInv.Rewrites.onlyIf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I : LocalInv Sig} {p : Prop}
    (h : p → I.Rewrites registry) : (I.onlyIf p).Rewrites registry where
  substitute hf hI := LocalInv.holds_onlyIf.mpr fun hp =>
    (h hp).substitute hf (LocalInv.holds_onlyIf.mp hI hp)
  renameSlot he hI := LocalInv.holds_onlyIf.mpr fun hp =>
    (h hp).renameSlot he (LocalInv.holds_onlyIf.mp hI hp)
  drop hf hI := LocalInv.holds_onlyIf.mpr fun hp =>
    (h hp).drop hf (LocalInv.holds_onlyIf.mp hI hp)
  dropSlot hf hI := LocalInv.holds_onlyIf.mpr fun hp =>
    (h hp).dropSlot hf (LocalInv.holds_onlyIf.mp hI hp)

theorem LocalInv.Respells.onlyIf {T : GTheory Sig} {I : LocalInv Sig} {p : Prop}
    (h : p → I.Respells T) : (I.onlyIf p).Respells T :=
  ⟨fun hC hI => LocalInv.holds_onlyIf.mpr fun hp =>
    (h hp).respell hC (LocalInv.holds_onlyIf.mp hI hp)⟩

/-! ## The reductions without a case in the scope -/

section NoCase

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] {next : Supply} {ctx : Ctx Sig}

theorem variantsOf_eq_none {T : GTheory Sig} (hv : T.variants = []) (f : Sig.FunSym) (n : Nat) :
    variantsOf T f n = none := by
  simp [variantsOf, hv]

theorem nameTerm_eq_none (hg : registry.theory.groups = [])
    {c : GTermCondition Sig.toGTermSignature} :
    checkNameTermReduction registry next ctx c = none := by
  simp [checkNameTermReduction, hg]

theorem changeVar_eq_none (hg : registry.theory.groups = []) {x : TermMetaId} {f : Sig.FunSym}
    {s : Sig.GTermPattern} : checkChangeVarReduction registry next ctx x f s = none := by
  simp [checkChangeVarReduction, hg]

theorem root_eq_none (hg : registry.theory.groups = []) {l r a b : Sig.GTermPattern} {g : Nat} :
    checkRootReduction registry next ctx l r a b g = none := by
  simp [checkRootReduction, hg]

theorem variants_eq_none (hv : registry.theory.variants = []) {l r : Sig.GTermPattern} :
    checkVariantsReduction registry next ctx l r = none := by
  unfold checkVariantsReduction
  split
  · dsimp only
    split
    · rw [variantsOf_eq_none hv]
    · rfl
  · rfl

theorem defVariants_eq_none (hv : registry.theory.variants = []) {x : TermMetaId}
    {t : Sig.GTermPattern} : checkDefVariantsReduction registry next ctx x t = none := by
  unfold checkDefVariantsReduction
  simp only []
  split
  · split
    · rw [variantsOf_eq_none hv]
    · rfl
  · rfl

theorem sortVariants_eq_none (hv : registry.theory.variants = [])
    {c : GTermCondition Sig.toGTermSignature} :
    checkSortVariantsReduction registry next ctx c = none := by
  unfold checkSortVariantsReduction
  split
  · dsimp only
    split
    · rw [variantsOf_eq_none hv]
    · rfl
  · rfl

end NoCase

/-- **The laws of the carrier's tables of variants that the replacements read**: every case of a
table says what the application is (`SymbolVariants.Sound`), so a case of `defVariants` or of
`sortVariants` implies what it replaces; and has the symbol's number of arguments, with patterns
that pass the shape tests of the scope, so the patterns it puts in front do; and puts normal-form
conditions only on applications whose arguments have normal-form instances under normal values
(`appliedNormalB`), so a case's conditions are such applications (`Invariant.normalConditions`).
A carrier without a table has them (`TableLaws.of_nil`); Diffie–Hellman's table says what
exponentiation is
(`Theories.DHGroup.theory_variants_sound`), and so do the tables of every carrier of the frontend
over the equations it decides (`TableLaws.of_soundModulo`), which the frontend proves for each
model (`{registry}_tableLaws`). -/
structure TableLaws (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop where
  /-- Every case of a table says what the application is.  Read by `defVariants_replaced` and
  `sortVariants_replaced`. -/
  sound : ∀ V ∈ registry.theory.variants, V.Sound registry.theory.normTerm
  /-- Every case of a table has the symbol's number of arguments, and patterns that pass the
  shape tests of the scope.  Read by `defVariants_replaced` and `sortVariants_replaced`. -/
  shaped : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases,
    c.args.length = V.arity ∧ ∀ p ∈ c.patterns, p.passes ShapeTest.scope = true
  /-- Every normal-form pattern of a case is an application whose arguments have normal-form
  instances under normal values (`appliedNormalB`): Diffie–Hellman's `exp(?0, ?1)`, a ground
  equation's head applied to metavariables.  Read by `normalConditions_keeps` and
  `ReplaceFits.normal`. -/
  normalApplied : TablesNormalApplied registry
  /-- The argument patterns of every case are as the closer of irreducible applications reads
  them (`caseArgsB`): without fresh names, each a normal-form pattern of the case at a symbol
  where the carrier is not argument-wise and that has a table the search splits on, or one whose
  instances are normal forms at normal values.  Read by the progress at a normal-form condition (`reducible_residual`): a case's
  argument patterns are then normal forms at the case's values, so the values the carrier's
  covering law gives are the arguments themselves. -/
  argsNormal : TablesArgsNormal registry

/-- **The patterns of the carrier's tables of variants pass the test `P`.** -/
def TablesPass (P : ShapeTest Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Prop :=
  ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, ∀ p ∈ c.patterns, p.passes P = true

/-- The patterns of tables with their laws pass the shape tests of the scope. -/
theorem TableLaws.tablesPass {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (h : TableLaws registry) :
    TablesPass ShapeTest.scope registry :=
  fun V hV c hc p hp => (h.shaped V hV c hc).2 p hp

/-- **A carrier without a table of variants has the laws of its tables.** -/
theorem TableLaws.of_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hv : registry.theory.variants = []) :
    TableLaws registry where
  sound V h := by rw [hv] at h; cases h
  shaped V h := by rw [hv] at h; cases h
  normalApplied V h := by rw [hv] at h; cases h
  argsNormal V h := by rw [hv] at h; cases h

/-- **The shape check of the carrier's tables of variants**, as one test: every case of every
table has the symbol's number of arguments, and patterns that pass the shape tests of the scope
(`TableLaws.shaped`), and its normal-form patterns are applications whose arguments have
normal-form instances under normal values (`TableLaws.normalApplied`).  The kernel decides it
once per model. -/
def _root_.Tamalean.Engine.GTheory.variantsShapedB (T : GTheory Sig) : Bool :=
  T.variants.all fun V => V.cases.all fun c =>
    c.args.length == V.arity && c.patterns.all (·.passes ShapeTest.scope) &&
      c.normal.all (appliedNormalB T)

/-- **A carrier whose tables are consequences of the equations it decides has the laws of its
tables**: each table is sound modulo every extension of the equations `E`
(`SymbolVariants.SoundModulo`), so it says what an application is under the normalizer that
decides `E` (`SymbolVariants.SoundModulo.sound`), the shape check holds
(`GTheory.variantsShapedB`), and the argument patterns are as the closer of irreducible
applications reads them (`TablesArgsNormal`).  A model of the frontend has it with the equations
it is about (`LawfulCarrier.normalizing`), its layer's tables
(`RTheory.withDestructors_variants_soundModulo`) and their argument patterns
(`TablesArgsNormal.withDestructors`), over Diffie–Hellman too. -/
theorem TableLaws.of_soundModulo {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (E : Equations Sig.toGTermSignature)
    (hE : Normalization.IsNormalizingFor E registry.theory.normTerm)
    (hV : ∀ V ∈ registry.theory.variants, V.SoundModulo E)
    (hs : registry.theory.variantsShapedB = true) (ha : TablesArgsNormal registry) :
    TableLaws registry where
  sound V h := (hV V h).sound hE
  shaped V h c hc := by
    simp only [GTheory.variantsShapedB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    exact (hs V h c hc).1
  normalApplied V h c hc := by
    simp only [GTheory.variantsShapedB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    exact (hs V h c hc).2
  argsNormal := ha

end Tamalean.Metatheory.Refutation.Search
