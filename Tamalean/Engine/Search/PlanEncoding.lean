import Tamalean.Engine.Proof.Checker.RefutationChecker

/-!
# Transporting a plan out of the search, to the elaborator

A `Plan` is untrusted data: anything may produce one, as long as `checkPlan`
verifies it.  Computation performed *during elaboration* leaves no trace in the
proof term, so the plan synthesizer can run compiled — at native speed, with no
axiom — and hand the kernel its result.  What stands in the way is purely
representational: `Plan Sig` is signature-dependent, so a meta-program cannot
name its type statically (`evalExpr` needs a type known at compile time), and a
protocol's fact and action symbols have no printable form to rebuild them from.

This module supplies the missing representation.  `PlanData` mirrors `Plan`
with every signature-specific leaf replaced by an index:

* function symbols index `Sig.funSymbols`, the enumeration the signature already
  carries;
* fact and action symbols index tables harvested from the registry's own rules
  (`factSyms`/`actionSyms`) — every symbol a protocol can mention occurs in some
  rule.

`PlanData` is an ordinary monomorphic inductive, so the elaborator can evaluate
a plan into one (`encodePlan`, compiled).  The tactics rebuild it there as a literal
`Plan` term (`planE`, `RefutationInteractive.lean`), resolving each index against the
same tables, and the kernel checks that term with the verified checker.  The transport
is untrusted: a wrong table, a bad index or a mangled tree yields no term, or a plan the
checker rejects, and never a theorem.

A context is transported the same way (`ConstraintD`, `encodeCtx`), the rule of a step as its
index in the registry's rule list: the context of a leaf, rebuilt as a literal term
(`ctxLiteral`), is what the kernel evaluates `Witness.realizesB` on.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Symbol tables (derived from the registry, identical on both sides) -/

private def factSymOf : GFactPattern Sig → Option Sig.FactSym
  | .ProtoFact s _ => some s
  | _ => none

private def actionSymOf : GActionPattern Sig → Option Sig.ActionSym
  | .ProtoAction a _ => some a
  | _ => none

/-- Every fact symbol the protocol can mention, in registry order. -/
def factSyms (registry : GRuleRegistry Sig) : List Sig.FactSym :=
  haveI := Sig.deqFact
  (registry.rules.flatMap fun lr =>
    (lr.rule.premises ++ lr.rule.conclusions).filterMap factSymOf).eraseDups

/-- Every action symbol the protocol can mention, in registry order. -/
def actionSyms (registry : GRuleRegistry Sig) : List Sig.ActionSym :=
  haveI := Sig.deqAction
  (registry.rules.flatMap fun lr => lr.rule.actions.filterMap actionSymOf).eraseDups

/-! ## The signature-independent mirror -/

/-- A ground term with function symbols as indices into `Sig.funSymbols`. -/
inductive TermD where
  | fresh (n : Nat)
  | const (s : String)
  | func (f : Nat) (args : List TermD)
  deriving Inhabited, Repr

/-- A term pattern. -/
inductive PatD where
  | metaVar (n : Nat)
  | concrete (t : TermD)
  | func (f : Nat) (args : List PatD)
  deriving Inhabited, Repr

inductive FactD where
  | In (t : PatD) | Out (t : PatD) | Fr (t : PatD) | KD (t : PatD) | KU (t : PatD)
  | proto (s : Nat) (args : List PatD)
  deriving Inhabited, Repr

inductive ActD where
  | fresh (t : PatD) | k (t : PatD) | ku (t : PatD)
  | proto (a : Nat) (args : List PatD)
  deriving Inhabited, Repr

inductive AtomD where
  | action (A : ActD) (slot : Nat)
  | tLt (a b : Nat) | tEq (a b : Nat)
  | mEq (a b : PatD)
  deriving Inhabited, Repr

inductive FmlD where
  | tt | ff
  | atom (pos : Bool) (a : AtomD)
  | and (f g : FmlD) | or (f g : FmlD)
  | allM (sort : Nat) (x : Nat) (f : FmlD) | exM (sort : Nat) (x : Nat) (f : FmlD)
  | allT (i : Nat) (f : FmlD) | exT (i : Nat) (f : FmlD)
  deriving Inhabited, Repr

inductive RedD where
  | producer (F : FactD)
  | consumes (A : ActD) (L : FactD) (off : Nat)
  | actionOrigin (A : ActD)
  | freshUnique (n : PatD)
  | openExistsAction (f : FmlD)
  | decomposeFormula (f : FmlD)
  | stepActionEq (a b : ActD)
  | rewriteObserved (A : ActD) (src dst : PatD)
  | rewriteFact (F : FactD) (src dst : PatD)
  | decomposeTermEq (a b : PatD)
  | openExistsFormula (f : FmlD)
  | chainUnique (A : ActD) (n : PatD) (chain : List FactD) (off : Nat)
  | actionOriginAt (A : ActD) (slot : Nat)
  | splitEq (a b : Nat)
  | consumerCollide (n : PatD) (chain : List FactD) (off : Nat)
  | splitAtoms (l r : PatD)
  | conclusionEq (F G : FactD) (s t : Nat)
  | instantiate (φ : FmlD) (σ : List (Nat × PatD)) (ρ : List (Nat × Nat))
  | openExistsMsg (φ : FmlD)
  | kuLog (t : PatD) (s : Nat)
  | kuFact (t : PatD) (j : Nat)
  | inLog (t : PatD) (s : Nat)
  | kuImplicit (t : PatD) (j : Nat)
  | kuUnique (t : PatD) (i j : Nat)
  | kdUnique (t : PatD) (i j : Nat)
  | kdBeforeKu (t : PatD) (i j : Nat)
  | producerAt (F : FactD) (slot : Nat)
  | instanceEq (s t : Nat)
  | splitNotBefore (i j : Nat)
  | kdSource (u : PatD) (s : Nat)
  | kdChainStep (t : PatD) (c : Nat) (u : PatD) (s : Nat)
  | nodeEq (s t : Nat)
  | solvePremise (t l : Nat)
  | edgeUnique (e₁ e₂ : Nat × Nat × Nat × Nat)
  | solveAction (s : Nat) (A : ActD)
  | variants (l r : PatD)
  | irreducibleEq (l r p q : PatD)
  | substitute (x : Nat) (t : PatD)
  | solveFor (l r : PatD) (x : Nat) (t : PatD)
  | defVariants (x : Nat) (t : PatD)
  | sortVariants (fresh : Bool) (t : PatD)
  | normalize (p q : PatD)
  | chainStep (s k t l : Nat)
  deriving Inhabited, Repr

/-- A plan with every signature-specific leaf replaced by an index. -/
inductive PlanD where
  | close
  | reduce (r : RedD) (cases : List PlanD)
  deriving Inhabited, Repr

/-! ## Encoding (runs compiled, in the elaborator) -/

private def idxFun (sig : GProtocolSignature) (f : sig.FunSym) : Option Nat :=
  sig.funSymbols.findIdx? fun g => @decide (g = f) (sig.deqFun g f)

private def idxFact (registry : GRuleRegistry Sig) (s : Sig.FactSym) : Option Nat :=
  (factSyms registry).findIdx? fun t => @decide (t = s) (Sig.deqFact t s)

private def idxAction (registry : GRuleRegistry Sig) (a : Sig.ActionSym) : Option Nat :=
  (actionSyms registry).findIdx? fun b => @decide (b = a) (Sig.deqAction b a)

mutual
def encTerm (sig : GProtocolSignature) : GTerm sig.toGTermSignature → Option TermD
  | .fresh n => some (.fresh n)
  | .const s => some (.const s)
  | .func f args => do
      let i ← idxFun sig f
      let as ← encTermList sig args
      some (.func i as)
def encTermList (sig : GProtocolSignature) : List (GTerm sig.toGTermSignature) →
    Option (List TermD)
  | [] => some []
  | t :: ts => do let d ← encTerm sig t; let ds ← encTermList sig ts; some (d :: ds)
end

mutual
def encPat (sig : GProtocolSignature) : sig.GTermPattern → Option PatD
  | .metaVar id => some (.metaVar id.val)
  | .concrete t => (encTerm sig t).map .concrete
  | .func f args => do
      let i ← idxFun sig f
      let as ← encPatList sig args
      some (.func i as)
def encPatList (sig : GProtocolSignature) : List sig.GTermPattern → Option (List PatD)
  | [] => some []
  | t :: ts => do let d ← encPat sig t; let ds ← encPatList sig ts; some (d :: ds)
end

def encFact (registry : GRuleRegistry Sig) : GFactPattern Sig → Option FactD
  | .In t => (encPat Sig t).map .In
  | .Out t => (encPat Sig t).map .Out
  | .Fr t => (encPat Sig t).map .Fr
  | .KD t => (encPat Sig t).map .KD
  | .KU t => (encPat Sig t).map .KU
  | .ProtoFact s args => do
      let i ← idxFact registry s
      let as ← encPatList Sig args
      some (.proto i as)

def encFactList (registry : GRuleRegistry Sig) :
    List (GFactPattern Sig) → Option (List FactD)
  | [] => some []
  | F :: Fs => do
      let d ← encFact registry F; let ds ← encFactList registry Fs; some (d :: ds)

def encAction (registry : GRuleRegistry Sig) : GActionPattern Sig → Option ActD
  | .Fresh t => (encPat Sig t).map .fresh
  | .K t => (encPat Sig t).map .k
  | .KU t => (encPat Sig t).map .ku
  | .ProtoAction a args => do
      let i ← idxAction registry a
      let as ← encPatList Sig args
      some (.proto i as)

def encSort : VarSort → Nat
  | .msg => 0 | .fresh => 1 | .pub => 2

def encAtom (registry : GRuleRegistry Sig) : FormulaAtom Sig → Option AtomD
  | .action A i => (encAction registry A).map (.action · i.val)
  | .tLt i j => some (.tLt i.val j.val)
  | .tEq i j => some (.tEq i.val j.val)
  | .mEq a b => do let x ← encPat Sig a; let y ← encPat Sig b; some (.mEq x y)

def encFml (registry : GRuleRegistry Sig) : NNFFormula Sig → Option FmlD
  | .tt => some .tt
  | .ff => some .ff
  | .atom pos a => (encAtom registry a).map (.atom pos)
  | .and f g => do let x ← encFml registry f; let y ← encFml registry g; some (.and x y)
  | .or f g => do let x ← encFml registry f; let y ← encFml registry g; some (.or x y)
  | .allM s x f => (encFml registry f).map (.allM (encSort s) x.val)
  | .exM s x f => (encFml registry f).map (.exM (encSort s) x.val)
  | .allT i f => (encFml registry f).map (.allT i.val)
  | .exT i f => (encFml registry f).map (.exT i.val)

def encRed (registry : GRuleRegistry Sig) : Reduction Sig → Option RedD
  | .producer F => (encFact registry F).map .producer
  | .consumes A L off => do
      let a ← encAction registry A; let l ← encFact registry L; some (.consumes a l off)
  | .actionOrigin A => (encAction registry A).map .actionOrigin
  | .actionOriginAt A slot => (encAction registry A).map (.actionOriginAt · slot.val)
  | .splitEq a b => some (.splitEq a.val b.val)
  | .consumerCollide n chain off => do
      let x ← encPat Sig n; let cs ← chain.mapM (encFact registry)
      some (.consumerCollide x cs off)
  | .splitAtoms l r => do
      let x ← encPat Sig l; let y ← encPat Sig r; some (.splitAtoms x y)
  | .conclusionEq F G s t => do
      let x ← encFact registry F; let y ← encFact registry G; some (.conclusionEq x y s.val t.val)
  | .instantiate φ σ ρ => do
      let f ← encFml registry φ
      let σ' ← σ.mapM fun (m, p) => (encPat Sig p).map (m.val, ·)
      some (.instantiate f σ' (ρ.map fun (i, s) => (i.val, s.val)))
  | .openExistsMsg φ => (encFml registry φ).map .openExistsMsg
  | .kuLog t s => (encPat Sig t).map (.kuLog · s.val)
  | .kuFact t j => (encPat Sig t).map (.kuFact · j.val)
  | .inLog t s => (encPat Sig t).map (.inLog · s.val)
  | .kuImplicit t j => (encPat Sig t).map (.kuImplicit · j.val)
  | .kuUnique t i j => (encPat Sig t).map (.kuUnique · i.val j.val)
  | .kdUnique t i j => (encPat Sig t).map (.kdUnique · i.val j.val)
  | .kdBeforeKu t i j => (encPat Sig t).map (.kdBeforeKu · i.val j.val)
  | .producerAt F slot => (encFact registry F).map (.producerAt · slot.val)
  | .instanceEq s t => some (.instanceEq s.val t.val)
  | .splitNotBefore i j => some (.splitNotBefore i.val j.val)
  | .kdSource u s => (encPat Sig u).map (.kdSource · s.val)
  | .kdChainStep t c u s => do
      let x ← encPat Sig t; let y ← encPat Sig u; some (.kdChainStep x c.val y s.val)
  | .chainStep s k t l => some (.chainStep s.val k t.val l)
  | .nodeEq s t => some (.nodeEq s.val t.val)
  | .solvePremise t l => some (.solvePremise t.val l)
  | .solveAction s A => (encAction registry A).map (.solveAction s.val ·)
  | .edgeUnique (s, k, t, l) (s', k', t', l') =>
      some (.edgeUnique (s.val, k, t.val, l) (s'.val, k', t'.val, l'))
  | .variants l r => do
      let x ← encPat Sig l; let y ← encPat Sig r; some (.variants x y)
  | .irreducibleEq l r p q => do
      let x ← encPat Sig l; let y ← encPat Sig r; let u ← encPat Sig p; let v ← encPat Sig q
      some (.irreducibleEq x y u v)
  | .substitute x t => (encPat Sig t).map (.substitute x.val ·)
  | .solveFor l r x t => do
      let a ← encPat Sig l; let b ← encPat Sig r; let u ← encPat Sig t
      some (.solveFor a b x.val u)
  | .defVariants x t => (encPat Sig t).map (.defVariants x.val ·)
  | .sortVariants (.isFresh t) => (encPat Sig t).map (.sortVariants true ·)
  | .sortVariants (.isConst t) => (encPat Sig t).map (.sortVariants false ·)
  | .normalize p q => do
      let x ← encPat Sig p; let y ← encPat Sig q; some (.normalize x y)
  | .freshUnique n => (encPat Sig n).map .freshUnique
  | .openExistsAction f => (encFml registry f).map .openExistsAction
  | .decomposeFormula f => (encFml registry f).map .decomposeFormula
  | .stepActionEq a b => do
      let x ← encAction registry a; let y ← encAction registry b; some (.stepActionEq x y)
  | .rewriteObserved A s d => do
      let a ← encAction registry A; let x ← encPat Sig s; let y ← encPat Sig d
      some (.rewriteObserved a x y)
  | .rewriteFact F s d => do
      let f ← encFact registry F; let x ← encPat Sig s; let y ← encPat Sig d
      some (.rewriteFact f x y)
  | .decomposeTermEq a b => do
      let x ← encPat Sig a; let y ← encPat Sig b; some (.decomposeTermEq x y)
  | .openExistsFormula f => (encFml registry f).map .openExistsFormula
  | .chainUnique A n chain off => do
      let a ← encAction registry A; let x ← encPat Sig n
      let cs ← encFactList registry chain
      some (.chainUnique a x cs off)

mutual
def encodePlan (registry : GRuleRegistry Sig) : Plan Sig → Option PlanD
  | .close .contra => some .close
  | .reduce r cases => do
      let rd ← encRed registry r
      let cs ← encodePlanList registry cases
      some (.reduce rd cs)
def encodePlanList (registry : GRuleRegistry Sig) : List (Plan Sig) → Option (List PlanD)
  | [] => some []
  | p :: ps => do
      let d ← encodePlan registry p; let ds ← encodePlanList registry ps; some (d :: ds)
end

/-! ## A context -/

/-- A constraint, with every signature-specific leaf replaced by an index; the rule of a
`ruleAt` or of a node is its index in the registry's rule list. -/
inductive ConstraintD where
  | formula (φ : FmlD)
  | frPremise (n : PatD) (slot : Nat)
  | factInState (F : FactD) (slot : Nat)
  | premiseAt (F : FactD) (slot : Nat)
  | isFresh (t : PatD)
  | isConst (t : PatD)
  | ruleAt (rule : Nat) (slot : Nat)
  | conclusionAt (F : FactD) (slot : Nat)
  | kdChain (start : PatD) (src : Nat) (goal : PatD) (stop : Nat)
  | node (slot : Nat) (rule : Nat) (inst : List PatD)
  | edge (src k tgt l : Nat)
  | chain (src k tgt l : Nat)
  | irreducible (p : PatD)
  deriving Inhabited, Repr

def encConstraint (registry : GRuleRegistry Sig) : Constraint Sig → Option ConstraintD
  | .formula φ => (encFml registry φ).map .formula
  | .frPremise n s => (encPat Sig n).map (.frPremise · s.val)
  | .factInState F s => (encFact registry F).map (.factInState · s.val)
  | .premiseAt F s => (encFact registry F).map (.premiseAt · s.val)
  | .termCondition (.isFresh t) => (encPat Sig t).map .isFresh
  | .termCondition (.isConst t) => (encPat Sig t).map .isConst
  | .ruleAt rule s => (registry.rules.findIdx? fun r => decide (r = rule)).map (.ruleAt · s.val)
  | .conclusionAt F s => (encFact registry F).map (.conclusionAt · s.val)
  | .kdChain t c u s => do
      let x ← encPat Sig t; let y ← encPat Sig u; some (.kdChain x c.val y s.val)
  | .node s n => do
      let r ← registry.rules.findIdx? fun r => decide (r = n.rule)
      let ps ← encPatList Sig n.inst
      some (.node s.val r ps)
  | .edge s k t l => some (.edge s.val k t.val l)
  | .chain s k t l => some (.chain s.val k t.val l)
  | .irreducible p => (encPat Sig p).map .irreducible

/-- Encode a context. -/
def encodeCtx (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Option (List ConstraintD) :=
  ctx.mapM (encConstraint registry)

/-! ## Plans with explicit leaves

A `LeafPlan` goes to the elaborator as a plan does; its hints (`LeafHint`) are signature-free
already.  Its leaves that are closed in Lean's context go along with it, as contexts
(`ConstraintD`, `encodeCtx`): the tactic rebuilds them as literal contexts (`ctxLiteral`), states
one obligation for each, and the kernel compares them with the obligations `checkLeafPlan`
returns when it checks the proof.  So the tactic never reads a context back from the kernel's
evaluation. -/

/-- A plan with explicit, hinted leaves, with every signature-specific part replaced by an
index. -/
inductive LeafPlanD where
  | leaf (h : LeafHint)
  | reduce (r : RedD) (cases : List LeafPlanD)
  deriving Inhabited, Repr

mutual
def encodeLeafPlan (registry : GRuleRegistry Sig) : LeafPlan Sig → Option LeafPlanD
  | .leaf h => some (.leaf h)
  | .reduce r cases => do
      let rd ← encRed registry r
      let cs ← encodeLeafPlanList registry cases
      some (.reduce rd cs)
def encodeLeafPlanList (registry : GRuleRegistry Sig) :
    List (LeafPlan Sig) → Option (List LeafPlanD)
  | [] => some []
  | p :: ps => do
      let d ← encodeLeafPlan registry p; let ds ← encodeLeafPlanList registry ps; some (d :: ds)
end

end Tamalean.Core.Refutation.Checker
