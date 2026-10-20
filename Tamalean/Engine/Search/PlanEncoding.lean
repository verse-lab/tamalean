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

A term always encodes (`encTerm_isSome`, `encPat_isSome`); a plan does where the registry's tables
have every symbol (`TablesComplete`, `encodeLeafPlan_isSome`), and a context then where the rule
of each of its steps is the registry's (`encodeCtx_isSome`).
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
  | freshUnique (n : PatD)
  | openExistsAction (f : FmlD)
  | decomposeFormula (f : FmlD)
  | rewriteObserved (A : ActD) (src dst : PatD)
  | rewriteFact (F : FactD) (src dst : PatD)
  | decomposeTermEq (a b : PatD)
  | openExistsFormula (f : FmlD)
  | chainUnique (A : ActD) (n : PatD) (chain : List FactD) (off : Nat)
  | splitEq (a b : Nat)
  | consumerCollide (n : PatD) (chain : List FactD) (off : Nat)
  | splitAtoms (l r : PatD)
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
  | splitNotBefore (i j : Nat)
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
  | constructionNormal (s : Nat)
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

/-- A function symbol has an index: the signature's enumeration is complete
(`GTermSignature.funSymbols_complete`). -/
theorem idxFun_isSome (sig : GProtocolSignature) (f : sig.FunSym) :
    (idxFun sig f).isSome = true := by
  unfold idxFun
  rw [List.findIdx?_isSome]
  exact List.any_eq_true.mpr ⟨f, sig.funSymbols_complete f, by simp⟩

mutual
/-- **A ground term always encodes**: its function symbols index the signature's complete
enumeration. -/
theorem encTerm_isSome (sig : GProtocolSignature) :
    (t : GTerm sig.toGTermSignature) → (encTerm sig t).isSome = true
  | .fresh _ => rfl
  | .const _ => rfl
  | .func f args => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (idxFun_isSome sig f)
      obtain ⟨as, has⟩ := Option.isSome_iff_exists.mp (encTermList_isSome sig args)
      simp [encTerm, hi, has]
/-- Companion of `encTerm_isSome`. -/
theorem encTermList_isSome (sig : GProtocolSignature) :
    (ts : List (GTerm sig.toGTermSignature)) → (encTermList sig ts).isSome = true
  | [] => rfl
  | t :: ts => by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encTerm_isSome sig t)
      obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.mp (encTermList_isSome sig ts)
      simp [encTermList, hd, hds]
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
  | .splitEq a b => some (.splitEq a.val b.val)
  | .consumerCollide n chain off => do
      let x ← encPat Sig n; let cs ← chain.mapM (encFact registry)
      some (.consumerCollide x cs off)
  | .splitAtoms l r => do
      let x ← encPat Sig l; let y ← encPat Sig r; some (.splitAtoms x y)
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
  | .splitNotBefore i j => some (.splitNotBefore i.val j.val)
  | .chainStep s k t l => some (.chainStep s.val k t.val l)
  | .constructionNormal s => some (.constructionNormal s.val)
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
  | node (slot : Nat) (rule : Nat) (inst : List PatD)
  | edge (src k tgt l : Nat)
  | chain (src k tgt l : Nat)
  | irreducible (p : PatD)
  | irreducibleAC (p : PatD)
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
  | .node s n => do
      let r ← registry.rules.findIdx? fun r => decide (r = n.rule)
      let ps ← encPatList Sig n.inst
      some (.node s.val r ps)
  | .edge s k t l => some (.edge s.val k t.val l)
  | .chain s k t l => some (.chain s.val k t.val l)
  | .irreducible p => (encPat Sig p).map .irreducible
  | .irreducibleAC p => (encPat Sig p).map .irreducibleAC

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

/-! ## The encodings succeed

A pattern always encodes, its function symbols indexing the signature's complete enumeration; a
fact, an action, a formula, a reduction and a plan with explicit leaves encode where the
registry's tables have every symbol (`TablesComplete`); and a constraint encodes then where the
rule of its loose step or of its node is one of the registry's (`Constraint.RuleIn`). -/

/-- **The registry's tables have every symbol**: every fact symbol and every action symbol of the
signature occurs in one of its rules (`factSyms`, `actionSyms`).  The frontend's models have it:
their symbol enums are their rules' symbols.  Decided once per model. -/
def TablesComplete (registry : GRuleRegistry Sig) : Prop :=
  (∀ s : Sig.FactSym, s ∈ factSyms registry) ∧ (∀ a : Sig.ActionSym, a ∈ actionSyms registry)

/-- The constraint is no loose step and no node, or its rule is one of the registry's: the rule
of a step a constraint names is transported as its index there. -/
def Constraint.RuleIn (registry : GRuleRegistry Sig) : Constraint Sig → Prop
  | .ruleAt rule _ => rule ∈ registry.rules
  | .node _ n => n.rule ∈ registry.rules
  | _ => True

/-- An option that has a value is that value. -/
theorem eq_some_getD {α : Type} [Inhabited α] {o : Option α} (h : o.isSome = true) :
    o = some (o.getD default) := by
  cases o <;> simp_all

/-- A list encodes, in the option monad, where each of its elements does. -/
theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome = true) → (l.mapM f).isSome = true
  | [], _ => rfl
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
        (mapM_isSome l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
      simp [List.mapM_cons, hb, hbs]

/-- An element of a table has an index there. -/
private theorem findIdx?_eq_isSome {α : Type} [DecidableEq α] {l : List α} {a : α}
    (h : a ∈ l) : (l.findIdx? fun b => decide (b = a)).isSome = true := by
  rw [List.findIdx?_isSome]
  exact List.any_eq_true.mpr ⟨a, h, by simp⟩

mutual
/-- **A term pattern always encodes.** -/
theorem encPat_isSome (sig : GProtocolSignature) :
    (p : sig.GTermPattern) → (encPat sig p).isSome = true
  | .metaVar _ => rfl
  | .concrete t => by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encTerm_isSome sig t)
      simp [encPat, hd]
  | .func f args => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (idxFun_isSome sig f)
      obtain ⟨as, has⟩ := Option.isSome_iff_exists.mp (encPatList_isSome sig args)
      simp [encPat, hi, has]
/-- Companion of `encPat_isSome`. -/
theorem encPatList_isSome (sig : GProtocolSignature) :
    (ps : List sig.GTermPattern) → (encPatList sig ps).isSome = true
  | [] => rfl
  | p :: ps => by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encPat_isSome sig p)
      obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.mp (encPatList_isSome sig ps)
      simp [encPatList, hd, hds]
end

/-- `encPat` as a total function, for the proofs below: its value, which it has
(`encPat_isSome`). -/
private def encPatT (sig : GProtocolSignature) (p : sig.GTermPattern) : PatD :=
  (encPat sig p).getD default

private theorem encPat_eq_some (sig : GProtocolSignature) (p : sig.GTermPattern) :
    encPat sig p = some (encPatT sig p) :=
  eq_some_getD (encPat_isSome sig p)

/-- A list whose elements all encode encodes. -/
private theorem mapM_eq_some {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ (l : List α), (∀ a, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [List.mapM_cons, h a, mapM_eq_some l h]

section Tables

variable {registry : GRuleRegistry Sig} (ht : TablesComplete registry)
include ht

/-- **A fact encodes**, where the tables have every symbol. -/
theorem encFact_isSome (F : GFactPattern Sig) : (encFact registry F).isSome = true := by
  cases F with
  | ProtoFact s args =>
      have hi : (idxFact registry s).isSome = true := findIdx?_eq_isSome (ht.1 s)
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hi
      obtain ⟨as, has⟩ := Option.isSome_iff_exists.mp (encPatList_isSome Sig args)
      simp [encFact, hi, has]
  | _ t => simp [encFact, encPat_eq_some]

/-- **An action encodes**, where the tables have every symbol. -/
theorem encAction_isSome (A : GActionPattern Sig) : (encAction registry A).isSome = true := by
  cases A with
  | ProtoAction a args =>
      have hi : (idxAction registry a).isSome = true := findIdx?_eq_isSome (ht.2 a)
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hi
      obtain ⟨as, has⟩ := Option.isSome_iff_exists.mp (encPatList_isSome Sig args)
      simp [encAction, hi, has]
  | _ t => simp [encAction, encPat_eq_some]

/-- **A formula encodes**, where the tables have every symbol. -/
theorem encFml_isSome (φ : NNFFormula Sig) : (encFml registry φ).isSome = true := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom pos a =>
      cases a with
      | action A i =>
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encAction_isSome ht A)
          simp [encFml, encAtom, hd]
      | tLt i j => rfl
      | tEq i j => rfl
      | mEq a b => simp [encFml, encAtom, encPat_eq_some]
  | and f g ihf ihg | or f g ihf ihg =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ihf
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ihg
      simp [encFml, hx, hy]
  | allM _ _ f ih | exM _ _ f ih | allT _ f ih | exT _ f ih =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ih
      simp [encFml, hx]

private def encFactT (F : GFactPattern Sig) : FactD := (encFact registry F).getD default
private def encActionT (A : GActionPattern Sig) : ActD := (encAction registry A).getD default
private def encFmlT (φ : NNFFormula Sig) : FmlD := (encFml registry φ).getD default

private theorem encFact_eq_some (F : GFactPattern Sig) :
    encFact registry F = some (encFactT (registry := registry) F) :=
  eq_some_getD (encFact_isSome ht F)
private theorem encAction_eq_some (A : GActionPattern Sig) :
    encAction registry A = some (encActionT (registry := registry) A) :=
  eq_some_getD (encAction_isSome ht A)
private theorem encFml_eq_some (φ : NNFFormula Sig) :
    encFml registry φ = some (encFmlT (registry := registry) φ) :=
  eq_some_getD (encFml_isSome ht φ)

/-- **A reduction encodes**, where the tables have every symbol. -/
theorem encRed_isSome (r : Reduction Sig) : (encRed registry r).isSome = true := by
  have hfl : ∀ Fs : List (GFactPattern Sig),
      encFactList registry Fs = some (Fs.map (encFactT (registry := registry))) := by
    intro Fs
    induction Fs with
    | nil => rfl
    | cons F Fs ih => simp [encFactList, encFact_eq_some ht F, ih]
  cases r with
  | instantiate φ σ ρ =>
      simp only [encRed, encFml_eq_some ht, encPat_eq_some, Option.map_some]
      rw [mapM_eq_some σ (g := fun x => (x.1.val, encPatT Sig x.2)) (fun _ => rfl)]
      rfl
  | consumerCollide n chain off =>
      simp only [encRed, encPat_eq_some]
      rw [mapM_eq_some chain (g := encFactT (registry := registry)) (encFact_eq_some ht)]
      rfl
  | sortVariants c => cases c <;> simp [encRed, encPat_eq_some]
  | _ => simp [encRed, encPat_eq_some, encFact_eq_some ht, encAction_eq_some ht,
      encFml_eq_some ht, hfl]

/-- **A constraint encodes**, where the tables have every symbol and its rule is the
registry's. -/
theorem encConstraint_isSome {c : Constraint Sig} (hc : c.RuleIn registry) :
    (encConstraint registry c).isSome = true := by
  cases c with
  | formula φ => rw [encConstraint, eq_some_getD (encFml_isSome ht φ)]; rfl
  | factInState F s => rw [encConstraint, eq_some_getD (encFact_isSome ht F)]; rfl
  | premiseAt F s => rw [encConstraint, eq_some_getD (encFact_isSome ht F)]; rfl
  | conclusionAt F s => rw [encConstraint, eq_some_getD (encFact_isSome ht F)]; rfl
  | termCondition t => cases t <;> simp [encConstraint, encPat_eq_some]
  | ruleAt rule s =>
      rw [encConstraint, eq_some_getD (findIdx?_eq_isSome (α := GLawfulProtocolRule Sig) hc)]
      rfl
  | node s n =>
      rw [encConstraint, eq_some_getD (findIdx?_eq_isSome (α := GLawfulProtocolRule Sig) hc),
        eq_some_getD (encPatList_isSome Sig n.inst)]
      rfl
  | _ => simp [encConstraint, encPat_eq_some]

/-- **A context encodes**, where the tables have every symbol and the rule of each of its loose
steps and nodes is the registry's. -/
theorem encodeCtx_isSome {ctx : Ctx Sig} (hc : ∀ c ∈ ctx, c.RuleIn registry) :
    (encodeCtx registry ctx).isSome = true :=
  mapM_isSome ctx fun c h => encConstraint_isSome ht (hc c h)

end Tables

mutual
/-- **A plan with explicit leaves encodes**, where the tables have every symbol. -/
theorem encodeLeafPlan_isSome {registry : GRuleRegistry Sig} (ht : TablesComplete registry) :
    (lp : LeafPlan Sig) → (encodeLeafPlan registry lp).isSome = true
  | .leaf _ => rfl
  | .reduce r cases => by
      rw [encodeLeafPlan, eq_some_getD (encRed_isSome ht r),
        eq_some_getD (encodeLeafPlanList_isSome ht cases)]
      rfl
/-- Companion of `encodeLeafPlan_isSome`. -/
theorem encodeLeafPlanList_isSome {registry : GRuleRegistry Sig} (ht : TablesComplete registry) :
    (lps : List (LeafPlan Sig)) → (encodeLeafPlanList registry lps).isSome = true
  | [] => rfl
  | lp :: lps => by
      rw [encodeLeafPlanList, eq_some_getD (encodeLeafPlan_isSome ht lp),
        eq_some_getD (encodeLeafPlanList_isSome ht lps)]
      rfl
end


end Tamalean.Core.Refutation.Checker
