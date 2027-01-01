module

import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Normalized.ConstraintLanguage
public import Tamalean.Engine.Proof.Checker.Refutation

/-!
# Transporting a plan out of the search, to the elaborator

A `Plan` is untrusted data: anything may produce one, as long as `checkPlan`
verifies it.  Computation performed *during elaboration* leaves no trace in the
proof term, so the plan synthesizer can run compiled — at native speed, with no
axiom — and hand the kernel its result.  What stands in the way is purely
representational: `Plan Sig` is signature-dependent, so a meta-program cannot
name its type statically (`evalExpr` needs a type known at compile time), and a
protocol's fact and action symbols have no printable form to rebuild them from.

This module supplies the missing representation.  `LeafPlanD` mirrors a plan (`LeafPlan`)
with every signature-specific leaf replaced by an index:

* function symbols index `Sig.funSymbols`, the enumeration the signature already
  carries;
* fact and action symbols index tables harvested from the registry's own rules
  (`factSyms`/`actionSyms`) — every symbol a protocol can mention occurs in some
  rule.

`LeafPlanD` is an ordinary monomorphic inductive, so the elaborator can evaluate
a plan into one (`encodeLeafPlan`, compiled).  The tactics rebuild it there as a literal
plan term (`planE`, `RefutationInteractive.lean`), resolving each index against the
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

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Symbol tables (derived from the registry, identical on both sides) -/

@[expose] def factSymOf : GFactPattern Sig → Option Sig.FactSym
  | .ProtoFact s _ => some s
  | _ => none

@[expose] def actionSymOf : GActionPattern Sig → Option Sig.ActionSym
  | .ProtoAction a _ => some a
  | _ => none

/-- Every fact symbol the protocol can mention, in registry order. -/
@[expose] def factSyms (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : List Sig.FactSym :=
  haveI := Sig.deqFact
  (registry.rules.flatMap fun lr =>
    (lr.rule.premises ++ lr.rule.conclusions).filterMap factSymOf).eraseDups

/-- Every action symbol the protocol can mention, in registry order. -/
@[expose] def actionSyms (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : List Sig.ActionSym :=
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
  | fresh (n : Nat)
  | const (s : String)
  | func (f : Nat) (args : List PatD)
  deriving Inhabited, Repr

inductive FactD where
  | In (t : PatD) | Out (t : PatD) | Fr (t : PatD) | KD (t : PatD) | KU (t : PatD)
  | K (t : PatD)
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
  | freshUnique (n : PatD)
  | openExistsAction (f : FmlD)
  | decomposeFormula (f : FmlD)
  | rewriteObserved (A : ActD) (src dst : PatD)
  | decomposeTermEq (a b : PatD)
  | openExistsFormula (f : FmlD)
  | chainUnique (A : ActD) (n : PatD) (chain : List FactD) (off : Nat)
  | splitEq (a b : Nat)
  | consumerCollide (n : PatD) (chain : List FactD) (off : Nat)
  | splitAtoms (l r : PatD)
  | instantiate (φ : FmlD) (σ : List (Nat × PatD)) (ρ : List (Nat × Nat))
  | openExistsMsg (φ : FmlD)
  | kuImplicit (t : PatD) (j : Nat)
  | kuUnique (t : PatD) (i j : Nat)
  | kdUnique (t : PatD) (i j : Nat)
  | kdBeforeKu (t : PatD) (i j : Nat)
  | splitNotBefore (i j : Nat)
  | injectiveEdge (s k t l j : Nat)
  | injectiveMono (i l j l' p : Nat)
  | nodeEq (s t : Nat)
  | solvePremise (t l : Nat)
  | edgeUnique (e₁ e₂ : Nat × Nat × Nat × Nat)
  | solveAction (s : Nat) (A : ActD)
  | variants (l r : PatD)
  | irreducibleEq (l r p q : PatD)
  | substitute (x : Nat) (t : PatD) (pos : Nat)
  | solveFor (l r : PatD) (x : Nat) (t : PatD)
  | splitGroupAtoms (l r u v : PatD)
  | nameTerm (fresh : Bool) (t : PatD)
  | changeVar (x : Nat) (f : Nat) (s : PatD)
  | root (l r a b : PatD) (g : Nat)
  | cancel (l r c a b : PatD)
  | defVariants (x : Nat) (t : PatD)
  | sortVariants (fresh : Bool) (t : PatD)
  | chainStep (s k t l : Nat)
  | constructionNormal (s : Nat)
  | substituteSlot (s t : Nat)
  deriving Inhabited, Repr

/-! ## Encoding (runs compiled, in the elaborator) -/

def idxFun (sig : GProtocolSignature) (f : sig.FunSym) : Option Nat :=
  sig.funSymbols.findIdx? fun g => @decide (g = f) (sig.deqFun g f)

@[expose] def idxFact (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (s : Sig.FactSym) : Option Nat :=
  (factSyms registry).findIdx? fun t => @decide (t = s) (Sig.deqFact t s)

@[expose] def idxAction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (a : Sig.ActionSym) : Option Nat :=
  (actionSyms registry).findIdx? fun b => @decide (b = a) (Sig.deqAction b a)

mutual
@[expose] def encTerm (sig : GProtocolSignature) : GTerm sig.toGTermSignature → Option TermD
  | .fresh n => some (.fresh n)
  | .const s => some (.const s)
  | .func f args => do
      let i ← idxFun sig f
      let as ← encTermList sig args
      some (.func i as)
@[expose] def encTermList (sig : GProtocolSignature) : List (GTerm sig.toGTermSignature) →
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
@[expose] def encPat (sig : GProtocolSignature) : sig.GTermPattern → Option PatD
  | .metaVar id => some (.metaVar id.val)
  | .fresh n => some (.fresh n)
  | .const s => some (.const s)
  | .func f args => do
      let i ← idxFun sig f
      let as ← encPatList sig args
      some (.func i as)
@[expose] def encPatList (sig : GProtocolSignature) : List sig.GTermPattern → Option (List PatD)
  | [] => some []
  | t :: ts => do let d ← encPat sig t; let ds ← encPatList sig ts; some (d :: ds)
end

@[expose] def encFact (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : GFactPattern Sig → Option FactD
  | .In t => (encPat Sig t).map .In
  | .Out t => (encPat Sig t).map .Out
  | .Fr t => (encPat Sig t).map .Fr
  | .KD t => (encPat Sig t).map .KD
  | .KU t => (encPat Sig t).map .KU
  | .K t => (encPat Sig t).map .K
  | .ProtoFact s args => do
      let i ← idxFact registry s
      let as ← encPatList Sig args
      some (.proto i as)

@[expose] def encFactList (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    List (GFactPattern Sig) → Option (List FactD)
  | [] => some []
  | F :: Fs => do
      let d ← encFact registry F; let ds ← encFactList registry Fs; some (d :: ds)

@[expose] def encAction (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : GActionPattern Sig → Option ActD
  | .Fresh t => (encPat Sig t).map .fresh
  | .K t => (encPat Sig t).map .k
  | .KU t => (encPat Sig t).map .ku
  | .ProtoAction a args => do
      let i ← idxAction registry a
      let as ← encPatList Sig args
      some (.proto i as)

def encSort : VarSort → Nat
  | .msg => 0 | .fresh => 1 | .pub => 2

def encAtom (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : FormulaAtom Sig → Option AtomD
  | .action A i => (encAction registry A).map (.action · i.val)
  | .tLt i j => some (.tLt i.val j.val)
  | .tEq i j => some (.tEq i.val j.val)
  | .mEq a b => do let x ← encPat Sig a; let y ← encPat Sig b; some (.mEq x y)

@[expose] def encFml (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : NNFFormula Sig → Option FmlD
  | .tt => some .tt
  | .ff => some .ff
  | .atom pos a => (encAtom registry a).map (.atom pos)
  | .and f g => do let x ← encFml registry f; let y ← encFml registry g; some (.and x y)
  | .or f g => do let x ← encFml registry f; let y ← encFml registry g; some (.or x y)
  | .allM s x f => (encFml registry f).map (.allM (encSort s) x.val)
  | .exM s x f => (encFml registry f).map (.exM (encSort s) x.val)
  | .allT i f => (encFml registry f).map (.allT i.val)
  | .exT i f => (encFml registry f).map (.exT i.val)

@[expose] def encRed (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Reduction Sig → Option RedD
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
  | .kuImplicit t j => (encPat Sig t).map (.kuImplicit · j.val)
  | .kuUnique t i j => (encPat Sig t).map (.kuUnique · i.val j.val)
  | .kdUnique t i j => (encPat Sig t).map (.kdUnique · i.val j.val)
  | .kdBeforeKu t i j => (encPat Sig t).map (.kdBeforeKu · i.val j.val)
  | .splitNotBefore i j => some (.splitNotBefore i.val j.val)
  | .injectiveEdge s k t l j => some (.injectiveEdge s.val k t.val l j.val)
  | .injectiveMono i l j l' p => some (.injectiveMono i.val l j.val l' p)
  | .chainStep s k t l => some (.chainStep s.val k t.val l)
  | .constructionNormal s => some (.constructionNormal s.val)
  | .substituteSlot s t => some (.substituteSlot s.val t.val)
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
  | .substitute x t pos => (encPat Sig t).map (.substitute x.val · pos)
  | .solveFor l r x t => do
      let a ← encPat Sig l; let b ← encPat Sig r; let u ← encPat Sig t
      some (.solveFor a b x.val u)
  | .splitGroupAtoms l r u v => do
      let a ← encPat Sig l; let b ← encPat Sig r; let x ← encPat Sig u; let y ← encPat Sig v
      some (.splitGroupAtoms a b x y)
  | .nameTerm (.isFresh t) => (encPat Sig t).map (.nameTerm true ·)
  | .nameTerm (.isConst t) => (encPat Sig t).map (.nameTerm false ·)
  | .changeVar x f t => do
      let i ← idxFun Sig f; let u ← encPat Sig t
      some (.changeVar x.val i u)
  | .root l r a b g => do
      let x ← encPat Sig l; let y ← encPat Sig r; let u ← encPat Sig a; let v ← encPat Sig b
      some (.root x y u v g)
  | .cancel l r c a b => do
      let x ← encPat Sig l; let y ← encPat Sig r; let z ← encPat Sig c
      let u ← encPat Sig a; let v ← encPat Sig b
      some (.cancel x y z u v)
  | .defVariants x t => (encPat Sig t).map (.defVariants x.val ·)
  | .sortVariants (.isFresh t) => (encPat Sig t).map (.sortVariants true ·)
  | .sortVariants (.isConst t) => (encPat Sig t).map (.sortVariants false ·)
  | .freshUnique n => (encPat Sig n).map .freshUnique
  | .openExistsAction f => (encFml registry f).map .openExistsAction
  | .decomposeFormula f => (encFml registry f).map .decomposeFormula
  | .rewriteObserved A s d => do
      let a ← encAction registry A; let x ← encPat Sig s; let y ← encPat Sig d
      some (.rewriteObserved a x y)
  | .decomposeTermEq a b => do
      let x ← encPat Sig a; let y ← encPat Sig b; some (.decomposeTermEq x y)
  | .openExistsFormula f => (encFml registry f).map .openExistsFormula
  | .chainUnique A n chain off => do
      let a ← encAction registry A; let x ← encPat Sig n
      let cs ← encFactList registry chain
      some (.chainUnique a x cs off)

/-! ## A context -/

/-- A constraint, with every signature-specific leaf replaced by an index; the rule of a node is
its index in the registry's rule list. -/
inductive ConstraintD where
  | formula (φ : FmlD)
  | isFresh (t : PatD)
  | isConst (t : PatD)
  | node (slot : Nat) (rule : Nat) (inst : List PatD)
  | edge (src k tgt l : Nat)
  | chain (src k tgt l : Nat)
  | irreducible (p : PatD)
  | irreducibleAC (p : PatD)
  | last (slot : Nat)
  | solved (φ : FmlD)
  deriving Inhabited, Repr

@[expose] def encConstraint (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Constraint Sig → Option ConstraintD
  | .formula φ => (encFml registry φ).map .formula
  | .termCondition (.isFresh t) => (encPat Sig t).map .isFresh
  | .termCondition (.isConst t) => (encPat Sig t).map .isConst
  | .node s n => do
      let r ← registry.rules.findIdx? fun r => decide (r = n.rule)
      let ps ← encPatList Sig n.inst
      some (.node s.val r ps)
  | .edge s k t l => some (.edge s.val k t.val l)
  | .chain s k t l => some (.chain s.val k t.val l)
  | .irreducible p => (encPat Sig p).map .irreducible
  | .irreducibleAC p => (encPat Sig p).map .irreducibleAC
  | .last s => some (.last s.val)
  | .solved φ => (encFml registry φ).map .solved

/-- Encode a context. -/
@[expose] def encodeCtx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Option (List ConstraintD) :=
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
@[expose] def encodeLeafPlan (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : LeafPlan Sig → Option LeafPlanD
  | .leaf h => some (.leaf h)
  | .reduce r cases => do
      let rd ← encRed registry r
      let cs ← encodeLeafPlanList registry cases
      some (.reduce rd cs)
@[expose] def encodeLeafPlanList (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    List (LeafPlan Sig) → Option (List LeafPlanD)
  | [] => some []
  | p :: ps => do
      let d ← encodeLeafPlan registry p; let ds ← encodeLeafPlanList registry ps; some (d :: ds)
end

/-! ## The encodings succeed

A pattern always encodes, its function symbols indexing the signature's complete enumeration; a
fact, an action, a formula, a reduction and a plan with explicit leaves encode where the
registry's tables have every symbol (`TablesComplete`); and a constraint encodes then where the
rule of its node is one of the registry's (`Constraint.RuleIn`). -/

/-- **The registry's tables have every symbol**: every fact symbol and every action symbol of the
signature occurs in one of its rules (`factSyms`, `actionSyms`).  The frontend's models have it:
their symbol enums are their rules' symbols.  Decided once per model. -/
@[expose] def TablesComplete (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  (∀ s : Sig.FactSym, s ∈ factSyms registry) ∧ (∀ a : Sig.ActionSym, a ∈ actionSyms registry)

/-- The constraint is no node, or its rule is one of the registry's: the rule of a step a
constraint names is transported as its index there. -/
@[expose] def Constraint.RuleIn (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Constraint Sig → Prop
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
  | .metaVar _ | .fresh _ | .const _ => rfl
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

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] (ht : TablesComplete registry)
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
  | nameTerm c => cases c <;> simp [encRed, encPat_eq_some]
  | changeVar x f t =>
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (idxFun_isSome Sig f)
      simp [encRed, encPat_eq_some, hi]
  | _ => simp [encRed, encPat_eq_some, encAction_eq_some ht, encFml_eq_some ht, hfl]

/-- **A constraint encodes**, where the tables have every symbol and its rule is the
registry's. -/
theorem encConstraint_isSome {c : Constraint Sig} (hc : c.RuleIn registry) :
    (encConstraint registry c).isSome = true := by
  cases c with
  | formula φ => rw [encConstraint, eq_some_getD (encFml_isSome ht φ)]; rfl
  | solved φ => rw [encConstraint, eq_some_getD (encFml_isSome ht φ)]; rfl
  | termCondition t => cases t <;> simp [encConstraint, encPat_eq_some]
  | node s n =>
      rw [encConstraint, eq_some_getD (findIdx?_eq_isSome (α := GLawfulProtocolRule Sig) hc),
        eq_some_getD (encPatList_isSome Sig n.inst)]
      rfl
  | _ => simp [encConstraint, encPat_eq_some]

/-- **A context encodes**, where the tables have every symbol and the rule of each of its nodes is
the registry's. -/
theorem encodeCtx_isSome {ctx : Ctx Sig} (hc : ∀ c ∈ ctx, c.RuleIn registry) :
    (encodeCtx registry ctx).isSome = true :=
  mapM_isSome ctx fun c h => encConstraint_isSome ht (hc c h)

end Tables

mutual
/-- **A plan with explicit leaves encodes**, where the tables have every symbol. -/
theorem encodeLeafPlan_isSome {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ht : TablesComplete registry) :
    (lp : LeafPlan Sig) → (encodeLeafPlan registry lp).isSome = true
  | .leaf _ => rfl
  | .reduce r cases => by
      rw [encodeLeafPlan, eq_some_getD (encRed_isSome ht r),
        eq_some_getD (encodeLeafPlanList_isSome ht cases)]
      rfl
/-- Companion of `encodeLeafPlan_isSome`. -/
theorem encodeLeafPlanList_isSome {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ht : TablesComplete registry) :
    (lps : List (LeafPlan Sig)) → (encodeLeafPlanList registry lps).isSome = true
  | [] => rfl
  | lp :: lps => by
      rw [encodeLeafPlanList, eq_some_getD (encodeLeafPlan_isSome ht lp),
        eq_some_getD (encodeLeafPlanList_isSome ht lps)]
      rfl
end


end Tamalean.Engine.Refutation.Checker
