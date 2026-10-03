import Tamalean.Engine.Proof.Checker.RefutationChecker

/-!
# Transporting a plan out of the elaborator and back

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
a plan into one (`encodePlan`, compiled) and reify it as a term.  The kernel
turns it back (`decodePlan`) and checks the result with the same verified
`checkPlan`.  Both directions are untrusted: a wrong table, a bad index or a
mangled tree yields `none`, hence `false`, and never a theorem.

The proofs about these definitions are in `PlanEncodingSound.lean`.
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

/-! ## Decoding (runs in the kernel: structural, no search) -/

mutual
def decTerm (sig : GProtocolSignature) : TermD → Option (GTerm sig.toGTermSignature)
  | .fresh n => some (.fresh n)
  | .const s => some (.const s)
  | .func i args => do
      let f ← sig.funSymbols[i]?
      let as ← decTermList sig args
      some (.func f as)
def decTermList (sig : GProtocolSignature) :
    List TermD → Option (List (GTerm sig.toGTermSignature))
  | [] => some []
  | t :: ts => do let d ← decTerm sig t; let ds ← decTermList sig ts; some (d :: ds)
end

mutual
def decPat (sig : GProtocolSignature) : PatD → Option sig.GTermPattern
  | .metaVar n => some (.metaVar ⟨n⟩)
  | .concrete t => (decTerm sig t).map .concrete
  | .func i args => do
      let f ← sig.funSymbols[i]?
      let as ← decPatList sig args
      some (.func f as)
def decPatList (sig : GProtocolSignature) : List PatD → Option (List sig.GTermPattern)
  | [] => some []
  | t :: ts => do let d ← decPat sig t; let ds ← decPatList sig ts; some (d :: ds)
end

def decFact (ftab : List Sig.FactSym) : FactD → Option (GFactPattern Sig)
  | .In t => (decPat Sig t).map .In
  | .Out t => (decPat Sig t).map .Out
  | .Fr t => (decPat Sig t).map .Fr
  | .KD t => (decPat Sig t).map .KD
  | .KU t => (decPat Sig t).map .KU
  | .proto i args => do
      let s ← ftab[i]?
      let as ← decPatList Sig args
      some (.ProtoFact s as)

def decFactList (ftab : List Sig.FactSym) :
    List FactD → Option (List (GFactPattern Sig))
  | [] => some []
  | F :: Fs => do
      let d ← decFact ftab F; let ds ← decFactList ftab Fs; some (d :: ds)

def decAction (atab : List Sig.ActionSym) : ActD → Option (GActionPattern Sig)
  | .fresh t => (decPat Sig t).map .Fresh
  | .k t => (decPat Sig t).map .K
  | .ku t => (decPat Sig t).map .KU
  | .proto i args => do
      let a ← atab[i]?
      let as ← decPatList Sig args
      some (.ProtoAction a as)

def decSort : Nat → VarSort
  | 0 => .msg | 1 => .fresh | _ => .pub

def decAtom (atab : List Sig.ActionSym) : AtomD → Option (FormulaAtom Sig)
  | .action A i => (decAction atab A).map (.action · ⟨i⟩)
  | .tLt i j => some (.tLt ⟨i⟩ ⟨j⟩)
  | .tEq i j => some (.tEq ⟨i⟩ ⟨j⟩)
  | .mEq a b => do let x ← decPat Sig a; let y ← decPat Sig b; some (.mEq x y)

def decFml (atab : List Sig.ActionSym) : FmlD → Option (NNFFormula Sig)
  | .tt => some .tt
  | .ff => some .ff
  | .atom pos a => (decAtom atab a).map (.atom pos)
  | .and f g => do let x ← decFml atab f; let y ← decFml atab g; some (.and x y)
  | .or f g => do let x ← decFml atab f; let y ← decFml atab g; some (.or x y)
  | .allM s x f => (decFml atab f).map (.allM (decSort s) ⟨x⟩)
  | .exM s x f => (decFml atab f).map (.exM (decSort s) ⟨x⟩)
  | .allT i f => (decFml atab f).map (.allT ⟨i⟩)
  | .exT i f => (decFml atab f).map (.exT ⟨i⟩)

def decRed (ftab : List Sig.FactSym) (atab : List Sig.ActionSym) : RedD → Option (Reduction Sig)
  | .producer F => (decFact ftab F).map .producer
  | .consumes A L off => do
      let a ← decAction atab A; let l ← decFact ftab L; some (.consumes a l off)
  | .actionOrigin A => (decAction atab A).map .actionOrigin
  | .actionOriginAt A slot => (decAction atab A).map (.actionOriginAt · ⟨slot⟩)
  | .splitEq a b => some (.splitEq ⟨a⟩ ⟨b⟩)
  | .consumerCollide n chain off => do
      let x ← decPat Sig n; let cs ← chain.mapM (decFact ftab)
      some (.consumerCollide x cs off)
  | .splitAtoms l r => do
      let x ← decPat Sig l; let y ← decPat Sig r; some (.splitAtoms x y)
  | .conclusionEq F G s t => do
      let x ← decFact ftab F; let y ← decFact ftab G; some (.conclusionEq x y ⟨s⟩ ⟨t⟩)
  | .instantiate φ σ ρ => do
      let f ← decFml atab φ
      let σ' ← σ.mapM fun (m, p) => (decPat Sig p).map (⟨m⟩, ·)
      some (.instantiate f σ' (ρ.map fun (i, s) => (⟨i⟩, ⟨s⟩)))
  | .openExistsMsg φ => (decFml atab φ).map .openExistsMsg
  | .kuLog t s => (decPat Sig t).map (.kuLog · ⟨s⟩)
  | .kuFact t j => (decPat Sig t).map (.kuFact · ⟨j⟩)
  | .inLog t s => (decPat Sig t).map (.inLog · ⟨s⟩)
  | .kuImplicit t j => (decPat Sig t).map (.kuImplicit · ⟨j⟩)
  | .kuUnique t i j => (decPat Sig t).map (.kuUnique · ⟨i⟩ ⟨j⟩)
  | .kdUnique t i j => (decPat Sig t).map (.kdUnique · ⟨i⟩ ⟨j⟩)
  | .kdBeforeKu t i j => (decPat Sig t).map (.kdBeforeKu · ⟨i⟩ ⟨j⟩)
  | .freshUnique n => (decPat Sig n).map .freshUnique
  | .openExistsAction f => (decFml atab f).map .openExistsAction
  | .decomposeFormula f => (decFml atab f).map .decomposeFormula
  | .stepActionEq a b => do
      let x ← decAction atab a; let y ← decAction atab b; some (.stepActionEq x y)
  | .rewriteObserved A s d => do
      let a ← decAction atab A; let x ← decPat Sig s; let y ← decPat Sig d
      some (.rewriteObserved a x y)
  | .rewriteFact F s d => do
      let f ← decFact ftab F; let x ← decPat Sig s; let y ← decPat Sig d
      some (.rewriteFact f x y)
  | .decomposeTermEq a b => do
      let x ← decPat Sig a; let y ← decPat Sig b; some (.decomposeTermEq x y)
  | .openExistsFormula f => (decFml atab f).map .openExistsFormula
  | .chainUnique A n chain off => do
      let a ← decAction atab A; let x ← decPat Sig n
      let cs ← decFactList ftab chain
      some (.chainUnique a x cs off)

mutual
def decodePlan (ftab : List Sig.FactSym) (atab : List Sig.ActionSym) :
    PlanD → Option (Plan Sig)
  | .close => some (.close .contra)
  | .reduce r cases => do
      let rd ← decRed ftab atab r
      let cs ← decodePlanList ftab atab cases
      some (.reduce rd cs)
def decodePlanList (ftab : List Sig.FactSym) (atab : List Sig.ActionSym) :
    List PlanD → Option (List (Plan Sig))
  | [] => some []
  | p :: ps => do
      let d ← decodePlan ftab atab p; let ds ← decodePlanList ftab atab ps; some (d :: ds)
end

/-! ## The verified front door -/

/-- Decode a transported plan and check it.  Composition of an untrusted
reconstruction with the verified checker, so its soundness is `checkPlan`'s. -/
def checkPlanData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (d : PlanD) : Bool :=
  -- the symbol tables are computed once, not once per symbol occurrence
  match decodePlan (factSyms registry) (actionSyms registry) d with
  | some plan => checkPlan registry refs ctx plan
  | none => false

end Tamalean.Core.Refutation.Checker
