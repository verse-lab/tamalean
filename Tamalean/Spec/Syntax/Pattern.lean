module

public import Tamalean.Spec.Syntax.Signature

/-!
# Patterns and their instantiation

Term, fact and action patterns: terms, facts and actions over metavariables (`GTermPattern`,
`GFactPattern`, `GActionPattern`).  The value of a term at a valuation (`GTerm.eval`), which is
also its substitution (`GTerm.subst`), its variables (`GTerm.metas`), and the two checks rule
validity reads (`GTerm.wellFormed`, `GTerm.constructorOnly`); and the same for facts and
actions.
-/

@[expose] public section

namespace Tamalean.Core

/-- Opaque ID for term meta variables.  A distinct type (not `Nat`) to prevent
mix-ups with trace-step indices and their meta variables. -/
structure TermMetaId where
  val : Nat
  deriving DecidableEq, Repr, Hashable, Ord

-- `==` on TermMetaId goes through `DecidableEq`, which is lawful.
instance : LawfulBEq TermMetaId where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp

/-- Assignment of term meta variables to ground terms. -/
abbrev TermValuation (TSig : GTermSignature) := TermMetaId → GTerm TSig

/-- Term patterns: terms whose variables are metavariables (`metaVar x`, `?x`), as in a rule or
a formula. -/
abbrev GTermPattern (TSig : GTermSignature) : Type := GTerm TSig TermMetaId

namespace GTerm

variable {TSig : GTermSignature} {V W : Type}

mutual

/-- The term with each variable `x` replaced by `σ x`.  At a valuation (`σ : TermValuation TSig`)
it is the value of a pattern, a ground term; at patterns, a substitution. -/
def eval : GTerm TSig V → (V → GTerm TSig W) → GTerm TSig W
  | .metaVar x, σ => σ x
  | .fresh n, _ => .fresh n
  | .const s, _ => .const s
  | .func f args, σ => .func f (evalList args σ)

def evalList : List (GTerm TSig V) → (V → GTerm TSig W) → List (GTerm TSig W)
  | [], _ => []
  | p :: ps, σ => eval p σ :: evalList ps σ

end

/-- Substitute the variables by terms: `eval`, its arguments swapped. -/
def subst (σ : V → GTerm TSig W) (t : GTerm TSig V) : GTerm TSig W := t.eval σ

mutual

/-- The variables of a term, in order, with repetitions. -/
def metas : GTerm TSig V → List V
  | .metaVar x => [x]
  | .fresh _ | .const _ => []
  | .func _ args => metasList args

def metasList : List (GTerm TSig V) → List V
  | [] => []
  | p :: ps => metas p ++ metasList ps

end

mutual

/-- Every function symbol is applied to the declared number of arguments. -/
def wellFormed : GTerm TSig V → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => args.length == TSig.funArity f && wellFormedList args

def wellFormedList : List (GTerm TSig V) → Bool
  | [] => true
  | p :: ps => wellFormed p && wellFormedList ps

end

mutual

/-- No destructor symbol occurs anywhere in the term (it cannot match or
produce a "stuck" destructor application).  See `GTermSignature.isDestructor`
for the stage-1 no-stuck-terms limitation this enforces. -/
def constructorOnly : GTerm TSig V → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => !TSig.isDestructor f && constructorOnlyList args

def constructorOnlyList : List (GTerm TSig V) → Bool
  | [] => true
  | p :: ps => constructorOnly p && constructorOnlyList ps

end

end GTerm

/-- The term patterns over a signature, `Sig.GTermPattern`: dot notation finds it for a term, an
action and a protocol signature alike. -/
abbrev GTermSignature.GTermPattern (TSig : GTermSignature) : Type :=
  Tamalean.Core.GTermPattern TSig

/-- The term valuations over a signature, `Sig.TermValuation`: dot notation finds it for a term,
an action and a protocol signature alike. -/
abbrev GTermSignature.TermValuation (TSig : GTermSignature) : Type :=
  Tamalean.Core.TermValuation TSig

/-- Fact patterns: facts with pattern arguments, as in a rule. -/
abbrev GFactPattern (Sig : GProtocolSignature) (Kn : Knowledge) : Type := GFact Sig Kn TermMetaId

namespace GFact

variable {Sig : GProtocolSignature} {Kn Kn' : Knowledge} {V W : Type}

/-- The fact with each variable `x` of its arguments replaced by `σ x` (`GTerm.eval`). -/
def eval (fp : GFact Sig Kn V) (σ : V → GTerm Sig.toGTermSignature W) : GFact Sig Kn W :=
  match fp with
  | .In t => .In (t.eval σ)
  | .Out t => .Out (t.eval σ)
  | .Fr t => .Fr (t.eval σ)
  | .Know k t => .Know k (t.eval σ)
  | .ProtoFact s args => .ProtoFact s (args.map (·.eval σ))

/-- Substitute the variables of the arguments by terms (`GTerm.subst`). -/
def subst (σ : V → GTerm Sig.toGTermSignature W) : GFact Sig Kn V → GFact Sig Kn W
  | .In t => .In (t.subst σ)
  | .Out t => .Out (t.subst σ)
  | .Fr t => .Fr (t.subst σ)
  | .Know k t => .Know k (t.subst σ)
  | .ProtoFact s args => .ProtoFact s (args.map (·.subst σ))

def metas : GFact Sig Kn V → List V
  | .In t | .Out t | .Fr t | .Know _ t => t.metas
  | .ProtoFact _ args => args.flatMap GTerm.metas

/-- Fact symbols applied to the declared number of arguments, with all argument
terms themselves well-formed. -/
def wellFormed : GFact Sig Kn V → Bool
  | .In t | .Out t | .Fr t | .Know _ t => t.wellFormed
  | .ProtoFact s args =>
    args.length == Sig.factArity s && args.all GTerm.wellFormed

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly : GFact Sig Kn V → Bool
  | .In t | .Out t | .Fr t | .Know _ t => t.constructorOnly
  | .ProtoFact _ args => args.all GTerm.constructorOnly

/-- **The fact on another layer**: each kind of knowledge `k` becomes `f k`; every other fact stays
as it is. -/
def mapKnow (f : Kn.Fact → Kn'.Fact) : GFact Sig Kn V → GFact Sig Kn' V
  | .In t => .In t
  | .Out t => .Out t
  | .Fr t => .Fr t
  | .Know k t => .Know (f k) t
  | .ProtoFact s args => .ProtoFact s args

end GFact

/-- Action patterns: actions with pattern arguments, as in a rule or a formula. -/
abbrev GActionPattern (Sig : GActionSignature) (Kn : Knowledge) : Type :=
  GAction Sig Kn TermMetaId

namespace GAction

variable {Sig : GActionSignature} {Kn Kn' : Knowledge} {V W : Type}

/-- The action with each variable `x` of its arguments replaced by `σ x` (`GTerm.eval`). -/
def eval (ap : GAction Sig Kn V) (σ : V → GTerm Sig.toGTermSignature W) : GAction Sig Kn W :=
  match ap with
  | .Fresh t => .Fresh (t.eval σ)
  | .Know k t => .Know k (t.eval σ)
  | .ProtoAction a args => .ProtoAction a (args.map (·.eval σ))

/-- Substitute the variables of the arguments by terms (`GTerm.subst`). -/
def subst (σ : V → GTerm Sig.toGTermSignature W) : GAction Sig Kn V → GAction Sig Kn W
  | .Fresh t => .Fresh (t.subst σ)
  | .Know k t => .Know k (t.subst σ)
  | .ProtoAction a args => .ProtoAction a (args.map (·.subst σ))

def metas : GAction Sig Kn V → List V
  | .Fresh t | .Know _ t => t.metas
  | .ProtoAction _ args => args.flatMap GTerm.metas

/-- Action symbols applied to the declared number of arguments, with all
argument terms themselves well-formed. -/
def wellFormed : GAction Sig Kn V → Bool
  | .Fresh t | .Know _ t => t.wellFormed
  | .ProtoAction a args =>
    args.length == Sig.actionArity a && args.all GTerm.wellFormed

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly : GAction Sig Kn V → Bool
  | .Fresh t | .Know _ t => t.constructorOnly
  | .ProtoAction _ args => args.all GTerm.constructorOnly

/-- **The action on another layer**: each kind of knowledge action `k` becomes `f k`; every other
action stays as it is. -/
def mapKnow (f : Kn.Action → Kn'.Action) : GAction Sig Kn V → GAction Sig Kn' V
  | .Fresh t => .Fresh t
  | .Know k t => .Know (f k) t
  | .ProtoAction a args => .ProtoAction a args

end GAction

end Tamalean.Core
