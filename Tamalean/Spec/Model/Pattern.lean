module

public import Tamalean.Spec.Model.Signature

/-!
# Patterns and their instantiation

Term, fact and action patterns: terms, facts and actions over metavariables (`GTermPattern`,
`GFactPattern`, `GActionPattern`).  The value of a term at a valuation (`GTerm.eval`), its
variables (`GTerm.metas`), and the two checks rule validity reads (`GTerm.wellFormed`,
`GTerm.constructorOnly`); and the same for facts and actions.  The pattern variables `x`, `y` and
`z` (`GTermPattern.x`) are the first three metavariables, which are provided as commonly used
shorthands.

Each function on terms has a companion on lists of terms (`evalList`, `metasList`,
`wellFormedList`, `constructorOnlyList`), which is `List.map`, `List.flatMap` or `List.all` of it
(`evalList_eq`, `metasList_eq`, `wellFormedList_eq`, `constructorOnlyList_eq`, in
`Tamalean/Spec/Model/Proofs/Pattern.lean`).  Lean accepts the recursion through the arguments of
`func` as structural recursion only in this form.  Written with `List.map`, the function would be
defined by well-founded recursion, which neither `rfl` nor `decide` can evaluate, and rule
validity is checked by `rfl`.
-/

@[expose] public section

namespace Tamalean.Spec

/-- Opaque ID for term meta variables.  A distinct type (not `Nat`) to prevent
mix-ups with trace-step indices and their meta variables. -/
structure TermMetaId where
  val : Nat
  deriving DecidableEq

/-- Assignment of term meta variables to ground terms. -/
abbrev TermValuation (TSig : GTermSignature) := TermMetaId → GTerm TSig

/-- Term patterns: terms whose variables are metavariables (`metaVar x`, `?x`), as in a rule or
a formula. -/
abbrev GTermPattern (TSig : GTermSignature) : Type := GTerm TSig TermMetaId

namespace GTermPattern

/-- The metavariable of `x`, `?0`. -/
abbrev x_id : TermMetaId := ⟨0⟩

/-- The metavariable of `y`, `?1`. -/
abbrev y_id : TermMetaId := ⟨1⟩

/-- The metavariable of `z`, `?2`. -/
abbrev z_id : TermMetaId := ⟨2⟩

/-- The pattern variable `x`, the metavariable `?0`.  The theories' equations and the attacker's
rules are written in `x`, `y` (`?1`) and `z` (`?2`). -/
abbrev x {TSig : GTermSignature} : GTermPattern TSig := .metaVar x_id

/-- The pattern variable `y`, the metavariable `?1`. -/
abbrev y {TSig : GTermSignature} : GTermPattern TSig := .metaVar y_id

/-- The pattern variable `z`, the metavariable `?2`. -/
abbrev z {TSig : GTermSignature} : GTermPattern TSig := .metaVar z_id

end GTermPattern

namespace GTerm

mutual

/-- The term with each variable `x` replaced by `σ x`.  At a valuation (`σ : TermValuation TSig`)
it is the value of a pattern, a ground term; at patterns, a substitution. -/
def eval {TSig : GTermSignature} {V W : Type} :
    GTerm TSig V → (V → GTerm TSig W) → GTerm TSig W
  | .metaVar x, σ => σ x
  | .fresh n, _ => .fresh n
  | .const s, _ => .const s
  | .func f args, σ => .func f (evalList args σ)

def evalList {TSig : GTermSignature} {V W : Type} :
    List (GTerm TSig V) → (V → GTerm TSig W) → List (GTerm TSig W)
  | [], _ => []
  | p :: ps, σ => eval p σ :: evalList ps σ

end

mutual

/-- The variables of a term, in order, with repetitions. -/
def metas {TSig : GTermSignature} {V : Type} : GTerm TSig V → List V
  | .metaVar x => [x]
  | .fresh _ | .const _ => []
  | .func _ args => metasList args

def metasList {TSig : GTermSignature} {V : Type} : List (GTerm TSig V) → List V
  | [] => []
  | p :: ps => metas p ++ metasList ps

end

mutual

/-- Every function symbol is applied to the declared number of arguments. -/
def wellFormed {TSig : GTermSignature} {V : Type} : GTerm TSig V → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => args.length == TSig.funArity f && wellFormedList args

def wellFormedList {TSig : GTermSignature} {V : Type} : List (GTerm TSig V) → Bool
  | [] => true
  | p :: ps => wellFormed p && wellFormedList ps

end

mutual

/-- No destructor symbol occurs anywhere in the term (it cannot match or
produce a "stuck" destructor application). -/
def constructorOnly {TSig : GTermSignature} {V : Type} : GTerm TSig V → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => !TSig.isDestructor f && constructorOnlyList args

def constructorOnlyList {TSig : GTermSignature} {V : Type} : List (GTerm TSig V) → Bool
  | [] => true
  | p :: ps => constructorOnly p && constructorOnlyList ps

end

end GTerm

/-- The term patterns over a signature, `Sig.GTermPattern`: dot notation finds it for a term, an
action and a protocol signature alike. -/
abbrev GTermSignature.GTermPattern (TSig : GTermSignature) : Type :=
  Tamalean.Spec.GTermPattern TSig

/-- The term valuations over a signature, `Sig.TermValuation`: dot notation finds it for a term,
an action and a protocol signature alike. -/
abbrev GTermSignature.TermValuation (TSig : GTermSignature) : Type :=
  Tamalean.Spec.TermValuation TSig

/-- Fact patterns: facts with pattern arguments, as in a rule. -/
abbrev GFactPattern (Sig : GProtocolSignature) : Type := GFact Sig TermMetaId

namespace GFact

/-- The fact with each variable `x` of its arguments replaced by `σ x` (`GTerm.eval`). -/
def eval {Sig : GProtocolSignature} {V W : Type} (fp : GFact Sig V)
    (σ : V → GTerm Sig.toGTermSignature W) : GFact Sig W :=
  match fp with
  | .In t => .In (t.eval σ)
  | .Out t => .Out (t.eval σ)
  | .Fr t => .Fr (t.eval σ)
  | .KD t => .KD (t.eval σ)
  | .KU t => .KU (t.eval σ)
  | .K t => .K (t.eval σ)
  | .ProtoFact s args => .ProtoFact s (args.map (·.eval σ))

def metas {Sig : GProtocolSignature} {V : Type} : GFact Sig V → List V
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.metas
  | .ProtoFact _ args => args.flatMap GTerm.metas

/-- Fact symbols applied to the declared number of arguments, with all argument
terms themselves well-formed. -/
def wellFormed {Sig : GProtocolSignature} {V : Type} : GFact Sig V → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.wellFormed
  | .ProtoFact s args =>
    args.length == Sig.factArity s && args.all GTerm.wellFormed

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly {Sig : GProtocolSignature} {V : Type} : GFact Sig V → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.constructorOnly
  | .ProtoFact _ args => args.all GTerm.constructorOnly

end GFact

/-- Action patterns: actions with pattern arguments, as in a rule or a formula. -/
abbrev GActionPattern (Sig : GActionSignature) : Type := GAction Sig TermMetaId

namespace GAction

/-- The action with each variable `x` of its arguments replaced by `σ x` (`GTerm.eval`). -/
def eval {Sig : GActionSignature} {V W : Type} (ap : GAction Sig V)
    (σ : V → GTerm Sig.toGTermSignature W) : GAction Sig W :=
  match ap with
  | .Fresh t => .Fresh (t.eval σ)
  | .K t => .K (t.eval σ)
  | .KU t => .KU (t.eval σ)
  | .ProtoAction a args => .ProtoAction a (args.map (·.eval σ))

def metas {Sig : GActionSignature} {V : Type} : GAction Sig V → List V
  | .Fresh t | .K t | .KU t => t.metas
  | .ProtoAction _ args => args.flatMap GTerm.metas

/-- Action symbols applied to the declared number of arguments, with all
argument terms themselves well-formed. -/
def wellFormed {Sig : GActionSignature} {V : Type} : GAction Sig V → Bool
  | .Fresh t | .K t | .KU t => t.wellFormed
  | .ProtoAction a args =>
    args.length == Sig.actionArity a && args.all GTerm.wellFormed

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly {Sig : GActionSignature} {V : Type} : GAction Sig V → Bool
  | .Fresh t | .K t | .KU t => t.constructorOnly
  | .ProtoAction _ args => args.all GTerm.constructorOnly

end GAction

end Tamalean.Spec
