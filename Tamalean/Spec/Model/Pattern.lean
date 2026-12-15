module

public import Tamalean.Spec.Model.Signature

/-!
# Patterns and their instantiation

Term, fact and action patterns over metavariables (`GTermPattern`, `GFactPattern`,
`GActionPattern`), their value at a valuation (`eval`), their substitution (`subst`), their
metavariables (`metas`), and the two checks rule validity reads (`wellFormed`,
`constructorOnly`).  The pattern variables `x`, `y` and `z` (`GTermPattern.x`) are the first
three metavariables, which are provided as commonly used shorthands.

Each function on term patterns has a companion on lists of patterns (`evalList`, `metasList`,
`substList`, `wellFormedList`, `constructorOnlyList`), which is `List.map`, `List.flatMap` or
`List.all` of it (`evalList_eq`, `metasList_eq`, `substList_eq`, `wellFormedList_eq`,
`constructorOnlyList_eq`, in `Tamalean/Spec/Model/Proofs/Pattern.lean`).  Lean accepts the
recursion through the arguments of `func` as structural recursion only in this form.  Written
with `List.map`, the function would be defined by well-founded recursion, which neither `rfl`
nor `decide` can evaluate, and rule validity is checked by `rfl`.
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

/-- A term with meta variables at the leaves: mirrors `GTerm` plus `metaVar`.  Its other leaves
are the names: a fresh name (`fresh n`, `~n`) and a public name (`const s`, `'s'`). -/
inductive GTermPattern (TSig : GTermSignature) where
  | metaVar : TermMetaId → GTermPattern TSig
  | fresh : Nat → GTermPattern TSig
  | const : String → GTermPattern TSig
  | func : (f : TSig.FunSym) → (args : List (GTermPattern TSig)) → GTermPattern TSig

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

mutual

def eval {TSig : GTermSignature} : GTermPattern TSig → TermValuation TSig → GTerm TSig
  | .metaVar id, tv => tv id
  | .fresh n, _ => .fresh n
  | .const s, _ => .const s
  | .func f args, tv => .func f (evalList args tv)

def evalList {TSig : GTermSignature} :
    List (GTermPattern TSig) → TermValuation TSig → List (GTerm TSig)
  | [], _ => []
  | p :: ps, tv => eval p tv :: evalList ps tv

end

mutual

def metas {TSig : GTermSignature} : GTermPattern TSig → List TermMetaId
  | .metaVar id => [id]
  | .fresh _ | .const _ => []
  | .func _ args => metasList args

def metasList {TSig : GTermSignature} : List (GTermPattern TSig) → List TermMetaId
  | [] => []
  | p :: ps => metas p ++ metasList ps

end

mutual

/-- Substitute meta variables by patterns. -/
def subst {TSig : GTermSignature} (σ : TermMetaId → GTermPattern TSig) :
    GTermPattern TSig → GTermPattern TSig
  | .metaVar id => σ id
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func f (substList σ args)

def substList {TSig : GTermSignature} (σ : TermMetaId → GTermPattern TSig) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => subst σ p :: substList σ ps

end

mutual

/-- Every function symbol is applied to the declared number of arguments. -/
def wellFormed {TSig : GTermSignature} : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => args.length == TSig.funArity f && wellFormedList args

def wellFormedList {TSig : GTermSignature} : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => wellFormed p && wellFormedList ps

end

mutual

/-- No destructor symbol occurs anywhere in the pattern (it cannot match or
produce a "stuck" destructor application). -/
def constructorOnly {TSig : GTermSignature} : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => !TSig.isDestructor f && constructorOnlyList args

def constructorOnlyList {TSig : GTermSignature} : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => constructorOnly p && constructorOnlyList ps

end

end GTermPattern

/-- The term patterns over a signature, `Sig.GTermPattern`: dot notation finds it for a term, an
action and a protocol signature alike. -/
abbrev GTermSignature.GTermPattern (TSig : GTermSignature) : Type :=
  Tamalean.Spec.GTermPattern TSig

/-- The term valuations over a signature, `Sig.TermValuation`: dot notation finds it for a term,
an action and a protocol signature alike. -/
abbrev GTermSignature.TermValuation (TSig : GTermSignature) : Type :=
  Tamalean.Spec.TermValuation TSig

/-- A fact with pattern arguments: mirrors `GFact`. -/
inductive GFactPattern (Sig : GProtocolSignature) where
  | In : Sig.GTermPattern → GFactPattern Sig
  | Out : Sig.GTermPattern → GFactPattern Sig
  | Fr : Sig.GTermPattern → GFactPattern Sig
  | KD : Sig.GTermPattern → GFactPattern Sig
  | KU : Sig.GTermPattern → GFactPattern Sig
  | K : Sig.GTermPattern → GFactPattern Sig
  | ProtoFact : (s : Sig.FactSym) → (args : List Sig.GTermPattern) → GFactPattern Sig

namespace GFactPattern

def eval {Sig : GProtocolSignature} (fp : GFactPattern Sig) (tv : Sig.TermValuation) :
    GFact Sig :=
  match fp with
  | .In t => .In (t.eval tv)
  | .Out t => .Out (t.eval tv)
  | .Fr t => .Fr (t.eval tv)
  | .KD t => .KD (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .K t => .K (t.eval tv)
  | .ProtoFact s args => .ProtoFact s (args.map (·.eval tv))

def metas {Sig : GProtocolSignature} : GFactPattern Sig → List TermMetaId
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.metas
  | .ProtoFact _ args => args.flatMap GTermPattern.metas

def subst {Sig : GProtocolSignature} (σ : TermMetaId → Sig.GTermPattern) :
    GFactPattern Sig → GFactPattern Sig
  | .In t => .In (t.subst σ)
  | .Out t => .Out (t.subst σ)
  | .Fr t => .Fr (t.subst σ)
  | .KD t => .KD (t.subst σ)
  | .KU t => .KU (t.subst σ)
  | .K t => .K (t.subst σ)
  | .ProtoFact s args => .ProtoFact s (args.map (·.subst σ))

/-- Fact symbols applied to the declared number of arguments, with all argument
patterns themselves well-formed. -/
def wellFormed {Sig : GProtocolSignature} : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.wellFormed
  | .ProtoFact s args =>
    args.length == Sig.factArity s && args.all GTermPattern.wellFormed

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly {Sig : GProtocolSignature} : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.constructorOnly
  | .ProtoFact _ args => args.all GTermPattern.constructorOnly

end GFactPattern

/-- An action fact with pattern arguments: mirrors `GAction`. -/
inductive GActionPattern (Sig : GActionSignature) where
  | Fresh : Sig.GTermPattern → GActionPattern Sig
  | K : Sig.GTermPattern → GActionPattern Sig
  | KU : Sig.GTermPattern → GActionPattern Sig
  | ProtoAction : (a : Sig.ActionSym) → (args : List Sig.GTermPattern) → GActionPattern Sig

namespace GActionPattern

def eval {Sig : GActionSignature} (ap : GActionPattern Sig) (tv : Sig.TermValuation) :
    GAction Sig :=
  match ap with
  | .Fresh t => .Fresh (t.eval tv)
  | .K t => .K (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .ProtoAction a args => .ProtoAction a (args.map (·.eval tv))

def metas {Sig : GActionSignature} : GActionPattern Sig → List TermMetaId
  | .Fresh t | .K t | .KU t => t.metas
  | .ProtoAction _ args => args.flatMap GTermPattern.metas

def subst {Sig : GActionSignature} (σ : TermMetaId → Sig.GTermPattern) :
    GActionPattern Sig → GActionPattern Sig
  | .Fresh t => .Fresh (t.subst σ)
  | .K t => .K (t.subst σ)
  | .KU t => .KU (t.subst σ)
  | .ProtoAction a args => .ProtoAction a (args.map (·.subst σ))

/-- Action symbols applied to the declared number of arguments, with all
argument patterns themselves well-formed. -/
def wellFormed {Sig : GActionSignature} : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.wellFormed
  | .ProtoAction a args =>
    args.length == Sig.actionArity a && args.all GTermPattern.wellFormed

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly {Sig : GActionSignature} : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.constructorOnly
  | .ProtoAction _ args => args.all GTermPattern.constructorOnly

end GActionPattern

end Tamalean.Spec
