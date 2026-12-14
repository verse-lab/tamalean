module

public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Formula
public import Tamalean.Spec.Syntax.Equations
public import Tamalean.Spec.Syntax.Theories.Multiset
public import Tamalean.Spec.Syntax.Theories.Xor
public import Tamalean.Spec.Syntax.Theories.DHGroup
public import Tamalean.Spec.Syntax.Theories.DHModule
public import Tamalean.Spec.Syntax.Attacker

/-!
# A model

A model is what a human writes down about a protocol: its equational builtins, its equations as
written, its attacker, its protocol rules and its restrictions, over a signature.  This file has
the data and the functions of it that a statement reads: the model's equations (its builtins'
then the user's, `Model.equations`), its union symbols and the rules of its traces (the
attacker's then the protocol's, `Model.rules`).  What its traces are and what a lemma states are in `Tamalean/Spec/Model.lean`.

**Builtins.**  A model names a set of equational builtins (Diffie–Hellman, its additive form,
xor, multiset), each at most once, as Tamarin's `builtins:` sets independent flags.  Every
definition here works for any set.  The engine proves lemmas of models with at most one
equational builtin: the frontend refuses two, and a normalizer exists for one at a time.  The
subterm-convergent builtins (`hashing`, `signing`, …) are not builtins here: the reader expands
them into symbols and equations, as Tamarin does.

**Equations.**  `Model.userEquations` is one list of pairs `(lhs, rhs)`, in the order the user
wrote them, as Tamarin's `equations:`.  The engine reads two kinds: `f(args) = x` with `x` a variable of
an argument, and `f(args) = c` with `c` a nullary symbol.

**The attacker** is a field: a model may have any attacker.  `DYModel` fixes it to the
Dolev–Yao attacker: the textbook attacker of Tamarin's publications (`TextbookAttacker.rules`),
with a rule that takes apart each union of the model's builtins.  The frontend generates
`DYModel`s, and the engine proves the lemmas of these models only.  A model with another attacker
(one without `pub`, say) is a `Model` with its own meaning.

Nothing of the engine's split attacker is defined here, and no file outside the specification
adds a name to `Model` (`scripts/guards/SpecBoundary.lean` checks).
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

/-- The kinds of equational builtin; a model names each at most once. -/
inductive Model.BuiltinKind where
  | diffieHellman
  | diffieHellmanAdditive
  | xor
  | multiset
  deriving DecidableEq

/-- **The equational builtins**, with their symbols: Diffie–Hellman exponentiation
(`diffie-hellman`), its additive form (`diffie-hellman-additive`), xor and multiset union. -/
inductive Model.Builtin (TSig : GTermSignature) where
  | diffieHellman (S : Theories.DHGroup.Symbols TSig)
  | diffieHellmanAdditive (S : Theories.DHModule.Symbols TSig)
  | xor (xor zero : TSig.FunSym)
  | multiset (S : Theories.Multiset.Symbols TSig)

namespace Model.Builtin

/-- The builtin's kind. -/
def kind {TSig : GTermSignature} : Model.Builtin TSig → Model.BuiltinKind
  | .diffieHellman _ => .diffieHellman
  | .diffieHellmanAdditive _ => .diffieHellmanAdditive
  | .xor _ _ => .xor
  | .multiset _ => .multiset

/-- **The builtin's equations**, from the library of theories. -/
def equations {TSig : GTermSignature} : Model.Builtin TSig → Equations TSig
  | .diffieHellman S => Theories.DHGroup.eqs S
  | .diffieHellmanAdditive S => Theories.DHModule.eqs S
  | .xor x z => Theories.Xor.xorEqs x z
  | .multiset S => Theories.Multiset.eqs S

/-- **The unions the attacker takes apart**: multiset union's.  No equation can say that a symbol
is a union, so the builtin names it. -/
def unions {TSig : GTermSignature} : Model.Builtin TSig → List (Theories.Multiset.Symbols TSig)
  | .multiset S => [S]
  | _ => []

end Model.Builtin

/-- **A model**: its builtins, its equations as written, its attacker's rules, its protocol rules
and its restrictions, over the signature `Sig`.  The protocol rules are of protocol role
(`protocol`, decided when the model is defined), and no builtin kind is named twice. -/
structure Model (Sig : GProtocolSignature) where
  /-- the equational builtins -/
  builtins : List (Model.Builtin Sig.toGTermSignature) := []
  /-- no kind of builtin is named twice -/
  builtins_nodup : (builtins.map Model.Builtin.kind).Nodup := by decide
  /-- the user's equations, as written -/
  userEquations : Equations Sig.toGTermSignature
  /-- the attacker's rules -/
  attacker : List (GLawfulProtocolRule Sig)
  /-- the protocol's rules -/
  protocolRules : List (GLawfulProtocolRule Sig)
  /-- the restrictions: every trace of the model satisfies each -/
  restrictions : List (TraceFormula Sig) := []
  /-- the protocol's rules are of protocol role -/
  protocol : protocolRules.all (fun lr => decide (lr.role = .protocol)) = true := by decide

namespace Model

/-- **The model's equations**: its builtins', then the user's. -/
def equations {Sig : GProtocolSignature} (M : Model Sig) : Equations Sig.toGTermSignature :=
  M.builtins.flatMap Model.Builtin.equations ++ M.userEquations

/-- **The unions the attacker takes apart**: its builtins'. -/
def unions {Sig : GProtocolSignature} (M : Model Sig) :
    List (Theories.Multiset.Symbols Sig.toGTermSignature) :=
  M.builtins.flatMap Model.Builtin.unions

/-- **The rules of the model's traces**: the attacker's, then the protocol's. -/
def rules {Sig : GProtocolSignature} (M : Model Sig) : List (GLawfulProtocolRule Sig) :=
  M.attacker ++ M.protocolRules

end Model

/-- **A model against the Dolev–Yao attacker**: the textbook attacker of Tamarin's publications,
which receives and sends, makes public and fresh names, applies every function symbol and takes
every union of the builtins apart, all modulo the equations.  The attacker is filled in, and
`isDY` records it. -/
structure DYModel (Sig : GProtocolSignature) extends Model Sig where
  attacker := TextbookAttacker.rules Sig (builtins.flatMap Model.Builtin.unions)
  /-- the attacker is the textbook attacker -/
  isDY : attacker = TextbookAttacker.rules Sig (builtins.flatMap Model.Builtin.unions) := by rfl

end Tamalean.Core
