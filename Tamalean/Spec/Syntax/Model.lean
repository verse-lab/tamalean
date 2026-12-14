module

public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Proofs.Rule
public import Tamalean.Spec.Syntax.Formula
public import Tamalean.Spec.Syntax.Equations
public import Tamalean.Spec.Syntax.Theories.AC
public import Tamalean.Spec.Syntax.Theories.Xor
public import Tamalean.Spec.Syntax.Theories.DHGroup
public import Tamalean.Spec.Syntax.Theories.DHModule
public import Tamalean.Spec.Syntax.Textbook

/-!
# A model

A model is what a human writes down about a protocol: its equational builtins, its equations as
written, its attacker, its protocol rules and its restrictions, over a signature.  This file has
the data and the functions of it that a statement reads: the model's equations (its builtins'
then its own), its union symbols and the rules of its traces (the attacker's then the
protocol's).  What its traces are and what a lemma states are in `Tamalean/Spec/Model.lean`.

**Builtins.**  A model names a set of equational builtins (Diffie–Hellman, its additive form,
xor, multiset), each at most once, as Tamarin's `builtins:` sets independent flags.  Every
definition here works for any set.  The engine proves lemmas of models with at most one
equational builtin: the frontend refuses two, and a normalizer exists for one at a time.  The
subterm-convergent builtins (`hashing`, `signing`, …) are not builtins here: the reader expands
them into symbols and equations, as Tamarin does.

**Equations.**  `Model.equations` is one list of pairs `(lhs, rhs)`, in the order the user wrote
them, as Tamarin's `equations:`.  The engine reads two kinds: `f(args) = x` with `x` a variable of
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

variable {TSig : GTermSignature}

/-- The builtin's kind. -/
def kind : Model.Builtin TSig → Model.BuiltinKind
  | .diffieHellman _ => .diffieHellman
  | .diffieHellmanAdditive _ => .diffieHellmanAdditive
  | .xor _ _ => .xor
  | .multiset _ => .multiset

/-- **The builtin's equations**, from the library of theories. -/
def equations : Model.Builtin TSig → Equations TSig
  | .diffieHellman S => Theories.DHGroup.eqs S
  | .diffieHellmanAdditive S => Theories.DHModule.eqs S
  | .xor x z => Theories.Xor.xorEqs x z
  | .multiset S => (AC.acSpec₁ S.mun).equations

/-- **The unions the attacker takes apart**: multiset union's.  No equation can say that a symbol
is a union, so the builtin names it. -/
def unions : Model.Builtin TSig → List (Theories.Multiset.Symbols TSig)
  | .multiset S => [S]
  | _ => []

end Model.Builtin

/-- **A protocol rule among the attacker's**: the same rule, with the same role, on the layer of
the knowledge `Kn`.  It names no knowledge, so nothing changes but its type; it is valid by
`GProtocolRule.valid_mapKnow`. -/
def GLawfulProtocolRule.ofProtocol {Sig : GProtocolSignature} {Kn : Knowledge}
    (r : GLawfulProtocolRule Sig .protocol) : GLawfulProtocolRule Sig Kn where
  rule := r.rule.mapKnow Empty.elim Empty.elim
  role := r.role
  valid := (GProtocolRule.valid_mapKnow _ _ _ _).trans r.valid

/-- **A model**: its builtins, its equations as written, its attacker's rules, its protocol rules
and its restrictions, over the signature `Sig`.  The attacker's rules and the restrictions are on
the textbook layer, whose knowledge is `K(t)`; the protocol rules name no knowledge
(`Knowledge.protocol`) and are of protocol role (`protocol`, decided when the model is defined).
No builtin kind is named twice. -/
structure Model (Sig : GProtocolSignature) where
  /-- the equational builtins -/
  builtins : List (Model.Builtin Sig.toGTermSignature) := []
  /-- no kind of builtin is named twice -/
  builtins_nodup : (builtins.map Model.Builtin.kind).Nodup := by decide
  /-- the equations, as written -/
  equations : Equations Sig.toGTermSignature
  /-- the attacker's rules -/
  attacker : List (GLawfulProtocolRule Sig .textbook)
  /-- the protocol's rules -/
  rules : List (GLawfulProtocolRule Sig .protocol)
  /-- the restrictions: every trace of the model satisfies each -/
  restrictions : List (TraceFormula Sig .textbook) := []
  /-- the protocol's rules are of protocol role -/
  protocol : rules.all (fun lr => decide (lr.role = .protocol)) = true := by decide

namespace Model

variable {Sig : GProtocolSignature} (M : Model Sig)

/-- **The model's equations**: its builtins', then its own. -/
def allEquations : Equations Sig.toGTermSignature :=
  M.builtins.flatMap Model.Builtin.equations ++ M.equations

/-- **The unions the attacker takes apart**: its builtins'. -/
def unions : List (Theories.Multiset.Symbols Sig.toGTermSignature) :=
  M.builtins.flatMap Model.Builtin.unions

/-- **The rules of the model's traces**: the attacker's, then the protocol's, on the textbook
layer. -/
def textbookRules : List (GLawfulProtocolRule Sig .textbook) :=
  M.attacker ++ M.rules.map .ofProtocol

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
