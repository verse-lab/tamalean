module

public import Tamalean.Spec.Model.Term
public import Tamalean.Spec.Model.Signature
public import Tamalean.Spec.Model.Pattern
public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Formula
public import Tamalean.Spec.Model.Attacker
public import Tamalean.Spec.Model.Equations
public import Tamalean.Spec.Model.Theories.AC
public import Tamalean.Spec.Model.Proofs.Theories.AC
public import Tamalean.Spec.Model.Theories.Multiset
public import Tamalean.Spec.Model.Proofs.Theories.Multiset
public import Tamalean.Spec.Model.Theories.Xor
public import Tamalean.Spec.Model.Theories.DHMonoid
public import Tamalean.Spec.Model.Theories.DHGroup
public import Tamalean.Spec.Model.Theories.ExpRing
public import Tamalean.Spec.Model.Theories.DHRing
public import Tamalean.Spec.Model.Theories.DHModule

/-!
# A model

A model is what a human writes down about a protocol: its equational builtins, its equations as
written, its attacker, its protocol rules and its restrictions, over a signature.  This file has
the data and the functions of it that a statement reads: the model's equations (its builtins'
then the user's, `Model.equations`), its builtins' attacker rules (`Model.Builtin.attackerRules`)
and the rules of its traces (the attacker's then the protocol's, `Model.rules`).  What its traces
are and what a lemma states are in `Tamalean/Spec/Statements.lean`.

**The library.**  This file is the root of the library `Tamalean.Spec.Model`, whose other files are
in `Tamalean/Spec/Model/`: signatures, terms, facts, actions, patterns and their instantiation,
rules and their validity, trace formulas, equations, the builtins' theories and the textbook
attacker's rules.  It imports nothing outside Lean, so the engine, which is compiled to native
code, imports it and it is compiled with the engine (`lakefile.toml`).  The folder adds no
namespace: its names are below `Tamalean.Spec`.  The files under `Tamalean/Spec/Model/Proofs/`
hold proofs only and need not be read.

**Builtins.**  A model names a set of equational builtins (Diffie–Hellman, its additive form,
xor, multiset), each at most once, like Tamarin's `builtins:`.  The subterm-convergent
builtins (`hashing`, `signing`, …) are not builtins here: the reader expands them into symbols
and equations, as Tamarin does.

**Equations.**  `Model.userEquations` is one list of pairs `(lhs, rhs)`, in the order the user
wrote them, as Tamarin's `equations:`.  The engine reads two kinds: `f(args) = x` with `x` a variable of
an argument, and `f(args) = c` with `c` a nullary symbol.

**The attacker** is a field: a model may have any attacker.  `DYModel` fixes it to the
Dolev–Yao attacker, which we call the textbook attacker.  The frontend generates `DYModel`s,
which depends on the protocol signature, and the engine proves the lemmas of these models only.
A model with another attacker (one without `pub`, say) is a `Model` with its own meaning.

Nothing of the engine's split attacker is defined here, and no file outside the specification
adds a name to `Model` (`scripts/guards/SpecBoundary.lean` checks).
-/

@[expose] public section

namespace Tamalean.Spec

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
  | xor (S : Theories.Xor.Symbols TSig)
  | multiset (S : Theories.Multiset.Symbols TSig)

namespace Model.Builtin

/-- The builtin's kind. -/
def kind {TSig : GTermSignature} : Model.Builtin TSig → Model.BuiltinKind
  | .diffieHellman _ => .diffieHellman
  | .diffieHellmanAdditive _ => .diffieHellmanAdditive
  | .xor _ => .xor
  | .multiset _ => .multiset

/-- **The builtin's equations**, from the library of theories. -/
def equations {TSig : GTermSignature} : Model.Builtin TSig → Equations TSig
  | .diffieHellman S => Theories.DHGroup.eqs S
  | .diffieHellmanAdditive S => Theories.DHModule.eqs S
  | .xor S => Theories.Xor.eqs S
  | .multiset S => Theories.Multiset.eqs S

/-- **The builtin's attacker rules.**  Like Tamarin, each builtin brings its own attacker rules.
Only multiset union needs one for the textbook attacker, because taking a union apart is a rule
and not an equation (`TextbookAttacker.takeApart`; Tamarin's `d_union`, `[KD(x ++ y)] --> [KD(x)]`,
`multisetIntruderRules` in `lib/theory/src/Theory/Tools/IntruderRules.hs`).  The other builtins'
intruder rules in Tamarin exist for its split of the attacker's knowledge into `KU` and `KD`;
applying the function symbols modulo the equations gives the textbook attacker the same
knowledge. -/
def attackerRules {Sig : GProtocolSignature} :
    Model.Builtin Sig.toGTermSignature → List (GLawfulProtocolRule Sig)
  | .multiset S => [TextbookAttacker.takeApart Sig S]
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

/-- **The rules of the model's traces**: the attacker's, then the protocol's. -/
def rules {Sig : GProtocolSignature} (M : Model Sig) : List (GLawfulProtocolRule Sig) :=
  M.attacker ++ M.protocolRules

end Model

/-- **A model against the Dolev–Yao attacker**: the textbook attacker, which receives
and sends, makes public and fresh names and applies every function symbol, with its builtins'
attacker rules, which take every union of the builtins apart, all modulo the equations.  The
attacker is filled in, and `isDY` records it. -/
structure DYModel (Sig : GProtocolSignature) extends Model Sig where
  attacker := TextbookAttacker.rules Sig ++ builtins.flatMap Model.Builtin.attackerRules
  /-- the attacker is the textbook attacker -/
  isDY : attacker = TextbookAttacker.rules Sig ++ builtins.flatMap Model.Builtin.attackerRules :=
    by rfl

end Tamalean.Spec
