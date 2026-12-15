module

public import Tamalean.Spec.Model.Term
public import Tamalean.Spec.Model.Signature
public import Tamalean.Spec.Model.Pattern
public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Formula
public import Tamalean.Spec.Model.Attacker
public import Tamalean.Spec.Model.Equations
public import Tamalean.Spec.Model.BuiltinTheory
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
public import Tamalean.Spec.Model.Builtin

/-!
# A model

A model is what a human writes down about a protocol: its equational builtins, its equations as
written, its attacker, its protocol rules and its restrictions, over a signature.  This file has
the data and the functions of it that a statement reads: the model's equations (its builtins'
then the user's, `Model.equations`) and the rules of its traces (the attacker's then the
protocol's, `Model.rules`).  What its traces
are and what a lemma states are in `Tamalean/Spec/Statements.lean`.

**The library.**  This file is the root of the library `Tamalean.Spec.Model`, whose other files are
in `Tamalean/Spec/Model/`: signatures, terms, facts, actions, patterns and their instantiation,
rules and their validity, trace formulas, equations, the builtins' theories and the textbook
attacker's rules.  It imports nothing outside Lean, so the engine, which is compiled to native
code, imports it and it is compiled with the engine (`lakefile.toml`).  The folder adds no
namespace: its names are below `Tamalean.Spec`.  The files under `Tamalean/Spec/Model/Proofs/`
hold proofs only and need not be read.

**Builtins** (Diffie–Hellman, its additive form, xor, multiset) are in
`Tamalean/Spec/Model/Builtin.lean`.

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

/-- **A model**: its builtins, its equations as written, its attacker's rules, its protocol rules
and its restrictions, over the signature `Sig`.  The protocol rules are of protocol role
(`protocol`, decided when the model is defined), no builtin kind is named twice, and no symbol
belongs to two builtins. -/
structure Model (Sig : GProtocolSignature) where
  /-- the equational builtins -/
  builtins : List (Model.Builtin Sig.toGTermSignature) := []
  /-- no kind of builtin is named twice -/
  builtins_nodup : (builtins.map Model.Builtin.kind).Nodup := by decide
  /-- no symbol belongs to two builtins, or plays two roles in one -/
  symbols_nodup : (builtins.flatMap Model.Builtin.symbols).Nodup := by decide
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
  attacker := TextbookAttacker.rules Sig builtins
  /-- the attacker is the textbook attacker -/
  isDY : attacker = TextbookAttacker.rules Sig builtins := by rfl

end Tamalean.Spec
