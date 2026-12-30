module

public import Tamalean.Spec.Model.Term
public import Tamalean.Spec.Model.Signature
public import Tamalean.Spec.Model.Pattern
public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Formula
public import Tamalean.Spec.Model.Equations
public import Tamalean.Spec.Model.Rename
public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Attacker
public import Tamalean.Spec.Model.Theories.AC
public import Tamalean.Spec.Model.Proofs.Theories.AC
public import Tamalean.Spec.Model.Theories.Multiset
public import Tamalean.Spec.Model.Theories.Xor
public import Tamalean.Spec.Model.Theories.DHGroup
public import Tamalean.Spec.Model.Theories.DHModule
public import Tamalean.Spec.Model.Theories.AdditiveHomomorphicEncryption
public import Tamalean.Spec.Model.Theories.Hashing
public import Tamalean.Spec.Model.Theories.SymmetricEncryption
public import Tamalean.Spec.Model.Theories.AsymmetricEncryption
public import Tamalean.Spec.Model.Theories.Signing
public import Tamalean.Spec.Model.Theories.RevealingSigning
public import Tamalean.Spec.Model.Theories.Pairing
public import Tamalean.Spec.Model.Theories.ConstructorSystem

/-!
# A model

A model is what a human writes down about a protocol: its theories, its attacker, its protocol
rules and its restrictions.  Its function symbols are its theories' declarations (`Model.sig`,
`Tamalean/Spec/Model/Theory.lean`); its facts and actions are its own (`FASig`).  This file has
the data and the functions of it that a statement reads: the model's equations (its theories',
`Model.equations`) and the rules of its traces (the attacker's then the protocol's,
`Model.rules`).  What its traces are and what a lemma states are in
`Tamalean/Spec/Statements.lean`.

**The library.**  This file is the root of the library `Tamalean.Spec.Model`, whose other files are
in `Tamalean/Spec/Model/`: signatures, terms, facts and actions (each one type parametric in the
type of variables to cover ground terms and patterns), their instantiation and renaming, rules and
rule validity, trace formulas, equations, declarations and theories, the builtins' theories and
the textbook attacker's rules.  It imports nothing outside Lean, so the engine, which is compiled
to native code, can import it and it is compiled with the engine (`lakefile.toml`).  The folder
adds no namespace: its names are below `Tamalean.Spec`.  The files under
`Tamalean/Spec/Model/Proofs/` hold proofs only and need not be read.

**Theories** give the function symbols their meaning: the builtins' (Diffie–Hellman, its additive
form, xor, multiset, additively homomorphic encryption, hashing, the encryptions, the signings,
pairing), in `Tamalean/Spec/Model/Theories/`, a model's own `functions:` and `equations:`
(`Theories.ConstructorSystem.theory`), and any other.

**The attacker** is a field: a model may have any attacker.  `DYModel` fixes it to the
Dolev–Yao attacker, which we call the textbook attacker.  The frontend generates `DYModel`s, and
the engine proves the lemmas of these models only.

Nothing of the engine's split attacker is defined here, and no file outside the specification
adds a name to `Model` (`scripts/guards/SpecBoundary.lean` checks).
-/

@[expose] public section

namespace Tamalean.Spec

/-- **A model**: its theories, its attacker's rules, its protocol rules and its restrictions, over
its theories' declarations and its facts and actions `FA`. -/
structure Model (FA : FASig) where
  /-- the theories -/
  theories : List Theory
  /-- the attacker's rules -/
  attacker : List (GLawfulProtocolRule (Model.sig theories FA))
  /-- the protocol's rules -/
  protocolRules : List (GLawfulProtocolRule (Model.sig theories FA))
  /-- the restrictions: every trace of the model satisfies each -/
  restrictions : List (TraceFormula (Model.sig theories FA)) := []

namespace Model

variable {FA : FASig}

/-- **The model's equations**: its theories', each symbol the same declaration in the model. -/
def equations (M : Model FA) : Equations (Model.sig M.theories FA).toGTermSignature :=
  M.theories.attach.flatMap fun ⟨T, hT⟩ => T.equations.rename (Theory.embed FA hT).fn

/-- **The rules of the model's traces**: the attacker's, then the protocol's. -/
def rules (M : Model FA) : List (GLawfulProtocolRule (Model.sig M.theories FA)) :=
  M.attacker ++ M.protocolRules

end Model

/-- **A well-formed model**: one arity per name, as Tamarin requires; every symbol applied to its
declared number of arguments in the equations and the restrictions; protocol rules of protocol
role.  Every rule checks its own scoping and arities (`GLawfulProtocolRule.valid`). -/
structure LawfulModel (FA : FASig) extends Model FA where
  /-- a name declared twice has one arity -/
  signature_wf : Decl.oneArityPerName (Model.decls theories) = true := by decide
  /-- every equation applies each symbol to its declared number of arguments -/
  equations_wf :
    theories.all (fun T => T.equations.all fun e => e.1.wellFormed && e.2.wellFormed) = true := by
    decide
  /-- likewise every restriction -/
  restrictions_wf : restrictions.all TraceFormula.wellFormed = true := by decide
  /-- the protocol's rules are of protocol role -/
  protocol_wf : protocolRules.all (fun lr => decide (lr.role = .protocol)) = true := by decide

/-- **A model against the Dolev–Yao attacker**: the textbook attacker, which receives
and sends, makes public and fresh names and applies every function symbol, with its theories'
attacker rules, all modulo the equations.  The attacker is filled in, and `isDY` records it. -/
structure DYModel (FA : FASig) extends LawfulModel FA where
  attacker := TextbookAttacker.rules theories FA
  /-- the attacker is the textbook attacker -/
  isDY : attacker = TextbookAttacker.rules theories FA := by rfl

end Tamalean.Spec
