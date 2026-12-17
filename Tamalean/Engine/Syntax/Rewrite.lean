module

public import Tamalean.Engine.Syntax.Pattern

/-!
# Rewrite rules: convergent interpretations of destructor symbols

A protocol's destructor symbols (`fst`, `snd`, `sdec`, `verify`, …) are interpreted
by **rewrite rules** such as

```
fst(<x,y>) → x      sdec(senc(m,k),k) → m
verify(sign(m,k),pk(k)) → true
```

mirroring Tamarin's convergent equational axioms over uninterpreted functions.  A
`GRewriteRule` stores one such axiom: a destructor applied to constructor-built
arguments on the left, and either a subterm of an argument or a public ground
constant on the right.  The latter case covers boolean-style checks such as
signature verification.  These properties are decidable (`GRewriteRule.valid`) and
are discharged by `rfl` at declaration time (`GLawfulRewriteRule`).

The framework *derives* the attacker's destruction capabilities from these
rules (`AttackerRules.kdApplyRules`), so a protocol author states axioms,
never intruder rules.

**Protocol rules apply no destructor.**  The destructors are the heads of the destructor
equations (`Destructors`, `DestructorRules.isDestructor`): the engine infers them from the model's
theory, and the specification has none.  Destructor symbols are banned from the premises,
actions and conclusions of every protocol rule (`GProtocolRule.constructorOnly`, the engine's
check where the frontend sets the registry's flag; rule validity admits them, as Tamarin does) and
of the default attacker's rules.  A lemma is
stated modulo the equations, over traces whose terms are equivalence classes
(`Metatheory/ModuloE/QuotientSemantics.lean`).  The proofs run over traces whose steps record their
rule's instance in normal form (`GStep`, `Metatheory/Normalized/Semantics.lean`), and in a registry
whose every rule is constructor-only (`GRuleRegistry.constructorOnlyB`) a "stuck" term such as
`fst(x)` for a non-pair `x` never occurs in such a trace.  The textbook attacker, against which
lemmas are stated (`GRuleRegistry.textbook`, in the proof library), applies every function symbol,
destructors included, and can build stuck terms; the bridge between the two attackers is
`Metatheory/Textbook/Layers.lean`.

This is *not* a restriction on matching constructor structure: "accept only
messages encrypted with the right key" is written as a constructor pattern in
the premise — `In(senc(m, k))` with `k` bound by a state fact — which is also
the idiomatic Tamarin formulation.  The destructor-style equivalent
`[In(c)] → … sdec(c,k) …` is, in its success case, the same rule: resolving
destructor applications into constructor patterns is exactly Tamarin's
internal *variant computation*, done here by the protocol author instead.

What is given up: protocol rules that fire even when a destructor application
is stuck (e.g. a decryption oracle answering arbitrary input with `sdec(c,k)`),
and protocol rules that store or forward destructor applications of opaque data.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine

/-- One supported convergent rewrite rule `head(args) → rhs`.

The left-hand side is intrinsically a function application; validity
(`GRewriteRule.valid`) additionally requires `head` to be a destructor
(`Destructors`), the arguments and right-hand side to be constructor-only and
well-formed, and `rhs` to occur in an argument or be a public ground constant. -/
structure GRewriteRule (TSig : GTermSignature) where
  /-- Root symbol of the left-hand side — a destructor. -/
  head : TSig.FunSym
  /-- Arguments of the left-hand side `head(args)`. -/
  args : List (GTermPattern TSig)
  /-- Right-hand side: a subterm of an argument or a public ground constant. -/
  rhs : GTermPattern TSig

namespace GRewriteRule

variable {TSig : GTermSignature} [Destructors TSig]

/-- The left-hand side as a pattern. -/
def lhs (rule : GRewriteRule TSig) : GTermPattern TSig :=
  .func rule.head rule.args

/-- A right-hand side that is public independently of the rewrite arguments.

A quoted constant and a declared nullary constructor are the two ground public
shapes.  `valid` separately checks constructor-onlyness and well-formedness, so a
nullary destructor or a symbol of nonzero declared arity is still rejected. -/
@[expose] def publicGround : GTermPattern TSig → Bool
  | .const _ => true
  | .func _ [] => true
  | _ => false

/-- Decidable convergence/shape check:

* the head is a destructor (`Destructors`) of the right arity;
* arguments and right-hand side are constructor-only (destructors occur only
  at the root) and well-formed;
* the right-hand side occurs in an argument, or is a public ground constant. -/
@[expose] def valid (rule : GRewriteRule TSig) : Bool :=
  TSig.isDestructor rule.head
    && (rule.args.length == TSig.funArity rule.head)
    && rule.args.all GTerm.constructorOnly
    && rule.args.all GTerm.wellFormed
    && rule.rhs.constructorOnly
    && rule.rhs.wellFormed
    && (rule.args.any (rule.rhs.occursIn ·) || publicGround rule.rhs)

@[expose] def toString (rule : GRewriteRule TSig) : String :=
  s!"{TSig.funName rule.head}({joinSep ", " (rule.args.map GTerm.toString)}) → {rule.rhs}"

instance : ToString (GRewriteRule TSig) := ⟨toString⟩

end GRewriteRule

/-- A rewrite rule that passes the supported-convergence check; validity is
discharged by the default `rfl` at declaration time. -/
structure GLawfulRewriteRule (TSig : GTermSignature) [Destructors TSig] where
  rule : GRewriteRule TSig
  valid : rule.valid = true := by rfl

end Tamalean.Engine
