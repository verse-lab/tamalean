import TamaleanCore.Pattern

/-!
# Rewrite rules: subterm-convergent interpretations of function symbols

A protocol's destructor symbols (`fst`, `snd`, `sdec`, …) are interpreted by
**rewrite rules** such as

```
fst(<x,y>) → x      snd(<x,y>) → y      sdec(senc(m,k),k) → m
```

mirroring Tamarin, which accepts subterm-convergent equational axioms over
uninterpreted functions.  A `GRewriteRule` stores one such axiom: a destructor
applied to constructor-built arguments on the left, and a strict subterm of an
argument on the right.  Both properties are decidable (`GRewriteRule.valid`)
and are discharged by `rfl` at declaration time (`GLawfulRewriteRule`).

The framework *derives* the attacker's destruction capabilities from these
rules (`TamaleanCore.Attacker.kdApply`), so a protocol author states axioms,
never intruder rules.

**Stage-1 limitation (no stuck terms).**  The term algebra remains free: terms
are never rewritten, and destructor symbols are banned from every step's
premises/actions/conclusions (`GProtocolRule.constructorOnly`, checked for both
protocol- and attacker-role steps).  A "stuck" term such as `fst(x)` for
non-pair `x` therefore never occurs in a trace, every trace term is
constructor-built (hence in normal form), and attacker deducibility over such
terms coincides with deduction modulo the subterm-convergent theory.

This is *not* a restriction on matching constructor structure: "accept only
messages encrypted with the right key" is written as a constructor pattern in
the premise — `In(senc(m, k))` with `k` bound by a state fact — which is also
the idiomatic Tamarin formulation.  The destructor-style equivalent
`[In(c)] → … sdec(c,k) …` is, in its success case, the same rule: resolving
destructor applications into constructor patterns is exactly Tamarin's
internal *variant computation*, done here by the protocol author instead.

What is genuinely given up: rules that fire even when a destructor application
is stuck (e.g. a decryption oracle answering arbitrary input with `sdec(c,k)`),
storing/forwarding destructor applications of opaque data, and equality beyond
the syntactic one.  Lifting the limitation (terms modulo the rewrite system,
variant-based matching) is a planned later stage; the axiom data defined here
is exactly the input that machinery needs.
-/

namespace TamaleanCore

/-- One subterm-convergent rewrite rule `head(args) → rhs`.

The left-hand side is intrinsically a function application; validity
(`GRewriteRule.valid`) additionally requires `head` to be a declared
destructor, the arguments and right-hand side to be constructor-only and
well-formed, and `rhs` to occur as a subterm of some argument. -/
structure GRewriteRule (TSig : GTermSignature) where
  /-- Root symbol of the left-hand side — a destructor. -/
  head : TSig.FunSym
  /-- Arguments of the left-hand side `head(args)`. -/
  args : List (GTermPattern TSig)
  /-- Right-hand side: a subterm of some argument. -/
  rhs : GTermPattern TSig

namespace GRewriteRule

variable {TSig : GTermSignature}

/-- The left-hand side as a pattern. -/
def lhs (rule : GRewriteRule TSig) : GTermPattern TSig :=
  .func rule.head rule.args

/-- Decidable subterm-convergence check:

* the head is a declared destructor of the right arity;
* arguments and right-hand side are constructor-only (destructors occur only
  at the root) and well-formed;
* the right-hand side occurs as a subterm of some argument. -/
def valid (rule : GRewriteRule TSig) : Bool :=
  TSig.isDestructor rule.head
    && (rule.args.length == TSig.funArity rule.head)
    && rule.args.all GTermPattern.constructorOnly
    && rule.args.all GTermPattern.wellFormed
    && rule.rhs.constructorOnly
    && rule.rhs.wellFormed
    && rule.args.any (rule.rhs.occursIn ·)

def toString (rule : GRewriteRule TSig) : String :=
  s!"{TSig.funName rule.head}({String.intercalate ", " (rule.args.map GTermPattern.toString)}) → {rule.rhs}"

instance : ToString (GRewriteRule TSig) := ⟨toString⟩

end GRewriteRule

/-- A rewrite rule that passes the subterm-convergence check; validity is
discharged by the default `rfl` at declaration time. -/
structure GLawfulRewriteRule (TSig : GTermSignature) where
  rule : GRewriteRule TSig
  valid : rule.valid = true := by rfl

end TamaleanCore
