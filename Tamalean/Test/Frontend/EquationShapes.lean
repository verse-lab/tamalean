module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Frontend: the shapes of `equations:` it does not read yet

The frontend reads one equation per symbol, whose right-hand side is a variable of an argument or
a declared constant.  For any other equation its error says which kind it is, with an example of
each from the benchmark's Tamarin models:

* a **rule at a symbol** (its patterns and its right-hand side over symbols without equations of
  their own, the rules of one symbol matching no common term), which Tamarin accepts and the
  frontend does not read yet: several rules at one symbol (`verifyAgg`), a right-hand side that is
  a subterm of the left-hand side (`convertpcs`), or any other term (`unblind`);
* **no rule at a symbol**, which needs general rewriting: a symbol with equations of its own
  inside an equation (`aes_ccm_enc` and `aes_ccm_dec`), or two rules of one symbol that match one
  term.  Such a theory is supplied with `with_theories`;
* a symbol the model declares associative and commutative (`[AC]`), which the `.spthy` reader does
  not detect yet.

The `.spthy` reader reads the equation attribute `[convergent]`, the author's claim, and the
frontend checks the equations as any others: a block it reads is accepted, and a block with an
equation of another shape gets that shape's error.
-/

@[expose] public section

namespace Tamalean.Test.Frontend.EquationShapes

/--
error: tamarin_theory: a second equation for `verifyAgg` is not supported yet: the frontend reads one equation per symbol. The two are rules at one symbol (their left-hand sides match no common term), which Tamarin accepts; remove one from the theory (it cannot be silently dropped) or supply the theory with `with_theories [T]`, its normalizer built from the primitives or written by hand, with the proofs of its laws
-/
#guard_msgs in
tamarin_theory EsSeveral
functions: verifyAgg/3, validAgg/2, rogueAgg/2, true/0
equations: verifyAgg(validAgg(x, y), x, y) = true, verifyAgg(rogueAgg(x, y), x, y) = true
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/--
error: tamarin_theory: equation `convertpcs(…) = …` is not supported yet: the frontend reads an equation whose right-hand side is a variable occurring in an argument or a declared nullary function (`true/0`). This one is a rule at a symbol, which Tamarin accepts; remove it from the theory (it cannot be silently dropped) or supply the theory with `with_theories [T]`, its normalizer built from the primitives or written by hand, with the proofs of its laws.
  sign(m, sk(y))
-/
#guard_msgs in
tamarin_theory EsSubterm
functions: convertpcs/2, pcs/3, sign/2, sk/1, pk/1
equations: convertpcs(sk(x), pcs(sign(m, sk(y)), pk(z), pk(x))) = sign(m, sk(y))
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/--
error: tamarin_theory: equation `unblind(…) = …` is not supported yet: the frontend reads an equation whose right-hand side is a variable occurring in an argument or a declared nullary function (`true/0`). This one is a rule at a symbol, which Tamarin accepts; remove it from the theory (it cannot be silently dropped) or supply the theory with `with_theories [T]`, its normalizer built from the primitives or written by hand, with the proofs of its laws.
  sign(m, sk)
-/
#guard_msgs in
tamarin_theory EsGeneral
functions: unblind/2, blind/2, sign/2
equations: unblind(blind(m, r), r) = m, unblind(sign(blind(m, r), sk), r) = sign(m, sk)
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/--
error: tamarin_theory: equation `aes_ccm_dec(…) = …` is no rule at a symbol: `aes_ccm_enc`, which has equations of its own, occurs in it, so normalizing it needs general rewriting; supply the theory with `with_theories [T]`, its normalizer built from the primitives or written by hand, with the proofs of its laws
-/
#guard_msgs in
tamarin_theory EsNested
functions: aes_ccm_enc/3, aes_ccm_dec/3
equations: aes_ccm_dec(k, n, aes_ccm_enc(k, n, m)) = m, aes_ccm_enc(k, n, aes_ccm_dec(k, n, c)) = c
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/--
error: tamarin_theory: the equations for `f` are no rules at a symbol: two of their left-hand sides match one term, so normalizing needs general rewriting; supply the theory with `with_theories [T]`, its normalizer built from the primitives or written by hand, with the proofs of its laws
-/
#guard_msgs in
tamarin_theory EsOverlap
functions: f/2, L/0
equations: f(x, L) = x, f(L, x) = x
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/-- The reader's error for a theory, or the number of its items. -/
meta def readError (src : String) : String :=
  let cs := src.toList.toArray
  match Tamalean.Engine.Frontend.Spthy.readTheory cs with
  | .ok thy => s!"{thy.items.size} items"
  | .error (i, msg) => s!"error at {Tamalean.Engine.Frontend.Spthy.showPos cs i}: {msg}"

/-- info: "error at 2:18: the attribute `[AC]` of `add` is not supported yet: the reader does not detect a theory from a symbol a model declares associative and commutative; supply the theory with `with_theories [T]`, built from the primitives" -/
#guard_msgs in
#eval readError "theory T begin\nfunctions: add/2 [AC], unionUD/1\nequations: unionUD(add(x, y)) = x\nend"

/-! ## `[convergent]` -/

tamarin_theory_file "../Spthy/spthy/convergent.spthy"

/-- Pairing's two equations, then the file's one. -/
example : Convergent.model.theories.map (·.equations.length) = [2, 1] := rfl

/--
error: ../Spthy/spthy/err_convergent_shape.spthy:4:90: tamarin_theory: equation `unblind(…) = …` is not supported yet: the frontend reads an equation whose right-hand side is a variable occurring in an argument or a declared nullary function (`true/0`). This one is a rule at a symbol, which Tamarin accepts; remove it from the theory (it cannot be silently dropped) or supply the theory with `with_theories [T]`, its normalizer built from the primitives or written by hand, with the proofs of its laws.
  sign(m, sk)
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_convergent_shape.spthy"

/-- info: "error at 2:12: unknown equation attribute `sound`: Tamarin's only one is `[convergent]`" -/
#guard_msgs in
#eval readError "theory T begin\nequations [sound]: f(x) = x\nend"

end Tamalean.Test.Frontend.EquationShapes
