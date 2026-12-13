module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of Diffie–Hellman over an exponent ring: the proofs

That the AC specification of `add` and `mult` (`Theories.DHRing.acSpec`, in
`Tamalean/Spec/Syntax/Theories/DHRing.lean`) declares each symbol once, from the distinctness of
the theory's seven symbols.  Proofs only: a reader of the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Theories.DHRing

open Tamalean.Core
variable {TSig : GTermSignature}

/-- Distinct `add` and `mult` give an AC specification with one declaration per symbol. -/
theorem acSpec_decls_nodup {add neg zero mult one exp neutral : TSig.FunSym}
    (distinct : [add, neg, zero, mult, one, exp, neutral].Nodup) :
    ([⟨add⟩, ⟨mult⟩] : List (AC.SpineDecl TSig)).Pairwise (fun a b => a.head ≠ b.head) :=
  List.pairwise_pair.mpr
    ((List.pairwise_cons.mp distinct).1 mult (by simp))

end Tamalean.Theories.DHRing
