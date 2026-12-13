module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of the Diffie–Hellman module: the proofs

That the AC specification of `add`, `mult` and `gmult` (`Theories.DHModule.acSpec`, in
`Tamalean/Spec/Syntax/Theories/DHModule.lean`) declares each symbol once, from the distinctness
of the theory's eight symbols.  Proofs only: a reader of the specification need not read this
file.
-/

@[expose] public section

namespace Tamalean.Theories.DHModule

open Tamalean.Core
variable {TSig : GTermSignature}

/-- Distinct `add`, `mult` and `gmult` give an AC specification with one declaration per
symbol. -/
theorem acSpec_decls_nodup {add neg zero mult one exp neutral gmult : TSig.FunSym}
    (distinct : [add, neg, zero, mult, one, exp, neutral, gmult].Nodup) :
    ([⟨add⟩, ⟨mult⟩, ⟨gmult⟩] : List (AC.SpineDecl TSig)).Pairwise
      (fun a b => a.head ≠ b.head) := by
    have h := distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, ne_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
    exact ⟨⟨h.1.2.2.1, h.1.2.2.2.2.2.2⟩, h.2.2.2.1.2.2.2⟩

end Tamalean.Theories.DHModule
