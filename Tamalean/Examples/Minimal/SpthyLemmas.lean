module

public import Tamalean.Examples.Minimal.CertifiedProofs
meta import Tamalean.Examples.Minimal.CertifiedProofs

/-!
# The `minimal.spthy` lemmas

Every lemma of `minimal.spthy` that holds, proved by `certify`, with the model's derived sources
(`CertifiedProofs.lean`).  The all-traces lemmas are proved by a plan the search finds and the
kernel checks; `executable`, an exists-trace lemma, by a trace `certify` builds from a leaf of
its search, which the kernel checks too.  Every statement is against the full attacker, which
also applies destructors, and modulo the model's equations: `tamarinProperty` is
`ModuloTheory.Holds registry.withDestructorConstructions`, and `executable` is a
`ModuloTheory.Sat` over the same registry.

* **`executable`** (`exists-trace "Ex #i. Finish() @ i"`) — by the 17-step happy path.
* **`nonce_secrecy`** —
  `Secret(A,B,s)@i ⟹ ¬(∃j. K(s)@j) ∨ (∃X #r. Reveal(X)@r ∧ Honest(X)@i)`.
* **`noninjective_agreement_A`**, **`noninjective_agreement_B`**, **`injective_agreement_A`**.
* **`runningImpliesFreshLemma`**, in its full form (any roles, with the compromise escape).
  `Fresh` is the protocol's own action, logged by the initiator's `i1Send` as by `I_1_send`
  in `minimal.spthy`, not the built-in `GAction.Fresh` that the framework's `fr` logs.

`injective_agreement_B` is commented out in `minimal.spthy`: it does not hold (the responder
commits before the initiator confirms, so one first message replayed to two responder sessions
yields two commits).
-/

@[expose] public section

namespace Tamalean.Examples.Minimal.SpthyLemmas

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/-- `minimal.spthy`'s `executable`. -/
theorem executable :
    ModuloTheory.Sat MinimalPSK.registry.withDestructorConstructions
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) :=
  CertifiedProofs.executable

/-- `minimal.spthy`'s `nonce_secrecy`. -/
theorem nonce_secrecy : nonceSecrecyProperty :=
  CertifiedProofs.nonce_secrecy

/-- `minimal.spthy`'s `noninjective_agreement_A`. -/
theorem noninjective_agreement_A :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) :=
  CertifiedProofs.noninjective_agreement_A

/-- `minimal.spthy`'s `runningImpliesFreshLemma`. -/
theorem runningImpliesFresh :
    tamarinProperty
      All S1 S2 I R n #i.
        Running(S1, S2, ⟨⟨I, R⟩, n⟩) @ #i
          ==> (Ex #j. Fresh(n) @ #j)
            | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) :=
  CertifiedProofs.running_implies_fresh_full

/-- `minimal.spthy`'s `injective_agreement_A`. -/
theorem injective_agreement_A :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) :=
  CertifiedProofs.injective_agreement_A

/-- `minimal.spthy`'s `noninjective_agreement_B`. -/
theorem noninjective_agreement_B :
    tamarinProperty
      All A B t #i.
        Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) :=
  CertifiedProofs.noninjective_agreement_B

end Tamalean.Examples.Minimal.SpthyLemmas
