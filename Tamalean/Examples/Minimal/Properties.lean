module

public import Tamalean.Metatheory
public import Tamalean.Examples.Minimal.Pattern
meta import Tamalean.Metatheory
meta import Tamalean.Examples.Minimal.Pattern

/-!
# MinimalPSK: nonce secrecy, stated

The two statements of nonce secrecy that the certified proofs (`CertifiedProofs.lean`), the
tutorial (`TacticShowcase.lean`) and the tests prove: `nonceSecrecyProperty`, which is
`minimal.spthy`'s `nonce_secrecy`, and `nonceSecrecyWoHonestyProperty`, with the weaker escape.
The protocol's other lemmas are stated where they are proved, in `CertifiedProofs.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Minimal.Properties

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK

/-- Nonce secrecy with the weaker escape: learning a secret nonce is permitted only when some
`Reveal(X)` occurred. -/
def nonceSecrecyWoHonestyProperty : Prop :=
  model.Holds (tamarinFormula
    All A B s #i.
    Secret(A, B, s) @ #i
      ==> not (Ex #j. K(s) @ #j)
        | (Ex X #r. Reveal(X) @ #r))

/-- `minimal.spthy`'s `nonce_secrecy`: the escape additionally requires the revealed agent to
be `Honest` at the secret event. -/
def nonceSecrecyProperty : Prop :=
  model.Holds (tamarinFormula
    All A B s #i.
    Secret(A, B, s) @ #i
      ==> not (Ex #j. K(s) @ #j)
        | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i))

end Tamalean.Examples.Minimal.Properties
