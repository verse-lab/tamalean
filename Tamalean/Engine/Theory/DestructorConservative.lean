module

public import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Theory.Spine
import Tamalean.Engine.Theory.NormalizationSpec

/-!
# Destructor-free terms

`destrFree`: no subterm of a term, a fact or an action is headed by a symbol carrying a destructor
rule.  The proofs about these definitions are in `DestructorConservativeSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## Destructor-free terms -/

mutual

/-- No subterm of `t` is headed by a symbol carrying a destructor rule of `D`. -/
def destrFree (D : DestructorRules TSig) : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => (D.ruleFor f).isNone && destrFreeList D args

/-- `destrFree` on every element of a list. -/
def destrFreeList (D : DestructorRules TSig) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => destrFree D t && destrFreeList D ts

end

/-! ## Facts and actions -/

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
open Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

section FactsActions

variable {Sig : GProtocolSignature}

/-- Every term of the fact is destructor-free. -/
def GFact.destrFree (D : DestructorRules Sig.toGTermSignature) : GFact Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => Tamalean.Engine.destrFree D t
  | .ProtoFact _ args => args.all (Tamalean.Engine.destrFree D)

/-- Every term of the action is destructor-free. -/
def GAction.destrFree (D : DestructorRules Sig.toGTermSignature) : GAction Sig → Bool
  | .Fresh t | .K t | .KU t => Tamalean.Engine.destrFree D t
  | .ProtoAction _ args => args.all (Tamalean.Engine.destrFree D)

end FactsActions

end Tamalean.Spec
