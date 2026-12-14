module

import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Engine.Syntax.Term

/-!
# Layer atoms

`layerAtoms`: the maximal subterms of a term whose head is not a symbol of the layer, which a
theory's normalizer can bring to the root.  The proofs about these definitions are in
`LayerAtomsSound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core

open Tamalean.Core.Normalization

variable {TSig : GTermSignature}

section Layer

variable (inT : TSig.FunSym → Bool)

mutual

/-- **The layer atoms of a term**: descend through applications of layer symbols (`inT`),
collecting every maximal subterm whose head is not one — fresh names, constants, and
foreign-headed applications.  A 0-ary layer symbol (`one`) contributes nothing. -/
def layerAtoms : GTerm TSig → List (GTerm TSig)
  | .fresh n => [.fresh n]
  | .const c => [.const c]
  | .func f args => if inT f = true then layerAtomsList args else [.func f args]

/-- `layerAtoms` of every element, concatenated. -/
def layerAtomsList : List (GTerm TSig) → List (GTerm TSig)
  | [] => []
  | t :: ts => layerAtoms t ++ layerAtomsList ts

end

end Layer

end Tamalean.Core
