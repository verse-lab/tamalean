module

public import Tamalean.Engine.Syntax.Rule

/-!
# The shape of a deconstruction rule

Tamarin's attacker takes a message apart with *deconstruction rules*,

    [KD(c), KU(k₁), …, KU(kₙ)] --> [KD(ρ)]

which read the deconstruction knowledge of a *carrier* `c` and the construction knowledge of
*keys*, and conclude the deconstruction knowledge of a term found inside the carrier
(`destructionRules`, `lib/theory/src/Theory/Tools/IntruderRules.hs`; here
`AttackerRules.kdRulesOf`).  `DeconstructionFirst.destruction?` reads that shape off a rule.  Two
users need it as data: the requirements of deconstruction before construction
(`DeconstructionFirst.okB`), which walk down a rule's carrier, and the chain constraint
(`Constraint.chain`), whose steps are instances of such rules and whose reduction
(`Reduction.chainStep`) has one case per rule of this shape.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

namespace DeconstructionFirst

/-- The term of a `KD` fact pattern. -/
def kdArg? : GFactPattern Sig → Option Sig.GTermPattern
  | .KD p => some p
  | _ => none

/-- The term of a `KU` fact pattern. -/
def kuArg? : GFactPattern Sig → Option Sig.GTermPattern
  | .KU p => some p
  | _ => none

/-- The rule concludes a `KD` fact. -/
def concludesKD (r : GProtocolRule Sig) : Bool := r.conclusions.any fun C => (kdArg? C).isSome

/-- **The destruction shape of a rule**: no action, no side condition, the one conclusion `KD ρ`,
one `KD` premise `c`, and every other premise a `KU`, of the terms `keys`.  Every deconstruction
rule of the attacker (`AttackerRules.kdRulesOf`) has it. -/
def destruction? (r : GProtocolRule Sig) :
    Option (Sig.GTermPattern × List Sig.GTermPattern × Sig.GTermPattern) :=
  if r.actions.isEmpty && r.sideConditions.isEmpty &&
      r.premises.all (fun P => (kdArg? P).isSome || (kuArg? P).isSome) then
    match r.conclusions, r.premises.filterMap kdArg? with
    | [.KD ρ], [c] => some (c, r.premises.filterMap kuArg?, ρ)
    | _, _ => none
  else none

end DeconstructionFirst

end Tamalean.Core

namespace Tamalean.Spec.Syntax

open Tamalean.Core
variable {Sig : GProtocolSignature}

/-- **The rule is a deconstruction rule**: it has the destruction shape
(`DeconstructionFirst.destruction?`). -/
def GProtocolRule.isDeconstruction (r : GProtocolRule Sig) : Bool :=
  (DeconstructionFirst.destruction? r).isSome

end Tamalean.Spec.Syntax
