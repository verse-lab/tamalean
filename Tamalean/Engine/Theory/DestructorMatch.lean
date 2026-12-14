module

public import Tamalean.Engine.Syntax.Pattern

/-!
# Matching a constructor pattern against a ground term

The destructor layer (`DestructorLayer.lean`) fires a rule `d(p₁, …, pₙ) → x` at a node
`d(t₁, …, tₙ)` whose arguments are already normal forms, by matching the patterns `pᵢ`
against the terms `tᵢ` **syntactically**: the arguments are canonical, so syntactic
equality of normal forms is the theory's equality, and repeated variables (`dec(enc(m,k),k)`)
compare by plain equality.

`dmatch` is that matcher.  Its two properties are what the layer's certificate uses:

* **soundness** — a successful match binds the pattern's variables so that the pattern
  evaluates to the term (`dmatch_sound`);
* **completeness** — if the term *is* an instance `p.eval tv`, the match succeeds with
  bindings that agree with `tv` (`dmatch_complete`).

The proofs about these definitions are in `DestructorMatchSound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core

variable {TSig : GTermSignature}

/-- Bindings accumulated by matching. -/
abbrev DBind (TSig : GTermSignature) := List (TermMetaId × GTerm TSig)

namespace DBind

def lookup? (σ : DBind TSig) (x : TermMetaId) : Option (GTerm TSig) :=
  (σ.find? (fun p => p.1 = x)).map (·.2)

/-- The valuation a binding list denotes (unbound variables get a dummy). -/
def toVal (σ : DBind TSig) : TermValuation TSig := fun x => ((DBind.lookup? σ) x).getD (.const "")

end DBind

/-! ## The matcher -/

mutual

def dmatch : GTermPattern TSig → GTerm TSig → DBind TSig → Option (DBind TSig)
  | .metaVar x, t, σ =>
      match (DBind.lookup? σ) x with
      | some u => if u = t then some σ else none
      | none => some ((x, t) :: σ)
  | .fresh n, t, σ => if .fresh n = t then some σ else none
  | .const c, t, σ => if .const c = t then some σ else none
  | .func f ps, t, σ =>
      match t with
      | .func g ts => if f = g then dmatchList ps ts σ else none
      | _ => none

def dmatchList : List (GTermPattern TSig) → List (GTerm TSig) → DBind TSig →
    Option (DBind TSig)
  | [], [], σ => some σ
  | p :: ps, t :: ts, σ =>
      match dmatch p t σ with
      | some σ' => dmatchList ps ts σ'
      | none => none
  | _, _, _ => none

end

end Tamalean.Core
