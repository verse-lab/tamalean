module

public import Tamalean.Spec.Model

/-!
# A theory over a structure of symbols, and the specification's theory it implements

The engine and its proofs name a theory's symbols by a structure with their arities
(`Theories.Xor.Symbols`, …) and read its equations through the class `EquationalTheory`, one
instance per structure.  The structure implements a theory of the specification `T`
(`TheoryImpl T Symbols`) when every model with `T` has `T`'s symbols as a value of it
(`TheoryImpl.symbolsIn`), at which its equations prove what `T`'s prove in the model
(`TheoryImpl.equations_symbolsIn`): mostly they are `T`'s, by `rfl`.  Lean finds the
implementation by instance resolution at `T`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

/-- **A theory's equations over a structure of symbols**, at each value of the structure. -/
class EquationalTheory (Symbols : GTermSignature → Type) where
  /-- the theory's equations -/
  equations {TSig : GTermSignature} : Symbols TSig → Equations TSig

/-- **The engine's implementation of the specification's theory `T`**: `T`'s symbols in every
model with `T`, as a value of `Symbols`, at which the equations prove what `T`'s, renamed into
the model, prove. -/
class TheoryImpl (T : Theory) (Symbols : outParam (GTermSignature → Type))
    [EquationalTheory Symbols] where
  /-- `T`'s symbols in a model with `T` -/
  symbolsIn {theories : List Theory} (FA : FASig) (hT : T ∈ theories) :
    Symbols (Model.sig theories FA).toGTermSignature
  /-- `T`'s equations in the model prove what the implementation's prove at them -/
  equations_symbolsIn {theories : List Theory} (FA : FASig) (hT : T ∈ theories)
    (s t : (Model.sig theories FA).GTerm) :
    EquationalEq (T.equations.rename (Theory.embed FA hT).fn) s t ↔
      EquationalEq (EquationalTheory.equations (symbolsIn FA hT)) s t

/-- A theory's symbols with distinct declarations are distinct in a model with the theory. -/
theorem _root_.Tamalean.Spec.Theory.nodup_embed {theories : List Theory} (FA : FASig) {T : Theory}
    (hT : T ∈ theories) {l : List (Decl.sig T.decls FASig.none).FunSym}
    (h : (l.map (·.1)).Nodup) :
    (l.map (Theory.embed FA hT).fn).Nodup := by
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map] at h ⊢
  exact h.imp fun hne heq =>
    hne (congrArg (fun d : (Model.sig theories FA).FunSym => (d.1 : Decl)) heq :)

end Tamalean.Engine
