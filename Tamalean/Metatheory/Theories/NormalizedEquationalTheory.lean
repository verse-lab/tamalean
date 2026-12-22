module

public import Tamalean.Engine.Theory.Builtins
public import Tamalean.Metatheory.SplitAttacker.Checks
public import Tamalean.Metatheory.Theories.SymbolNormalizer.RTheory
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Theory.LocalSwap
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
public import Tamalean.Metatheory.Textbook.DestructorConstructions.SwapAtEach

/-!
# An equational theory with a certified normalizer

`NormalizedEquationalTheory` bundles a theory's equations over a structure of symbols
(`EquationalTheory`) with what the engine needs to search over every trace of a model with it.
Every theory, a builtin or one a model supplies, gives its normalizer as a table (`table`, a
`SymbolNormalizer`) with the table's laws for its equations (`laws`).  Everything else is derived
from them: the rewrite theory the engine runs (`rtheory`, the table's) and the laws the frontend's
emitters take (`composable`, `layerAtomsClosed`, `swapAtEach`).  A model's own checks are not here:
the frontend has the kernel decide them for each model.

`tamarin_theory_file "m.spthy" with_theories [T]` (and `tamarin_theory NAME with_theories [T] …
end`) adds such a theory `T`, a `Tamalean.Spec.Theory` the model supplies itself, to the model it
reads, and emits for it what it emits for a builtin.  The model's statements read `T` only; the
engine reaches its normalizer through `T`'s implementation (`TheoryImpl T Symbols`) and this
class at `Symbols`.
-/

@[expose] public section

namespace Tamalean.Metatheory.Theories

open Tamalean.Spec Tamalean.Engine

/-- **An equational theory with its normalizer as a table, and the table's laws.** -/
class NormalizedEquationalTheory (Symbols : GTermSignature → Type) extends EquationalTheory Symbols
    where
  /-- the normalizer, symbol by symbol -/
  table {TSig : GTermSignature} : Symbols TSig → SymbolNormalizer TSig
  /-- the equations the table stands for besides AC -/
  rules {TSig : GTermSignature} : Symbols TSig → Equations TSig
  /-- the table's laws for the theory's equations -/
  laws {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig) :
    LawfulSymbolNormalizer (table S) (equations S) (rules S)
  /-- a symbol at which the rewrite theory is a union, whose multiset facts the leaf tactics read;
  none by default -/
  leafUnion? {TSig : GTermSignature} : Symbols TSig → Option TSig.FunSym := fun _ => none
  /-- `leafUnion?`'s symbol is a union -/
  leafUnion_unionAt {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig)
    (u : TSig.FunSym) : leafUnion? S = some u →
      (SymbolNormalizer.rtheory (table S) _ (rules S) (laws S)).UnionAt u := by
    intro _ _ _ _ h
    cases h

namespace NormalizedEquationalTheory

/-- **A theory from its table's laws alone**: the table `P S` and the rules `rules S` are read off
their type. -/
@[instance_reducible] def ofSymbolNormalizer {Symbols : GTermSignature → Type}
    [T : EquationalTheory Symbols]
    {P : ∀ {TSig : GTermSignature}, Symbols TSig → SymbolNormalizer TSig}
    {rules : ∀ {TSig : GTermSignature}, Symbols TSig → Equations TSig}
    (h : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      LawfulSymbolNormalizer (P S) (T.equations S) (rules S)) :
    NormalizedEquationalTheory Symbols where
  toEquationalTheory := T
  table := P
  rules := rules
  laws := h

variable {Symbols : GTermSignature → Type} [NormalizedEquationalTheory Symbols]

section Derived

variable {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig)

/-- **The theory as a rewrite theory modulo AC**, the table's, which the engine runs. -/
abbrev rtheory : RTheory TSig := SymbolNormalizer.rtheory (table S) _ (rules S) (laws S)

/-- The normalizer is for the theory's equations: both lists have the same members. -/
theorem rtheory_equations : ∀ e, e ∈ (rtheory S).equations ↔ e ∈ EquationalTheory.equations S :=
  SymbolNormalizer.rtheory_equations (laws S)

/-- A model's destructor equations go on top of it (`RTheory.withDestructors`). -/
theorem composable : (rtheory S).Composable := SymbolNormalizer.composable (laws S)

/-- The layer-atom law, for the exposure sources and normal construction. -/
theorem layerAtomsClosed : LayerAtomsClosed (fun f => !(rtheory S).isOpaque f) (rtheory S).top :=
  SymbolNormalizer.layerAtomsClosed (laws S)

/-- The swap law at each of its symbols, for the bridge from the textbook attacker. -/
theorem swapAtEach : (rtheory S).SwapAtEach := (composable S).swapAtEach

end Derived

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The carrier of a model over the theory, with the model's layer of equations `D`. -/
abbrev carrier (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (rtheory S)) : GTheory Sig :=
  GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D (composable S) hd)

/-- **The rewrite theory's equations prove what the base equations of theories whose one base
theory `T` the theory implements prove**, at `T`'s symbols in `Sig`
(`SplitAttacker.isNormalizingFor_equations` reads it). -/
theorem equationalEq_builtin_equations {T : Theory} [TheoryImpl T Symbols] {theories : List Theory}
    (ι : Interpretation theories Sig) (hb : SplitAttacker.baseTheories theories = [T]) (s t) :
    EquationalEq (rtheory (TheoryImpl.symbolsIn (T := T)
      (ι.map (SplitAttacker.mem_of_baseTheories_eq hb)))).equations s t ↔
      EquationalEq (SplitAttacker.baseEquations (SplitAttacker.images ι)) s t :=
  (SplitAttacker.equationalEq_iff_of_mem (rtheory_equations _) s t).trans
    (SplitAttacker.equationalEq_baseEquations_of_impl ι hb s t).symm

/-- **The carrier of a model over the theory with ground equations** (the layer of its destructor
equations `D` and its ground equations `G` on the theory) reads its destructor equations
(`GTheory.DestructorNormal`), by the theory's swap law. -/
theorem destructorNormal_addGround (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (h : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hc : (rtheory S).Composable) (hd : (D.addGround G h).DisjointFrom (rtheory S))
    (hRd : ∀ f, Sig.isDestructor f = true → (rtheory S).isOpaque f = true)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) (D.addGround G h) hc hd)).DestructorNormal
      D :=
  GTheory.destructorNormal_addGround_of_swapAtEach _ D G h hc hd hRd hDd hshape (swapAtEach S)

end NormalizedEquationalTheory

end Tamalean.Metatheory.Theories
