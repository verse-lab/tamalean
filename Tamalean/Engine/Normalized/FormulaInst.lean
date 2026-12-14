module

import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Syntax.Formula
import Tamalean.Engine.Normalized.DestructorFree

/-!
# Instantiating formulas: renaming, substitution, guarded instantiation

The tools a proved lemma needs to be reused inside a refutation: a closed lemma holds under
any valuation (`realize_closed_lemma`); renaming a formula's variables by injective maps
changes its meaning only through the valuations (`evalT_mapVars`), which is how a lemma's
binders are moved above a context's variables; capture-checked simultaneous substitution
(`evalT_subst`); and instantiating a leading block of universals, in any order, at any values
(`peelAllAux_inst`), with the body's disjuncts (`disjuncts`, `orList`).

The normalization lemmas at the top of `FormulaInstSound.lean` moved there from
`RefutationChecker`, which uses them to realize a branch at a normalized valuation.

The proofs about these definitions are in `FormulaInstSound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Free variables -/

/-- Free term metas: occurrences not under a binder of the same id. -/
def NNFFormula.freeTermMetas : NNFFormula Sig → List TermMetaId
  | .tt | .ff => []
  | .atom _ a => a.toTrace.termMetas
  | .and a b | .or a b => a.freeTermMetas ++ b.freeTermMetas
  | .allM _ x b | .exM _ x b => b.freeTermMetas.filter (· ≠ x)
  | .allT _ b | .exT _ b => b.freeTermMetas

def NNFFormula.freeTimeMetas : NNFFormula Sig → List TimeMetaId
  | .tt | .ff => []
  | .atom _ a => a.toTrace.timeMetas
  | .and a b | .or a b => a.freeTimeMetas ++ b.freeTimeMetas
  | .allM _ _ b | .exM _ _ b => b.freeTimeMetas
  | .allT i b | .exT i b => b.freeTimeMetas.filter (· ≠ i)

/-- A formula with no free variable. -/
def NNFFormula.closed (φ : NNFFormula Sig) : Bool :=
  φ.freeTermMetas.isEmpty && φ.freeTimeMetas.isEmpty

/-! ## Capture-checked simultaneous substitution -/

def FormulaAtom.subst (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    FormulaAtom Sig → FormulaAtom Sig
  | .action A i => .action (A.subst σ) (ρ i)
  | .tLt i j => .tLt (ρ i) (ρ j)
  | .tEq i j => .tEq (ρ i) (ρ j)
  | .mEq a b => .mEq (a.subst σ) (b.subst σ)

def shadowT (σ : TermMetaId → Sig.GTermPattern) (x : TermMetaId) :
    TermMetaId → Sig.GTermPattern :=
  fun y => if y = x then .metaVar x else σ y

def shadowI (ρ : TimeMetaId → TimeMetaId) (i : TimeMetaId) : TimeMetaId → TimeMetaId :=
  fun j => if j = i then i else ρ j

def NNFFormula.subst (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    NNFFormula Sig → NNFFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom b a => .atom b (a.subst σ ρ)
  | .and l r => .and (l.subst σ ρ) (r.subst σ ρ)
  | .or l r => .or (l.subst σ ρ) (r.subst σ ρ)
  | .allM s x b => .allM s x (b.subst (shadowT σ x) ρ)
  | .exM s x b => .exM s x (b.subst (shadowT σ x) ρ)
  | .allT i b => .allT i (b.subst σ (shadowI ρ i))
  | .exT i b => .exT i (b.subst σ (shadowI ρ i))

/-- No binder of `φ` captures a free variable of what is substituted under it. -/
def NNFFormula.captureFree (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and l r | .or l r => l.captureFree σ ρ && r.captureFree σ ρ
  | .allM _ x b | .exM _ x b =>
      (b.freeTermMetas.all fun y => decide (y = x) || !((σ y).metas.contains x))
        && b.captureFree (shadowT σ x) ρ
  | .allT i b | .exT i b =>
      (b.freeTimeMetas.all fun j => decide (j = i) || decide (ρ j ≠ i))
        && b.captureFree σ (shadowI ρ i)

/-! ## Peeling a mixed prefix -/

/-- Peel every leading message (`.msg`-sorted) and time universal, in any interleaving, and stop
at a fresh- or public-sorted binder; the binder lists come out reversed, which no use depends
on. -/
def NNFFormula.peelAllAux :
    NNFFormula Sig → List TermMetaId → List TimeMetaId →
      List TermMetaId × List TimeMetaId × NNFFormula Sig
  | .allM .msg x b, xs, is => b.peelAllAux (x :: xs) is
  | .allT i b, xs, is => b.peelAllAux xs (i :: is)
  | φ, xs, is => (xs, is, φ)

def NNFFormula.peelAll (φ : NNFFormula Sig) : List TermMetaId × List TimeMetaId × NNFFormula Sig :=
  φ.peelAllAux [] []

/-- The valuation `tv` overridden by `v` on `xs`. -/
def overM (xs : List TermMetaId) (v : TermMetaId → Sig.GTerm) (tv : Sig.TermValuation) :
    Sig.TermValuation := fun y => if y ∈ xs then v y else tv y

def overT (is : List TimeMetaId) (w : TimeMetaId → Nat) (iv : TimeValuation) : TimeValuation :=
  fun j => if j ∈ is then w j else iv j

/-! ## Disjuncts -/

def NNFFormula.disjuncts : NNFFormula Sig → List (NNFFormula Sig)
  | .or a b => a.disjuncts ++ b.disjuncts
  | φ => [φ]

/-- A right-nested disjunction; `ff` when empty. -/
def orList : List (NNFFormula Sig) → NNFFormula Sig
  | [] => .ff
  | [d] => d
  | d :: e :: ds => .or d (orList (e :: ds))

/-! ## Renaming by injective maps -/

/-- Rename the metavariables of an atom. -/
def FormulaAtom.mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    FormulaAtom Sig → FormulaAtom Sig
  | .action A i => .action (A.subst fun m => .metaVar (f m)) (g i)
  | .tLt i j => .tLt (g i) (g j)
  | .tEq i j => .tEq (g i) (g j)
  | .mEq a b => .mEq (a.subst fun m => .metaVar (f m)) (b.subst fun m => .metaVar (f m))

/-- Rename every variable of a formula, bound ones included. -/
def NNFFormula.mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    NNFFormula Sig → NNFFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom b a => .atom b (a.mapVars f g)
  | .and a b => .and (a.mapVars f g) (b.mapVars f g)
  | .or a b => .or (a.mapVars f g) (b.mapVars f g)
  | .allM s x body => .allM s (f x) (body.mapVars f g)
  | .exM s x body => .exM s (f x) (body.mapVars f g)
  | .allT i body => .allT (g i) (body.mapVars f g)
  | .exT i body => .exT (g i) (body.mapVars f g)

end Tamalean.Core
