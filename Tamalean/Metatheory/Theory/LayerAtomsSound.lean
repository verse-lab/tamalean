module

public import Tamalean.Engine.Theory.LayerAtoms
public import Tamalean.Metatheory.Theory.DestructorLayerSound

/-!
# Layer atoms: what a theory's normalizer can bring to the root

A term over a signature with a builtin theory has a **layer**: the part reachable from the
root through the theory's own symbols (`inT`).  Everything the layer bottoms out in (fresh
names, public constants, and applications of *foreign* symbols) is a **layer atom**.  For
Tamarin's `diffie-hellman`, `exp('g', mult(~x, inv(~y)))` has the three layer atoms `'g'`, `~x`,
`~y`; `exp(pk(~k), ~x)` has `pk(~k)` and `~x`, but not `~k`, which sits *inside* an atom.

The **layer-atom law** (`LayerAtomsClosed inT top`) is the statement a secrecy argument needs
from a theory:

    at a layer symbol f, every layer atom of  top f args  is a layer atom of some argument.

A normalizer that rearranges atoms (AC) and cancels them (`x ⊕ x = 0`, `x · x⁻¹ = 1`) but never
manufactures one satisfies it.  It strengthens the composability obligation
`RTheory.Composable.alien_subterm` ("every foreign-headed subterm of the result is a *subterm*
of an argument") to "every layer atom of the result is a *layer atom* of an argument": the atom
keeps its **position** (it stays reachable through theory symbols only), not merely its
presence (`LayerAtomsClosed.alien_subterm`).  The law survives a destructor layer unchanged
(`destrTop_layerAtomsClosed`), since destructor heads are not layer symbols.

Every table's normalizer has it (`Tamalean.Metatheory.Theories.SymbolNormalizer.layerAtomsClosed`).

The definitions it is about are in `LayerAtoms.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

section Layer

variable (inT : TSig.FunSym → Bool)

/-- `u` is off the layer: not an application of a layer symbol. -/
def OffLayer (u : GTerm TSig) : Prop := ∀ g bs, u = .func g bs → inT g = false

/-- **The layer-atom law** for a normalizing constructor: at a layer symbol, every layer atom
of the result is a layer atom of some argument. -/
def LayerAtomsClosed (top : NormConstructor TSig) : Prop :=
  ∀ f, inT f = true → ∀ (args : List (GTerm TSig)) (u : GTerm TSig),
    u ∈ layerAtoms inT (top f args) → ∃ a ∈ args, u ∈ layerAtoms inT a

variable {inT}

theorem layerAtomsList_eq (ts : List (GTerm TSig)) :
    layerAtomsList inT ts = ts.flatMap (layerAtoms inT) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [layerAtomsList, ih]

@[simp] theorem layerAtoms_fresh (n : Nat) :
    layerAtoms inT (.fresh n : GTerm TSig) = [.fresh n] := by
  simp [layerAtoms]

@[simp] theorem layerAtoms_const (c : String) :
    layerAtoms inT (.const c : GTerm TSig) = [.const c] := by
  simp [layerAtoms]

theorem layerAtoms_func_in {f : TSig.FunSym} (hf : inT f = true) (args : List (GTerm TSig)) :
    layerAtoms inT (.func f args) = args.flatMap (layerAtoms inT) := by
  simp [layerAtoms, hf, layerAtomsList_eq]

theorem layerAtoms_func_out {f : TSig.FunSym} (hf : inT f = false) (args : List (GTerm TSig)) :
    layerAtoms inT (.func f args) = [.func f args] := by
  simp [layerAtoms, hf]

/-- Through a layer symbol, the atoms are the arguments' atoms. -/
theorem mem_layerAtoms_func_in {f : TSig.FunSym} (hf : inT f = true)
    {args : List (GTerm TSig)} {u : GTerm TSig} :
    u ∈ layerAtoms inT (.func f args) ↔ ∃ a ∈ args, u ∈ layerAtoms inT a := by
  rw [layerAtoms_func_in hf, List.mem_flatMap]

/-- Layer atoms over a larger layer are the larger layer's atoms of the smaller layer's atoms. -/
theorem mem_layerAtoms_split {in₁ : TSig.FunSym → Bool} (hle : ∀ f, in₁ f = true → inT f = true) :
    ∀ (t : GTerm TSig) {u : GTerm TSig},
      u ∈ layerAtoms inT t ↔ ∃ v ∈ layerAtoms in₁ t, u ∈ layerAtoms inT v
  | .fresh _, _ => by simp
  | .const _, _ => by simp
  | .func f args, u => by
      cases h₁ : in₁ f with
      | false => rw [layerAtoms_func_out h₁]; simp
      | true =>
          rw [mem_layerAtoms_func_in (hle f h₁)]
          constructor
          · rintro ⟨a, ha, hu⟩
            obtain ⟨v, hv, hvu⟩ := (mem_layerAtoms_split hle a).mp hu
            exact ⟨v, (mem_layerAtoms_func_in h₁).mpr ⟨a, ha, hv⟩, hvu⟩
          · rintro ⟨v, hv, hvu⟩
            obtain ⟨a, ha, hva⟩ := (mem_layerAtoms_func_in h₁).mp hv
            exact ⟨a, ha, (mem_layerAtoms_split hle a).mpr ⟨v, hva, hvu⟩⟩

/-- An off-layer term is its own (only) layer atom. -/
theorem layerAtoms_of_offLayer {t : GTerm TSig} (h : OffLayer inT t) :
    layerAtoms inT t = [t] := by
  match t with
  | .fresh _ => simp
  | .const _ => simp
  | .func f args => exact layerAtoms_func_out (h f args rfl) args

/-- Layer atoms are off the layer. -/
theorem offLayer_of_mem_layerAtoms {u : GTerm TSig} :
    ∀ {t : GTerm TSig}, u ∈ layerAtoms inT t → OffLayer inT u := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro h; simp only [layerAtoms_fresh, List.mem_singleton] at h
      subst h; intro g bs h; cases h
  | const c =>
      intro h; simp only [layerAtoms_const, List.mem_singleton] at h
      subst h; intro g bs h; cases h
  | func f args ih =>
      intro h
      cases hf : inT f with
      | true =>
          obtain ⟨a, ha, hu⟩ := (mem_layerAtoms_func_in hf).mp h
          exact ih a ha hu
      | false =>
          rw [layerAtoms_func_out hf, List.mem_singleton] at h
          subst h
          intro g bs h
          cases h
          exact hf

/-- Layer atoms are subterms. -/
theorem subterm_of_mem_layerAtoms {u : GTerm TSig} :
    ∀ {t : GTerm TSig}, u ∈ layerAtoms inT t → u.IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro h; simp only [layerAtoms_fresh, List.mem_singleton] at h; subst h; exact .refl _
  | const c =>
      intro h; simp only [layerAtoms_const, List.mem_singleton] at h; subst h; exact .refl _
  | func f args ih =>
      intro h
      cases hf : inT f with
      | true =>
          obtain ⟨a, ha, hu⟩ := (mem_layerAtoms_func_in hf).mp h
          exact .func ha (ih a ha hu)
      | false =>
          rw [layerAtoms_func_out hf, List.mem_singleton] at h
          subst h; exact .refl _

/-- An off-layer subterm sits inside some layer atom. -/
theorem exists_layerAtom_of_subterm {u : GTerm TSig} (hu : OffLayer inT u) :
    ∀ {t : GTerm TSig}, u.IsSubterm t → ∃ w ∈ layerAtoms inT t, u.IsSubterm w := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro h; exact ⟨_, by simp, h⟩
  | const c => intro h; exact ⟨_, by simp, h⟩
  | func f args ih =>
      intro h
      cases hf : inT f with
      | true =>
          cases h with
          | refl => exact absurd (hu f args rfl) (by simp [hf])
          | func ha hsub =>
              obtain ⟨w, hw, huw⟩ := ih _ ha hsub
              exact ⟨w, (mem_layerAtoms_func_in hf).mpr ⟨_, ha, hw⟩, huw⟩
      | false => exact ⟨_, by rw [layerAtoms_func_out hf]; simp, h⟩

/-- **The layer-atom law in normalized form**: at a layer symbol, a layer atom of the normal
form of the application is a layer atom of the normal form of some argument. -/
theorem LayerAtomsClosed.norm_func {top : NormConstructor TSig} (h : LayerAtomsClosed inT top)
    {f : TSig.FunSym} (hf : inT f = true) (args : List (GTerm TSig)) {u : GTerm TSig}
    (hu : u ∈ layerAtoms inT (norm top (.func f args))) :
    ∃ a ∈ args, u ∈ layerAtoms inT (norm top a) := by
  rw [Normalization.norm_func] at hu
  obtain ⟨c, hc, huc⟩ := h f hf _ u hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact ⟨a, ha, huc⟩

/-- **The layer-atom law strengthens the alien-subterm law** (`Composable.alien_subterm`,
read with `inT = !isOpaque`): an off-layer subterm of the result lies in a layer atom of the
result, that atom is a layer atom of an argument, hence a subterm of it. -/
theorem LayerAtomsClosed.alien_subterm {top : NormConstructor TSig}
    (h : LayerAtomsClosed inT top) :
    ∀ f, inT f = true → ∀ (args : List (GTerm TSig)) (u : GTerm TSig),
      u.IsSubterm (top f args) → OffLayer inT u → ∃ a ∈ args, u.IsSubterm a := by
  intro f hf args u hsub hu
  obtain ⟨w, hw, huw⟩ := exists_layerAtom_of_subterm hu hsub
  obtain ⟨a, ha, hwa⟩ := h f hf args w hw
  exact ⟨a, ha, huw.trans (subterm_of_mem_layerAtoms hwa)⟩

/-- **The law survives a destructor layer.**  The combined constructor `destrTop R D` agrees
with `R.top` at every symbol of `R` (destructor heads are foreign to `R`), so a layer-atom law
for `R` read with `inT = !R.isOpaque` is one for the combination. -/
theorem destrTop_layerAtomsClosed (R : RTheory TSig) (D : DestructorRules TSig)
    (hd : D.DisjointFrom R) (h : LayerAtomsClosed (fun f => !R.isOpaque f) R.top) :
    LayerAtomsClosed (fun f => !R.isOpaque f) (destrTop R D) := by
  intro f hf args u hu
  have hf' : R.isOpaque f = false := by simpa using hf
  rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd hf')] at hu
  exact h f hf args u hu

end Layer

end Tamalean.Metatheory
