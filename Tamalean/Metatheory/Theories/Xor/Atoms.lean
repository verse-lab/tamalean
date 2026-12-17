module

import Tamalean.Metatheory.Theories.Xor.Composable
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Theories.Xor.NormalizeSpec
import Tamalean.Metatheory.Theory.BagCountSound
public import Mathlib.Data.Finset.Basic

/-!
# xor-layer atoms: normalization cancels them, never invents one

The xor analogue of `Tamalean/Metatheory/Theories/DHGroup/Atoms.lean`, over the generic layer-atom
machinery of `Tamalean.Engine.Theory.LayerAtoms` (`layerAtoms`, `LayerAtomsClosed`,
`destrTop_layerAtomsClosed`, all generic in the layer).  Generic over the xor symbols `xr zr`
and any destructor set `D` disjoint from xor: nothing here mentions a protocol.

The **xor layer** is `{xr, zr}`, exactly the heads at which `rtheory` is not argument-wise.
The layer atoms of a term are the maximal subterms reachable through `xr`/`zr` whose head is
not `xr`/`zr`.

* `xorTop_layerAtomsClosed`: **xor normalization never invents a layer atom.**  At `xr` the
  result is the comb of `parity (xflat a ++ xflat b)`, a sub-multiset of the arguments'
  summands (`mem_of_mem_parity`), and every summand's layer atoms are layer atoms of the term
  it was flattened from (`xorAtoms_of_mem_xflat`).  Cancellation removes atoms; it never
  creates one.  The law passes through the destructor layer unchanged
  (`withDestructors_xorAtomsClosed`, via `destrTop_layerAtomsClosed`).
* `theory_head_closure` is the form a knowledge invariant consumes.  Take a predicate `P` that
  is **transparent through the xor layer** (`P T ↔ ∃ w ∈ layerAtoms T, P w`).  If `P` holds of
  the normal form at an xor symbol, it holds of the normal form of one of the arguments.  This
  is the collapse case shared by construction at `xor`/`zero` and by the attacker's KD-side
  theory rules (Tamarin's `d_xor`).  Instance: "`H` is a subterm" for an off-layer `H`
  (`subterm_theory_head`).  Exposure goes through the generic law instead
  (`Tamalean.Metatheory.Theories.Xor.Exposure`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Spine Tamalean.Engine.Spine

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

/-! ## §1  Layer atoms -/

/-- **The xor layer**: `xr` and `zr`, the heads at which `rtheory` is not argument-wise. -/
abbrev xorLayer : TSig.FunSym → Bool := fun f => !(rtheory xr zr).isOpaque f

theorem xorLayer_iff {f : TSig.FunSym} : xorLayer xr zr f = true ↔ f = xr ∨ f = zr := by
  by_cases h1 : f = xr <;> by_cases h2 : f = zr <;> simp [xorLayer, rtheory, h1, h2]

theorem xorLayer_xr : xorLayer xr zr xr = true := (xorLayer_iff xr zr).mpr (.inl rfl)
theorem xorLayer_zr : xorLayer xr zr zr = true := (xorLayer_iff xr zr).mpr (.inr rfl)

/-- The xor-layer atoms of a term. -/
abbrev xorAtoms : GTerm TSig → List (GTerm TSig) := layerAtoms (xorLayer xr zr)

variable {xr zr}

/-- The atoms of an `xr`-comb are the atoms of its base and elements. -/
theorem xorAtoms_rebuild : ∀ (es : List (GTerm TSig)) (base u : GTerm TSig),
    u ∈ xorAtoms xr zr (rebuild xr base es) →
      u ∈ xorAtoms xr zr base ∨ ∃ e ∈ es, u ∈ xorAtoms xr zr e
  | [], base, u, h => Or.inl (by simpa [rebuild] using h)
  | e :: es, base, u, h => by
      rw [rebuild_cons] at h
      rcases xorAtoms_rebuild es _ u h with h' | ⟨e', he', hu⟩
      · obtain ⟨a, ha, hu⟩ := (mem_layerAtoms_func_in (xorLayer_xr xr zr)).mp h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr ⟨a, by simp, hu⟩
      · exact Or.inr ⟨e', by simp [he'], hu⟩

/-- The atoms of an encoding are the atoms of its elements. -/
theorem xorAtoms_encode (l : List (GTerm TSig)) (u : GTerm TSig)
    (h : u ∈ xorAtoms xr zr (encode xr zr l)) : ∃ e ∈ l, u ∈ xorAtoms xr zr e := by
  match l with
  | [] =>
      simp only [encode, zeroT, xorAtoms] at h
      rw [layerAtoms_func_in (xorLayer_zr xr zr)] at h
      simp at h
  | c :: cs =>
      simp only [encode] at h
      rcases xorAtoms_rebuild cs c u h with h' | ⟨e, he, hu⟩
      · exact ⟨c, by simp, h'⟩
      · exact ⟨e, by simp [he], hu⟩

/-- **A summand's layer atoms are layer atoms of the term it was flattened from.** -/
theorem xorAtoms_of_mem_xflat : ∀ (t : GTerm TSig) {e u : GTerm TSig},
    e ∈ xflat xr zr t → u ∈ xorAtoms xr zr e → u ∈ xorAtoms xr zr t := by
  intro t
  induction t using xinduction (xr := xr) (zr := zr) with
  | fresh n => intro e u he hu; simp [xflat] at he; subst he; exact hu
  | const s => intro e u he hu; simp [xflat] at he; subst he; exact hu
  | app a b iha ihb =>
      intro e u he hu
      rw [xflat_xr] at he
      simp only [xorAtoms] at iha ihb hu ⊢
      rw [layerAtoms_func_in (xorLayer_xr xr zr)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      rcases List.mem_append.mp he with h | h
      · exact .inl (iha h hu)
      · exact .inr (ihb h hu)
  | zero => intro e u he; rw [xflat_zero] at he; simp at he
  | other f args _ hat =>
      intro e u he hu
      rw [xflat_atom hat, List.mem_singleton] at he
      subst he; exact hu

/-- **The layer-atom law for xor**: at `xr` or `zr`, every layer atom of `xorTop f args` is a
layer atom of some argument. -/
theorem xorTop_layerAtomsClosed : LayerAtomsClosed (xorLayer xr zr) (xorTop xr zr) := by
  intro f hf args u hu
  by_cases h : f = xr ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := h
    match args, hl with
    | [a, b], _ =>
        rw [xorTop_xr] at hu
        obtain ⟨e, he, hue⟩ := xorAtoms_encode _ u hu
        rcases List.mem_append.mp (mem_of_mem_parity he) with h' | h'
        · exact ⟨a, by simp, xorAtoms_of_mem_xflat a h' hue⟩
        · exact ⟨b, by simp, xorAtoms_of_mem_xflat b h' hue⟩
  · rw [xorTop_id f args h] at hu
    exact (mem_layerAtoms_func_in hf).mp hu

variable (xr zr)

/-- …and for xor together with any disjoint destructor set. -/
theorem withDestructors_xorAtomsClosed (D : DestructorRules TSig)
    (hd : D.DisjointFrom (rtheory xr zr)) :
    LayerAtomsClosed (xorLayer xr zr) (destrTop (rtheory xr zr) D) :=
  destrTop_layerAtomsClosed (rtheory xr zr) D hd
    xorTop_layerAtomsClosed

/-- **The collapse case, once and for all**: for a predicate transparent through the xor
layer, `P` of the combined normal form of an xor-headed application is `P` of the normal form
of an argument.  This is the only xor-specific step of a knowledge invariant's construction
case at `xor`/`zero`, and of its case for the attacker's KD-side xor rules (`d_xor`). -/
theorem theory_head_closure (D : DestructorRules TSig) (hd : D.DisjointFrom (rtheory xr zr))
    {P : GTerm TSig → Prop}
    (hdown : ∀ T, P T → ∃ w ∈ xorAtoms xr zr T, P w)
    (hup : ∀ T w, w ∈ xorAtoms xr zr T → P w → P T)
    {f : TSig.FunSym} (hf : (rtheory xr zr).isOpaque f = false) (args : List (GTerm TSig))
    (h : P (norm (destrTop (rtheory xr zr) D) (.func f args))) :
    ∃ a ∈ args, P (norm (destrTop (rtheory xr zr) D) a) := by
  obtain ⟨w, hw, hPw⟩ := hdown _ h
  obtain ⟨a, ha, hwa⟩ :=
    (withDestructors_xorAtomsClosed xr zr D hd).norm_func (by simp [hf]) args hw
  exact ⟨a, ha, hup _ w hwa hPw⟩

/-- The subterm instance: an off-layer subterm of the normal form at an xor symbol lies in the
normal form of an argument. -/
theorem subterm_theory_head (D : DestructorRules TSig) (hd : D.DisjointFrom (rtheory xr zr))
    {H : GTerm TSig} (hH : OffLayer (xorLayer xr zr) H)
    {f : TSig.FunSym} (hf : (rtheory xr zr).isOpaque f = false) (args : List (GTerm TSig))
    (h : H.IsSubterm (norm (destrTop (rtheory xr zr) D) (.func f args))) :
    ∃ a ∈ args, H.IsSubterm (norm (destrTop (rtheory xr zr) D) a) :=
  theory_head_closure xr zr D hd (P := fun T => H.IsSubterm T)
    (fun _ hT => exists_layerAtom_of_subterm hH hT)
    (fun _ _ hw hHw => hHw.trans (subterm_of_mem_layerAtoms hw)) hf args h

/-- A summand of a term is reachable through the xor layer: its layer atoms are the term's. -/
theorem mem_xorAtoms_of_mem_xflat {t e u : GTerm TSig} (he : e ∈ xflat xr zr t)
    (hu : u ∈ xorAtoms xr zr e) : u ∈ xorAtoms xr zr t :=
  xorAtoms_of_mem_xflat t he hu

end Tamalean.Metatheory.Theories.Xor
