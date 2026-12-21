module

public import Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption.RTheory
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Theory.LocalSwap
public import Tamalean.Metatheory.Textbook.DestructorConstructions.SwapAtEach
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
import Tamalean.Metatheory.Theories.DHModule.Atoms

/-!
# The laws the bridges read

* **The layer-atom law** (`top_layerAtomsClosed`): at one of the nine symbols, a layer atom of
  `top f args` (a maximal subterm headed by none of them) is a layer atom of an argument.  The
  exposure sources and the normal-construction evidence read it.
* **The swap law in local form** (`rtheory_swapAtEach`): for every normalizer `N` that is `top`
  at the nine symbols, and every map `β` that commutes with them, `N ∘ β` commutes with `top` on
  normal arguments.  A canonical term of either group is determined by its coefficients, and the
  coefficient of `x` in `N (β t)` is the signed sum, over the signed atoms `p` of `t`, of that of
  `x` in `N (β p)` (`coef_map`): so `N ∘ β` adds and negates (`map_gmul`, `map_ginv`), encrypts
  (`map_hencTop`, as a ciphertext's coefficients are its plaintext's) and decrypts
  (`map_hdecTop`: the image of a sum of ciphertexts under one key is one too).
* **The carrier's law** (`Swap.destructorNormal`, `Swap.destructorNormal_addGround`): the
  frontend's carrier reads its destructor equations, which the bridge from the textbook attacker
  reads.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption

open Tamalean.Spec.Theories.AdditiveHomomorphicEncryption
open Tamalean.Engine.Theory.AdditiveHomomorphicEncryption
open Tamalean.Engine.Theories.DHGroup (SBag gadd gflat gNF gmul ginv nfPair cancelCommon)
open Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Metatheory.Theories.DHModule (atoms_gNF atoms_gmul atoms_ginv atoms_of_gflat)
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
  Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted

variable {TSig : GTermSignature}

/-! ## The layer-atom law -/

section Layer

variable {S : Symbols TSig}

/-- The nine symbols, the heads at which `rtheory` is not argument-wise. -/
abbrev heLayer (S : Symbols TSig) : TSig.FunSym → Bool := fun f => !opaqueGate S f

/-- The layer atoms of a term. -/
abbrev heAtoms (S : Symbols TSig) : GTerm TSig → List (GTerm TSig) := layerAtoms (heLayer S)

private theorem layer_of_gate {f : TSig.FunSym} (h : opaqueGate S f = false) :
    heLayer S f = true := by simp [heLayer, h]

theorem heAtoms_hencTop {m k u : GTerm TSig} (h : u ∈ heAtoms S (hencTop S m k)) :
    u ∈ heAtoms S m ∨ u ∈ heAtoms S k := by
  obtain ⟨v, hv, hu⟩ := atoms_gNF (layer_of_gate gate_hadd) (layer_of_gate gate_hneg)
    (layer_of_gate gate_hzero) _ u h
  obtain ⟨w, hw, rfl⟩ := inBag_encBag hv
  obtain ⟨a, ha, hua⟩ := (mem_layerAtoms_func_in (layer_of_gate gate_henc)).mp hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact Or.inl (atoms_of_gflat (layer_of_gate gate_padd) (layer_of_gate gate_pneg) m a u hw hua)
  · exact Or.inr hua

theorem heAtoms_hdecTop {c s u : GTerm TSig} (h : u ∈ heAtoms S (hdecTop S c s)) :
    u ∈ heAtoms S c ∨ u ∈ heAtoms S s := by
  unfold hdecTop at h
  split at h
  · next hall =>
      obtain ⟨v, hv, hu⟩ := atoms_gNF (layer_of_gate gate_padd) (layer_of_gate gate_pneg)
        (layer_of_gate gate_pzero) _ u h
      obtain ⟨e, he, rfl⟩ := inBag_plainBag hv
      obtain ⟨w, rfl⟩ := allEncUnder_iff.mp hall e he
      refine Or.inl (atoms_of_gflat (layer_of_gate gate_hadd) (layer_of_gate gate_hneg) c _ u he ?_)
      exact (mem_layerAtoms_func_in (layer_of_gate gate_henc)).mpr ⟨w, by simp, hu⟩
  · obtain ⟨a, ha, hua⟩ := (mem_layerAtoms_func_in (layer_of_gate gate_hdec)).mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl hua
    · exact Or.inr hua

variable (S)

/-- **The layer-atom law of `top`.** -/
theorem top_layerAtomsClosed : LayerAtomsClosed (heLayer S) (top S) := by
  intro f hf args u hu
  by_cases h : Rewritten S f args
  · rcases h with ⟨hf', hl⟩ | ⟨hf', hl⟩
    · match args, hl with
      | [a], _ =>
          refine ⟨a, by simp, ?_⟩
          rcases hf' with rfl | rfl
          · rw [top_pneg] at hu
            exact atoms_ginv (layer_of_gate gate_padd) (layer_of_gate gate_pneg)
              (layer_of_gate gate_pzero) hu
          · rw [top_hneg] at hu
            exact atoms_ginv (layer_of_gate gate_hadd) (layer_of_gate gate_hneg)
              (layer_of_gate gate_hzero) hu
    · match args, hl with
      | [a, b], _ =>
          have key : u ∈ heAtoms S a ∨ u ∈ heAtoms S b → ∃ c ∈ [a, b], u ∈ heAtoms S c :=
            fun h => h.elim (fun h => ⟨a, by simp, h⟩) (fun h => ⟨b, by simp, h⟩)
          rcases hf' with rfl | rfl | rfl | rfl
          · rw [top_padd] at hu
            exact key (atoms_gmul (layer_of_gate gate_padd) (layer_of_gate gate_pneg)
              (layer_of_gate gate_pzero) hu)
          · rw [top_hadd] at hu
            exact key (atoms_gmul (layer_of_gate gate_hadd) (layer_of_gate gate_hneg)
              (layer_of_gate gate_hzero) hu)
          · rw [top_henc] at hu; exact key (heAtoms_hencTop hu)
          · rw [top_hdec] at hu; exact key (heAtoms_hdecTop hu)
  · rw [top_id S f args h] at hu
    exact (mem_layerAtoms_func_in hf).mp hu

/-- The law, read at the rewrite theory. -/
theorem rtheory_layerAtomsClosed :
    LayerAtomsClosed (fun f => !(rtheory S).isOpaque f) (rtheory S).top :=
  top_layerAtomsClosed S

end Layer

/-- A signed sum over ciphertexts is one over their plaintexts. -/
theorem ssum_encBag (F : GTerm TSig → Int) (henc : TSig.FunSym) (k : GTerm TSig) (X : SBag TSig) :
    ssum F (encBag henc k X) = ssum (fun u => F (.func henc [u, k])) X := by
  simp only [ssum, encBag, List.map_map, Function.comp_def]

/-! ## The swap law -/

section Swap

variable (S : Symbols TSig) {N : GTerm TSig → GTerm TSig} (hN : ∀ t, Canon (top S) (N t))
  (hT : ∀ g, opaqueGate S g = false → ∀ args, N (.func g args) = top S g (args.map N))
  {β : GTerm TSig → GTerm TSig}
  (hβ : ∀ g, opaqueGate S g = false → ∀ args, β (.func g args) = .func g (args.map β))

include hT hβ

/-- `N ∘ β` at one of the nine symbols is `top`. -/
theorem M_func {g : TSig.FunSym} (hg : opaqueGate S g = false) (ts : List (GTerm TSig)) :
    N (β (.func g ts)) = top S g (ts.map fun t => N (β t)) := by
  rw [hβ g hg, hT g hg, List.map_map]
  rfl

/-! ### The groups -/

section Group

variable {add neg zero : TSig.FunSym} (ha : opaqueGate S add = false)
  (hn : opaqueGate S neg = false) (hz : opaqueGate S zero = false)
  (hadd : ∀ a b, top S add [a, b] = gmul add neg zero a b)
  (hneg : ∀ a, top S neg [a] = ginv add neg zero a)
  (hzero : top S zero [] = .func zero [])
include ha hn hz hadd hneg hzero

/-- **The coefficients of the normalized image**: the coefficient of `x` in `N (β t)` is the
signed sum, over the signed atoms `p` of `t`, of its coefficient in `N (β p)`. -/
theorem coef_map (x : GTerm TSig) : ∀ t : GTerm TSig,
    coef add neg zero x (N (β t)) =
      ssum (fun p => coef add neg zero x (N (β p))) (gflat add neg zero t) := by
  intro t
  induction t using gInduction (mult := add) (inv := neg) (one := zero) with
  | mul a b iha ihb =>
      rw [M_func S hT hβ ha, List.map_cons, List.map_cons, List.map_nil, hadd, coef_gmul, iha,
        ihb, gflat_mult, ssum_gadd]
  | neg a iha =>
      rw [M_func S hT hβ hn, List.map_cons, List.map_nil, hneg, coef_ginv, iha, gflat_inv,
        ssum_swap]
  | unit =>
      rw [M_func S hT hβ hz, List.map_nil, hzero, coef_one, gflat_one]
      simp [ssum]
  | atom t ht =>
      rw [gflat_atom ht]
      simp [ssum]

include hN

/-- **`N ∘ β` adds.** -/
theorem map_gmul (a b : GTerm TSig) :
    N (β (gmul add neg zero a b)) = gmul add neg zero (N (β a)) (N (β b)) := by
  apply canon_ext_coef hadd hneg hzero (hN _) (canon_gmul hadd hneg hzero (hN _) (hN _))
  intro x
  rw [coef_map S hT hβ ha hn hz hadd hneg hzero x, coef_gmul,
    coef_map S hT hβ ha hn hz hadd hneg hzero x a, coef_map S hT hβ ha hn hz hadd hneg hzero x b,
    gmul, gflat_gNF (atoms_gadd_gflat a b), ssum_nfPair, ssum_gadd]

/-- **`N ∘ β` negates.** -/
theorem map_ginv (a : GTerm TSig) :
    N (β (ginv add neg zero a)) = ginv add neg zero (N (β a)) := by
  apply canon_ext_coef hadd hneg hzero (hN _) (canon_ginv hadd hneg hzero (hN _))
  intro x
  rw [coef_map S hT hβ ha hn hz hadd hneg hzero x, coef_ginv,
    coef_map S hT hβ ha hn hz hadd hneg hzero x a, ginv, gflat_gNF (atoms_swap_gflat a),
    ssum_nfPair, ssum_swap]

end Group

/-- The coefficients at the plaintext group. -/
theorem coef_map_p (x t : GTerm TSig) :
    coef S.padd S.pneg S.pzero x (N (β t)) =
      ssum (fun p => coef S.padd S.pneg S.pzero x (N (β p))) (gflat S.padd S.pneg S.pzero t) :=
  coef_map S hT hβ gate_padd gate_pneg gate_pzero (top_padd S) (top_pneg S) rfl x t

/-- The coefficients at the ciphertext group. -/
theorem coef_map_h (x t : GTerm TSig) :
    coef S.hadd S.hneg S.hzero x (N (β t)) =
      ssum (fun p => coef S.hadd S.hneg S.hzero x (N (β p))) (gflat S.hadd S.hneg S.hzero t) :=
  coef_map S hT hβ gate_hadd gate_hneg gate_hzero (top_hadd S) (top_hneg S) rfl x t

/-! ### Encryption and decryption -/

include hN in
/-- **`N ∘ β` encrypts.** -/
theorem map_hencTop (m k : GTerm TSig) :
    N (β (hencTop S m k)) = hencTop S (N (β m)) (N (β k)) := by
  apply canon_ext_coef (top_hadd S) (top_hneg S) rfl (hN _) (canon_hencTop S (hN _) (hN _))
  intro w
  rw [coef_map_h S hT hβ w, gflat_hencTop, ssum_nfPair, ssum_encBag, coef_hencTop]
  simp only [M_func S hT hβ gate_henc, List.map_cons, List.map_nil, top_henc, coef_hencTop]
  rcases gcoef_encBag_cases (henc := S.henc) (k := N (β k)) w with ⟨v, rfl⟩ | hz
  · simp only [gcoef_encBag]
    exact (coef_map_p S hT hβ v m).symm
  · simp only [hz, ssum_zero]

/-- The coefficients of the image of a sum of ciphertexts under `hpk(s)`: those of the images of
the ciphertexts, each under `hpk` of the image of `s`. -/
theorem coef_map_dec {c s : GTerm TSig}
    (hall : allEncUnder S.henc (.func S.hpk [s]) (gflat S.hadd S.hneg S.hzero c) = true)
    (w : GTerm TSig) :
    coef S.hadd S.hneg S.hzero w (N (β c)) =
      ssum (fun u => gcoef w (encBag S.henc (.func S.hpk [N (β s)])
        (gflat S.padd S.pneg S.pzero (N (β u))))) (plainBag (gflat S.hadd S.hneg S.hzero c)) := by
  rw [coef_map_h S hT hβ w]
  conv_lhs => rw [← encBag_plainBag hall]
  rw [ssum_encBag]
  simp only [M_func S hT hβ gate_henc, M_func S hT hβ gate_hpk, List.map_cons, List.map_nil,
    top_henc, top_hpk, coef_hencTop]

omit hT hβ in
/-- A canonical sum whose coefficients vanish away from the ciphertexts under `k` is a sum of
ciphertexts under `k`. -/
theorem allEncUnder_of_coef {t k : GTerm TSig} (ht : Canon (top S) t)
    (h : ∀ w, (∀ v, w ≠ .func S.henc [v, k]) → coef S.hadd S.hneg S.hzero w t = 0) :
    allEncUnder S.henc k (gflat S.hadd S.hneg S.hzero t) = true := by
  obtain ⟨-, hr, -⟩ := canon_gflat (top_hadd S) (top_hneg S) rfl t ht
  refine allEncUnder_iff.mpr fun e he => ?_
  by_contra hne
  have h0 := h e fun v hv => hne ⟨v, hv⟩
  have hd := hr.disjoint e
  simp only [coef, gcoef] at h0
  rcases he with he | he <;> have := List.count_pos_iff.mpr he <;> omega

include hN in
/-- **`N ∘ β` decrypts**, on a canonical ciphertext. -/
theorem map_hdecTop {c s : GTerm TSig} (hc : Canon (top S) c) :
    N (β (hdecTop S c s)) = hdecTop S (N (β c)) (N (β s)) := by
  by_cases hall : allEncUnder S.henc (.func S.hpk [s]) (gflat S.hadd S.hneg S.hzero c) = true
  · have hX := coef_map_dec S hT hβ hall
    have hall' : allEncUnder S.henc (.func S.hpk [N (β s)])
        (gflat S.hadd S.hneg S.hzero (N (β c))) = true := by
      refine allEncUnder_of_coef S (hN _) fun w hw => ?_
      rw [hX w]
      rcases gcoef_encBag_cases (henc := S.henc) (k := .func S.hpk [N (β s)]) w with
        ⟨v, rfl⟩ | hz
      · exact absurd rfl (hw v)
      · simp only [hz, ssum_zero]
    apply canon_ext_coef (top_padd S) (top_pneg S) rfl (hN _) (canon_hdecTop S (hN _) (hN _))
    intro v
    have hpa := fun x hx => (canonBag_plainBag S hc hall x hx).2
    have hpa' := fun x hx => (canonBag_plainBag S (hN (β c)) hall' x hx).2
    rw [hdecTop_of_all S hall, hdecTop_of_all S hall', coef_map_p S hT hβ v, gflat_gNF hpa,
      ssum_nfPair, coef_gNF hpa', gcoef_plainBag hall']
    have h := hX (.func S.henc [v, .func S.hpk [N (β s)]])
    simp only [coef, gcoef_encBag] at h
    rw [h]
    rfl
  · rw [hdecTop_of_not S hall, M_func S hT hβ gate_hdec]
    simp only [List.map_cons, List.map_nil, top_hdec]

include hN in
/-- **`N ∘ β` commutes with `top`** at the nine symbols, on canonical arguments. -/
theorem M_top {f : TSig.FunSym} (hf : opaqueGate S f = false) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, Canon (top S) a) :
    N (β (top S f args)) = top S f (args.map fun t => N (β t)) := by
  by_cases h : Rewritten S f args
  · rcases h with ⟨hf', hl⟩ | ⟨hf', hl⟩
    · match args, hl with
      | [a], _ =>
          simp only [List.map_cons, List.map_nil]
          rcases hf' with rfl | rfl
          · rw [top_pneg, top_pneg]
            exact map_ginv S hN hT hβ gate_padd gate_pneg gate_pzero (top_padd S) (top_pneg S) rfl a
          · rw [top_hneg, top_hneg]
            exact map_ginv S hN hT hβ gate_hadd gate_hneg gate_hzero (top_hadd S) (top_hneg S) rfl a
    · match args, hl, hargs with
      | [a, b], _, hargs =>
          simp only [List.map_cons, List.map_nil]
          rcases hf' with rfl | rfl | rfl | rfl
          · rw [top_padd, top_padd]
            exact map_gmul S hN hT hβ gate_padd gate_pneg gate_pzero (top_padd S) (top_pneg S) rfl
              a b
          · rw [top_hadd, top_hadd]
            exact map_gmul S hN hT hβ gate_hadd gate_hneg gate_hzero (top_hadd S) (top_hneg S) rfl
              a b
          · rw [top_henc, top_henc]; exact map_hencTop S hN hT hβ a b
          · rw [top_hdec, top_hdec]; exact map_hdecTop S hN hT hβ (hargs a (by simp))
  · rw [top_id S f args h]
    exact M_func S hT hβ hf args

end Swap

section Local

variable (S : Symbols TSig)

/-- **The swap law in local form** at each of the nine symbols. -/
theorem rtheory_localSwapAt {f : TSig.FunSym} (hf : (rtheory S).isOpaque f = false) :
    (rtheory S).LocalSwapAt f := by
  intro N hN hT _ β hβ args hargs
  change ∀ t, Canon (top S) (N t) at hN
  change ∀ g, opaqueGate S g = false → ∀ args, N (.func g args) = top S g (args.map N) at hT
  change ∀ g, opaqueGate S g = false → ∀ args, β (.func g args) = .func g (args.map β) at hβ
  change opaqueGate S f = false at hf
  have hmap : args.map N = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  rw [hT f hf, hmap, hT f hf, List.map_map]
  exact M_top S hN hT hβ hf args fun a ha => hargs a ha ▸ hN a

theorem rtheory_swapAtEach : (rtheory S).SwapAtEach := fun _ hf => Or.inl (rtheory_localSwapAt S hf)

end Local

/-! ## The carrier's law -/

section Carrier

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature)
  (D : DestructorRules Sig.toGTermSignature) (hd : D.DisjointFrom (rtheory S))

private theorem opaque_of_destructor
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false) :
    ∀ f, Sig.isDestructor f = true → (rtheory S).isOpaque f = true := fun f hf => by
  cases h : (rtheory S).isOpaque f with
  | true => rfl
  | false => rw [hTh f h] at hf; cases hf

/-- **The frontend's carrier for a model over `additive-homomorphic-encryption` reads its
destructor equations, and its only equations at constructors are the theory's**
(`GTheory.DestructorNormal`). -/
theorem Swap.destructorNormal
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd)).DestructorNormal
      D :=
  GTheory.destructorNormal_of_swapAtEach (rtheory S) D (rtheory_composable S) hd
    (opaque_of_destructor S hTh) hDd (rtheory_swapAtEach S)

/-- **The frontend's carrier for a model over `additive-homomorphic-encryption` with ground
equations** (the layer of its destructor equations `D` and its ground equations `G`) reads its
destructor equations (`GTheory.swapLaw_addGround`, with the theory's law in local form). -/
theorem Swap.destructorNormal_addGround
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hdE : (D.addGround G hnd).DisjointFrom (rtheory S))
    (hshape : G.rules.all GRewriteRule.groundShapeB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) (D.addGround G hnd)
      (rtheory_composable S) hdE)).DestructorNormal D :=
  have h := GTheory.swapLaw_addGround (rtheory S) D G hnd (rtheory_composable S) hdE hDd
    hshape (opaque_of_destructor S hTh) (fun f hf β hβ args hargs =>
      RTheory.withDestructors_swap (rtheory S) (D.addGround G hnd) (rtheory_composable S) hdE
        (rtheory_localSwapAt S (by simpa using hf)) β (fun g hg => hβ g (by simpa using hg))
        args hargs)
  ⟨h.1, _, _, h.2⟩

end Carrier

end Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
