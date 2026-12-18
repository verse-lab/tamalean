module

public import Tamalean.Metatheory.Theories.PerSymbol

/-!
# Additively homomorphic encryption over groups, as a table

Public-key encryption `henc(m, hpk(k))` with decryption `hdec`, whose ciphertexts form an abelian
group (`hadd`, `hneg`, `hzero`) and add by adding their plaintexts, which form one too (`padd`,
`pneg`, `pzero`), one ciphertext per key (`theory`):

    hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)      hdec(henc(x, hpk(y)), y) = x

Its normalizer is a table of the builder's primitives (`perSymbol`):

    hpk, hzero, pzero: kept
    padd: group pneg pzero                          pneg: its inverse
    hadd: group hneg hzero, linear henc 0 padd      hneg: its inverse
    henc: rule henc(pzero, z) ⇒ hzero
    hdec: rules hdec(henc(x, hpk(y)), y) ⇒ x, hdec(hzero, y) ⇒ pzero

A sum of ciphertexts keeps one per key, positive: `hneg(henc(m, k))` is `henc(pneg(m), k)`.  The
two rules besides the theory's equations follow from them: `henc(pzero, z) = hzero` from the
group and the linear equation (`linear_unit`), and `hdec(hzero, y) = pzero` from that and
decryption.

The laws (`laws`) are the primitives' (`linearLaws_unitRule`, `linear_groupLaws`,
`linear_negLaws`, `agree_linearGroup`, `agree_groupEquations`, `rootLaws_of_rules`), but for
decryption's agreement (`agree_dec`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.HEncGroup

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.PerSymbol
open GTermPattern (x y z x_id y_id)

/-- The nine symbols of the theory, their distinctness and their arities. -/
structure Symbols (TSig : GTermSignature) where
  /-- encryption, binary: plaintext, key -/
  henc : TSig.FunSym
  /-- decryption, binary: ciphertext, secret key -/
  hdec : TSig.FunSym
  /-- the public key of a secret key, unary -/
  hpk : TSig.FunSym
  /-- the sum of ciphertexts, binary -/
  hadd : TSig.FunSym
  /-- the inverse of a ciphertext, unary -/
  hneg : TSig.FunSym
  /-- the unit of `hadd`, 0-ary -/
  hzero : TSig.FunSym
  /-- the sum of plaintexts, binary -/
  padd : TSig.FunSym
  /-- the inverse of a plaintext, unary -/
  pneg : TSig.FunSym
  /-- the unit of `padd`, 0-ary -/
  pzero : TSig.FunSym
  /-- the nine symbols are pairwise distinct -/
  distinct : [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero].Nodup
  /-- the arity per symbol -/
  arities : [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero].map TSig.funArity =
    [2, 2, 1, 2, 1, 0, 2, 1, 0]

variable {TSig : GTermSignature}

/-- The six equations besides AC. -/
def eqsWithoutAC (S : Symbols TSig) : Equations TSig :=
  [ -- padd(x, pzero) = x
    (.func S.padd [x, .func S.pzero []], x),
    -- padd(x, pneg(x)) = pzero
    (.func S.padd [x, .func S.pneg [x]], .func S.pzero []),
    -- hadd(x, hzero) = x
    (.func S.hadd [x, .func S.hzero []], x),
    -- hadd(x, hneg(x)) = hzero
    (.func S.hadd [x, .func S.hneg [x]], .func S.hzero []),
    -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
    (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]], .func S.henc [.func S.padd [x, y], z]),
    -- hdec(henc(x, hpk(y)), y) = x
    (.func S.hdec [.func S.henc [x, .func S.hpk [y]], y], x) ]

/-- **The theory**: its nine symbols, AC for `padd` and `hadd`, and the six equations above. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.henc, S.hdec, S.hpk, S.hadd, S.hneg, S.hzero, S.padd, S.pneg, S.pzero]
  equations S := Theories.AC.equations S.padd ++ Theories.AC.equations S.hadd ++ eqsWithoutAC S

/-- Decryption, and decryption of the unit. -/
def decRules (S : Symbols TSig) : List (GTermPattern TSig × GTermPattern TSig) :=
  [(.func S.hdec [.func S.henc [x, .func S.hpk [y]], y], x),
    (.func S.hdec [.func S.hzero [], y], .func S.pzero [])]

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : PerSymbol TSig where
  entries := [(S.henc, .root (.rules [(.func S.henc [.func S.pzero [], z], .func S.hzero [])])),
    (S.hdec, .root (.rules (decRules S))), (S.hpk, .kept),
    (S.hadd, .group S.hneg S.hzero (some (.linear S.henc 2 0 S.padd none))),
    (S.hneg, .inverse S.hadd S.hzero), (S.hzero, .kept), (S.padd, .group S.pneg S.pzero none),
    (S.pneg, .inverse S.padd S.pzero), (S.pzero, .kept)]
  nodup := S.distinct

/-! ## The laws -/

section Laws

variable (S : Symbols TSig)

theorem lookup_henc : (perSymbol S).lookup S.henc =
    some (.root (.rules [unitRule S.henc 2 0 S.pzero S.hzero])) :=
  lookup_of_mem List.mem_cons_self

theorem lookup_hdec : (perSymbol S).lookup S.hdec = some (.root (.rules (decRules S))) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_hpk : (perSymbol S).lookup S.hpk = some .kept := lookup_of_mem (by simp [perSymbol])

theorem lookup_hadd : (perSymbol S).lookup S.hadd =
    some (.group S.hneg S.hzero (some (.linear S.henc 2 0 S.padd none))) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_hneg : (perSymbol S).lookup S.hneg = some (.inverse S.hadd S.hzero) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_hzero : (perSymbol S).lookup S.hzero = some .kept :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_padd : (perSymbol S).lookup S.padd = some (.group S.pneg S.pzero none) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_pneg : (perSymbol S).lookup S.pneg = some (.inverse S.padd S.pzero) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_pzero : (perSymbol S).lookup S.pzero = some .kept :=
  lookup_of_mem (by simp [perSymbol])

theorem henc_ne_hadd : S.henc ≠ S.hadd := fun h => by have := S.distinct; simp [h] at this

theorem henc_ne_hneg : S.henc ≠ S.hneg := fun h => by have := S.distinct; simp [h] at this

theorem mem_eqs {e : GTermPattern TSig × GTermPattern TSig} (he : e ∈ eqsWithoutAC S) :
    e ∈ EquationalTheory.equations S :=
  List.mem_append_right _ he

/-- Both additions' group axioms are among the equations. -/
theorem groupEqs_padd : ∀ e ∈ SymbolNorm.groupEquations S.padd S.pneg S.pzero,
    e ∈ EquationalTheory.equations S := fun e he => by
  simp only [SymbolNorm.groupEquations, SymbolNorm.unitEquation, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact mem_eqs S (by simp [eqsWithoutAC])

theorem groupEqs_hadd : ∀ e ∈ SymbolNorm.groupEquations S.hadd S.hneg S.hzero,
    e ∈ EquationalTheory.equations S := fun e he => by
  simp only [SymbolNorm.groupEquations, SymbolNorm.unitEquation, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact mem_eqs S (by simp [eqsWithoutAC])

theorem hasGroup_padd : Theories.DHGroup.HasGroup (EquationalTheory.equations S) S.padd S.pneg S.pzero :=
  hasGroup_of_mem (fun _ he => List.mem_append_left _ (List.mem_append_left _ he))
    (groupEqs_padd S)

theorem hasGroup_hadd : Theories.DHGroup.HasGroup (EquationalTheory.equations S) S.hadd S.hneg S.hzero :=
  hasGroup_of_mem (fun _ he => List.mem_append_left _ (List.mem_append_right _ he))
    (groupEqs_hadd S)

/-- The linear equation, at every key. -/
theorem eq_linear (k : List (GTerm TSig)) (a b : GTerm TSig) (hk : k.length + 1 = 2) :
    EquationalEq (EquationalTheory.equations S)
      (.func S.hadd [.func S.henc (argPut 0 a k), .func S.henc (argPut 0 b k)])
      (.func S.henc (argPut 0 (.func S.padd [a, b]) k)) :=
  linear_of_mem (mem_eqs S (by simp [eqsWithoutAC, linPats, linKey, argPut])) k a b hk

/-- `henc(pzero, k) = hzero`. -/
theorem eq_henc_unit (k : List (GTerm TSig)) (hk : k.length + 1 = 2) :
    EquationalEq (EquationalTheory.equations S) (.func S.henc (argPut 0 (.func S.pzero []) k))
      (.func S.hzero []) :=
  linear_unit (hasGroup_hadd S) (Theories.ACU.eq_unit (hasGroup_padd S).acu) (eq_linear S) hk

theorem linearLaws : LinearLaws (perSymbol S) (EquationalTheory.equations S)
    (Canon (perSymbol S).top) S.hadd S.hzero S.henc 2 0 S.padd S.pzero none :=
  linearLaws_unitRule (lookup_henc S) (lookup_hadd S) (lookup_hzero S) (by omega)
    (sumLaws_group (lookup_padd S) (lookup_pneg S) (lookup_pzero S) (hasGroup_padd S))
    (eq_linear S) (eq_henc_unit S)

/-- Decryption, and decryption of the unit, hold. -/
theorem decRules_hold : ∀ e ∈ decRules S, ∀ σ : TermValuation TSig,
    EquationalEq (EquationalTheory.equations S) (e.1.eval σ) (e.2.eval σ) := by
  have hdec := EquationalEq.equation (E := EquationalTheory.equations S)
    (lhs := .func S.hdec [.func S.henc [x, .func S.hpk [y]], y]) (rhs := x)
    (mem_eqs S (by simp [eqsWithoutAC]))
  intro e he σ
  simp only [decRules, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hdec σ
  · -- `hdec(hzero, y) = hdec(henc(pzero, hpk(y)), y) = pzero`
    let σ' : TermValuation TSig := fun v => if v.val = 0 then .func S.pzero [] else σ v
    have h := hdec σ'
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      σ'] at h ⊢
    exact (EquationalEq.congr (.cons (eq_henc_unit S [_] rfl).symm (.cons (.refl _) .nil))).trans h

theorem symbolLaws (f : TSig.FunSym) (k : SymbolNorm TSig)
    (hl : (perSymbol S).lookup f = some k) :
    SymbolLaws (perSymbol S) (EquationalTheory.equations S) f k := by
  have hm := mem_of_lookup hl
  simp only [perSymbol, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rootLaws_unitRule (eq_henc_unit S) (by omega) (lookup_hzero S)
  · refine rootLaws_of_rules (fun e he => ?_) (decRules_hold S)
    have hop : ∀ {g k}, (perSymbol S).lookup g = some k → (perSymbol S).isOpaque g = false :=
      isOpaque_of_lookup
    simp only [decRules, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨⟨_, rfl, ?_⟩, trivial, by simp⟩
      simp [patInTheory, patInTheoryList, hop (lookup_henc S), hop (lookup_hpk S)]
    · refine ⟨⟨_, rfl, ?_⟩, ⟨by simp [perSymbol], trivial⟩, by simp⟩
      simp [patInTheory, patInTheoryList, hop (lookup_hzero S)]
  · trivial
  · refine ⟨lookup_hneg S, lookup_hzero S, groupEqs_hadd S, ?_, ?_⟩
    · exact linear_groupLaws (linearLaws S) (henc_ne_hadd S) (henc_ne_hneg S)
    · refine linear_negLaws (linearLaws S) (hasGroup_hadd S) (hasGroup_padd S) (lookup_padd S)
        (lookup_pneg S) (lookup_pzero S) (henc_ne_hadd S) (henc_ne_hneg S) fun k hk => ?_
      rw [baseTop_unitRule (lookup_henc S) (by omega) hk, ite_eq_left rfl]
  · exact ⟨_, lookup_hadd S⟩
  · trivial
  · exact ⟨lookup_pneg S, lookup_pzero S, groupEqs_padd S, noKeys_laws, negLaws_noKeys⟩
  · exact ⟨_, lookup_padd S⟩
  · trivial

/-- **Decryption has one normal form on both sides**, on normal values: a ciphertext of `pzero`
is `hzero`, which the second rule decrypts. -/
theorem agree_dec (σ : TermValuation TSig) (hσ : ∀ v, Canon (perSymbol S).top (σ v)) :
    norm (perSymbol S).top
        ((GTerm.func S.hdec [.func S.henc [x, .func S.hpk [y]], y] : GTermPattern TSig).eval σ) =
      norm (perSymbol S).top ((x : GTermPattern TSig).eval σ) := by
  have hclash : (decRules S).Pairwise fun a b => clash a.1 b.1 = true := by
    simp [decRules, clash, clashList]
  simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
    norm_func, canon_norm_eq (hσ _), top_kept (lookup_hpk S), top_eq_baseTop_root (lookup_henc S),
    top_eq_baseTop_root (lookup_hdec S)]
  have hb := baseTop_unitRule (lookup_henc S) (by omega) (k := [.func S.hpk [σ y_id]]) rfl (σ x_id)
  simp only [argPut] at hb
  rw [hb, baseTop_of_lookup (lookup_hdec S)]
  show (rewriteBy _ (decRules S)).getD _ = _
  split_ifs with hx
  · have h := rewriteBy_eval (l := .func S.hdec [.func S.hzero [], y]) (r := .func S.pzero []) σ
      (by simp) hclash (by simp [decRules])
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil] at h
    rw [h, hx]
    rfl
  · have h := rewriteBy_eval (l := .func S.hdec [.func S.henc [x, .func S.hpk [y]], y]) (r := x) σ
      (by simp) hclash (by simp [decRules])
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil] at h
    rw [h]
    rfl

/-- **The normalizer's laws**, from which `NormalizedEquationalTheory.ofPerSymbol` derives the
rest. -/
theorem laws : Laws (perSymbol S) (EquationalTheory.equations S) (eqsWithoutAC S) where
  equations e := by
    simp only [EquationalTheory.equations, PerSymbol.acSpec, PerSymbol.acDecls, perSymbol,
      AC.ACSpec.equations, AC.SpineDecl.equations, Spine.swapEq, Theories.AC.equations,
      SymbolNorm.isAC, Bool.false_eq_true, reduceIte, List.filterMap_cons, List.filterMap_nil,
      List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.nil_append, List.append_nil,
      List.cons_append]
    tauto
  rules_freshFree := rfl
  inTheory e he := by
    have hop : ∀ {g k}, (perSymbol S).lookup g = some k → (perSymbol S).isOpaque g = false :=
      isOpaque_of_lookup
    simp only [EquationalTheory.equations, Theories.AC.equations, eqsWithoutAC, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [patInTheory, patInTheoryList, hop (lookup_henc S), hop (lookup_hdec S),
        hop (lookup_hpk S), hop (lookup_hadd S), hop (lookup_hneg S), hop (lookup_hzero S),
        hop (lookup_padd S), hop (lookup_pneg S), hop (lookup_pzero S)]
  symbols := symbolLaws S
  rules_agree e he σ hσ := by
    simp only [eqsWithoutAC, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact agree_groupEquations (symbolLaws S) (lookup_padd S) List.mem_cons_self σ hσ
    · exact agree_groupEquations (symbolLaws S) (lookup_padd S)
        (List.mem_cons_of_mem _ List.mem_cons_self) σ hσ
    · exact agree_groupEquations (symbolLaws S) (lookup_hadd S) List.mem_cons_self σ hσ
    · exact agree_groupEquations (symbolLaws S) (lookup_hadd S)
        (List.mem_cons_of_mem _ List.mem_cons_self) σ hσ
    · obtain ⟨-, -, -, hM, hN⟩ := symbolLaws S _ _ (lookup_hadd S)
      exact agree_linearGroup (lookup_hadd S) (linearLaws S)
        (buildsAtoms_unitRule (lookup_henc S) (lookup_hadd S) (by omega)) (by omega)
        (lookup_hneg S) (lookup_hzero S) hM hN (henc_ne_hadd S) (henc_ne_hneg S)
        (top_eq_baseTop_root (lookup_henc S))
        (fun a b => by rw [top_group (lookup_padd S), baseTop_of_lookup (lookup_padd S)]; rfl) σ hσ
    · exact agree_dec S σ hσ

end Laws

open Tamalean.Metatheory.Theories in
/-- The theory with its normalizer, and the laws the frontend reads. -/
instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofPerSymbol perSymbol eqsWithoutAC laws

/-! ## Normal forms, checked by the kernel -/

namespace Check

/-- The nine symbols. -/
inductive Fn where
  | henc | hdec | hpk | hadd | hneg | hzero | padd | pneg | pzero
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := Fn
  funArity := fun
    | .henc | .hdec | .hadd | .padd => 2 | .hpk | .hneg | .pneg => 1 | .hzero | .pzero => 0
  funName := fun
    | .henc => "henc" | .hdec => "hdec" | .hpk => "hpk" | .hadd => "hadd" | .hneg => "hneg"
    | .hzero => "hzero" | .padd => "padd" | .pneg => "pneg" | .pzero => "pzero"
  funSymbols := [.henc, .hdec, .hpk, .hadd, .hneg, .hzero, .padd, .pneg, .pzero]

def syms : Symbols sig :=
  ⟨.henc, .hdec, .hpk, .hadd, .hneg, .hzero, .padd, .pneg, .pzero, by decide, by decide⟩

abbrev T : Type := GTerm sig

def nf (t : T) : T := norm (perSymbol syms).top t

def m₁ : T := .fresh 0
def m₂ : T := .fresh 1
def k : T := .fresh 2
def k' : T := .fresh 3
def enc (m key : T) : T := .func Fn.henc [m, .func Fn.hpk [key]]
def hadd (a b : T) : T := .func Fn.hadd [a, b]
def hneg (a : T) : T := .func Fn.hneg [a]
def padd (a b : T) : T := .func Fn.padd [a, b]
def pneg (a : T) : T := .func Fn.pneg [a]
def hzero : T := .func Fn.hzero []
def pzero : T := .func Fn.pzero []

/-- Two ciphertexts under one key add up to one. -/
example : nf (hadd (enc m₁ k) (enc m₂ k)) = nf (enc (padd m₁ m₂) k) := by decide +kernel

/-- Under two keys, they stay two. -/
example : nf (hadd (enc m₁ k) (enc m₂ k')) ≠ nf (enc (padd m₁ m₂) k) := by decide +kernel

/-- A ciphertext's inverse is the ciphertext of the plaintext's, and cancels it. -/
example : nf (hneg (enc m₁ k)) = enc (pneg m₁) k := by decide +kernel
example : nf (hadd (enc m₁ k) (hneg (enc m₁ k))) = hzero := by decide +kernel

/-- The ciphertext of `pzero` is `hzero`, which decrypts to `pzero`. -/
example : nf (enc pzero k) = hzero := by decide +kernel
example : nf (.func Fn.hdec [hzero, k]) = pzero := by decide +kernel

/-- The difference of two ballots under one key decrypts to the difference of the votes. -/
example : nf (.func Fn.hdec [hadd (enc m₁ k) (hneg (enc m₂ k)), k]) = nf (padd m₁ (pneg m₂)) := by
  decide +kernel

end Check

end Tamalean.Test.Theories.HEncGroup
