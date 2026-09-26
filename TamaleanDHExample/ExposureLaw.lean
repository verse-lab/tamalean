import TamaleanDHExample.SignatureSource
import TamaleanCore.ExposureCover

/-!
# The model's carrier, for the generic exposure analysis

`TamaleanCore.ExposureCover` derives where an honest fresh name can reach the attacker from
the rules alone, given which argument positions expose (`OpenTable`) and one law of the
carrier (`ExposureLaw`: normalization never invents exposure).  For this model's carrier —
Tamarin's DH group with the model's six destructor equations — both come from
`KeyExposure.lean`: the table is `Exposed`'s (a signature's message, a `format` field, every
DH position), and the law is `KeyExposure.exposed_nrm_func`.

The law is a fact about the equational theory, not about the protocol's rules; nothing here
mentions a rule.
-/

namespace TamaleanDHExample.ExposureLaw

open TamaleanCore TamaleanCore.Exposure TamaleanDHExample
open TamaleanDHExample.KeyExposure (Exposed exposedB dhSym nrm exposed_iff)
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory

/-- The open positions: every argument of a DH symbol, every field of a five-field
`format`, and the message of a signature. -/
def dhOpen : OpenTable protocolSig := fun f i k =>
  dhSym f || (decide (f = Fun.format) && k == 5) || (decide (f = Fun.sign) && k == 2 && i == 0)

theorem exposes_iff {n : Nat} {t : protocolSig.GTerm} :
    exposes dhOpen n t = true ↔ Exposed n t := by
  constructor
  · intro h
    induction t using GTerm.inductionOn with
    | fresh m =>
        simp only [exposes, decide_eq_true_eq] at h
        subst h
        exact .fresh
    | const c => simp [exposes] at h
    | func f args ih =>
        obtain ⟨j, a, ha, hopn, hexp⟩ := exposes_func_iff.mp h
        have hamem := List.mem_of_getElem? ha
        have hea := ih a hamem hexp
        simp only [dhOpen, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hopn
        rcases hopn with (hdh | ⟨rfl, hl⟩) | ⟨⟨rfl, hl⟩, rfl⟩
        · exact .dh hdh hamem hea
        · match args, hl, hamem with
          | [x₁, x₂, x₃, x₄, x₅], _, hamem => exact .format hamem hea
        · match args, hl, ha with
          | [m, k], _, ha =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
              subst ha
              exact .sign hea
  · intro h
    induction h with
    | fresh => simp [exposes]
    | @sign m k _ ih =>
        exact exposes_func_iff.mpr ⟨0, m, rfl, by simp [dhOpen], ih⟩
    | @format x₁ x₂ x₃ x₄ x₅ x hx _ ih =>
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
        exact exposes_func_iff.mpr ⟨j, x, hj, by simp [dhOpen], ih⟩
    | @dh f args a hf ha _ ih =>
        obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
        exact exposes_func_iff.mpr ⟨j, a, hj, by simp [dhOpen, hf], ih⟩

/-- **The carrier's exposure law**, from `KeyExposure.exposed_nrm_func`. -/
theorem law : ExposureLaw registry.theory dhOpen := by
  intro n f ts h
  obtain ⟨t, ht, hexp⟩ := KeyExposure.exposed_nrm_func f ts (exposes_iff.mp h)
  exact ⟨t, ht, exposes_iff.mpr hexp⟩

theorem consts : ConstsFixed registry.theory :=
  fun c => (registry.theory.openAtoms_sound (by decide)).2 c

theorem payload : registry.freshPayloadCheck = true := by decide

/-- **The analysis for this model**, computed once: per rule consuming a fresh name, the
outputs through which the attacker can learn that name.  A registered key only through
`Corrupt_Ltk`; an ephemeral through `'g'^~x` and the signed message carrying it (every DH
position counts as exposing, an over-approximation that costs nothing for keys).  Checked
against the analysis by `decide` (`table_valid`), like Tamarin's precomputed sources. -/
def table : List (ExposureEntry protocolSig) :=
  let mv (i : Nat) : protocolSig.GTermPattern := .metaVar ⟨i⟩
  let gx : protocolSig.GTermPattern := .func Fun.exp [.concrete (.const "g"), mv 5]
  let signed (tag : String) : protocolSig.GTermPattern :=
    .func Fun.sign [.func Fun.format [.concrete (.const tag), mv 1, mv 2, mv 6, gx], mv 3]
  [⟨Register_key, [(Corrupt_Ltk, mv 1, ⟨1⟩)]⟩,
   ⟨Alice_init, []⟩,
   ⟨Alice_send, [(Alice_send, gx, ⟨5⟩), (Alice_recvAndSend, signed "1", ⟨5⟩)]⟩,
   ⟨Bob_init, []⟩,
   ⟨Bob_recvAndSend, [(Bob_recvAndSend, signed "0", ⟨5⟩)]⟩]

theorem table_valid :
    table.all (entryValid registry.theory.argwise dhOpen registry.rules) = true := by
  decide

/-- **The exposure refinement** for this model. -/
def refined (t : protocolSig.GTermPattern) : RefinedSources registry (.KU t) :=
  tableRefined registry dhOpen law consts payload KeySecrecy.frFromFresh table table_valid t

/-- **The exposure source** for this model: every `KU` query, refined when its term is an
honest fresh name. -/
def source : SourceRefinement registry :=
  tableSources registry dhOpen law consts payload KeySecrecy.frFromFresh table table_valid

/-- The default sources for `DH.baseRegistry`: the model's sources lemma
(`SignatureSource.sources`, the counterpart of `dh.spthy`'s `types`), then the generic
exposure analysis.  `source` matches every `KU` fact, so it comes last. -/
instance : DefaultSources registry := ⟨SignatureSource.sources ++ [source]⟩

end TamaleanDHExample.ExposureLaw
