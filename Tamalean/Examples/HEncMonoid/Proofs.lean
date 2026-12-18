module

public import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Examples.HEncMonoid.NoCancellation
meta import Tamalean.Examples.HEncMonoid.Model

/-!
# The lemmas of `henc_tally.spthy`, modulo the theory

The model has no redundancy criteria (none of the built-in ones covers the theory), so
`tally_executable` is proved by a trace and `tally_integrity` over every trace.

`tally_executable`'s trace is written by hand (`honestRun`) and checked by `witness`: `certify`'s
search follows the attacker's knowledge of a ballot into chains through the theory's
deconstructions before it tries the ballot's own output, and runs out of fuel.

`tally_integrity` needs no step by hand: the search binds the tally's ballots to the two cast
ciphertexts, and the normal form of `hdec(hadd(henc(~v1, pk(~k)), henc(~v2, pk(~k))), ~k)` is
`padd(~v1, ~v2)`.  It says what the tally computes from two ballots cast under its key; a tally
of a ballot the attacker posts is outside its premise.

`vote_counted` is proved by step tactics.  The search binds the tally's first ballot to the cast
one and reaches the equation `hdec(hadd(c2, henc(~v, pk(~s))), ~s) = pzero`, for which it has no
move; `tally_ne_pzero` refutes it in Lean's context (`HEnc.hdec_sum_ne_pzero`).

`vote_secrecy` is not proved here.  The leaf check refutes a vote's fresh name that is a ciphertext
(`henc` is shape-safe, so it keeps its head) and splits a decryption on `hdec`'s table of variants,
but `certify_all_traces` stops at a leaf where the attacker constructs the vote as a sum
`hadd(?7, ?8)`, which may be a name.  A proof would
close the attacker's knowledge of a vote in Lean's context by a forward invariant of the theory:
every term the attacker knows holds the vote only under encryption with the uncorrupted tallier's
key.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid

open Tamalean.Metatheory Tamalean.Engine HEncTally

abbrev Term := HEncTally.protocolSig.GTerm

/-- **The honest run**: a tallier's setup, two votes cast under its key, each ballot relayed by the
attacker, and the tally of the two. -/
def honestRun : List (Witness.StepD HEncTally.protocolSig) := Witness.ofNamed registry
  [("fr", [sk]), ("Setup_Tallier", [sk]),
   ("fr", [v₁]), ("Cast_Vote", [pkT, v₁]),
   ("irecv", [ballot₁]), ("coerce", [ballot₁]), ("isend", [ballot₁]),
   ("fr", [v₂]), ("Cast_Vote", [pkT, v₂]),
   ("irecv", [ballot₂]), ("coerce", [ballot₂]), ("isend", [ballot₂]),
   ("Tally", [sk, ballot₁, ballot₂])]
where
  sk : Term := .fresh 0
  v₁ : Term := .fresh 1
  v₂ : Term := .fresh 2
  pkT : Term := .func .pk [sk]
  ballot₁ : Term := .func .henc [v₁, pkT]
  ballot₂ : Term := .func .henc [v₂, pkT]

/-- **`lemma tally_executable: exists-trace`**, by the honest run:

    Ex pkT c1 c2 t v1 v2 #i #j #k.
      Tally(pkT, c1, c2, t) @ #i & Cast(pkT, v1, c1) @ #j & Cast(pkT, v2, c2) @ #k
        & not (v1 = v2)
-/
theorem tally_executable : Lemmas.tally_executable := by
  witness honestRun

/-- **`lemma tally_integrity`**, over every trace:

    All pkT c1 c2 t v1 v2 #i #j #k.
      Tally(pkT, c1, c2, t) @ #i & Cast(pkT, v1, c1) @ #j & Cast(pkT, v2, c2) @ #k
        ==> t = padd(v1, v2)
-/
theorem tally_integrity : Lemmas.tally_integrity := by
  certify_all_traces

/-- The model's normal form of an application of a symbol of the theory to normal arguments:
the theory's normalizer, per symbol. -/
theorem normTerm_func {f : Fun} (hf : destructors.ruleFor f = none) {args : List Term}
    (hargs : ∀ a ∈ args, registry.theory.normTerm a = a) :
    registry.theory.normTerm (.func f args) = (HEnc.perSymbol theorySymbols).top f args := by
  show Normalization.norm (destrTop _ destructors) (.func f args) = _
  rw [Normalization.norm_func]
  show destrTop _ destructors f (args.map registry.theory.normTerm) = _
  rw [List.map_congr_left hargs, List.map_id']
  exact destrTop_of_none _ destructors hf args

/-- **The leaf of `vote_counted`**: a tally of a ballot of a fresh vote is not `pzero`
(`HEnc.hdec_sum_ne_pzero`). -/
theorem tally_ne_pzero {c v s : Term} (hc : registry.theory.normTerm c = c)
    (hv : registry.theory.normTerm v = v) (hs : registry.theory.normTerm s = s)
    (hfr : v.IsFresh)
    (h : registry.theory.normTerm (.func .hdec [registry.theory.normTerm (.func .hadd
      [c, registry.theory.normTerm (.func .henc [v, registry.theory.normTerm (.func .pk [s])])]),
      s]) = registry.theory.normTerm (.func .pzero [])) : False := by
  have hpk : registry.theory.normTerm (.func .pk [s]) = .func .pk [s] :=
    (normTerm_func (by decide) (by simpa using hs)).trans
      (Theories.PerSymbol.top_kept (by rfl) _)
  have hb : registry.theory.normTerm (.func .henc [v, .func .pk [s]]) =
      .func .henc [v, .func .pk [s]] :=
    (normTerm_func (by decide) (by simp [hv, hpk])).trans
      (Theories.PerSymbol.top_kept (by rfl) _)
  rw [hpk, hb, normTerm_func (by decide) (by simp [hs, registry.theory.normTerm_idempotent]),
    normTerm_func (by decide) (by simp [hc, hb]), normTerm_func (by decide) (by simp)] at h
  exact HEnc.hdec_sum_ne_pzero theorySymbols hfr
    (h.trans (Theories.PerSymbol.top_kept (by rfl) []))

/-- **`lemma vote_counted`**, over every trace:

    All pkT c1 c2 t v #i #j. Tally(pkT, c1, c2, t) @ #i & Cast(pkT, v, c1) @ #j
      ==> not (t = pzero)
-/
theorem vote_counted : Lemmas.vote_counted := by
  refute_enter
  chase
  origin Cast
  chase
  origin Tally
  chase
  realize
  exact tally_ne_pzero (hnv ⟨2⟩) (hnv ⟨4⟩) (hnv ⟨5⟩) ‹_› ‹_›

/-- info: 'Tamalean.Examples.HEncMonoid.tally_executable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_executable

/-- info: 'Tamalean.Examples.HEncMonoid.tally_integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_integrity

/-- info: 'Tamalean.Examples.HEncMonoid.vote_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_counted

end Tamalean.Examples.HEncMonoid
