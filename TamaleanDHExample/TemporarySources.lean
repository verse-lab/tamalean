import TamaleanDHExample.SignatureSource
import TamaleanDHExample.ForwardSecrecy
import TamaleanDHExample.ExposureLaw
import TamaleanCore.RefutationSearch

/-!
# A TEMPORARY closing source for the DH plan search

The plan search over `DH.baseRegistry` needs one secrecy fact that Tamarin derives by itself
and Tamalean does not yet derive generically:

* **DH-key secrecy** — `KU((g^y)^x)` for two honest ephemerals `~x`, `~y` (fresh names consumed
  by `Alice_send` / `Bob_recvAndSend`).  From `ForwardSecrecy.dh_key_secret`.  Tamarin gets it
  from its DH deduction rules and normal forms.

It is supplied here as a closing refinement for `KU(t)` (`dhKeyRefined`), proved from this
model's hand-proved invariant.  It is sound; it is temporary because it is model-specific, not
because it is doubtful.

Long-term-key secrecy used to be supplied here too.  It is now derived by the generic exposure
analysis (`TamaleanCore.Exposure`, with this model's carrier law in `ExposureLaw.lean`): for a
key `Register_key` consumed, the analysis finds the single case "`Corrupt_Ltk` output it", as
Tamarin's precomputed source has, and the search does the rest (`Corrupt_Ltk`'s premise, the
key's registration, and the owner's identity by fresh-name uniqueness and `conclusionEq`).

`Certified.lean` uses `sources` to certify the agreement lemmas and `forward_secrecy`.
-/

namespace TamaleanDHExample.TemporarySources
open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.Refutation.Search
open TamaleanCore.KnowledgeInvariant
open TamaleanDHExample
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory

private abbrev TP := protocolSig.GTermPattern
private abbrev mv (i : Nat) : TP := .metaVar ⟨i⟩

local notation "N" => registry.theory.normTerm

private theorem evalT_ku (k : TP) (tv : protocolSig.TermValuation) :
    (GFactPattern.KU k).evalT registry.theory tv = GFact.KU (N (k.eval tv)) := by
  simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval]

/-! ## The honest DH key -/

/-- `?m` is a fresh name consumed by an honest ephemeral rule (`Alice_send`,
`Bob_recvAndSend`). -/
def ephSlot (ctx : Ctx protocolSig) (m : TermMetaId) : Bool :=
  ctx.any fun c => match c with
    | .frPremise (.metaVar m') s => decide (m' = m) && ctx.any (fun d => match d with
        | .ruleAt r s' => decide (s' = s) &&
            (decide (r = Alice_send) || decide (r = Bob_recvAndSend))
        | _ => false)
    | _ => false

/-- `KU(t)` for the shared key `(g^y)^x` of two honest ephemerals. -/
def dhKeyGuard (ctx : Ctx protocolSig) (t : TP) : Bool :=
  let defs := ctxDefs registry.theory ctx
  match resolveN defs (defs.length + 1) t with
  | .func Fun.exp [.func Fun.exp [.concrete (.const "g"), .metaVar y], .metaVar x] =>
      (freshMetas ctx).contains x && (freshMetas ctx).contains y && ephSlot ctx x && ephSlot ctx y
  | _ => false

theorem ephSlot_sound {ctx : Ctx protocolSig} {dt : GDetailedTrace protocolSig}
    {tv : protocolSig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {m : TermMetaId} {n : Nat}
    (hn : N (tv m) = .fresh n) (h : ephSlot ctx m = true) : ForwardSecrecy.EphUse dt n := by
  simp only [ephSlot, List.any_eq_true] at h
  obtain ⟨c, hc, hcm⟩ := h
  split at hcm
  · rename_i m' s
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcm
    obtain ⟨rfl, d, hd, hdm⟩ := hcm
    split at hdm
    · rename_i r s'
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdm
      obtain ⟨rfl, hr⟩ := hdm
      obtain ⟨hlt, hmem⟩ := henv _ hc
      obtain ⟨hlt', hrule⟩ := henv _ hd
      refine ⟨iv s', hlt, ?_, ?_⟩
      · simpa [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval, hn]
          using hmem
      · rcases hr with rfl | rfl
        · exact .inl hrule
        · exact .inr hrule
    · simp at hdm
  · simp at hcm

/-- The DH-key closure alone: `KU((g^y)^x)` for two honest ephemerals has no source. -/
def dhKeyRefined (t : TP) : RefinedSources registry (.KU t) where
  alternatives := fun ctx => if dhKeyGuard ctx t then some [] else none
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    split_ifs at hcases with hg
    simp only [Option.some.injEq] at hcases
    subst cases
    exfalso
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKU⟩ := henv _ hknow
    rw [evalT_ku] at hKU
    have hK : KnownAt registry dt (iv querySlot) (N (t.eval tv)) := .inl ⟨state, hpre, hKU⟩
    simp only [dhKeyGuard] at hg
    split at hg
    · rename_i y x hres
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
      obtain ⟨⟨⟨hxf, hyf⟩, hxe⟩, hye⟩ := hg
      have hfr := freshMetas_sound registry henv
      obtain ⟨a, ha⟩ := hfr x hxf
      obtain ⟨b, hb⟩ := hfr y hyf
      have hx := ephSlot_sound henv ha hxe
      have hy := ephSlot_sound henv hb hye
      have hr := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
        ((ctxDefs registry.theory ctx).length + 1) t
      rw [hres] at hr
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil,
        GTermPattern.eval_concrete, GTermPattern.eval_metaVar] at hr
      have hkey := ForwardSecrecy.Assembly.key_nf (Y := .func Fun.exp [.const "g", tv y])
        (z := tv y) rfl hb ha
      rw [hr.symm.trans hkey] at hK
      exact ForwardSecrecy.dh_key_secret htr hfu hx hy _ hK
    · simp at hg

/-- The `KU` refinement the search uses: the generic exposure analysis (long-term keys),
then the temporary DH-key closure. -/
def secrecyClose : SourceRefinement registry where
  pattern := .KU (mv 0)
  sourcesFor := fun σ =>
    let t := (mv 0).subst σ.toSubst
    let q := GFactPattern.KU t
    let result : Sources registry q :=
      { registry.rawSources q with
        refined := some ((ExposureLaw.refined t).orElse (dhKeyRefined t)) }
    by simpa [q, t, GFactPattern.subst] using result

/-- The sources the five certified lemmas use: the model's (`SignatureSource.sources`), then
the `KU` refinement (the generic exposure analysis, then the temporary DH-key closure).
`secrecyClose` matches every `KU` fact, so it comes last. -/
def sources : List (SourceRefinement registry) :=
  SignatureSource.sources ++ [secrecyClose]

end TamaleanDHExample.TemporarySources
