import TamaleanCore.Sources
import TamaleanMinimalExample.NonceSecrecy

/-!
# Proof-carrying normalized sources for MinimalPSK nonce secrecy

The conservative `KU` producer set contains cyclic constructor/destructor
families.  This refinement keeps that raw set as its fallback, but attaches a
context-aware normalization justified by `secret_and_KU_implies_reveal`:
whenever the context contains both `Secret(A,B,s)@i` and reachable `KU(s)`, it
may add a fresh existential observation `Reveal(X)@r` in one finite branch.
-/

namespace TamaleanMinimalExample.NonceSources

open TamaleanCore TamaleanCore.Refutation.Checker
  TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry TamaleanMinimalExample.NonceSecrecy

/-- Decode a positive `Secret(_,_,s)` observation from one checker constraint. -/
private def asSecretObservation (s : protocolSig.GTermPattern) :
    Constraint protocolSig →
      Option (protocolSig.GTermPattern × protocolSig.GTermPattern × TimeMetaId)
  | .formula (.atom true
      (.action (GActionPattern.ProtoAction (Sig := protocolSig)
        Action.secret [a, b, s']) slot)) =>
      if s' = s then some (a, b, slot) else none
  | _ => none

/-- The first observed `Secret(_,_,s)` in a constraint context. -/
private def secretObservation? (s : protocolSig.GTermPattern)
    (ctx : Ctx protocolSig) :
    Option (protocolSig.GTermPattern × protocolSig.GTermPattern × TimeMetaId) :=
  (ctx.filterMap (asSecretObservation s)).head?

private theorem asSecretObservation_sound
    {s a b : protocolSig.GTermPattern} {slot : TimeMetaId}
    {c : Constraint protocolSig}
    (h : asSecretObservation s c = some (a, b, slot)) :
    c = Constraint.observed
      (GActionPattern.ProtoAction (Sig := protocolSig) Action.secret [a, b, s]) slot := by
  cases c with
  | formula phi =>
      cases phi with
      | atom polarity atom =>
          cases polarity with
          | false => simp [asSecretObservation] at h
          | true =>
              cases atom with
              | action action actionSlot =>
                  cases action with
                  | Fresh _ | K _ | KU _ => simp [asSecretObservation] at h
                  | ProtoAction name args =>
                      cases name with
                      | register | reveal | running | commit | honest | finish =>
                          simp [asSecretObservation] at h
                      | secret =>
                          cases args with
                          | nil => simp [asSecretObservation] at h
                          | cons a' rest =>
                              cases rest with
                              | nil => simp [asSecretObservation] at h
                              | cons b' rest =>
                                  cases rest with
                                  | nil => simp [asSecretObservation] at h
                                  | cons s' rest =>
                                      cases rest with
                                      | cons _ _ => simp [asSecretObservation] at h
                                      | nil =>
                                          simp only [asSecretObservation] at h
                                          split at h
                                          next heq =>
                                            simp only [Option.some.injEq,
                                              Prod.mk.injEq] at h
                                            obtain ⟨rfl, rfl, rfl⟩ := h
                                            subst s'
                                            rfl
                                          next _ => simp at h
              | tLt _ _ | tEq _ _ | mEq _ _ => simp [asSecretObservation] at h
      | tt => simp [asSecretObservation] at h
      | ff => simp [asSecretObservation] at h
      | and _ _ => simp [asSecretObservation] at h
      | or _ _ => simp [asSecretObservation] at h
      | allM _ _ _ => simp [asSecretObservation] at h
      | exM _ _ _ => simp [asSecretObservation] at h
      | allT _ _ => simp [asSecretObservation] at h
      | exT _ _ => simp [asSecretObservation] at h
  | frPremise _ _ => simp [asSecretObservation] at h
  | factInState _ _ => simp [asSecretObservation] at h
  | termCondition _ => simp [asSecretObservation] at h
  | ruleAt _ _ => simp [asSecretObservation] at h

private theorem secretObservation_mem
    {s a b : protocolSig.GTermPattern} {slot : TimeMetaId}
    {ctx : Ctx protocolSig}
    (h : secretObservation? s ctx = some (a, b, slot)) :
    Constraint.observed
      (GActionPattern.ProtoAction (Sig := protocolSig) Action.secret [a, b, s]) slot ∈ ctx := by
  have hresult : (a, b, slot) ∈ ctx.filterMap (asSecretObservation s) :=
    List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hresult
  obtain ⟨c, hc, heq⟩ := hresult
  rw [asSecretObservation_sound heq] at hc
  exact hc

/-- Computable normalized branch.  Absence of the matching `Secret` observation
returns `none`, so the checker retains the conservative immediate-source
fallback for unrelated contexts. -/
def nonceSourceReduce (s : protocolSig.GTermPattern) (ctx : Ctx protocolSig) :
    Option (List (Ctx protocolSig)) :=
  match secretObservation? s ctx with
  | none => none
  | some _ =>
      let x : TermMetaId := ⟨ctxTermCeil ctx⟩
      let r : TimeMetaId := ⟨ctxSlotCeil ctx⟩
      some [[Constraint.observed
        (GActionPattern.ProtoAction (Sig := protocolSig)
          Action.reveal [.metaVar x]) r] ++ ctx]

/-- The semantic certificate for `nonceSourceReduce`. -/
def nonceSourceNormalizer (s : protocolSig.GTermPattern) :
    SourceNormalizer registry (.KU s) where
  reduce := nonceSourceReduce s
  sound := by
    intro dt htr hfu ctx ctxs hred hfact hreal
    simp only [nonceSourceReduce] at hred
    cases hs : secretObservation? s ctx with
    | none => rw [hs] at hred; simp at hred
    | some result =>
        rcases result with ⟨a, b, secretSlot⟩
        rw [hs] at hred
        simp only [Option.some.injEq] at hred
        subst ctxs
        obtain ⟨tv, iv, henv⟩ := hreal
        obtain ⟨knowledgeSlot, hknowledge⟩ := hfact
        obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
        have hsecretMem := secretObservation_mem hs
        have hsecret := henv _ hsecretMem
        obtain ⟨X, revealAt, hReveal⟩ :=
          secret_and_KU_implies_reveal htr hfu hsecret hpre hKU
        let x : TermMetaId := ⟨ctxTermCeil ctx⟩
        let r : TimeMetaId := ⟨ctxSlotCeil ctx⟩
        let tv' : protocolSig.TermValuation := tv.set x X
        let iv' : TimeValuation := iv.set r revealAt
        refine ⟨_, List.mem_singleton.mpr rfl, tv', iv', ?_⟩
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · simp only [List.mem_singleton] at hc
          subst c
          simpa [Constraint.observed, Constraint.holds, NNFFormula.eval,
            FormulaAtom.eval, tv', iv', x, r, TermValuation.set,
            TimeValuation.set, GActionPattern.eval, GTermPattern.eval] using hReveal
        · rw [Constraint.holds_congr registry dt iv' c
            (fun id hid => by
              simp only [tv', TermValuation.set]
              rw [if_neg (by
                intro heq
                have hlt := le_ctxTermCeil_of_mem hc hid
                rw [heq] at hlt
                exact Nat.lt_irrefl _ hlt)])]
          rw [Constraint.holds_congr_iv registry dt tv c
            (fun slot hslot => by
              simp only [iv', TimeValuation.set]
              rw [if_neg (by
                intro heq
                have hlt := slot_lt_ctxSlotCeil hc hslot
                rw [heq] at hlt
                exact Nat.lt_irrefl _ hlt)])]
          exact henv _ hc

/-- A broad KU schema.  Its immediate rules remain `rawSources`; the attached
normalizer applies only when the current context carries a matching `Secret`.
The matcher instantiation preserves the queried term pattern. -/
def nonceKUSources : SourceRefinement registry where
  pattern := .KU (mv 0)
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let raw := registry.rawSources (.KU s)
    { raw with normalizer := some (nonceSourceNormalizer s) }

end TamaleanMinimalExample.NonceSources
