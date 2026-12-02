module

public import Tamalean.Core.Proof.Invariants.KnowledgeAtom
import Tamalean.Core.Theory.FreshSubtermSound
public import Tamalean.Engine.Theory.Theory

/-!
# Fresh origin: a fresh name the attacker knows was drawn earlier

If a fresh name `~n` occurs in a term the attacker knows after `q` steps, then some step before
`q` consumed its freshness resource `Fr(~n)` (`fresh_origin`).  With fresh-name uniqueness, a
name consumed at step `t` occurs in nothing the attacker knew by `t`
(`not_subterm_before_consumed`).  This is the fact behind "the challenge was known before the
nonce was drawn, so it cannot contain the nonce", which agreement proofs over xor use to rule
out cancellations.

The proof is `knowledge_induction` on `P T := ~n ⊑ T`, with the weakened goal
`FreshOriginGoal` (consumed before, or `KU(~n)` logged before).  Its atom case is then
trivial, and `eliminate_logged` removes the log disjunct afterwards.  Everything except the
protocol's own outputs is generic:

* **construction** and **theory deconstruction** (Tamarin's `d_xor`/`d_exp`): the carrier
  never invents a fresh atom as a subterm (`NormFreshSubterm`, proved once per builtin and
  lifted through the destructor layer in `DestructorLayerSound.lean`);
* **deconstruction**: each destructor axiom projects onto a subterm of one of its carrier
  arguments, and of the carrier of each of its destruction rules below the root
  (`ProjectsSubterm`, one line per model);
* **network receipt**: the instance's obligation `FreshOriginOut`: every fresh name in an
  honest output was consumed before (typically by the step itself, or by the step that made
  one of its state facts), or sits in something known earlier (the induction hypothesis).

Nothing in this file mentions a protocol or a theory.
-/

@[expose] public section

namespace Tamalean.Core.KnowledgeInvariant

open Tamalean.Core Tamalean.Core.StandardRegistry

variable {Sig : GProtocolSignature}

/-- `Fr(~n)` was consumed by a step before `p`. -/
def ConsumedBefore (dt : GDetailedTrace Sig) (n : Nat) (p : Nat) : Prop :=
  ∃ j < p, Consumes dt j (.fresh n)

theorem ConsumedBefore.mono {dt : GDetailedTrace Sig} {n : Nat} :
    ∀ p p', p ≤ p' → ConsumedBefore dt n p → ConsumedBefore dt n p' := by
  rintro p p' hle ⟨j, hj, hc⟩
  exact ⟨j, Nat.lt_of_lt_of_le hj hle, hc⟩

/-- The weakened goal the fresh-origin induction runs with: `Fr(~n)` was consumed before `p`,
or `KU(~n)` was logged before `p`. -/
def FreshOriginGoal (dt : GDetailedTrace Sig) (n : Nat) (p : Nat) : Prop :=
  ConsumedBefore dt n p ∨ LoggedBefore dt (.fresh n) p

theorem FreshOriginGoal.mono {dt : GDetailedTrace Sig} {n : Nat} :
    ∀ p p', p ≤ p' → FreshOriginGoal dt n p → FreshOriginGoal dt n p' := by
  rintro p p' hle (h | h)
  · exact .inl (ConsumedBefore.mono p p' hle h)
  · exact .inr (h.mono hle)

/-- A step `r < p` that consumed `Fr(~n)` gives the goal at `p`. -/
theorem FreshOriginGoal.of_consumes {dt : GDetailedTrace Sig} {n p r : Nat} (hrp : r < p)
    (hr : r < dt.length) (hFr : GFact.Fr (.fresh n) ∈ (dt[r]'hr).premise) :
    FreshOriginGoal dt n p :=
  .inl ⟨r, hrp, hr, hFr⟩

/-- **The protocol obligation of fresh origin**: a fresh name `~n` in the output of a protocol
step `r < p` yields the goal at `p`, given that every term containing `~n` known before `p`
does (the induction hypothesis, `Below`). -/
def FreshOriginOut (registry : GRuleRegistry Sig) (ps : List (GLawfulProtocolRule Sig))
    (dt : GDetailedTrace Sig) (n : Nat) : Prop :=
  ∀ p, Below registry dt (fun T => (GTerm.fresh n).IsSubterm T) (FreshOriginGoal dt n) p →
    ∀ r (hr : r < dt.length), r < p →
    (dt[r]'hr).lawfulRule ∈ ps → (dt[r]'hr).sideConditionsHold →
    (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
    ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → (GTerm.fresh n).IsSubterm T →
      FreshOriginGoal dt n p

/-- **Destructor axioms project onto a subterm of a carrier.**  For every axiom and valuation,
the normalized right-hand side is a subterm of the normalized value of an argument that
contains it, and of the normalized carrier of each of the axiom's destruction rules below the
root (`AttackerRules.pathDestructions`).  For a subterm-convergent axiom such as
`fst(<x, y>) = x`, whose carrier head is argument-wise, this is one line, and the second half is
vacuous (`ProjectsSubterm.of_noPath`). -/
def ProjectsSubterm (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) : Prop :=
  (∀ ax ∈ axioms, ∀ tv : Sig.TermValuation, ∃ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = true ∧
    (registry.theory.normTerm (ax.rule.rhs.eval tv)).IsSubterm
      (registry.theory.normTerm (c.eval tv))) ∧
  ∀ ax ∈ axioms, ∀ d ∈ AttackerRules.pathDestructions Sig ax.rule, ∀ tv : Sig.TermValuation,
    (registry.theory.normTerm (ax.rule.rhs.eval tv)).IsSubterm
      (registry.theory.normTerm (d.carrier.eval tv))

/-- `ProjectsSubterm` for axioms with no destruction rule below the root: its first half. -/
theorem ProjectsSubterm.of_noPath {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    (h : ∀ ax ∈ axioms, ∀ tv : Sig.TermValuation, ∃ c ∈ ax.rule.args,
      ax.rule.rhs.occursIn c = true ∧
      (registry.theory.normTerm (ax.rule.rhs.eval tv)).IsSubterm
        (registry.theory.normTerm (c.eval tv)))
    (hflat : axioms.all (fun ax => (AttackerRules.pathDestructions Sig ax.rule).isEmpty) = true) :
    ProjectsSubterm registry axioms := by
  refine ⟨h, fun ax hax d hd => ?_⟩
  have hnil := List.all_eq_true.mp hflat ax hax
  rw [List.isEmpty_iff] at hnil
  rw [hnil] at hd
  simp at hd

section FreshOrigin

variable {registry : GRuleRegistry Sig} {thys : List Sig.FunSym}
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  (hstd : registry.StandardWith thys) (hs : ProtocolSplit registry axioms ps thys)
  {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
  (hnfs : NormFreshSubterm registry.theory.normTerm) (hproj : ProjectsSubterm registry axioms)
  (n : Nat)

include hstd hs htr hnfs hproj in
/-- The fresh-origin invariant with the log disjunct, by `knowledge_induction`. -/
theorem fresh_origin_logged (hout : FreshOriginOut registry ps dt n) :
    ∀ p T, (GTerm.fresh n).IsSubterm T → KnownAt registry dt p T → FreshOriginGoal dt n p := by
  refine knowledge_induction hstd hs htr _ (FreshOriginGoal dt n) FreshOriginGoal.mono
    ?_ ?_ hout ?_ ?_ ?_ (by simp)
  · -- atoms: the atom is `~n`, and it was logged
    intro p q hq hqp T hsub hT hlab
    rw [← eq_of_isSubterm_atom hsub hT] at hlab
    exact .inr ⟨q, hq, hqp, hlab⟩
  · -- construction: normalization never invents a fresh atom
    intro p below q _ hqp f as _ hargs _ hsub
    obtain ⟨a, ha, hsa⟩ := hnfs f as n hsub
    exact below q hqp _ hsa (.inl (hargs a ha))
  · -- deconstruction: the projection is a subterm of its carrier
    intro p below q _ hqp ax hax _ hcar _ hsub
    obtain ⟨c, hc, hocc, hsc⟩ := hproj.1 ax hax _
    exact below q hqp _ (hsub.trans hsc) (.inr (hcar c hc hocc))
  · -- theory deconstruction: as construction, with every argument known
    intro p below q _ hqp f _ _ as _ _ _ _ hknown hsub
    obtain ⟨a, ha, hsa⟩ := hnfs f as n hsub
    exact below q hqp _ hsa (hknown a ha)
  · -- deconstruction below the root: the projection is a subterm of the rule's carrier
    intro p below q _ hqp ax hax d hd _ hcar _ hsub
    exact below q hqp _ (hsub.trans (hproj.2 ax hax d hd _)) (.inr hcar)

include hstd hs htr hnfs hproj in
/-- **Fresh origin**: a fresh name occurring in a term the attacker knows after `q` steps was
consumed (its `Fr` resource) by a step before `q`. -/
theorem fresh_origin (hout : FreshOriginOut registry ps dt n) :
    ∀ q T, (GTerm.fresh n).IsSubterm T → KnownAt registry dt q T → ConsumedBefore dt n q := by
  refine eliminate_logged hs htr _ (ConsumedBefore dt n) ConsumedBefore.mono
    (t := .fresh n) (.refl _) (fun h => h)
    (fresh_origin_logged hstd hs htr hnfs hproj n hout) ?_ ?_
  · intro f as _ hsub
    exact hnfs f as n hsub
  · intro q hq _ hFr
    exact ⟨q, Nat.lt_succ_self q, hq, hFr⟩

include hstd hs htr hnfs hproj in
/-- **Nothing known by the time a name is consumed contains it.** -/
theorem not_subterm_before_consumed (hout : FreshOriginOut registry ps dt n)
    (hwf : registry.frFromFresh) (hfu : dt.FreshUnique) {t q : Nat}
    (hc : Consumes dt t (.fresh n)) (hq : q ≤ t) {T : Sig.GTerm}
    (hK : KnownAt registry dt q T) : ¬ (GTerm.fresh n).IsSubterm T := by
  intro hsub
  obtain ⟨j, hj, hcj⟩ := fresh_origin hstd hs htr hnfs hproj n hout q T hsub hK
  have := Consumes.unique hwf htr hfu hcj hc
  omega

end FreshOrigin

end Tamalean.Core.KnowledgeInvariant
