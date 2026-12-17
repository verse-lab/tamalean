module

public import Tamalean.Engine.Proof.Uniqueness.LinearCollision

/-!
# The lineage searches, the rules read once per fact: the same answers

`lineageChainsFrom` and `findChainCollisionFast` (`LinearCollision.lean`) read the rules once for
each fact (`coverTargets`) and for each action (`consumeTargets`), and test each link against what
they read.  A link passes exactly where the rules' scan for it passes
(`lineageCoverCheck_eq_targets`, `actionConsumesScan_eq_targets`), so the two searches return
exactly what `lineageChainsFromPlain` and `findChainCollision` return
(`lineageChainsFrom_eq_plain`, `findChainCollisionFast_eq`), for every registry, fact, action,
offset and chain below the action's fact.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A scan of a list by index is a scan of its elements. -/
private theorem all_range_eq {α : Type _} (l : List α) (F : Nat → Bool) (f : α → Bool)
    (h : ∀ k (hk : k < l.length), F k = f l[k]) :
    (List.range l.length).all F = l.all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro H x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rw [← h k hk]; exact H k hk
  · intro H k hk
    rw [h k hk]; exact H _ (List.getElem_mem hk)

private theorem all_and' {α : Type _} (l : List α) (f g : α → Bool) :
    l.all (fun a => f a && g a) = (l.all f && l.all g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, ih]
      cases f a <;> cases g a <;> simp

/-- **A scan of patterns that clash or match**: every pattern of `xs` clashes (`c`) or matches
(`m`) with `X` among its candidates (`P`), exactly where every pattern clashes or matches, and `X`
is among the candidates of every pattern that does not clash. -/
private theorem all_clash_or_match {β γ : Type _} (xs : List β)
    (c : β → Bool) (m : β → Option γ) (P : β → γ → List (GFactPattern Sig)) (X : GFactPattern Sig) :
    xs.all (fun b => c b || (m b).any fun σ => (P b σ).any fun Y => decide (Y = X)) =
      (xs.all (fun b => c b || (m b).isSome) &&
        (xs.filterMap fun b => if c b then none else (m b).map (P b)).all
          fun t => t.any fun Y => decide (Y = X)) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      simp only [List.all_cons, List.filterMap_cons, ih]
      cases hc : c b <;> cases hm : m b <;> simp [Bool.and_left_comm]

/-- A premise scan is a test against the premises it keeps. -/
private theorem any_cond_eq {α : Type _} (l : List α) (p : α → Bool)
    (f : α → GFactPattern Sig) (X : GFactPattern Sig) :
    (l.any fun a => p a && decide (f a = X)) =
      (l.filterMap fun a => if p a then some (f a) else none).any fun Y => decide (Y = X) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.any_cons, List.filterMap_cons, ih]
      cases p a <;> simp

/-- The scan of `lineageCoverCheck`, over any rules: a gate, and for each rule (`F k` for the rule
at `k`) a test of its own and a scan of its patterns that clash or match, with premises kept and
instantiated. -/
private theorem cover_scan {R C S G : Type _} (rules : List R) (gate : Bool) (F : Nat → Bool)
    (d : R → Bool) (cs : R → List C) (cl : C → Bool) (m : C → Option S) (ps : R → List G)
    (keep : C → G → Bool) (inst : S → G → GFactPattern Sig) (X : GFactPattern Sig)
    (hF : ∀ k (hk : k < rules.length), F k = (d rules[k] && (cs rules[k]).all fun fp => cl fp ||
      (m fp).any fun σ => (ps rules[k]).any fun gp => keep fp gp && decide (inst σ gp = X))) :
    (gate && (List.range rules.length).all F) =
    targetsAdmit
      (if gate && rules.all (fun lr => d lr && (cs lr).all fun fp => cl fp || (m fp).isSome) then
        some (rules.flatMap fun lr => (cs lr).filterMap fun fp =>
          if cl fp then none
          else (m fp).map fun σ => (ps lr).filterMap fun gp =>
            if keep fp gp then some (inst σ gp) else none)
      else none) X := by
  rw [all_range_eq rules F (fun lr => d lr && (cs lr).all fun fp => cl fp ||
      (m fp).any fun σ => ((ps lr).filterMap fun gp =>
        if keep fp gp then some (inst σ gp) else none).any fun Y => decide (Y = X))
    (fun k hk => by rw [hF k hk]; simp only [any_cond_eq])]
  simp only [all_clash_or_match, all_and']
  split <;>
  · next h =>
      simp only [targetsAdmit, List.all_flatMap]
      revert h
      generalize rules.all d = a
      generalize (rules.all fun a => (cs a).all fun b => cl b || (m b).isSome) = b
      cases gate <;> cases a <;> cases b <;> simp

/-- The scan of `actionConsumesScan`, over any rules. -/
private theorem consume_scan {R C S G : Type _} (rules : List R) (F : Nat → Bool)
    (as : R → List C) (cl : C → Bool) (m : C → Option S) (ps : R → List G)
    (inst : S → G → GFactPattern Sig) (X : GFactPattern Sig)
    (hF : ∀ k (hk : k < rules.length), F k = ((as rules[k]).all fun ap => cl ap ||
      (m ap).any fun σ => (ps rules[k]).any fun fp => decide (inst σ fp = X))) :
    (List.range rules.length).all F =
    targetsAdmit
      (if rules.all (fun lr => (as lr).all fun ap => cl ap || (m ap).isSome) then
        some (rules.flatMap fun lr => (as lr).filterMap fun ap =>
          if cl ap then none else (m ap).map fun σ => (ps lr).map (inst σ))
      else none) X := by
  rw [all_range_eq rules F (fun lr => (as lr).all fun ap => cl ap ||
      (m ap).any fun σ => ((ps lr).map (inst σ)).any fun Y => decide (Y = X))
    (fun k hk => by rw [hF k hk]; simp only [List.any_map, Function.comp_def])]
  simp only [all_clash_or_match, all_and']
  split <;>
  · next h =>
      simp only [targetsAdmit, List.all_flatMap]
      revert h
      generalize (rules.all fun a => (as a).all fun b => cl b || (m b).isSome) = b
      cases b <;> simp

/-- **A lineage link is a test against the facts the rules allow below `Lm`.** -/
theorem lineageCoverCheck_eq_targets (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Lm Lprev : GFactPattern Sig) :
    lineageCoverCheck registry Lm Lprev = targetsAdmit (coverTargets registry Lm) Lprev := by
  unfold lineageCoverCheck coverTargets
  refine cover_scan _ _ _ _ _ _ _ _ _ _ _ fun k hk => ?_
  rw [List.getElem?_eq_getElem hk]
  dsimp only
  congr 1
  refine List.all_congr rfl fun fp => ?_
  cases matchFactPat fp Lm [] <;> rfl

/-- **An action's consumption scan is a test against the facts the rules consume where they
emit it.** -/
theorem actionConsumesScan_eq_targets (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (A : GActionPattern Sig)
    (L : GFactPattern Sig) (off : Nat) :
    actionConsumesScan registry A L off = targetsAdmit (consumeTargets registry A off) L := by
  unfold actionConsumesScan consumeTargets
  refine consume_scan _ _ _ _ _ _ _ _ fun k hk => ?_
  rw [List.getElem?_eq_getElem hk]
  dsimp only
  refine List.all_congr rfl fun ap => ?_
  cases matchActionPat ap A [] <;> rfl

private theorem findSome?_const_none {α β : Type _} (l : List α) :
    l.findSome? (fun _ => (none : Option β)) = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The link test of the checker from `Lm` is the test against the facts the rules allow below
`Lm`. -/
theorem lineageCoverCheck_eq_targets' (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Lm : GFactPattern Sig) :
    lineageCoverCheck registry Lm = targetsAdmit (coverTargets registry Lm) :=
  funext (lineageCoverCheck_eq_targets registry Lm)

/-- A fact no link leaves has no chain of length zero either. -/
private theorem lineageBase_none (L : GFactPattern Sig) :
    lineageBase (targetsAdmit none) L = [] := by
  simp [lineageBase, targetsAdmit]

/-- **The lineage chains, the rules read once per fact, are the chains of the checker's link
test**, for every fuel and every set of premises taken. -/
theorem lineageChainsWith_cover_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (off fuel : Nat) (visited : List (Nat × Nat)) (L : GFactPattern Sig) :
    lineageChainsWith registry (lineageCover registry) off fuel visited L =
      lineageChainsWith registry (lineageCoverPlain registry) off fuel visited L := by
  induction fuel generalizing visited L with
  | zero =>
      simp only [lineageChainsWith, lineageCover, lineageCoverPlain,
        lineageCoverCheck_eq_targets']
      cases coverTargets registry L
      · simp [lineageBase_none]
      · simp
  | succ n ih =>
      simp only [lineageChainsWith, lineageCover, lineageCoverPlain,
        lineageCoverCheck_eq_targets']
      cases coverTargets registry L
      · simp only [Option.isNone_none, ↓reduceIte, lineageBase_none, List.nil_append]
        symm
        refine List.flatMap_eq_nil_iff.mpr fun ri _ => ?_
        split
        · rfl
        · refine List.flatMap_eq_nil_iff.mpr fun pi _ => ?_
          simp [targetsAdmit]
      · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ih]

/-- **`lineageChainsFrom` returns `lineageChainsFromPlain`'s chains.** -/
theorem lineageChainsFrom_eq_plain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (off : Nat) (L : GFactPattern Sig) :
    lineageChainsFrom registry off L = lineageChainsFromPlain registry off L :=
  lineageChainsWith_cover_eq registry off _ [] L

/-- **`findChainCollisionFast` returns `findChainCollision`'s chain.** -/
theorem findChainCollisionFast_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (A B : GActionPattern Sig) (off : Nat)
    (below : GFactPattern Sig → Option (Nat × List (Nat × Nat))) :
    findChainCollisionFast registry A B off below = findChainCollision registry A B off below := by
  unfold findChainCollisionFast findChainCollision
  simp only [actionConsumesScan_eq_targets]
  split
  · rfl
  · cases consumeTargets registry A off <;> cases consumeTargets registry B off <;>
      first
      | rfl
      | (simp only [targetsAdmit, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, findSome?_const_none, Option.isNone_none, Option.isNone_some,
            Bool.or_true, Bool.true_or]
         symm
         refine List.findSome?_eq_none_iff.mpr fun ri _ => ?_
         split <;> rfl)

end Tamalean.Metatheory
