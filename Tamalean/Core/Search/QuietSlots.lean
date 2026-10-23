import Tamalean.Core.Search.InstanceProgress
import Tamalean.Core.Search.OpeningMoves
import Tamalean.Core.Search.ProgressMoves

/-!
# The facts the search places at a fresh slot stay at a slot without a step

Two reductions put a fact in a state at a fresh slot, without a step there: `kuFact` (the `KU`
of a logged `KU`, right after its logging) and a source case (its ingredient facts).  A copy of a
fact along an equation (`rewriteFact`) stays at the fact's slot.  Such a fact is no premise of a
node at its slot, and the condition on the steps' instances reports it where a merge puts its
slot in the class of a node's slot, or where a reduction adds a node at its slot (`notOfStep`).

The checker accepts both for `kuFact`: an instance of the statement that no step lies between the
logging and the fresh slot (`Constraint.adjacent`), at a node's slot, split by `splitNotBefore`,
equates the fresh slot with that node's.  The search does not: it instantiates only guarded
universals, at the slots of the observations their guards match.  This module proves it for the
facts of `kuFact` and of the source cases, over the contexts the search reaches without a source
table (`SearchReachable.factsPlaced`): every fact the leaf places in a state is a premise of a
node at its slot, or is at a quiet slot (`QuietSlot`), which no constraint mentions but facts in
a state, orderings and statements that no step lies between two slots.  A formula mentions its
free slots only (`Constraint.freeSlots`): an instance whose binders are renamed apart binds slots
under names the context may use.  A quiet slot is in a class of its own, without a node
(`QuietSlot.classRep_ne`).

The one other reduction that puts a fact in a state, `kdBeforeKu`, puts the `KD` at the slot of
a logged `KU` only with the `coerce` it adds there, whose premise the `KD` is
(`kdBeforeKu_case_placed`), as Tamarin adds the `coerce` node of a `KU` with its `KD` premise.
A received message is no fact at a fresh slot: the checker adds its sending step, with its `KU`
logged, with the node that receives it (`withExploit`), as Tamarin does.

The proof is one classification of the cases of every reduction (`AddsPlaced`): each case puts
constraints in front of the context; they mention a slot of the context only where the context
gives it a step, an action or an equality already, or in a way that keeps it quiet, and the facts
they place are placed.  An instance of a universal is the one reduction whose data name slots:
the search's saturation takes it only at the slots of observations (`InstanceAt`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-! ## Quiet slots -/

/-- **The constraint keeps the slots it mentions without a step**: a fact in a state, an ordering
`#a < #b`, or a statement that no step lies between two slots (`Constraint.adjacent`).  Such a
constraint gives no slot a step, an action or an equality with another slot. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.keepsQuiet : Constraint Sig → Bool
  | .factInState _ _ => true
  | .formula (.atom true (.tLt _ _)) => true
  | .formula (.allT k (.or (.atom false (.tLt _ k₁)) (.atom false (.tLt k₂ _)))) =>
      decide (k₁ = k ∧ k₂ = k)
  | _ => false

@[simp] theorem keepsQuiet_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).keepsQuiet = true := rfl

@[simp] theorem keepsQuiet_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).keepsQuiet = true := rfl

@[simp] theorem keepsQuiet_adjacent (s t k : TimeMetaId) :
    (Constraint.adjacent s t k : Constraint Sig).keepsQuiet = true := by
  simp [Constraint.adjacent, Constraint.keepsQuiet]

/-- **The slots a constraint mentions**: the free slots of a formula, every slot of any other
constraint.  A slot a formula binds is no slot of the context. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.freeSlots :
    Constraint Sig → List TimeMetaId
  | .formula φ => φ.freeTimeMetas
  | c => c.timeMetas

theorem Constraint.mem_timeMetas_of_freeSlots {c : Constraint Sig} {s : TimeMetaId}
    (h : s ∈ c.freeSlots) : s ∈ c.timeMetas := by
  cases c with
  | formula φ => exact NNFFormula.mem_timeMetas_of_free φ h
  | _ => exact h

/-- A slot of a constraint other than a formula is one it mentions. -/
theorem Constraint.freeSlots_of_not_formula {c : Constraint Sig} (h : ∀ φ, c ≠ .formula φ) :
    c.freeSlots = c.timeMetas := by
  cases c with
  | formula φ => exact absurd rfl (h φ)
  | _ => rfl

/-- The slots of an atom are free. -/
@[simp] theorem Constraint.freeSlots_atom (b : Bool) (a : FormulaAtom Sig) :
    (Constraint.formula (.atom b a)).freeSlots = (Constraint.formula (.atom b a)).timeMetas := by
  cases b <;> rfl

/-- **The slot `#s` is quiet in `ctx`**: every constraint of `ctx` that mentions it keeps it quiet
(`Constraint.keepsQuiet`).  So `ctx` gives it no step, no action and no equality with another
slot. -/
def QuietSlot (ctx : Ctx Sig) (s : TimeMetaId) : Prop :=
  ∀ c ∈ ctx, s ∈ c.freeSlots → c.keepsQuiet = true

/-- **The context mentions the slot `#s` without keeping it quiet**: a constraint of `ctx`
mentions it, and that constraint does not keep it quiet. -/
def LoudIn (ctx : Ctx Sig) (s : TimeMetaId) : Prop :=
  ∃ c ∈ ctx, s ∈ c.freeSlots ∧ c.keepsQuiet = false

theorem LoudIn.not_quiet {ctx : Ctx Sig} {s : TimeMetaId} (h : LoudIn ctx s) :
    ¬QuietSlot ctx s := fun hq => by
  obtain ⟨c, hc, hs, hk⟩ := h
  rw [hq c hc hs] at hk
  cases hk

theorem LoudIn.mono {C D : Ctx Sig} {s : TimeMetaId} (h : LoudIn C s) (hCD : ∀ c ∈ C, c ∈ D) :
    LoudIn D s := by
  obtain ⟨c, hc, hs, hk⟩ := h
  exact ⟨c, hCD c hc, hs, hk⟩

/-- **Every fact the context places in a state is placed**: it is a premise of a node at its slot
(`PremiseOfNode`), or its slot is quiet (`QuietSlot`). -/
def FactsPlaced (ctx : Ctx Sig) : Prop :=
  ∀ F s, Constraint.factInState F s ∈ ctx → PremiseOfNode ctx F s ∨ QuietSlot ctx s

/-- A context without constraints but formulas places no fact in a state. -/
theorem factsPlaced_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    FactsPlaced ctx := fun F s hm => by
  have := List.all_eq_true.mp h _ hm
  simp [Constraint.isFormula] at this

/-! ## A quiet slot is in a class of its own -/

/-- The slots a merge enters are the table's and the two it merges. -/
theorem hasEntry_mergeClass {cls : List (Nat × Nat)} {s t x : Nat}
    (h : HasEntry (mergeClass cls s t) x) : HasEntry cls x ∨ x = s ∨ x = t := by
  unfold mergeClass at h
  dsimp only at h
  split at h
  · exact .inl h
  · obtain ⟨q, hq, hq1⟩ := h
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have h1 : q'.1 = x := by
      obtain ⟨a, r⟩ := q'
      dsimp only at hq1 ⊢
      split at hq1 <;> exact hq1
    have hmem : ∀ c1 : List (Nat × Nat), ∀ y r, q' ∈ (if c1.any (·.1 == y) then c1 else (y, r) :: c1) →
        q' ∈ c1 ∨ q'.1 = y := by
      intro c1 y r hm
      split at hm
      · exact .inl hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact .inr rfl
        · exact .inl hm
    rcases hmem _ t _ hq' with hq' | ht
    · rcases hmem _ s _ hq' with hq' | hs
      · exact .inl ⟨q', hq', h1⟩
      · exact .inr (.inl (h1 ▸ hs))
    · exact .inr (.inr (h1 ▸ ht))

/-- The fold that computes the classes of a list of constraints, from a table. -/
private def foldClasses (l : Ctx Sig) (cls : List (Nat × Nat)) : List (Nat × Nat) :=
  l.foldl (fun cls c => match c with
    | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
    | _ => cls) cls

private theorem foldClasses_cons (c : Constraint Sig) (l : Ctx Sig) (cls : List (Nat × Nat)) :
    foldClasses (c :: l) cls = foldClasses l (match c with
      | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
      | _ => cls) := rfl

/-- **Every slot with an entry in the classes of a list of constraints is a slot of one of its
equalities of slots.** -/
theorem hasEntry_slotClasses {L : Ctx Sig} {x : Nat} (h : HasEntry (slotClasses L) x) :
    ∃ a b : TimeMetaId, Constraint.formula (.atom true (.tEq a b)) ∈ L ∧
      (a.val = x ∨ b.val = x) := by
  have key : ∀ (l : Ctx Sig) (cls : List (Nat × Nat)), HasEntry (foldClasses l cls) x →
      HasEntry cls x ∨ ∃ a b : TimeMetaId, Constraint.formula (.atom true (.tEq a b)) ∈ l ∧
        (a.val = x ∨ b.val = x) := by
    intro l
    induction l with
    | nil => intro cls h; exact .inl h
    | cons c l ih =>
        intro cls h₀
        rw [foldClasses_cons] at h₀
        rcases ih _ h₀ with h₁ | ⟨a, b, hab, hx⟩
        · clear h₀
          match c, h₁ with
          | .formula (.atom true (.tEq a b)), h₁ =>
              rcases hasEntry_mergeClass h₁ with h | h | h
              · exact .inl h
              · exact .inr ⟨a, b, List.mem_cons_self, .inl h.symm⟩
              · exact .inr ⟨a, b, List.mem_cons_self, .inr h.symm⟩
          | .formula (.atom true (.tLt _ _)), h₁ => exact .inl h₁
          | .formula (.atom true (.action _ _)), h₁ => exact .inl h₁
          | .formula (.atom true (.mEq _ _)), h₁ => exact .inl h₁
          | .formula (.atom false _), h₁ => exact .inl h₁
          | .formula .tt, h₁ | .formula .ff, h₁ | .formula (.and _ _), h₁
          | .formula (.or _ _), h₁ | .formula (.allM _ _ _), h₁ | .formula (.exM _ _ _), h₁
          | .formula (.allT _ _), h₁ | .formula (.exT _ _), h₁ => exact .inl h₁
          | .frPremise _ _, h₁ | .factInState _ _, h₁ | .premiseAt _ _, h₁
          | .termCondition _, h₁ | .ruleAt _ _, h₁ | .conclusionAt _ _, h₁ | .node _ _, h₁
          | .edge _ _ _ _, h₁ | .chain _ _ _ _, h₁ | .irreducible _, h₁
          | .irreducibleAC _, h₁ => exact .inl h₁
        · exact .inr ⟨a, b, List.mem_cons_of_mem _ hab, hx⟩
  rcases key L [] h with ⟨_, h, -⟩ | h
  · cases h
  · exact h

/-- The classes of a list of constraints form a well-formed table. -/
theorem classTable_slotClasses (L : Ctx Sig) : ClassTable (slotClasses L) := by
  have key : ∀ (l : Ctx Sig) (cls : List (Nat × Nat)), ClassTable cls →
      ClassTable (foldClasses l cls) := by
    intro l
    induction l with
    | nil => intro cls h; exact h
    | cons c l ih =>
        intro cls hw
        rw [foldClasses_cons]
        refine ih _ ?_
        split
        · exact classTable_mergeClass hw _ _
        · exact hw
  exact key L [] (fun _ h => nomatch h)

/-- **A slot that no equality of slots mentions is in a class of its own.** -/
theorem eq_of_classRep_eq_of_lone {L : Ctx Sig} {x u : TimeMetaId}
    (hx : ∀ a b : TimeMetaId, Constraint.formula (.atom true (.tEq a b)) ∈ L → a ≠ x ∧ b ≠ x)
    (h : classRep (slotClasses L) u.val = classRep (slotClasses L) x.val) : u = x := by
  have hne : ¬HasEntry (slotClasses L) x.val := fun he => by
    obtain ⟨a, b, hab, ha | hb⟩ := hasEntry_slotClasses he
    · exact (hx a b hab).1 (by cases a; cases x; simp_all)
    · exact (hx a b hab).2 (by cases b; cases x; simp_all)
  rw [classRep_of_not_entry hne] at h
  by_cases hu : HasEntry (slotClasses L) u.val
  · obtain ⟨p, hp, -, hpu⟩ := classRep_mem hu
    have := (classTable_slotClasses L p hp).1
    rw [hpu, h] at this
    exact absurd this hne
  · rw [classRep_of_not_entry hu] at h
    cases u; cases x; simp_all

/-- An equality of slots of a context's expansion is the context's: the expansion adds a node's
record, which has no formula, and the orderings of edges and chains. -/
theorem tEq_mem_of_mem_readCtx {ctx : Ctx Sig} {a b : TimeMetaId}
    (h : Constraint.formula (.atom true (.tEq a b)) ∈ readCtx ctx) :
    Constraint.formula (.atom true (.tEq a b)) ∈ ctx :=
  mem_of_mem_expand_atom (fun _ _ => nofun) h

/-- **A quiet slot is in a class of its own, without a node**: no equality of slots of the
expansion mentions it, and no node is at it. -/
theorem QuietSlot.classRep_ne {ctx : Ctx Sig} {s u : TimeMetaId} {n : Checker.Node Sig}
    (hq : QuietSlot ctx s) (hn : Constraint.node u n ∈ ctx) :
    classRep (slotClasses (readCtx ctx)) u.val ≠ classRep (slotClasses (readCtx ctx)) s.val := by
  intro h
  have hu := eq_of_classRep_eq_of_lone (L := readCtx ctx) (x := s) (u := u) (fun a b hab => by
    have hm := tEq_mem_of_mem_readCtx hab
    constructor
    · rintro rfl
      have := hq _ hm (by simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.timeMetas, Constraint.freeSlots_atom])
      simp [Constraint.keepsQuiet] at this
    · rintro rfl
      have := hq _ hm (by simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.timeMetas, Constraint.freeSlots_atom])
      simp [Constraint.keepsQuiet] at this) h
  subst hu
  have := hq _ hn (by simp [Constraint.freeSlots, Constraint.timeMetas])
  simp [Constraint.keepsQuiet] at this

/-! ## Constraints in front of a context -/

/-- **`X` keeps the quiet slots of `ctx` quiet**: a slot that a constraint of `X` mentions without
keeping it quiet is one that `ctx` mentions so already (`LoudIn`), or a slot from the supply
`next` on, which `ctx` does not mention. -/
def KeepsQuiet (next : Supply) (ctx X : Ctx Sig) : Prop :=
  ∀ x ∈ X, ∀ s ∈ x.freeSlots, x.keepsQuiet = false → LoudIn ctx s ∨ next.slot ≤ s.val

/-- **The facts `X` places in a state are placed in `C`.** -/
def PlacedIn (C X : Ctx Sig) : Prop :=
  ∀ F s, Constraint.factInState F s ∈ X → PremiseOfNode C F s ∨ QuietSlot C s

/-- **Every case puts constraints in front of the context that keep its quiet slots quiet and
place their facts.** -/
def AddsPlaced (next : Supply) (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ KeepsQuiet next ctx X ∧ PlacedIn (X ++ ctx) X

theorem KeepsQuiet.nil {next : Supply} {ctx : Ctx Sig} : KeepsQuiet next ctx [] := nofun

theorem KeepsQuiet.append {next : Supply} {ctx X Y : Ctx Sig} (hX : KeepsQuiet next ctx X)
    (hY : KeepsQuiet next ctx Y) : KeepsQuiet next ctx (X ++ Y) := fun x hx =>
  (List.mem_append.mp hx).elim (hX x) (hY x)

theorem KeepsQuiet.cons {next : Supply} {ctx X : Ctx Sig} {c : Constraint Sig}
    (hc : KeepsQuiet next ctx [c]) (hX : KeepsQuiet next ctx X) :
    KeepsQuiet next ctx (c :: X) :=
  KeepsQuiet.append (X := [c]) hc hX

/-- A constraint that keeps its slots quiet keeps every slot of the context quiet. -/
theorem KeepsQuiet.of_keepsQuiet {next : Supply} {ctx : Ctx Sig} {c : Constraint Sig}
    (h : c.keepsQuiet = true) : KeepsQuiet next ctx [c] := fun x hx _ _ hk => by
  rw [List.mem_singleton.mp hx, h] at hk
  cases hk

/-- A constraint that mentions only slots from the supply on keeps the context's quiet. -/
theorem KeepsQuiet.of_fresh {next : Supply} {ctx X : Ctx Sig}
    (h : ∀ x ∈ X, ∀ s ∈ x.timeMetas, next.slot ≤ s.val) : KeepsQuiet next ctx X :=
  fun x hx s hs _ => .inr (h x hx s (Constraint.mem_timeMetas_of_freeSlots hs))

/-- A constraint that mentions only slots the context mentions without keeping them quiet keeps
the context's quiet. -/
theorem KeepsQuiet.of_loud {next : Supply} {ctx X : Ctx Sig}
    (h : ∀ x ∈ X, ∀ s ∈ x.timeMetas, x.keepsQuiet = false → LoudIn ctx s ∨ next.slot ≤ s.val) :
    KeepsQuiet next ctx X := fun x hx s hs => h x hx s (Constraint.mem_timeMetas_of_freeSlots hs)

/-- A constraint that mentions no slot keeps the context's quiet. -/
theorem KeepsQuiet.of_noSlot {next : Supply} {ctx X : Ctx Sig}
    (h : ∀ x ∈ X, x.timeMetas = []) : KeepsQuiet next ctx X := fun x hx s hs _ => by
  have hs := Constraint.mem_timeMetas_of_freeSlots hs
  rw [h x hx] at hs
  cases hs

/-- No fact in a state: nothing to place. -/
theorem PlacedIn.of_noFact {C X : Ctx Sig} (h : ∀ F s, Constraint.factInState F s ∉ X) :
    PlacedIn C X := fun F s hm => absurd hm (h F s)

theorem PlacedIn.append {C X Y : Ctx Sig} (hX : PlacedIn C X) (hY : PlacedIn C Y) :
    PlacedIn C (X ++ Y) := fun F s hm => (List.mem_append.mp hm).elim (hX F s) (hY F s)

theorem AddsPlaced.nil {next : Supply} {ctx : Ctx Sig} : AddsPlaced next ctx [] := nofun

theorem AddsPlaced.append {next : Supply} {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsPlaced next ctx A) (hB : AddsPlaced next ctx B) : AddsPlaced next ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

theorem AddsPlaced.case {next : Supply} {ctx X : Ctx Sig} (hk : KeepsQuiet next ctx X)
    (hp : PlacedIn (X ++ ctx) X) : AddsPlaced next ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, hk, hp⟩

/-- **A case that puts such constraints in front of a context whose facts are placed has its
facts placed**, where the supply bounds the context: a fact of the context keeps its node and its
observation, and its quiet slot stays quiet, since `X` mentions it only where the context does
not keep it quiet already or keeps it quiet itself; a fact of `X` is placed by assumption. -/
theorem FactsPlaced.append {next : Supply} {ctx X : Ctx Sig} (hb : next.Bounds ctx)
    (hctx : FactsPlaced ctx) (hk : KeepsQuiet next ctx X) (hp : PlacedIn (X ++ ctx) X) :
    FactsPlaced (X ++ ctx) := by
  have hsub : ∀ c ∈ ctx, c ∈ X ++ ctx := fun _ h => List.mem_append_right _ h
  intro F s hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hp F s hm
  rcases hctx F s hm with ht | hq
  · exact .inl (ht.mono hsub)
  · refine .inr fun c hc hs => ?_
    rcases List.mem_append.mp hc with hc | hc
    · cases hkc : c.keepsQuiet
      · rcases hk c hc s hs hkc with hl | hle
        · exact absurd hq hl.not_quiet
        · have hlt := slot_lt_ctxSlotCeil hm (s := s) (by simp [Constraint.timeMetas])
          have := hb.2
          omega
      · rfl
    · exact hq c hc hs

/-! ## The slots the reductions mention -/

theorem timeMetas_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).timeMetas = [s] := by
  simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

theorem timeMetas_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).timeMetas = [s, t] := by
  simp [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

theorem timeMetas_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).timeMetas = [] := by
  simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

theorem mem_timeMetas_eqIdx {s t u : TimeMetaId} (h : u ∈ (Constraint.eqIdx s t : Constraint Sig).timeMetas) :
    u = s ∨ u = t := by
  unfold Constraint.eqIdx at h
  split at h <;>
    simp only [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
      TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    first | exact h | exact h.symm

/-- The constraint is a fact in a state. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.isFact : Constraint Sig → Bool
  | .factInState _ _ => true
  | _ => false

/-- **No constraint of `X` is a fact in a state.** -/
def NoFact (X : Ctx Sig) : Prop := ∀ c ∈ X, c.isFact = false

theorem NoFact.placedIn {C X : Ctx Sig} (h : NoFact X) : PlacedIn C X :=
  PlacedIn.of_noFact fun F s hm => by
    have := h _ hm
    simp [Constraint.isFact] at this

theorem NoFact.append {X Y : Ctx Sig} (hX : NoFact X) (hY : NoFact Y) : NoFact (X ++ Y) :=
  fun c hc => (List.mem_append.mp hc).elim (hX c) (hY c)

/-- **Every slot a constraint of `X` mentions is one that `ok` accepts.** -/
def SlotsOK (ok : TimeMetaId → Prop) (X : Ctx Sig) : Prop := ∀ x ∈ X, ∀ s ∈ x.timeMetas, ok s

theorem SlotsOK.append {ok : TimeMetaId → Prop} {X Y : Ctx Sig} (hX : SlotsOK ok X)
    (hY : SlotsOK ok Y) : SlotsOK ok (X ++ Y) := fun x hx =>
  (List.mem_append.mp hx).elim (hX x) (hY x)

/-- **A slot a case may mention without keeping it quiet**: one the context mentions so already
(`LoudIn`), or one from the supply on. -/
def OkSlot (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) : Prop :=
  LoudIn ctx s ∨ next.slot ≤ s.val

theorem okSlot_of_le {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId} (h : next.slot ≤ s.val) :
    OkSlot next ctx s := .inr h

theorem SlotsOK.keepsQuiet {next : Supply} {ctx X : Ctx Sig} (h : SlotsOK (OkSlot next ctx) X) :
    KeepsQuiet next ctx X := fun x hx s hs _ => h x hx s (Constraint.mem_timeMetas_of_freeSlots hs)

/-- **Every slot a constraint of `X` mentions is from `n` on.** -/
abbrev SlotsFrom (n : Nat) (X : Ctx Sig) : Prop := SlotsOK (fun s => n ≤ s.val) X

/-- A constraint of the context's expansion that mentions a slot without keeping it quiet is
the context's, or the record of a node at that slot: the context mentions the slot without
keeping it quiet.  (The ordering of an edge or a chain keeps its slots quiet.) -/
theorem loudIn_of_mem_expand {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx.expand)
    {s : TimeMetaId} (hs : s ∈ c.freeSlots) (hk : c.keepsQuiet = false) : LoudIn ctx s := by
  rcases Ctx.mem_expand hc with hc | ⟨u, n, hn, hr⟩ | ⟨u, k, t, l, -, rfl⟩
  · exact ⟨c, hc, hs, hk⟩
  · obtain rfl := Node.record_timeMetas hr (Constraint.mem_timeMetas_of_freeSlots hs)
    exact ⟨_, hn, by simp [Constraint.freeSlots, Constraint.timeMetas], rfl⟩
  · simp at hk

theorem loudIn_node {ctx : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node s n ∈ ctx) : LoudIn ctx s :=
  ⟨_, h, by simp [Constraint.freeSlots, Constraint.timeMetas], rfl⟩

theorem loudIn_observed {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (h : Constraint.observed A s ∈ ctx.expand) : LoudIn ctx s :=
  loudIn_of_mem_expand h (by simp [Constraint.observed, Constraint.freeSlots,
    NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]) rfl

/-- A node the context records at a slot (`nodesAt`). -/
theorem node_mem_of_nodesAt {ctx : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : (nodesAt ctx s).head? = some n) : Constraint.node s n ∈ ctx := by
  have hm := List.mem_of_head? h
  simp only [nodesAt, List.mem_filterMap] at hm
  obtain ⟨c, hc, hcn⟩ := hm
  cases c with
  | node s' n' =>
      dsimp only at hcn
      split at hcn
      · rename_i hs; cases hcn; subst hs; exact hc
      · cases hcn
  | _ => simp at hcn

theorem slotsOK_matchedRuleBody {ok : TimeMetaId → Prop} (lr : GLawfulProtocolRule Sig)
    (σ : Bindings Sig) (off : Nat) {p : TimeMetaId} (hp : ok p) :
    SlotsOK ok (matchedRuleBody lr σ off p) := by
  intro x hx s hs
  simp only [matchedRuleBody, List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | ⟨c, -, rfl⟩ | ⟨a, -, rfl⟩
  · simp only [Constraint.timeMetas, List.mem_singleton] at hs; exact hs ▸ hp
  · simp [Constraint.timeMetas] at hs
  · rw [timeMetas_observed, List.mem_singleton] at hs; exact hs ▸ hp

theorem noFact_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig) (off : Nat)
    (p : TimeMetaId) : NoFact (matchedRuleBody lr σ off p) := by
  intro x hx
  simp only [matchedRuleBody, List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | ⟨c, -, rfl⟩ | ⟨a, -, rfl⟩ <;> rfl

theorem slotsOK_unifiedEquations (ok : TimeMetaId → Prop) (u : Unified Sig) (off : Nat) :
    SlotsOK ok (u.equations off) := fun _ hx s hs => by
  rw [Unified.equations_timeMetas hx] at hs
  cases hs

theorem noFact_unifiedEquations (u : Unified Sig) (off : Nat) : NoFact (u.equations off) :=
  fun c hc => by
    simp only [Unified.equations, List.mem_filterMap, List.mem_reverse] at hc
    obtain ⟨e, -, hce⟩ := hc
    split at hce
    · cases hce
    · cases hce; rfl

theorem slotsOK_unifiedRuleBody {ok : TimeMetaId → Prop} (lr : GLawfulProtocolRule Sig)
    (u : Unified Sig) (off : Nat) {p : TimeMetaId} (hp : ok p) :
    SlotsOK ok (unifiedRuleBody lr u off p) :=
  (slotsOK_matchedRuleBody lr u.1 off hp).append (slotsOK_unifiedEquations ok u off)

theorem noFact_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : NoFact (unifiedRuleBody lr u off p) :=
  (noFact_matchedRuleBody lr u.1 off p).append (noFact_unifiedEquations u off)

theorem slotsOK_nodeBody {ok : TimeMetaId → Prop} (nd : Checker.Node Sig) {p : TimeMetaId}
    (hp : ok p) : SlotsOK ok (nodeBody nd p) := by
  intro x hx s hs
  simp only [nodeBody, List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | ⟨c, -, rfl⟩ | ⟨a, -, rfl⟩
  · simp only [Constraint.timeMetas, List.mem_singleton] at hs; exact hs ▸ hp
  · simp [Constraint.timeMetas] at hs
  · rw [timeMetas_observed, List.mem_singleton] at hs; exact hs ▸ hp

theorem noFact_nodeBody (nd : Checker.Node Sig) (p : TimeMetaId) : NoFact (nodeBody nd p) := by
  intro x hx
  simp only [nodeBody, List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | ⟨c, -, rfl⟩ | ⟨a, -, rfl⟩ <;> rfl

/-- The slots the exploitation of a premise mentions: its two fresh slots and the node's. -/
theorem slots_exploitAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {s : TimeMetaId} {base : Nat} {P : GFactPattern Sig} {l : Nat} {x : Constraint Sig}
    (hx : x ∈ exploitAt registry s base P l) {u : TimeMetaId} (hu : u ∈ x.timeMetas) :
    u = ⟨base + 2 * l⟩ ∨ u = ⟨base + 2 * l + 1⟩ ∨ u = s := by
  cases P <;> simp only [exploitAt] at hx
  all_goals first
    | (cases hx)
    | (split at hx
       · first
          | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
             rcases hx with rfl | rfl
             · rw [timeMetas_observed, List.mem_singleton] at hu; exact .inl hu
             · rw [timeMetas_ltIdx] at hu
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
               rcases hu with rfl | rfl
               · exact .inl rfl
               · exact .inr (.inr rfl))
          | (rcases List.mem_append.mp hx with hx | hx
             · exact .inl (slotsOK_nodeBody (ok := fun v => v = ⟨base + 2 * l⟩) _ rfl x hx u hu)
             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               rcases hx with rfl | rfl | rfl
               · simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil,
                   or_false] at hu
                 rcases hu with rfl | rfl
                 · exact .inl rfl
                 · exact .inr (.inr rfl)
               · rw [timeMetas_observed, List.mem_singleton] at hu; exact .inr (.inl hu)
               · rw [timeMetas_ltIdx] at hu
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                 rcases hu with rfl | rfl
                 · exact .inr (.inl rfl)
                 · exact .inl rfl)
          | (rcases List.mem_append.mp hx with hx | hx
             · exact .inl (slotsOK_nodeBody (ok := fun v => v = ⟨base + 2 * l⟩) _ rfl x hx u hu)
             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               subst hx
               simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at hu
               rcases hu with rfl | rfl
               · exact .inl rfl
               · exact .inr (.inr rfl))
       · cases hx)

theorem slotsOK_exploitPremises {ok : TimeMetaId → Prop} (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (nd : Checker.Node Sig) {s : TimeMetaId} {base : Nat}
    (hs : ok s) (hb : ∀ i, ok ⟨base + i⟩) : SlotsOK ok (exploitPremises registry nd s base) := by
  intro x hx u hu
  simp only [exploitPremises, List.mem_flatMap] at hx
  obtain ⟨⟨P, l⟩, -, hx⟩ := hx
  rcases slots_exploitAt registry hx hu with rfl | rfl | rfl
  · exact hb _
  · have := hb (2 * l + 1)
    rwa [← Nat.add_assoc] at this
  · exact hs

theorem noFact_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (nd : Checker.Node Sig) (s : TimeMetaId) (base : Nat) :
    NoFact (exploitPremises registry nd s base) := by
  intro x hx
  simp only [exploitPremises, List.mem_flatMap] at hx
  obtain ⟨⟨P, l⟩, -, hx⟩ := hx
  cases P <;> simp only [exploitAt] at hx
  all_goals first
    | (cases hx)
    | (split at hx
       · first
          | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
             rcases hx with rfl | rfl <;> rfl)
          | (rcases List.mem_append.mp hx with hx | hx
             · exact noFact_nodeBody _ _ x hx
             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               rcases hx with rfl | rfl | rfl <;> rfl)
       · cases hx)

theorem slotsOK_withExploit {ok : TimeMetaId → Prop} (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] {body : Ctx Sig} (h : SlotsOK ok body) {base : Nat}
    (hb : ∀ i, ok ⟨base + i⟩) : SlotsOK ok (withExploit registry body base) := by
  unfold withExploit
  split
  · rename_i s nd rest
    exact h.append (slotsOK_exploitPremises registry nd
      (h _ List.mem_cons_self s (by simp [Constraint.timeMetas])) hb)
  · exact h

theorem noFact_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NoFact body) (base : Nat) :
    NoFact (withExploit registry body base) := by
  unfold withExploit
  split
  · exact h.append (noFact_exploitPremises _ _ _ _)
  · exact h

theorem slotsOK_stepRecord {ok : TimeMetaId → Prop} (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) {d : TimeMetaId} (hd : ok d) :
    SlotsOK ok (stepRecord lr σ d) := by
  intro x hx s hs
  simp only [stepRecord, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨F, -, rfl⟩ <;>
    (simp only [Constraint.timeMetas, List.mem_singleton] at hs; exact hs ▸ hd)

theorem noFact_stepRecord (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern)
    (d : TimeMetaId) : NoFact (stepRecord lr σ d) := by
  intro x hx
  simp only [stepRecord, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨F, -, rfl⟩ <;> rfl

/-! ## The source cases -/

theorem mem_materializeFrom {q : TimeMetaId} :
    ∀ {k : Nat} {Fs : List (GFactPattern Sig)} {c : Constraint Sig},
      c ∈ FactSourceCase.materializeFrom q k Fs →
        c.keepsQuiet = true ∧ ∀ F s, c = .factInState F s → k ≤ s.val ∧ s.val < k + Fs.length
  | _, [], _, h => by cases h
  | k, G :: Fs, c, h => by
      simp only [FactSourceCase.materializeFrom, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · refine ⟨rfl, fun F s hc => ?_⟩
        cases hc
        simp
      · exact ⟨rfl, fun F s hc => by cases hc⟩
      · obtain ⟨hk, hs⟩ := mem_materializeFrom h
        refine ⟨hk, fun F s hc => ?_⟩
        obtain ⟨h1, h2⟩ := hs F s hc
        simp only [List.length_cons]
        omega

theorem mem_materializeConcluded {q : TimeMetaId} :
    ∀ {m : Nat} {Fs : List (GFactPattern Sig)} {c : Constraint Sig},
      c ∈ FactSourceCase.materializeConcluded q m Fs →
        c.isFact = false ∧ (c.keepsQuiet = true ∨ ∀ s ∈ c.timeMetas, m ≤ s.val)
  | _, [], _, h => by cases h
  | m, G :: Fs, c, h => by
      simp only [FactSourceCase.materializeConcluded, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · refine ⟨rfl, .inr fun s hs => ?_⟩
        simp only [Constraint.timeMetas, List.mem_singleton] at hs
        subst hs
        exact Nat.le_refl _
      · exact ⟨rfl, .inl rfl⟩
      · obtain ⟨hf, hk⟩ := mem_materializeConcluded h
        refine ⟨hf, hk.imp_right fun h s hs => ?_⟩
        have := h s hs
        omega

theorem mem_materializeBuilt {q : TimeMetaId} {m : Nat} {b : Option (Checker.Node Sig)}
    {c : Constraint Sig} (h : c ∈ FactSourceCase.materializeBuilt q m b) :
    c.isFact = false ∧ (c.keepsQuiet = true ∨ ∀ s ∈ c.timeMetas, m ≤ s.val) := by
  cases b with
  | none => cases h
  | some nd =>
      simp only [FactSourceCase.materializeBuilt, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact ⟨noFact_nodeBody nd _ c h, .inr fun s hs =>
          slotsOK_nodeBody (ok := fun v => m ≤ v.val) nd (Nat.le_refl _) c h s hs⟩
      · exact ⟨rfl, .inl rfl⟩

/-- A constraint of a body with its node's premises exploited is one of the body, or one of the
exploitation of the premises of the node it starts with. -/
theorem mem_withExploit' (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} {base : Nat} {x : Constraint Sig} (h : x ∈ withExploit registry body base) :
    x ∈ body ∨
      ∃ s nd rest, body = .node s nd :: rest ∧ x ∈ exploitPremises registry nd s base := by
  unfold withExploit at h
  split at h
  · rename_i s nd rest
    rcases List.mem_append.mp h with h | h
    · exact .inl h
    · exact .inr ⟨s, nd, rest, rfl, h⟩
  · exact .inl h

/-- **What a constraint of a source case is, as the checker adds it** (`FactSourceCase.checked`):
one without a slot (an equation), an ingredient fact or its ordering, or a constraint that is no
fact and keeps its slots quiet or mentions slots after the ingredients' only: a recorded
conclusion, the building step, and the exploitation of its premises, at slots after the case's
own. -/
theorem mem_checked_cases (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (sc : FactSourceCase Sig) (q : TimeMetaId) (k : Nat) {c : Constraint Sig}
    (hc : c ∈ sc.checked registry q k) :
    c.timeMetas = [] ∨ c ∈ FactSourceCase.materializeFrom q k sc.ingredientFacts ∨
      (c.isFact = false ∧ (c.keepsQuiet = true ∨ ∀ s ∈ c.timeMetas,
        k + sc.ingredientFacts.length ≤ s.val)) := by
  simp only [FactSourceCase.checked, List.mem_append, List.mem_map] at hc
  rcases hc with ((⟨e, -, rfl⟩ | hc) | hc) | hc
  · exact .inl (timeMetas_eqTerm _ _)
  · exact .inr (.inl (FactSourceCase.mem_materializeFrom_of_mem_materializeKept hc))
  · exact .inr (.inr (mem_materializeConcluded hc))
  · rcases mem_withExploit' registry hc with hc | ⟨u, nd, rest, hbody, hc⟩
    · obtain ⟨hf, hk⟩ := mem_materializeBuilt hc
      refine .inr (.inr ⟨hf, hk.imp_right fun h s hs => ?_⟩)
      have := h s hs
      omega
    · -- the exploitation: no fact, at the building step's slot or from the case's ceiling on
      refine .inr (.inr ⟨noFact_exploitPremises registry nd u _ c hc, .inr fun s hs => ?_⟩)
      have hnode : Constraint.node u nd ∈ sc.added q k := by
        simp only [FactSourceCase.added, List.mem_append]
        exact .inr (hbody ▸ List.mem_cons_self)
      have hu : k + sc.ingredientFacts.length ≤ u.val := by
        cases hb : sc.built with
        | none => simp [hb, FactSourceCase.materializeBuilt] at hbody
        | some n =>
            simp only [hb, FactSourceCase.materializeBuilt, nodeBody, List.cons_append,
              List.cons.injEq] at hbody
            obtain ⟨⟨rfl, -⟩, -⟩ := hbody
            dsimp only
            omega
      have hceil : u.val < ctxSlotCeil (sc.added q k) :=
        slot_lt_ctxSlotCeil hnode (by simp [Constraint.timeMetas])
      exact slotsOK_exploitPremises (ok := fun v => k + sc.ingredientFacts.length ≤ v.val)
        registry nd hu (fun i => by dsimp only; omega) c hc s hs

/-- **A source case keeps the context's quiet slots quiet and places its facts at quiet slots**,
as the checker adds it (`FactSourceCase.checked`): its ingredient facts at the slots from `k` on,
each mentioned only by the facts and orderings of the case, its recorded conclusions, the step
that builds its fact and the exploitation of that step's premises at later slots, its equations
at none; where the context's slots are below `k`. -/
theorem checked_placed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {ctx : Ctx Sig} {next : Supply} (hb : next.Bounds ctx)
    (sc : FactSourceCase Sig) (q : TimeMetaId) :
    KeepsQuiet next ctx (sc.checked registry q next.slot) ∧
      PlacedIn (sc.checked registry q next.slot ++ ctx) (sc.checked registry q next.slot) := by
  have hcases := fun c (hc : c ∈ sc.checked registry q next.slot) =>
    mem_checked_cases registry sc q next.slot hc
  refine ⟨fun x hx s hs hk => ?_, fun F s hm => .inr ?_⟩
  · replace hs := Constraint.mem_timeMetas_of_freeSlots hs
    rcases hcases x hx with h | h | ⟨-, h | h⟩
    · rw [h] at hs; cases hs
    · rw [(mem_materializeFrom h).1] at hk; cases hk
    · rw [h] at hk; cases hk
    · exact .inr (Nat.le_trans (Nat.le_add_right _ _) (h s hs))
  · -- the fact is an ingredient, at a slot from `next.slot` on, below the later slots
    have hmF : Constraint.factInState F s ∈
        FactSourceCase.materializeFrom q next.slot sc.ingredientFacts := by
      rcases hcases _ hm with h | h | ⟨h, -⟩
      · simp [Constraint.timeMetas] at h
      · exact h
      · cases h
    obtain ⟨hlo, hhi⟩ := (mem_materializeFrom hmF).2 F s rfl
    intro c hc hsc
    replace hsc := Constraint.mem_timeMetas_of_freeSlots hsc
    rcases List.mem_append.mp hc with hc | hc
    · rcases hcases c hc with h | h | ⟨-, h | h⟩
      · rw [h] at hsc; cases hsc
      · exact (mem_materializeFrom h).1
      · exact h
      · have := h s hsc
        omega
    · have := slot_lt_ctxSlotCeil hc hsc
      have := hb.2
      omega

/-! ## Each reduction the search takes keeps the facts placed -/

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem producerBranches_placed [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsPlaced next ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    refine ⟨_, rfl, KeepsQuiet.cons (KeepsQuiet.of_keepsQuiet rfl) ?_, ?_⟩
    · exact (slotsOK_withExploit registry
        (slotsOK_unifiedRuleBody lr u _ (okSlot_of_le (Nat.le_refl _)))
        (fun i => okSlot_of_le (by dsimp only; omega))).keepsQuiet
    · exact NoFact.placedIn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact noFact_withExploit registry (noFact_unifiedRuleBody _ _ _ _) _ x hx)

theorem producerCases_placed [RegistryEvidence registry] (hb : next.Bounds ctx)
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsPlaced next ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      obtain ⟨hk, hp⟩ := checked_placed registry hb sc slot
      exact ⟨_, rfl, hk, hp⟩
    · exact producerBranches_placed registry refs F slot
  · exact producerBranches_placed registry refs F slot

theorem producer_placed [RegistryEvidence registry] (hb : next.Bounds ctx)
    (refs : List (SourceRefinement registry)) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_placed registry hb refs F _
  · cases h

theorem producerAt_placed [RegistryEvidence registry] (hb : next.Bounds ctx)
    (refs : List (SourceRefinement registry)) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_placed registry hb refs F _
  · cases h

/-! ### Constraints that mention no slot, and equalities of loud slots -/

theorem noFact_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).isFact = false := by
  unfold Constraint.eqIdx
  split <;> rfl

/-- A case of equations of terms keeps every slot quiet and places no fact. -/
theorem eqTerms_placed (L : List (Sig.GTermPattern × Sig.GTermPattern)) :
    AddsPlaced next ctx [next.case (L.map fun e => Constraint.eqTerm e.1 e.2) ctx] :=
  AddsPlaced.case
    (KeepsQuiet.of_noSlot fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      exact timeMetas_eqTerm _ _)
    (NoFact.placedIn fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      rfl)

/-- A case of one equality of two slots the context does not keep quiet keeps the quiet slots
quiet and places no fact. -/
theorem eqIdx_placed {i j : TimeMetaId} (hi : LoudIn ctx i) (hj : LoudIn ctx j) :
    AddsPlaced next ctx [next.case [Constraint.eqIdx i j] ctx] :=
  AddsPlaced.case
    (KeepsQuiet.of_loud fun x hx s hs _ => by
      rw [List.mem_singleton.mp hx] at hs
      rcases mem_timeMetas_eqIdx hs with rfl | rfl
      · exact .inl hi
      · exact .inl hj)
    (NoFact.placedIn fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact noFact_eqIdx _ _)

/-- A logged `KU` in the expansion, after the definitions, is at a slot the context does not keep
quiet, and observes an action there. -/
theorem loudIn_of_logsKUAfter {res : Sig.GTermPattern → Sig.GTermPattern} {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : logsKUAfter res ctx.expand t j = true) :
    LoudIn ctx j ∧ ∃ A, Constraint.observed A j ∈ ctx := by
  obtain ⟨c, hc, hcj⟩ := List.any_eq_true.mp h
  split at hcj
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcj
    obtain ⟨rfl, -⟩ := hcj
    exact ⟨loudIn_observed hc, _, observed_of_mem_expand hc⟩
  · cases hcj

theorem loudIn_of_concludesKDAfter {res : Sig.GTermPattern → Sig.GTermPattern}
    {t : Sig.GTermPattern} {i : TimeMetaId} (h : concludesKDAfter res ctx.expand t i = true) :
    LoudIn ctx i := by
  obtain ⟨c, hc, hci⟩ := List.any_eq_true.mp h
  split at hci
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hci
    obtain ⟨rfl, -⟩ := hci
    exact loudIn_of_mem_expand hc (by simp [Constraint.freeSlots, Constraint.timeMetas]) rfl
  · cases hci

/-! ### The cases of each reduction -/

theorem solvePremiseBranches_placed [RegistryEvidence registry] (P : GFactPattern Sig)
    {t : TimeMetaId} (l : Nat) (ht : LoudIn ctx t) :
    AddsPlaced next ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    refine ⟨_, rfl, SlotsOK.keepsQuiet ?_, NoFact.placedIn ?_⟩
    · refine SlotsOK.append (X := [_]) (fun x hx s hs => ?_)
        (slotsOK_withExploit registry
          (slotsOK_unifiedRuleBody lr u _ (okSlot_of_le (Nat.le_refl _)))
          (fun i => okSlot_of_le (by dsimp only; omega)))
      rw [List.mem_singleton.mp hx] at hs
      simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact okSlot_of_le (Nat.le_refl _)
      · exact .inl ht
    · exact NoFact.append (X := [_]) (fun x hx => by rw [List.mem_singleton.mp hx]; rfl)
        (noFact_withExploit registry (noFact_unifiedRuleBody _ _ _ _) _)

theorem solvePremise_placed [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    have ht := loudIn_node (node_mem_of_nodesAt hn)
    split at h
    · split at h
      · cases h
        refine AddsPlaced.case (SlotsOK.keepsQuiet ?_) (NoFact.placedIn ?_)
        · refine (slotsOK_stepRecord _ _ (okSlot_of_le (Nat.le_refl _))).append
            (fun x hx s hs => ?_)
          rw [List.mem_singleton.mp hx] at hs
          simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact okSlot_of_le (Nat.le_refl _)
          · exact .inl ht
        · exact (noFact_stepRecord _ _ _).append
            (fun x hx => by rw [List.mem_singleton.mp hx]; rfl)
      · cases h
        exact solvePremiseBranches_placed registry _ l ht
    · cases h
  · cases h

theorem nodeActionBranches_placed (n : Checker.Node Sig) (A : GActionPattern Sig) :
    AddsPlaced next ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact eqTerms_placed (next := next) (ctx := ctx) _ _ List.mem_cons_self

theorem actionOriginBranches_placed [RegistryEvidence registry] (A : GActionPattern Sig)
    {slot : TimeMetaId} (hs : LoudIn ctx slot) :
    AddsPlaced next ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, SlotsOK.keepsQuiet (slotsOK_withExploit registry
        (slotsOK_unifiedRuleBody lr u _ (.inl hs)) (fun i => okSlot_of_le (by dsimp only; omega))),
      NoFact.placedIn (noFact_withExploit registry (noFact_unifiedRuleBody _ _ _ _) _)⟩

theorem solveAction_placed [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hobs
    have hs := loudIn_observed (List.contains_iff_mem.mp hobs)
    split at h
    · cases h; exact nodeActionBranches_placed registry _ _
    · cases h; exact actionOriginBranches_placed registry _ hs
  · cases h

theorem chainStep_placed [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkChainStepAtReduction at h
  split at h
  · rename_i hch
    have hch := List.contains_iff_mem.mp hch
    have hs : LoudIn ctx s := ⟨_, hch, by simp [Constraint.freeSlots, Constraint.timeMetas], rfl⟩
    have ht : LoudIn ctx t := ⟨_, hch, by simp [Constraint.freeSlots, Constraint.timeMetas], rfl⟩
    split at h
    · cases h
      unfold chainStepAtBranches
      refine AddsPlaced.append ?_ ?_
      · split
        · refine AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu _ => ?_)
            (NoFact.placedIn fun x hx => ?_)
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact .inl hs
              · exact .inl ht
            · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
              rw [timeMetas_eqTerm] at hu; cases hu
          · rcases List.mem_cons.mp hx with rfl | hx
            · rfl
            · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx; rfl
        · exact AddsPlaced.nil
      · intro c hc
        obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
        split at hlr
        · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
          dsimp only at hP
          split at hP
          · split at hP
            · cases hP
            · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
              refine ⟨_, rfl, SlotsOK.keepsQuiet ?_, NoFact.placedIn ?_⟩
              · intro x hx u hu
                rcases List.mem_cons.mp hx with rfl | hx
                · simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil,
                    or_false] at hu
                  rcases hu with rfl | rfl
                  · exact .inl hs
                  · exact okSlot_of_le (Nat.le_refl _)
                rcases List.mem_append.mp hx with hx | hx
                · rcases List.mem_append.mp hx with hx | hx
                  · exact slotsOK_withExploit registry
                      (slotsOK_stepRecord _ _ (okSlot_of_le (Nat.le_refl _)))
                      (fun i => okSlot_of_le (by dsimp only; omega)) x hx u hu
                  · rw [Unified.equations_timeMetas hx] at hu; cases hu
                · rw [List.mem_singleton.mp hx] at hu
                  simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil,
                    or_false] at hu
                  rcases hu with rfl | rfl
                  · exact okSlot_of_le (Nat.le_refl _)
                  · exact .inl ht
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · rfl
                rcases List.mem_append.mp hx with hx | hx
                · rcases List.mem_append.mp hx with hx | hx
                  · exact noFact_withExploit registry (noFact_stepRecord _ _ _) _ x hx
                  · exact noFact_unifiedEquations _ _ x hx
                · rw [List.mem_singleton.mp hx]; rfl
          · cases hP
        · cases hlr
    · cases h
  · cases h

theorem kuLog_placed [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsPlaced next ctx cases := by
  unfold checkKuLogReduction at h
  split at h
  · cases h
    refine AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu hk => ?_)
      (NoFact.placedIn fun x hx => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [timeMetas_observed, List.mem_singleton] at hu
        subst hu
        exact .inr (Nat.le_refl _)
      · cases hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
  · cases h

theorem kuFact_placed [RegistryEvidence registry] (hb : next.Bounds ctx) {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · cases h
    have hall : ∀ x ∈ ([Constraint.factInState (.KU t) ⟨next.slot⟩,
        Constraint.ltIdx j ⟨next.slot⟩, Constraint.adjacent j ⟨next.slot⟩ ⟨next.slot + 1⟩] :
          Ctx Sig), x.keepsQuiet = true := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · rfl
      · exact keepsQuiet_adjacent _ _ _
    refine AddsPlaced.case
      (KeepsQuiet.of_loud fun x hx u hu hk => by rw [hall x hx] at hk; cases hk) ?_
    intro F s hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
      refine .inr fun c hc hs => ?_
      rcases List.mem_append.mp hc with hc | hc
      · exact hall c hc
      · exact absurd (Nat.lt_of_lt_of_le
          (slot_lt_ctxSlotCeil hc (Constraint.mem_timeMetas_of_freeSlots hs)) hb.2)
          (Nat.lt_irrefl _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm <;> cases hm
  · cases h

theorem kuImplicitAdded_slots (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern) (x : Constraint Sig), x ∈ kuImplicitAdded c j k as →
      x.isFact = false ∧ (x.keepsQuiet = true ∨ ∀ s ∈ x.timeMetas, c ≤ s.val)
  | _, [], _, h => by cases h
  | k, _ :: as, x, h => by
      simp only [kuImplicitAdded, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · refine ⟨rfl, .inr fun s hs => ?_⟩
        rw [timeMetas_observed, List.mem_singleton] at hs
        subst hs
        exact Nat.le_add_right _ _
      · exact ⟨rfl, .inl rfl⟩
      · exact kuImplicitAdded_slots c j (k + 1) as x h

theorem kuImplicitAdded_placed {j : TimeMetaId} (as : List Sig.GTermPattern) :
    AddsPlaced next ctx [next.case (kuImplicitAdded next.slot j 0 as) ctx] :=
  AddsPlaced.case
    (KeepsQuiet.of_loud fun x hx u hu hk => by
      rcases (kuImplicitAdded_slots _ _ _ _ x hx).2 with h | h
      · rw [h] at hk; cases hk
      · exact .inr (h u hu))
    (NoFact.placedIn fun x hx => (kuImplicitAdded_slots _ _ _ _ x hx).1)

theorem kuImplicit_placed {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact kuImplicitAdded_placed _

theorem kuUnion_placed {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact kuImplicitAdded_placed _

theorem kuUnique_placed {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨-, hc⟩ := hc
    rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact eqIdx_placed (loudIn_observed (List.contains_iff_mem.mp hi))
        (loudIn_observed (List.contains_iff_mem.mp hj))
    · exact eqIdx_placed (loudIn_of_logsKUAfter hi).1 (loudIn_of_logsKUAfter hj).1
  · cases h

theorem kdUnique_placed {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨-, hc⟩ := hc
    rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact eqIdx_placed
        (loudIn_of_mem_expand (List.contains_iff_mem.mp hi)
          (by simp [Constraint.freeSlots, Constraint.timeMetas]) rfl)
        (loudIn_of_mem_expand (List.contains_iff_mem.mp hj)
          (by simp [Constraint.freeSlots, Constraint.timeMetas]) rfl)
    · exact eqIdx_placed (loudIn_of_concludesKDAfter hi) (loudIn_of_concludesKDAfter hj)
  · cases h

/-- The `coerce` of `t` takes `KD t`. -/
theorem kd_mem_coerce_premises (t : Sig.GTermPattern) :
    GFactPattern.KD t ∈ (Node.ofSubst (AttackerRules.coerce Sig) fun _ => t).premises := by
  simp [Node.premises, Node.ofSubst, AttackerRules.coerce, Node.paramCeil, Node.σ,
    GFactPattern.subst]

/-- The case of an ordering of deconstruction before construction: the order, or the `KD` in the
state at the slot of the logged `KU`, which the checker adds only for a term of a `coerce`
(`nonTransparentHead`), with the `coerce` there; that `KD` is the `coerce`'s premise. -/
theorem kdBeforeKu_case_placed {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {i j : TimeMetaId} {X₀ : Constraint Sig} (hj : LoudIn ctx j)
    (hX₀ : X₀ = Constraint.ltIdx i j ∨
      X₀ = Constraint.factInState (.KD t) j ∧ nonTransparentHead registry heads t = true) :
    AddsPlaced next ctx [next.case (X₀ :: coerceAtSlot registry heads t j) ctx] := by
  have hcoerce : ∀ x ∈ coerceAtSlot registry heads t j, x.isFact = false ∧
      ∀ u ∈ x.timeMetas, u = j := by
    intro x hx
    unfold coerceAtSlot at hx
    split at hx
    · rw [List.mem_singleton.mp hx]
      exact ⟨rfl, fun u hu => by simpa [Constraint.timeMetas] using hu⟩
    · cases hx
  refine AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu hk => ?_) (fun F s hm => ?_)
  · rcases List.mem_cons.mp hx with rfl | hx
    · rcases hX₀ with rfl | ⟨rfl, -⟩ <;> cases hk
    · rw [(hcoerce x hx).2 u hu]
      exact .inl hj
  · rcases List.mem_cons.mp hm with hm | hm
    · rcases hX₀ with rfl | ⟨rfl, hnt⟩
      · cases hm
      · cases hm
        -- the premise of the `coerce` the case adds at `#j`
        refine .inl ⟨_, _, List.mem_append_left _ (List.mem_cons_of_mem _ ?_),
          kd_mem_coerce_premises t, fun _ _ => rfl⟩
        simp [coerceAtSlot, hnt]
    · have := (hcoerce _ hm).1
      cases this

theorem kdBeforeKu_placed {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsPlaced next ctx cases := by
  have after : kdBeforeKuAfter registry heads next ctx t i j = some cases →
      AddsPlaced next ctx cases := fun h => by
    unfold kdBeforeKuAfter at h
    dsimp only at h
    split at h
    · rename_i hlog
      have hj := (loudIn_of_logsKUAfter hlog).1
      split at h
      · cases h; exact kdBeforeKu_case_placed registry hj (.inl rfl)
      · split at h
        · rename_i hkd
          cases h
          exact kdBeforeKu_case_placed (i := i) registry hj
            (.inr ⟨rfl, ((Bool.and_eq_true _ _).mp hkd).1⟩)
        · cases h
    · cases h
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hobs
      have hj := loudIn_observed (List.contains_iff_mem.mp hobs)
      split at h
      · cases h; exact kdBeforeKu_case_placed registry hj (.inl rfl)
      · split at h
        · rename_i hkd
          cases h
          exact kdBeforeKu_case_placed (i := i) registry hj
            (.inr ⟨rfl, ((Bool.and_eq_true _ _).mp hkd).1⟩)
        · exact after h
    · exact after h
  · cases h

theorem mem_slotPairs : ∀ {L : List TimeMetaId} {p : TimeMetaId × TimeMetaId},
    p ∈ slotPairs L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by cases h
  | s :: rest, p, h => by
      simp only [slotPairs, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ht⟩
      · obtain ⟨h1, h2⟩ := mem_slotPairs h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem freshUnique_placed [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsPlaced next ctx cases := by
  -- every slot of a pair takes a fresh name loosely or at a node, or generates one at a node
  have htaking : ∀ v ∈ takingSlots registry ctx n, LoudIn ctx v := by
    intro v hv
    obtain ⟨c, hc, hcv⟩ := List.mem_filterMap.mp hv
    split at hcv
    · split at hcv
      · cases hcv
        exact loudIn_of_mem_expand hc (by simp [Constraint.freeSlots, Constraint.timeMetas]) rfl
      · cases hcv
    · cases hcv
  have hslot : ∀ p ∈ freshPairs registry ctx n, LoudIn ctx p.1 ∧ LoudIn ctx p.2 := by
    intro p hp
    rcases List.mem_append.mp (List.mem_of_mem_filter hp) with hp | hp
    · split at hp
      · obtain ⟨h1, h2⟩ := mem_slotPairs hp
        exact ⟨htaking _ h1, htaking _ h2⟩
      · cases hp
    · obtain ⟨h1, h2⟩ := mem_slotPairs hp
      obtain ⟨_, _, hn1, -⟩ := mem_generatingSlots h1
      obtain ⟨_, _, hn2, -⟩ := mem_generatingSlots h2
      exact ⟨loudIn_node hn1, loudIn_node hn2⟩
  unfold checkFreshUniqueReduction at h
  split at h
  · cases h
  cases h
  refine AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu _ => ?_) (NoFact.placedIn fun x hx => ?_)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := hslot p hp
    rcases mem_timeMetas_eqIdx hu with rfl | rfl
    · exact .inl h1
    · exact .inl h2
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact noFact_eqIdx _ _

/-- A restated premise is at the slot of a premise of the expansion. -/
theorem copy_placed {c d : Constraint Sig} (hc : c ∈ ctx.expand)
    (hd : (∃ F s G, c = .premiseAt F s ∧ d = .premiseAt G s) ∨
      ∃ t s t', c = .frPremise t s ∧ d = .frPremise t' s) :
    d.isFact = false ∧ ∀ u ∈ d.timeMetas, LoudIn ctx u := by
  rcases hd with ⟨F, s, G, rfl, rfl⟩ | ⟨t, s, t', rfl, rfl⟩
  · refine ⟨rfl, fun u hu => ?_⟩
    simp only [Constraint.timeMetas, List.mem_singleton] at hu
    subst hu
    exact loudIn_of_mem_expand hc (by simp [Constraint.freeSlots, Constraint.timeMetas]) rfl
  · refine ⟨rfl, fun u hu => ?_⟩
    simp only [Constraint.timeMetas, List.mem_singleton] at hu
    subst hu
    exact loudIn_of_mem_expand hc (by simp [Constraint.freeSlots, Constraint.timeMetas]) rfl

theorem splitEq_placed {a b : TermMetaId} (h : checkSplitEqReduction next ctx a b = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    have hcopy : ∀ d ∈ ctx.expand.filterMap (copyWith a b),
        d.isFact = false ∧ ∀ u ∈ d.timeMetas, LoudIn ctx u := by
      intro d hd
      obtain ⟨c, hc, hcd⟩ := List.mem_filterMap.mp hd
      refine copy_placed hc ?_
      rcases copyWith_cases hcd with ⟨F, s, rfl, rfl⟩ | ⟨t, s, rfl, rfl⟩
      · exact .inl ⟨F, s, _, rfl, rfl⟩
      · exact .inr ⟨t, s, _, rfl, rfl⟩
    refine AddsPlaced.append (AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu _ => ?_)
      (NoFact.placedIn fun x hx => ?_)) (AddsPlaced.case (KeepsQuiet.of_noSlot fun x hx => ?_)
      (NoFact.placedIn fun x hx => ?_))
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [timeMetas_eqTerm] at hu; cases hu
      · exact .inl ((hcopy x hx).2 u hu)
    · rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact (hcopy x hx).1
    · rw [List.mem_singleton.mp hx]
      simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.timeMetas]
    · rw [List.mem_singleton.mp hx]; rfl

theorem splitAtoms_placed {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    have hcopy : ∀ d ∈ ctx.expand.filterMap (copyAssigned A),
        d.isFact = false ∧ ∀ u ∈ d.timeMetas, LoudIn ctx u := by
      intro d hd
      obtain ⟨c, hc, hcd⟩ := List.mem_filterMap.mp hd
      refine copy_placed hc ?_
      rcases copyAssigned_cases hcd with ⟨F, s, rfl, rfl⟩ | ⟨t, s, rfl, rfl⟩
      · exact .inl ⟨F, s, _, rfl, rfl⟩
      · exact .inr ⟨t, s, _, rfl, rfl⟩
    refine ⟨_, rfl, KeepsQuiet.of_loud fun x hx u hu _ => ?_, NoFact.placedIn fun x hx => ?_⟩
    · simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
        rw [timeMetas_eqTerm] at hu; cases hu
      · exact .inl ((hcopy x hx).2 u hu)
      · obtain ⟨a, -, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.timeMetas] at hu
    · simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx; rfl
      · exact (hcopy x hx).1
      · obtain ⟨a, -, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        rfl
  · cases h

theorem consumerCollide_placed [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsPlaced next ctx cases := by
  have hslot : ∀ {top : GFactPattern Sig} {v : TimeMetaId},
      v ∈ collideSlots top off ctx.expand → LoudIn ctx v := by
    intro top v hv
    obtain ⟨c, hc, hcv⟩ := List.mem_filterMap.mp hv
    split at hcv
    · split at hcv
      · split at hcv
        · cases hcv
          exact loudIn_of_mem_expand hc (by simp [Constraint.freeSlots, Constraint.timeMetas]) rfl
        · cases hcv
      · cases hcv
    · cases hcv
  unfold checkConsumerCollideReduction at h
  split at h
  · split at h
    · rename_i s rest hsr
      split at h
      · rename_i t ht
        cases h
        have hs : s ∈ collideSlots (chainTop n chain) off ctx.expand := by
          rw [hsr]; exact List.mem_cons_self
        have ht' : t ∈ collideSlots (chainTop n chain) off ctx.expand := by
          rw [hsr]
          exact List.mem_cons_of_mem _ (List.mem_filter.mp (List.mem_of_head? ht)).1
        exact eqIdx_placed (hslot hs) (hslot ht')
      · cases h
    · cases h
  · cases h

theorem chainUnique_placed [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkChainUniqueReduction at h
  split at h
  · split at h
    · rename_i s rest hsr
      have loud : ∀ v ∈ s :: rest, LoudIn ctx v := by
        intro v hv
        rw [← hsr] at hv
        obtain ⟨c, hc, hcv⟩ := List.mem_filterMap.mp hv
        split at hcv
        · split at hcv
          · cases hcv; exact loudIn_observed hc
          · cases hcv
        · cases hcv
      split at h
      · cases h
      · rename_i t ht
        cases h
        exact eqIdx_placed (loud s List.mem_cons_self)
          (loud t (List.mem_cons_of_mem _ (List.mem_filter.mp (List.mem_of_head? ht)).1))
    · cases h
  · cases h

theorem edgeUnique_placed {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsPlaced next ctx cases := by
  obtain ⟨s, k, t, l⟩ := e₁
  obtain ⟨s', k', t', l'⟩ := e₂
  unfold checkEdgeUniqueReduction at h
  dsimp only at h
  split at h
  · rename_i he
    simp only [Bool.and_eq_true] at he
    obtain ⟨he₁, he₂⟩ := he
    have he₁ := List.contains_iff_mem.mp he₁
    have he₂ := List.contains_iff_mem.mp he₂
    have loud : ∀ {a b : TimeMetaId} {k l : Nat}, Constraint.edge a k b l ∈ ctx →
        LoudIn ctx a ∧ LoudIn ctx b := fun hm =>
      ⟨⟨_, hm, by simp [Constraint.freeSlots, Constraint.timeMetas], rfl⟩,
        ⟨_, hm, by simp [Constraint.freeSlots, Constraint.timeMetas], rfl⟩⟩
    repeat' split at h
    all_goals (try cases h)
    all_goals first
      | exact AddsPlaced.nil
      | exact eqIdx_placed (loud he₁).1 (loud he₂).1
      | exact eqIdx_placed (loud he₁).2 (loud he₂).2
  · cases h

theorem splitNotBefore_placed {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsPlaced next ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · rename_i hc
    cases h
    have hm := List.contains_iff_mem.mp hc
    have tm : ∀ u, u = i ∨ u = j → u ∈ (Constraint.formula (.atom false (.tLt i j)) :
        Constraint Sig).timeMetas := by
      rintro u (rfl | rfl) <;>
        simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.timeMetas]
    have hi : LoudIn ctx i := ⟨_, hm, tm i (.inl rfl), rfl⟩
    have hj : LoudIn ctx j := ⟨_, hm, tm j (.inr rfl), rfl⟩
    refine AddsPlaced.append (eqIdx_placed hi hj) (AddsPlaced.case
      (KeepsQuiet.of_keepsQuiet rfl) (NoFact.placedIn fun x hx => ?_))
    rw [List.mem_singleton.mp hx]; rfl
  · cases h

theorem nodeEq_placed {s t : TimeMetaId} (h : checkNodeEqReduction next ctx s t = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact eqTerms_placed _
  · exact AddsPlaced.nil

theorem decomposeTermEq_placed {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first
    | exact eqTerms_placed _
    | exact eqTerms_placed (L := [(_, _)])

theorem irreducibleEq_placed {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact eqTerms_placed _

theorem rewriteObserved_placed {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    split at h
    · cases h
      have hm := List.mem_of_head? hslot
      obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp hm
      split at hcs
      · split at hcs
        · cases hcs
          have hs := loudIn_observed hc
          refine AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu _ => ?_)
            (NoFact.placedIn fun x hx => ?_)
          · rw [List.mem_singleton.mp hx, timeMetas_observed, List.mem_singleton] at hu
            subst hu
            exact .inl hs
          · rw [List.mem_singleton.mp hx]; rfl
        · cases hcs
      · cases hcs
    · cases h

/-- **A copy of a fact along an equation of the context is placed where the fact is**: at a
quiet slot, at a slot with an observed sending, or as a premise of the same node, which every
solution of the equations makes one with the copy, since it makes the two sides of the equation
one. -/
theorem rewriteFact_placed (hctx : FactsPlaced ctx) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern} (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkRewriteFactReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    split at h
    · rename_i heq
      cases h
      -- the fact the copy is made of, in the expansion
      have hF : Constraint.factInState F slot ∈ ctx.expand := by
        have hm := List.mem_of_head? hslot
        obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp hm
        split at hcs
        · split at hcs
          · rename_i heqF; cases hcs; subst heqF; exact hc
          · cases hcs
        · cases hcs
      have hsub : ∀ c ∈ ctx, c ∈ Constraint.factInState (F.replaceP src dst) slot :: ctx :=
        fun _ h => List.mem_cons_of_mem _ h
      -- every solution of the case makes the two sides of the equation one
      have hsd : ∀ θ, Unifies θ (Constraint.factInState (F.replaceP src dst) slot :: ctx) →
          src.eval θ = dst.eval θ := by
        intro θ hθ
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with he | he
        · exact hθ _ _ (hsub _ he)
        · exact (hθ _ _ (hsub _ he)).symm
      -- a premise of a node that every solution makes one with the fact
      have tied : PremiseOfNode ctx F slot →
          PremiseOfNode (Constraint.factInState (F.replaceP src dst) slot :: ctx)
            (F.replaceP src dst) slot := by
        rintro ⟨n, P, hn, hP, hu⟩
        refine ⟨n, P, hsub _ hn, hP, fun θ hθ => ?_⟩
        rw [GFactPattern.replaceP_eval (hsd θ hθ)]
        exact hu θ (hθ.mono hsub)
      refine AddsPlaced.case (KeepsQuiet.of_keepsQuiet rfl) (fun G s hm => ?_)
      rw [List.mem_singleton] at hm
      cases hm
      rcases Ctx.mem_expand hF with hF | ⟨u, n, hn, hr⟩ | ⟨u, k, t, l, -, he⟩
      · rcases hctx F slot hF with ht | hq
        · exact .inl (tied ht)
        · refine .inr fun c hc hs => ?_
          rcases List.mem_cons.mp hc with rfl | hc
          · rfl
          · exact hq c hc hs
      · -- a premise of a node's record
        obtain rfl := Node.record_timeMetas hr (u := slot) (by simp [Constraint.timeMetas])
        have hP : F ∈ n.premises := by
          simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append,
            List.mem_flatMap, List.mem_map, false_or] at hr
          rcases hr with ⟨G, hG, hm⟩ | ⟨G, -, hm⟩
          · unfold Node.recordPremise at hm
            split at hm
            · simp only [List.mem_cons, Constraint.factInState.injEq, reduceCtorEq,
                List.not_mem_nil, or_false] at hm
              obtain ⟨rfl, -⟩ := hm
              exact hG
            · simp only [List.mem_cons, Constraint.factInState.injEq, reduceCtorEq,
                List.not_mem_nil, or_false] at hm
              obtain ⟨rfl, -⟩ := hm
              exact hG
          · cases hm
        exact .inl (tied ⟨n, F, hn, hP, fun _ _ => rfl⟩)
      · cases he
    · cases h

/-! ### The reductions that rewrite the context

A substitution (`Reduction.substitute`) and a rewriting into a normal form (`Reduction.normalize`)
give a case that is the context with every constraint rewritten, where the search substitutes a
context's definitions as soon as it has them (`CriteriaData.eagerSubstitution`).  A rewritten
constraint has the slots it had and keeps them quiet where it did, and a fact in a state, a
node's premise and an observed action are rewritten alike, so the case keeps every fact placed. -/

/-- A slot a constraint with `?x` replaced mentions is one the constraint mentions. -/
theorem Constraint.mem_freeSlots_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {y : TimeMetaId}
    (hy : y ∈ (c.substitute T x t).freeSlots) : y ∈ c.freeSlots := by
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.freeSlots, substFormula] at hy ⊢
      split_ifs at hy
      · exact hy
      · obtain ⟨z, hz, rfl⟩ := NNFFormula.mem_freeTimeMetas_subst φ _ id hy; exact hz
      · exact hy
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute] at hy
      split at hy <;> exact hy
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _ => exact hy

theorem freeTimeMetas_replaceFormula (p q : Sig.GTermPattern) :
    ∀ φ : NNFFormula Sig, (replaceFormula p q φ).freeTimeMetas = φ.freeTimeMetas
  | .tt | .ff => rfl
  | .atom b a => by cases a <;> rfl
  | .and l r | .or l r => by
      simp only [replaceFormula, NNFFormula.freeTimeMetas, freeTimeMetas_replaceFormula p q l,
        freeTimeMetas_replaceFormula p q r]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [replaceFormula, NNFFormula.freeTimeMetas, freeTimeMetas_replaceFormula p q b]

/-- A constraint with `p` replaced by `q` mentions the slots it did. -/
theorem Constraint.freeSlots_replaceP (p q : Sig.GTermPattern) (c : Constraint Sig) :
    (c.replaceP p q).freeSlots = c.freeSlots := by
  cases c with
  | formula φ => exact freeTimeMetas_replaceFormula p q φ
  | termCondition cond => cases cond <;> rfl
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | ruleAt _ _ | conclusionAt _ _
  | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ => rfl

/-- A constraint that keeps its slots quiet keeps them quiet with `?x` replaced: an ordering and
a statement that no step lies between two slots name no term. -/
theorem substitute_keepsQuiet (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    {c : Constraint Sig} (h : c.keepsQuiet = true) : (c.substitute T x t).keepsQuiet = true := by
  unfold Constraint.keepsQuiet at h
  split at h
  · rfl
  · simp [Constraint.substitute, substFormula, definesAt, NNFFormula.captureFree,
      NNFFormula.subst, FormulaAtom.subst, Constraint.keepsQuiet]
  · simp [Constraint.substitute, substFormula, definesAt, NNFFormula.captureFree,
      NNFFormula.subst, FormulaAtom.subst, Constraint.keepsQuiet] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    simp [shadowI]
  · cases h

/-- A constraint that keeps its slots quiet keeps them quiet with `p` replaced by `q`. -/
theorem replaceP_keepsQuiet (p q : Sig.GTermPattern) {c : Constraint Sig}
    (h : c.keepsQuiet = true) : (c.replaceP p q).keepsQuiet = true := by
  unfold Constraint.keepsQuiet at h
  split at h
  · rfl
  · simp [Constraint.replaceP, replaceFormula, Constraint.keepsQuiet]
  · simp [Constraint.replaceP, replaceFormula, Constraint.keepsQuiet]
    simpa using h
  · cases h

theorem substitute_eq_factInState {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} {F' : GFactPattern Sig} {s : TimeMetaId}
    (h : Constraint.substitute T x t c = .factInState F' s) :
    ∃ F, c = .factInState F s ∧ F' = F.subst (substAt x t) := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq, Constraint.factInState.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  · split at h <;> cases h
  · split at h <;> cases h

theorem replaceP_eq_factInState {p q : Sig.GTermPattern} {c : Constraint Sig}
    {F' : GFactPattern Sig} {s : TimeMetaId} (h : Constraint.replaceP p q c = .factInState F' s) :
    ∃ F, c = .factInState F s ∧ F' = F.replaceP p q := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | factInState F s₀ =>
      simp only [Constraint.replaceP, Constraint.factInState.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, rfl⟩
  | _ => simp [Constraint.replaceP] at h

/-- A rewriting rewrites an observed action. -/
theorem replaceP_observed (p q : Sig.GTermPattern) (A : GActionPattern Sig) (s : TimeMetaId) :
    Constraint.replaceP p q (Constraint.observed A s) =
      Constraint.observed (A.replaceP p q) s := by
  simp [Constraint.replaceP, Constraint.observed, replaceFormula]

/-- **A substituted context keeps every fact placed**, where it has the defining equation
(`hdef`) and the constraints `Y` it states in front name no slot and place no fact: a fact in a
state is substituted with the node whose premise it is (`PremiseOfNode.substitute`), with the
action observed at its slot, and with the constraints that mention its slot. -/
theorem factsPlaced_substitute {x : TermMetaId} {t : Sig.GTermPattern} {Y : Ctx Sig}
    (hY : ∀ c ∈ Y, c.timeMetas = [] ∧ ∀ F s, c ≠ .factInState F s)
    (hdef : ∀ θ, Unifies θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      θ x = t.eval θ)
    (hctx : FactsPlaced ctx) :
    FactsPlaced (Y ++ ctx.map (Constraint.substitute registry.theory x t)) := by
  intro F' s hm
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd rfl ((hY _ hm).2 F' s)
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
  obtain ⟨F, rfl, rfl⟩ := substitute_eq_factInState hce
  rcases hctx F s hc with hp | hq
  · exact .inl (PremiseOfNode.substitute registry hdef hp)
  · refine .inr fun c' hc' hs => ?_
    rcases List.mem_append.mp hc' with hc' | hc'
    · have hs := Constraint.mem_timeMetas_of_freeSlots hs
      rw [(hY _ hc').1] at hs; cases hs
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
      exact substitute_keepsQuiet _ x t
        (hq c₀ hc₀ (Constraint.mem_freeSlots_substitute _ hs))

/-- **The case of a substitution keeps every fact placed**: the context substituted, with the
equation it records, or with the equation stated in front (`checkSubstituteReduction`). -/
theorem substitute_placed {x : TermMetaId} {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hctx : FactsPlaced ctx) (h : checkSubstituteReduction registry next ctx x t = some cases) :
    ∀ c ∈ cases, FactsPlaced c.2 := by
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i hm
      cases h
      intro c hc
      rw [List.mem_singleton.mp hc]
      refine factsPlaced_substitute registry (Y := []) (by simp) (fun θ hθ => ?_) hctx
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hm
      rcases hm with hm | hm
      · have hc := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
        rw [show Constraint.substitute registry.theory x t (Constraint.eqTerm (.metaVar x) t) =
          Constraint.eqTerm (.metaVar x) t by
            simp [Constraint.substitute, substFormula, definesAt, Constraint.eqTerm]] at hc
        exact hθ _ _ hc
      · have hc := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
        rw [show Constraint.substitute registry.theory x t (Constraint.eqTerm t (.metaVar x)) =
          Constraint.eqTerm t (.metaVar x) by
            simp [Constraint.substitute, substFormula, definesAt, Constraint.eqTerm]] at hc
        exact (hθ _ _ hc).symm
    · split at h
      · cases h
        intro c hc
        rw [List.mem_singleton.mp hc]
        refine factsPlaced_substitute registry (fun c hc => ?_) (fun θ hθ =>
          hθ _ _ List.mem_cons_self) hctx
        rw [List.mem_singleton.mp hc]
        exact ⟨by simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas],
          fun _ _ h => nomatch h⟩
      · cases h

/-- **The case of a rewriting keeps every fact placed**, on a context without destructors over a
structural carrier: a fact in a state is rewritten with the node whose premise it is
(`PremiseOfNode.normalize`), with the action observed at its slot, and with the constraints that
mention its slot, which keep their slots (`Constraint.timeMetas_replaceP`). -/
theorem normalize_placed (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) {p q : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hpq : (Reduction.normalize p q).dataConstructorOnly = true) (hctx : FactsPlaced ctx)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    ∀ c ∈ cases, FactsPlaced c.2 := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    intro c hc'
    rw [List.mem_singleton.mp hc']
    intro F' s hm
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
    obtain ⟨F, rfl, rfl⟩ := replaceP_eq_factInState hde
    have hF : F.constructorOnly = true := hnd _ hd
    rcases hctx F s hd with hp | hq
    · exact .inl (PremiseOfNode.normalize registry hT hnd hpq hc hF hp)
    · refine .inr fun c' hc' hs => ?_
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
      rw [Constraint.freeSlots_replaceP] at hs
      exact replaceP_keepsQuiet p q (hq c₀ hc₀ hs)
  · cases h

end Checkers

/-! ## Formulas: the openings, the decompositions and the instances -/

section Formulas

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- A slot of a formula of the context that does not keep its slots quiet is one the context
does not keep quiet. -/
theorem loudIn_of_formula {φ : NNFFormula Sig} (hφ : Constraint.formula φ ∈ ctx)
    (hk : (Constraint.formula φ).keepsQuiet = false) {s : TimeMetaId}
    (hs : s ∈ φ.freeTimeMetas) : LoudIn ctx s :=
  ⟨_, hφ, hs, hk⟩

/-- A case of formulas whose slots are free slots of a formula of the context that does not keep
its slots quiet, or fresh ones, keeps the quiet slots quiet and places no fact. -/
theorem formulas_placed {φ : NNFFormula Sig} (hφ : Constraint.formula φ ∈ ctx)
    (hk : (Constraint.formula φ).keepsQuiet = false) {X : Ctx Sig}
    (hX : ∀ x ∈ X, x.isFact = false ∧
      ∀ s ∈ x.freeSlots, s ∈ φ.freeTimeMetas ∨ next.slot ≤ s.val) :
    AddsPlaced next ctx [next.case X ctx] :=
  AddsPlaced.case
    (fun x hx s hs _ => ((hX x hx).2 s hs).imp_left (loudIn_of_formula hφ hk))
    (NoFact.placedIn fun x hx => (hX x hx).1)

theorem timeMetas_or (l r : NNFFormula Sig) :
    (NNFFormula.or l r).timeMetas = l.timeMetas ++ r.timeMetas := by
  simp [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas]

theorem decomposeFormula_placed {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsPlaced next ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφ := List.contains_iff_mem.mp hφ
    split at h
    · rename_i l r
      cases h
      refine formulas_placed hφ rfl fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨rfl, fun s hs => .inl (by
        simp only [Constraint.freeSlots, NNFFormula.freeTimeMetas, List.mem_append] at hs ⊢
        simp [hs])⟩
    · rename_i l r
      cases h
      refine AddsPlaced.append (formulas_placed hφ rfl fun x hx => ?_)
        (formulas_placed hφ rfl fun x hx => ?_)
      · rw [List.mem_singleton.mp hx]
        exact ⟨rfl, fun s hs => .inl (by
          simp only [Constraint.freeSlots, NNFFormula.freeTimeMetas, List.mem_append] at hs ⊢
          simp [hs])⟩
      · rw [List.mem_singleton.mp hx]
        exact ⟨rfl, fun s hs => .inl (by
          simp only [Constraint.freeSlots, NNFFormula.freeTimeMetas, List.mem_append] at hs ⊢
          simp [hs])⟩
    · cases h
  · cases h

theorem openExistsAction_placed {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsPlaced next ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  refine AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu _ => ?_) (NoFact.placedIn fun x hx => ?_)
  · rw [List.mem_singleton.mp hx, timeMetas_observed, List.mem_singleton] at hu
    subst hu
    exact .inr (Nat.le_refl _)
  · rw [List.mem_singleton.mp hx]; rfl

/-- The slots of the atoms of a conjunction of signed atoms are among its free slots. -/
theorem timeMetas_of_conjSignedAtoms : ∀ (body : NNFFormula Sig)
    {atoms : List (Bool × FormulaAtom Sig)}, conjSignedAtoms body = some atoms →
    ∀ sa ∈ atoms, ∀ s ∈ (NNFFormula.atom sa.1 sa.2).timeMetas, s ∈ body.freeTimeMetas
  | .atom b a, atoms, h, sa, hsa, s, hs => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      rw [List.mem_singleton.mp hsa] at hs
      cases b <;> simpa [NNFFormula.timeMetas, NNFFormula.toTrace, NNFFormula.freeTimeMetas,
        TraceFormula.timeMetas] using hs
  | .and l r, atoms, h, sa, hsa, s, hs => by
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        simp only [Option.some.injEq] at h
        subst h
        rw [NNFFormula.freeTimeMetas, List.mem_append]
        rcases List.mem_append.mp hsa with hsa | hsa
        · exact .inl (timeMetas_of_conjSignedAtoms l hl sa hsa s hs)
        · exact .inr (timeMetas_of_conjSignedAtoms r hr sa hsa s hs)
      · cases h
  | .tt, _, h, _, _, _, _ | .ff, _, h, _, _, _, _ | .or _ _, _, h, _, _, _, _
  | .allM _ _ _, _, h, _, _, _, _ | .exM _ _ _, _, h, _, _, _, _
  | .allT _ _, _, h, _, _, _, _ | .exT _ _, _, h, _, _, _, _ => by
      simp [conjSignedAtoms] at h

/-- A slot of an atom with a slot renamed is the new slot or one of the atom's. -/
theorem mem_timeMetas_renameSlot' {b : Bool} {a : FormulaAtom Sig} {i p s : TimeMetaId}
    (h : s ∈ (NNFFormula.atom b (a.renameSlot i p)).timeMetas) :
    s = p ∨ s ∈ (NNFFormula.atom b a).timeMetas ∧ s ≠ i := by
  have hf : ∀ u : TimeMetaId, (if u = i then p else u) = p ∨
      ((if u = i then p else u) = u ∧ u ≠ i) :=
    fun u => by split <;> simp_all
  have tm : ∀ (c : FormulaAtom Sig), (NNFFormula.atom b c).timeMetas = c.toTrace.timeMetas := by
    intro c; cases b <;> simp [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas]
  rw [tm] at h ⊢
  cases a with
  | action A u =>
      simp only [FormulaAtom.renameSlot, FormulaAtom.toTrace, TraceFormula.timeMetas,
        List.mem_singleton] at h ⊢
      subst h
      rcases hf u with h | ⟨h, hu⟩ <;> rw [h] <;> simp_all
  | tLt u v | tEq u v =>
      simp only [FormulaAtom.renameSlot, FormulaAtom.toTrace, TraceFormula.timeMetas,
        List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl
      · rcases hf u with h | ⟨h, hu⟩ <;> rw [h] <;> simp_all
      · rcases hf v with h | ⟨h, hv⟩ <;> rw [h] <;> simp_all
  | mEq _ _ => simp [FormulaAtom.renameSlot, FormulaAtom.toTrace, TraceFormula.timeMetas] at h

theorem openExistsFormula_placed {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsPlaced next ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφ := List.contains_iff_mem.mp hφ
    cases φ with
    | exT bound body =>
        dsimp only at h
        have hbody : ∀ s ∈ body.freeTimeMetas, s ≠ bound →
            s ∈ (NNFFormula.exT bound body).freeTimeMetas := by
          intro s hs hsb
          simp [NNFFormula.freeTimeMetas, hs, hsb]
        cases hat : conjSignedAtoms body with
        | some atoms =>
            simp only [hat, Option.some.injEq] at h
            subst h
            refine formulas_placed hφ rfl fun x hx => ?_
            obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hx
            refine ⟨rfl, fun s hs => ?_⟩
            rw [Constraint.freeSlots_atom] at hs
            rcases mem_timeMetas_renameSlot' (b := sa.1) hs with rfl | ⟨hs, hsb⟩
            · exact .inr (Nat.le_refl _)
            · exact .inl (hbody s (timeMetas_of_conjSignedAtoms body hat sa hsa s hs) hsb)
        | none =>
            simp only [hat] at h
            unfold openExistsGeneral at h
            dsimp only at h
            split at h
            · cases h
              refine formulas_placed hφ rfl fun x hx => ?_
              rw [List.mem_singleton.mp hx]
              refine ⟨rfl, fun s hs => ?_⟩
              obtain ⟨z, hz, rfl⟩ := NNFFormula.mem_freeTimeMetas_subst body _ _ hs
              split
              · exact .inr (Nat.le_refl _)
              · rename_i hzb; exact .inl (hbody z hz hzb)
            · cases h
    | _ => simp at h
  · cases h

theorem openExistsMsg_placed {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsPlaced next ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφ := List.contains_iff_mem.mp hφ
    cases φ with
    | exM vs x body =>
        dsimp only at h
        split at h
        · cases h
          refine formulas_placed hφ rfl fun c hc => ?_
          rcases List.mem_cons.mp hc with rfl | hc
          · refine ⟨rfl, fun u hu => ?_⟩
            obtain ⟨z, hz, rfl⟩ := NNFFormula.mem_freeTimeMetas_subst body _ _ hu
            exact .inl (by simpa [NNFFormula.freeTimeMetas] using hz)
          · unfold sortConditions at hc
            split at hc
            · cases hc
            · rw [List.mem_singleton.mp hc]
              exact ⟨rfl, fun u hu => by simp [Constraint.freeSlots, Constraint.timeMetas] at hu⟩
            · rw [List.mem_singleton.mp hc]
              exact ⟨rfl, fun u hu => by simp [Constraint.freeSlots, Constraint.timeMetas] at hu⟩
        · cases h
    | _ => simp at h
  · cases h

namespace QuietWalk

/-- A binder of the bindings is bound to one of their slots. -/
theorem lookupSlot_of_key {ρ : List (TimeMetaId × TimeMetaId)} {i : TimeMetaId}
    (h : ∃ c ∈ ρ, c.1 = i) : ∃ c ∈ ρ, lookupSlot ρ i = c.2 := by
  unfold lookupSlot
  cases hf : ρ.find? (fun p => p.1 == i) with
  | some p => exact ⟨p, List.mem_of_find?_eq_some hf, rfl⟩
  | none =>
      obtain ⟨c, hc, hci⟩ := h
      exact absurd (List.find?_eq_none.mp hf c hc) (by simp [hci])

/-- A guarded universal's slot binders are the time binders of its prefix. -/
theorem guardedOf_is {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    g.is = φ.peelAll.2.1 := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  rfl

theorem mem_freeTimeMetas_of_mem_disjuncts : ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts →
    ∀ {y : TimeMetaId}, y ∈ d.freeTimeMetas → y ∈ φ.freeTimeMetas
  | .or l r, d, hd, y, hy => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      simp only [NNFFormula.freeTimeMetas, List.mem_append]
      exact hd.imp (fun hd => mem_freeTimeMetas_of_mem_disjuncts hd hy)
        (fun hd => mem_freeTimeMetas_of_mem_disjuncts hd hy)
  | .tt, d, hd, _, hy | .ff, d, hd, _, hy | .atom _ _, d, hd, _, hy | .and _ _, d, hd, _, hy
  | .allM _ _ _, d, hd, _, hy | .exM _ _ _, d, hd, _, hy | .allT _ _, d, hd, _, hy
  | .exT _ _, d, hd, _, hy => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact hy

/-- The prefix the check peels keeps the binders it is given. -/
theorem mem_peelAllAux_is : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId)
    {y : TimeMetaId}, y ∈ is → y ∈ (φ.peelAllAux xs is).2.1
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux]; exact mem_peelAllAux_is b _ _ h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux]; exact mem_peelAllAux_is b _ _ (List.mem_cons_of_mem _ h)
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by simpa [NNFFormula.peelAllAux] using h

/-- **A free slot of the body the check peels is a free slot of the formula, or one of the time
binders it peels.** -/
theorem mem_freeTimeMetas_peelAllAux : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId)
    (is : List TimeMetaId) {y : TimeMetaId}, y ∈ (φ.peelAllAux xs is).2.2.freeTimeMetas →
    y ∈ φ.freeTimeMetas ∨ y ∈ (φ.peelAllAux xs is).2.1
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      simpa [NNFFormula.freeTimeMetas] using mem_freeTimeMetas_peelAllAux b _ _ h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      rcases mem_freeTimeMetas_peelAllAux b _ _ h with h | h
      · by_cases hyi : y = i
        · subst hyi
          exact .inr (mem_peelAllAux_is b _ _ List.mem_cons_self)
        · exact .inl (by simp [NNFFormula.freeTimeMetas, h, hyi])
      · exact .inr h
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      exact .inl h

end QuietWalk

/-! ### The instances -/

theorem mem_timeMetas_of_mem_disjuncts : ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts →
    ∀ {y : TimeMetaId}, y ∈ d.timeMetas → y ∈ φ.timeMetas
  | .or l r, d, hd, y, hy => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rw [timeMetas_or, List.mem_append]
      exact hd.imp (fun hd => mem_timeMetas_of_mem_disjuncts hd hy)
        (fun hd => mem_timeMetas_of_mem_disjuncts hd hy)
  | .tt, d, hd, _, hy | .ff, d, hd, _, hy | .atom _ _, d, hd, _, hy | .and _ _, d, hd, _, hy
  | .allM _ _ _, d, hd, _, hy | .exM _ _ _, d, hd, _, hy | .allT _ _, d, hd, _, hy
  | .exT _ _, d, hd, _, hy => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact hy

theorem mem_timeMetas_peelAllAux : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId)
    (is : List TimeMetaId) {y : TimeMetaId}, y ∈ (φ.peelAllAux xs is).2.2.timeMetas →
    y ∈ φ.timeMetas
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h
      simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using
        mem_timeMetas_peelAllAux b _ _ h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h
      simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using
        mem_timeMetas_peelAllAux b _ _ h
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by
      simpa [NNFFormula.peelAllAux] using h

theorem mem_freeTimeMetas_orList : ∀ {L : List (NNFFormula Sig)} {y : TimeMetaId},
    y ∈ (orList L).freeTimeMetas → ∃ d ∈ L, y ∈ d.freeTimeMetas
  | [], _, h => by simp [orList, NNFFormula.freeTimeMetas] at h
  | [d], _, h => ⟨d, List.mem_singleton_self _, h⟩
  | d :: e :: ds, y, h => by
      simp only [orList, NNFFormula.freeTimeMetas, List.mem_append] at h
      rcases h with h | h
      · exact ⟨d, List.mem_cons_self, h⟩
      · obtain ⟨d', hd', h⟩ := mem_freeTimeMetas_orList h
        exact ⟨d', List.mem_cons_of_mem _ hd', h⟩

/-- **A free slot of an instance is a free slot of the formula, or the slot it binds a time binder
of the formula to.** -/
theorem mem_freeTimeMetas_instantiateE {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {c : Ctx Sig} {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n c φ σb ρb = some ψ) {y : TimeMetaId}
    (hy : y ∈ ψ.freeTimeMetas) :
    y ∈ φ.freeTimeMetas ∨ ∃ i ∈ φ.peelAll.2.1, y = lookupSlot ρb i := by
  unfold instantiateE at h
  cases h
  obtain ⟨d', hd', hy⟩ := mem_freeTimeMetas_orList hy
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  obtain ⟨a, ha, hay⟩ := NNFFormula.mem_freeTimeMetas_substApart _ _ d
    (mem_freeTimeMetas_canonTEqAll hy)
  have hab := QuietWalk.mem_freeTimeMetas_of_mem_disjuncts (List.mem_filter.mp hd).1 ha
  rcases QuietWalk.mem_freeTimeMetas_peelAllAux φ [] [] hab with ha' | ha'
  · by_cases his : a ∈ φ.peelAll.2.1
    · exact .inr ⟨a, his, by rw [← hay]; simp [instSlots, his]⟩
    · rw [← hay]
      simp only [instSlots, his, ite_false]
      exact .inl ha'
  · exact .inr ⟨a, ha', by rw [← hay]; simp [instSlots, NNFFormula.peelAll, ha']⟩

/-- **The binders an instance the search takes binds, and where**: every slot it binds a
binder to is a slot of an observation of the context, or a free slot of the formula; and the
formula has no time binder, or is a guarded universal (`guardedOf`) whose every action guard is at
a bound binder and every equation guard of two slots has its binders bound.  Every binder of a
guarded universal is in a guard (`SolvedForm.binders_of_guardedOf`), so the instance binds every
time binder (`instanceObs_of_binds`). -/
def InstanceBinds (ctx : Ctx Sig) (φ : NNFFormula Sig) (ρ : List (TimeMetaId × TimeMetaId)) :
    Prop :=
  (∀ e ∈ ρ, (∃ A, Constraint.observed A e.2 ∈ readCtx ctx) ∨ e.2 ∈ φ.freeTimeMetas) ∧
    (φ.peelAll.2.1 = [] ∨ ∃ g, guardedOf φ = some g ∧ (∀ q ∈ g.guards, ∃ e ∈ ρ, e.1 = q.2) ∧
      ∀ a ∈ g.eqs, ∀ u v, a = .tEq u v →
        (u ∉ g.is ∨ ∃ e ∈ ρ, e.1 = u) ∧ (v ∉ g.is ∨ ∃ e ∈ ρ, e.1 = v))

/-- **The slots an instance the search takes binds its binders to**: slots that the context
does not keep quiet, or slots of the formula; and the formula does not keep its slots quiet, or
has none (`⊥`); and the binders it binds (`InstanceBinds`). -/
def InstanceAt (ctx : Ctx Sig) (φ : NNFFormula Sig) (ρ : List (TimeMetaId × TimeMetaId)) :
    Prop :=
  ((Constraint.formula φ).keepsQuiet = false ∨ φ.timeMetas = []) ∧
    (∀ e ∈ ρ, LoudIn ctx e.2 ∨ e.2 ∈ φ.timeMetas) ∧ InstanceBinds ctx φ ρ

/-- **What the search reads of a move to keep the facts placed**: for an instance, the slots it
binds its binders to (`InstanceAt`); nothing for any other move. -/
def InstanceOK (ctx : Ctx Sig) : Reduction Sig → Prop
  | .instantiate φ _ ρ => InstanceAt ctx φ ρ
  | _ => True

/-- **The search's instance binds every time binder of the universal**, to a slot of an
observation of the context or a free slot of the universal: every binder of a guarded universal
is in a guard (`SolvedForm.binders_of_guardedOf`), and the instance binds every guard's
(`InstanceBinds`). -/
theorem instanceObs_of_binds {ctx : Ctx Sig} {φ : NNFFormula Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} (h : InstanceBinds ctx φ ρ) :
    ∀ i ∈ φ.peelAll.2.1, (∃ A, Constraint.observed A (lookupSlot ρ i) ∈ readCtx ctx) ∨
      lookupSlot ρ i ∈ φ.freeTimeMetas := by
  intro i hi
  rcases h.2 with hnil | ⟨g, hg, hq, he⟩
  · rw [hnil] at hi; cases hi
  have hkey : ∃ c ∈ ρ, c.1 = i := by
    rw [← QuietWalk.guardedOf_is hg] at hi
    rcases (SolvedForm.binders_of_guardedOf hg).2.1 i hi with hgi | hei
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hgi
      exact hq q hq'
    · obtain ⟨a, ha, hia⟩ := List.mem_flatMap.mp hei
      cases a with
      | tEq u v =>
          simp only [SolvedForm.eqSlots, List.mem_cons, List.not_mem_nil, or_false] at hia
          obtain ⟨hu, hv⟩ := he _ ha u v rfl
          rcases hia with rfl | rfl
          · exact hu.resolve_left (not_not.mpr hi)
          · exact hv.resolve_left (not_not.mpr hi)
      | _ => simp [SolvedForm.eqSlots] at hia
  obtain ⟨c, hc, hci⟩ := QuietWalk.lookupSlot_of_key hkey
  rw [hci]
  exact h.1 c hc

theorem instantiate_placed {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} (hi : InstanceAt ctx φ ρ)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsPlaced next ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφ := List.contains_iff_mem.mp hφ
    dsimp only at h
    split at h
    · cases h; exact AddsPlaced.nil
    · rename_i ψ _ hψ
      cases h
      have hloud : ∀ y ∈ φ.freeTimeMetas, LoudIn ctx y := fun y hy => by
        rcases hi.1 with hk | hnil
        · exact loudIn_of_formula hφ hk hy
        · have hy := NNFFormula.mem_timeMetas_of_free φ hy
          rw [hnil] at hy; cases hy
      refine AddsPlaced.case (fun x hx y hy _ => ?_) (NoFact.placedIn fun x hx => ?_)
      · rw [List.mem_singleton.mp hx] at hy
        rcases mem_freeTimeMetas_instantiateE registry hψ hy with hy | ⟨i, hi', rfl⟩
        · exact .inl (hloud y hy)
        · rcases instanceObs_of_binds hi.2.2 i hi' with ⟨A, hA⟩ | h
          · exact .inl (loudIn_observed hA)
          · exact .inl (hloud _ h)
      · rw [List.mem_singleton.mp hx]; rfl
    · cases h
  · cases h

end Formulas

/-! ## Every reduction the search takes keeps the facts placed -/

/-- **Every case of a reduction that does not rewrite the context keeps the facts placed**, over
a carrier without a table of variants, without a source table, where an instance binds its
binders to slots the context does not keep quiet or to slots of the formula (`InstanceOK`) and
the supply bounds the context. -/
theorem checkReductionFromR_placed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ht : D.table = []) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hb : next.Bounds ctx)
    (hctx : FactsPlaced ctx) (hr : r.rewritesCtx = false) (hi : InstanceOK ctx r)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    AddsPlaced next ctx cases := by
  have from_ : ∀ {r : Reduction Sig}, r.rewritesCtx = false → InstanceOK ctx r →
      checkReductionFrom registry refs next ctx r = some cases → AddsPlaced next ctx cases := by
    intro r hr hi h
    cases r with
    | producer F => exact producer_placed registry hb refs h
    | producerAt F slot => exact producerAt_placed registry hb refs h
    | substitute x t | solveFor l r x t | normalize p q => cases hr
    | defVariants x t =>
        have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
        rw [defVariants_eq_none registry hv] at h'
        cases h'
    | sortVariants c =>
        have h' : checkSortVariantsReduction registry next ctx c = some cases := h
        rw [sortVariants_eq_none registry hv] at h'
        cases h'
    | variants l r =>
        have h' : checkVariantsReduction registry next ctx l r = some cases := h
        rw [variants_eq_none registry hv] at h'
        cases h'
    | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
    | constructionNormal _ => cases h
    | freshUnique n => exact freshUnique_placed registry h
    | openExistsAction φ => exact openExistsAction_placed h
    | decomposeFormula φ => exact decomposeFormula_placed h
    | rewriteObserved A src dst => exact rewriteObserved_placed h
    | rewriteFact F src dst => exact rewriteFact_placed hctx h
    | decomposeTermEq l r => exact decomposeTermEq_placed registry h
    | openExistsFormula φ => exact openExistsFormula_placed h
    | chainUnique A n chain off => exact chainUnique_placed registry h
    | splitEq a b => exact splitEq_placed h
    | consumerCollide n chain off => exact consumerCollide_placed registry h
    | splitAtoms l r => exact splitAtoms_placed registry h
    | instantiate φ σ ρ => exact instantiate_placed registry hi h
    | openExistsMsg φ => exact openExistsMsg_placed h
    | kuLog t s => exact kuLog_placed registry h
    | kuFact t j => exact kuFact_placed registry hb h
    | splitNotBefore i j => exact splitNotBefore_placed h
    | nodeEq s t => exact nodeEq_placed h
    | solvePremise t l => exact solvePremise_placed registry h
    | edgeUnique e₁ e₂ => exact edgeUnique_placed h
    | solveAction s A => exact solveAction_placed registry h
    | irreducibleEq l r p q => exact irreducibleEq_placed registry h
    | chainStep s k t l => exact chainStep_placed registry h
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hk : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hk] at h
          exact kuUnion_placed registry h
      | some x =>
          rw [hk] at h
          cases h
          exact kuImplicit_placed registry hk
  | kuUnique t i j => exact kuUnique_placed registry h
  | kdUnique t i j => exact kdUnique_placed registry h
  | kdBeforeKu t i j => exact kdBeforeKu_placed registry h
  | constructionNormal s =>
      obtain ⟨-, p, rfl | rfl⟩ := checkConstructionNormalReduction_eq_some h
      · exact AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu _ => by
            rw [List.mem_singleton] at hx
            subst hx
            simp [Constraint.timeMetas] at hu)
          (fun F s hm => by simp at hm)
      · exact AddsPlaced.case (KeepsQuiet.of_loud fun x hx u hu _ => by
            rw [List.mem_singleton] at hx
            subst hx
            simp [Constraint.timeMetas] at hu)
          (fun F s hm => by simp at hm)
  | solveAction s A =>
      simp only [checkReductionFromR, ht, tableSolveActionCases?] at h
      exact solveAction_placed registry h
  | _ =>
      simp only [checkReductionFromR] at h
      exact from_ hr hi h


/-! ## The instances the search takes

The search instantiates a universal in its saturation alone (`saturationMove?`): a guarded
universal of the context, whose guards it matches against the observations of the context, and
then its equation guards, which bind a time binder to a slot already bound or to a slot of the
formula (`matchEqGuards`).  Where a match needs an observation still to be added (a logging), the
move is the logging, not the instance.  So every slot an instance binds is a slot of an
observation of the context, which the context does not keep quiet, or a slot of the formula,
which does not keep its slots quiet either (`guardedOf_keepsQuiet`).  Every other generator of
the search proposes no instance but `⊥`'s, which binds nothing (`instanceOK_of_mem_rankedMoves`).
-/

namespace QuietWalk

open FormulaMoves (mem_of_mem_dedupFirstAux searchAccept searchAccept_fst)
open AttackerMoves (mem_of_mem_dedupFirst mem_of_mem_kuDiscipline mem_of_partition
  mem_of_mem_filterMap_searchAccept)
open OpeningMoves (groupSolveMove?_eq_none variantEquationMoves_eq_nil evaluationMove?_eq_none)

/-- Splits a hypothesis `h : (match … with …) = some r` down to its cases, and closes each:
`none = some r` is absurd, and `some r' = some r` names a reduction that is no instance. -/
macro "ia_cases " h:ident : tactic =>
  `(tactic| (repeat' (first
    | (cases $h:ident; done)
    | (cases $h:ident; ((repeat' split) <;> trivial))
    | (obtain ⟨-, $h:ident⟩ := $h:ident)
    | (simp only [Option.ite_none_right_eq_some, Option.ite_none_left_eq_some] at $h:ident)
    | ((try dsimp only at $h:ident); split at $h:ident))))

/-- A move of a `filterMap` whose function yields only moves that `InstanceOK` accepts. -/
theorem ia_of_mem_filterMap {α : Type} {ctx : Ctx Sig} {f : α → Option (Reduction Sig)}
    {l : List α} {r : Reduction Sig} (hf : ∀ a r, f a = some r → InstanceOK ctx r)
    (h : r ∈ l.filterMap f) : InstanceOK ctx r := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

theorem ia_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    InstanceOK ctx r := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial
      · rw [List.mem_singleton.mp h]; trivial
    · split at h
      · rw [List.mem_singleton.mp h]; trivial
      · cases h
  · unfold chainUniqueMoves at h
    exact ia_of_mem_filterMap (fun _ _ h => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; trivial) h
  · unfold consumerCollideMoves at h
    split at h
    · cases h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨F, s⟩, -, hx⟩ := List.mem_filterMap.mp (FormulaMoves.mem_of_mem_dedupFirstAux hx)
      dsimp only at hx
      obtain ⟨-, hx⟩ := Option.ite_none_right_eq_some.mp hx
      obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      trivial
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals (try cases h)
        all_goals trivial) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals trivial) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial

theorem ia_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    InstanceOK ctx r := by
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold mergeMoves at h
    simp only [List.mem_append] at h
    rcases h with h | h <;> (split at h <;> [skip; cases h]) <;>
      (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial)
  · unfold mergeLogMoves at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals trivial) h
  · unfold kdBeforeKuMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h <;> exact ia_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals trivial) h
  · unfold orderLogMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    exact ia_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals trivial) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · rcases List.mem_append.mp h with h | h <;> exact ia_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals trivial) h

theorem ia_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : InstanceOK ctx r := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact ia_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals trivial) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact ia_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals trivial) h

/-- A negated equality a disjunct is, as an atom, is the disjunct. -/
theorem negEqAtom?_some {d : NNFFormula Sig} {a : FormulaAtom Sig} (h : negEqAtom? d = some a) :
    d = .atom false a := by
  unfold negEqAtom? at h
  split at h <;> cases h <;> rfl

/-- The equalities that guard a binder are among those read. -/
theorem mem_bindingEqs : ∀ {ugM : List TermMetaId} {ugT : List TimeMetaId}
    {es : List (FormulaAtom Sig)} {e : FormulaAtom Sig}, e ∈ (bindingEqs ugM ugT es).1 → e ∈ es
  | _, _, [], e, h => by simp [bindingEqs] at h
  | ugM, ugT, e' :: es, e, h => by
      simp only [bindingEqs] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_bindingEqs h)
      · exact List.mem_cons_of_mem _ (mem_bindingEqs h)

theorem mem_disjuncts_of_split {body d : NNFFormula Sig}
    (h : d ∈ (match body with
      | .or l r => (l.disjuncts, r.disjuncts)
      | d => ([d], [])).1 ∨ d ∈ (match body with
      | .or l r => (l.disjuncts, r.disjuncts)
      | d => ([d], [])).2) : d ∈ body.disjuncts := by
  cases body with
  | or l r => simp only [NNFFormula.disjuncts, List.mem_append]; exact h
  | _ => simp_all [NNFFormula.disjuncts]

/-- **The slots of the equation guards of a guarded universal are slots of the formula.** -/
theorem guardedOf_eqs {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    ∀ a ∈ g.eqs, ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ φ.timeMetas := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  have hbody : ∀ t ∈ body.timeMetas, t ∈ φ.timeMetas := fun t ht => by
    have : body = (φ.peelAllAux [] []).2.2 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    rw [this] at ht
    exact mem_timeMetas_peelAllAux φ [] [] ht
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  intro a ha t ht
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp ha
    rw [← negEqAtom?_some hda] at ht
    exact hbody t (mem_timeMetas_of_mem_disjuncts (mem_disjuncts_of_split (.inl hd)) ht)
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp (mem_bindingEqs ha)
    rw [← negEqAtom?_some hda] at ht
    exact hbody t (mem_timeMetas_of_mem_disjuncts (mem_disjuncts_of_split (.inr hd)) ht)

theorem negEqAtom?_tLt (b : Bool) (i j : TimeMetaId) :
    negEqAtom? (NNFFormula.atom b (FormulaAtom.tLt i j) : NNFFormula Sig) = none := by
  cases b <;> rfl

/-- **A guarded universal does not keep its slots quiet**: an ordering and a statement that no
step lies between two slots have no guard. -/
theorem guardedOf_keepsQuiet {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    (Constraint.formula φ).keepsQuiet = false := by
  cases hk : (Constraint.formula φ).keepsQuiet
  · rfl
  · exfalso
    unfold Constraint.keepsQuiet at hk
    split at hk
    · rename_i heq; cases heq
    · rename_i heq
      injection heq with heq
      rw [heq] at h
      simp [guardedOf, NNFFormula.peelAll, NNFFormula.peelAllAux] at h
    · rename_i heq
      injection heq with heq
      rw [heq] at h
      simp only [decide_eq_true_eq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp [guardedOf, NNFFormula.peelAll, NNFFormula.peelAllAux, NNFFormula.disjuncts,
        negEqAtom?_tLt, unguardedAfterEqs, remainingUnguarded, bindingEqs] at h
    · cases hk

/-- The slot a binder is bound to: itself, or one of the bindings'. -/
theorem lookupSlot_cases (ρ : List (TimeMetaId × TimeMetaId)) (i : TimeMetaId) :
    lookupSlot ρ i = i ∨ ∃ e ∈ ρ, lookupSlot ρ i = e.2 := by
  unfold lookupSlot
  split
  · rename_i p hp
    exact .inr ⟨p, List.mem_of_find?_eq_some hp, rfl⟩
  · exact .inl rfl

/-- **What the matcher keeps at each equation guard, its passes keep** (`matchEqGuardsPass`): a
property `I` of the bindings that every extension to a guard of `E` keeps (`matchEqGuard`) holds at
the end of every pass over guards of `E` from bindings that have it, and the guards a pass leaves
are among the ones it reads. -/
theorem matchEqGuardsPass_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2) :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      (∀ e ∈ es, E e) → I σ ρ →
      ∀ r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ, I r.2.1 r.2.2 ∧ r.1.Sublist es
  | [], σ, ρ, _, hI, r, hr => by
      simp only [matchEqGuardsPass, List.mem_singleton] at hr
      subst hr
      exact ⟨hI, .slnil⟩
  | e :: es, σ, ρ, hE, hI, r, hr => by
      have hE' : ∀ e ∈ es, E e := fun e he => hE e (List.mem_cons_of_mem _ he)
      cases hm : matchEqGuard T acs modE defs n xs is capped σ ρ e with
      | none =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es σ ρ hE' hI r' hr'
          exact ⟨h1, .cons_cons e h2⟩
      | some bs =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es b.1 b.2 hE'
            (hstep e σ ρ bs (hE e List.mem_cons_self) hI hm b hb) r hr
          exact ⟨h1, .cons e h2⟩

/-- **What the matcher keeps at each equation guard, its passes to a fixpoint keep**
(`matchEqGuardsFrom`, `matchEqGuardsPass_inv`): each pass reads guards among the ones it is
given. -/
theorem matchEqGuardsFrom_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2) :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)), (∀ e ∈ es, E e) → I σ ρ →
      ∀ r ∈ matchEqGuardsFrom T acs modE defs n xs is capped fuel es σ ρ, I r.1 r.2
  | 0, _, _, _, _, _, r, hr => by simp [matchEqGuardsFrom] at hr
  | fuel + 1, es, σ, ρ, hE, hI, r, hr => by
      simp only [matchEqGuardsFrom] at hr
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es σ ρ hE hI p hp
      split at hr
      · rw [List.mem_singleton.mp hr]
        exact h1
      · split at hr
        · exact matchEqGuardsFrom_inv hstep fuel p.1 p.2.1 p.2.2
            (fun e he => hE e (h2.subset he)) h1 r hr
        · cases hr

/-- **What the matcher keeps at each equation guard, it keeps over the guards, whatever their
order** (`matchEqGuards`, `matchEqGuardsFrom_inv`). -/
theorem matchEqGuards_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2)
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (hE : ∀ e ∈ es, E e) (hI : I σ ρ) :
    ∀ r ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ, I r.1 r.2 :=
  matchEqGuardsFrom_inv hstep _ es σ ρ hE hI

/-- **The slots the matcher binds at an equation guard**: slots it was given, or the guard's. -/
theorem matchEqGuard_slots {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop} {e : FormulaAtom Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (he : ∀ t ∈ (NNFFormula.atom false e).timeMetas, P t) (hρ : ∀ c ∈ ρ, P c.2)
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, ∀ c ∈ b.2, P c.2 := by
  have hlook : ∀ k, P k → P (lookupSlot ρ k) := fun k hk => by
    rcases lookupSlot_cases ρ k with h | ⟨c, hc, h⟩
    · rw [h]; exact hk
    · rw [h]; exact hρ c hc
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · cases h
        · cases h
          intro b hb
          obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hb
          exact hρ
  | tEq i j =>
      have hi : P i := he i (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      have hj : P j := he j (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · cases h
          intro b hb c hc
          rw [List.mem_singleton.mp hb] at hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hlook i hi
          · exact hρ c hc
        · split at h
          · cases h
            intro b hb c hc
            rw [List.mem_singleton.mp hb] at hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hlook j hj
            · exact hρ c hc
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      simpa using hρ

/-- **The slots the matching of equation guards binds**: slots it was given, or slots of the
guards (`matchEqGuard_slots`, `matchEqGuards_inv`). -/
theorem matchEqGuards_slots {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop}
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (hρ : ∀ e ∈ ρ, P e.2) (hes : ∀ a ∈ es, ∀ t ∈ (NNFFormula.atom false a).timeMetas, P t)
    (σ' : Bindings Sig) (ρ' : List (TimeMetaId × TimeMetaId))
    (h : (σ', ρ') ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ) : ∀ e ∈ ρ', P e.2 :=
  matchEqGuards_inv (E := fun a => ∀ t ∈ (NNFFormula.atom false a).timeMetas, P t)
    (I := fun _ ρ => ∀ c ∈ ρ, P c.2) (fun _ _ _ _ he hρ hm => matchEqGuard_slots he hρ hm)
    es σ ρ hes hρ (σ', ρ') h

/-- **The slots the matching of action guards binds**: slots it was given, or slots of the
observations it matches; where it matches only observations of the context, those of the
context. -/
theorem findGuardMatch_slots {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α} {a : α}
    {P : TimeMetaId → Prop} (hobs : ∀ o ∈ obs, o.2.2.1 = ObsSrc.real → P o.2.1) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (virt : List (ObsSrc Sig)),
      (∀ v ∈ virt, v ≠ ObsSrc.real) → (virt = [] → ∀ e ∈ ρ, P e.2) →
      findGuardMatch obs modE same p gs σ ρ virt = some a →
      ∃ σ' ρ' virt', p σ' ρ' virt' = some a ∧ (∀ v ∈ virt', v ≠ ObsSrc.real) ∧
        (virt' = [] → ∀ e ∈ ρ', P e.2)
  | [], σ, ρ, virt, hv, hρ, h => ⟨σ, ρ, virt, by simpa [findGuardMatch] using h, hv, hρ⟩
  | (G, i) :: gs, σ, ρ, virt, hv, hρ, h => by
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, src, An⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      -- what the next level is given
      have hv' : ∀ v ∈ (match src with | .real => virt | _ => src :: virt), v ≠ ObsSrc.real := by
        intro v hvm
        cases src with
        | real => exact hv v hvm
        | ku t s' =>
            rcases List.mem_cons.mp hvm with rfl | hvm
            · exact nofun
            · exact hv v hvm
      have hρ' : (match src with | .real => virt | _ => src :: virt) = [] →
          ∀ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), P e.2 := by
        intro hnil e he
        cases src with
        | real =>
            have hs : P s := hobs _ hmem rfl
            split at he
            · exact hρ hnil e he
            · rcases List.mem_cons.mp he with rfl | he
              · exact hs
              · exact hρ hnil e he
        | ku t s' => cases hnil
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ', -, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact findGuardMatch_slots hobs gs _ _ _ hv' hρ' hσ'
        · obtain ⟨An', -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ', -, h⟩ := List.exists_of_findSome?_eq_some h
          exact findGuardMatch_slots hobs gs _ _ _ hv' hρ' h

/-- **The slots the matching of action guards binds, and the binders it binds**: as
`findGuardMatch_slots`, and every binder of the bindings is one `K` admits, every binder the
bindings had stays bound, and every guard's slot is bound. -/
theorem findGuardMatch_spec {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α} {a : α}
    {P K : TimeMetaId → Prop} (hobs : ∀ o ∈ obs, o.2.2.1 = ObsSrc.real → P o.2.1) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (virt : List (ObsSrc Sig)),
      (∀ v ∈ virt, v ≠ ObsSrc.real) → (virt = [] → ∀ e ∈ ρ, P e.2) → (∀ e ∈ ρ, K e.1) →
      (∀ q ∈ gs, K q.2) → findGuardMatch obs modE same p gs σ ρ virt = some a →
      ∃ σ' ρ' virt', p σ' ρ' virt' = some a ∧ (∀ v ∈ virt', v ≠ ObsSrc.real) ∧
        (virt' = [] → ∀ e ∈ ρ', P e.2) ∧ (∀ e ∈ ρ', K e.1) ∧
        (∀ k, (∃ e ∈ ρ, e.1 = k) → ∃ e ∈ ρ', e.1 = k) ∧ (∀ q ∈ gs, ∃ e ∈ ρ', e.1 = q.2)
  | [], σ, ρ, virt, hv, hρ, hK, _, h =>
      ⟨σ, ρ, virt, by simpa [findGuardMatch] using h, hv, hρ, hK, fun _ hk => hk, nofun⟩
  | (G, i) :: gs, σ, ρ, virt, hv, hρ, hK, hgs, h => by
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, src, An⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      have hv' : ∀ v ∈ (match src with | .real => virt | _ => src :: virt), v ≠ ObsSrc.real := by
        intro v hvm
        cases src with
        | real => exact hv v hvm
        | ku t s' =>
            rcases List.mem_cons.mp hvm with rfl | hvm
            · exact nofun
            · exact hv v hvm
      have hρ' : (match src with | .real => virt | _ => src :: virt) = [] →
          ∀ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), P e.2 := by
        intro hnil e he
        cases src with
        | real =>
            have hs : P s := hobs _ hmem rfl
            split at he
            · exact hρ hnil e he
            · rcases List.mem_cons.mp he with rfl | he
              · exact hs
              · exact hρ hnil e he
        | ku t s' => cases hnil
      have hi : K i := hgs (G, i) List.mem_cons_self
      have hK' : ∀ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), K e.1 := by
        intro e he
        split at he
        · exact hK e he
        · rcases List.mem_cons.mp he with rfl | he
          · exact hi
          · exact hK e he
      have hsub : ∀ k, (∃ e ∈ ρ, e.1 = k) →
          ∃ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), e.1 = k := by
        intro k ⟨e, he, hek⟩
        refine ⟨e, ?_, hek⟩
        split
        · exact he
        · exact List.mem_cons_of_mem _ he
      have hikey : ∃ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), e.1 = i := by
        split
        · rename_i hany
          obtain ⟨e, he, hei⟩ := List.any_eq_true.mp hany
          exact ⟨e, he, beq_iff_eq.mp hei⟩
        · exact ⟨(i, s), List.mem_cons_self, rfl⟩
      have hgs' : ∀ q ∈ gs, K q.2 := fun q hq => hgs q (List.mem_cons_of_mem _ hq)
      have finish : ∀ σ₁, findGuardMatch obs modE same p gs σ₁
          (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ)
          (match src with | .real => virt | _ => src :: virt) = some a →
          ∃ σ' ρ' virt', p σ' ρ' virt' = some a ∧ (∀ v ∈ virt', v ≠ ObsSrc.real) ∧
            (virt' = [] → ∀ e ∈ ρ', P e.2) ∧ (∀ e ∈ ρ', K e.1) ∧
            (∀ k, (∃ e ∈ ρ, e.1 = k) → ∃ e ∈ ρ', e.1 = k) ∧
            (∀ q ∈ (G, i) :: gs, ∃ e ∈ ρ', e.1 = q.2) := by
        intro σ₁ hσ₁
        obtain ⟨σ', ρ', virt', hp, hvv, hPP, hKK, hkk, hqq⟩ :=
          findGuardMatch_spec hobs gs σ₁ _ _ hv' hρ' hK' hgs' hσ₁
        refine ⟨σ', ρ', virt', hp, hvv, hPP, hKK, fun k hk => hkk k (hsub k hk), fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hkk i hikey
        · exact hqq q hq
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ', -, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact finish _ hσ'
        · obtain ⟨An', -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ', -, h⟩ := List.exists_of_findSome?_eq_some h
          exact finish _ h

/-- The matcher's test that a side of an equation guard is fixed: no slot binder, or bound. -/
theorem fixed_iff {is : List TimeMetaId} {ρ : List (TimeMetaId × TimeMetaId)} {k : TimeMetaId} :
    (!is.contains k || ρ.any (·.1 == k)) = true ↔ k ∉ is ∨ ∃ c ∈ ρ, c.1 = k := by
  have hc : is.contains k = false ↔ k ∉ is := by
    constructor
    · intro h hm; rw [List.contains_iff_mem.mpr hm] at h; cases h
    · intro h
      cases hcont : is.contains k
      · rfl
      · exact absurd (List.contains_iff_mem.mp hcont) h
  rw [Bool.or_eq_true, Bool.not_eq_true', hc, List.any_eq_true]
  exact or_congr_right ⟨fun ⟨c, hc, hck⟩ => ⟨c, hc, beq_iff_eq.mp hck⟩,
    fun ⟨c, hc, hck⟩ => ⟨c, hc, beq_iff_eq.mpr hck⟩⟩

/-- **The matcher at an equation guard keeps every binder bound, and binds both sides of an
equation of slots**: each that is a slot binder. -/
theorem matchEqGuard_keys {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {e : FormulaAtom Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, (∀ k, (∃ c ∈ ρ, c.1 = k) → ∃ c ∈ b.2, c.1 = k) ∧
      ∀ u v, e = .tEq u v → (u ∉ is ∨ ∃ c ∈ b.2, c.1 = u) ∧ (v ∉ is ∨ ∃ c ∈ b.2, c.1 = v) := by
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        intro b hb
        rw [List.mem_singleton.mp hb]
        exact ⟨fun _ hk => hk, fun _ _ he => nomatch he⟩
      · split at h
        · cases h
        · cases h
          intro b hb
          obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hb
          exact ⟨fun _ hk => hk, fun _ _ he => nomatch he⟩
  | tEq i j =>
      simp only [matchEqGuard] at h
      split at h
      · rename_i hij
        cases h
        intro b hb
        rw [List.mem_singleton.mp hb]
        simp only [Bool.and_eq_true] at hij
        refine ⟨fun _ hk => hk, ?_⟩
        suffices (i ∉ is ∨ ∃ c ∈ ρ, c.1 = i) ∧ (j ∉ is ∨ ∃ c ∈ ρ, c.1 = j) by
          intro u v he; cases he; exact this
        exact ⟨fixed_iff.mp hij.1, fixed_iff.mp hij.2⟩
      · split at h
        · rename_i hij hi
          cases h
          intro b hb
          rw [List.mem_singleton.mp hb]
          refine ⟨fun k ⟨c, hc, hck⟩ => ⟨c, List.mem_cons_of_mem _ hc, hck⟩, ?_⟩
          suffices (i ∉ is ∨ ∃ c ∈ (j, lookupSlot ρ i) :: ρ, c.1 = i) ∧
              (j ∉ is ∨ ∃ c ∈ (j, lookupSlot ρ i) :: ρ, c.1 = j) by
            intro u v he; cases he; exact this
          refine ⟨?_, .inr ⟨_, List.mem_cons_self, rfl⟩⟩
          rcases fixed_iff.mp hi with h | ⟨c, hc, hcu⟩
          · exact .inl h
          · exact .inr ⟨c, List.mem_cons_of_mem _ hc, hcu⟩
        · split at h
          · rename_i hij hi hj
            cases h
            intro b hb
            rw [List.mem_singleton.mp hb]
            refine ⟨fun k ⟨c, hc, hck⟩ => ⟨c, List.mem_cons_of_mem _ hc, hck⟩, ?_⟩
            suffices (i ∉ is ∨ ∃ c ∈ (i, lookupSlot ρ j) :: ρ, c.1 = i) ∧
                (j ∉ is ∨ ∃ c ∈ (i, lookupSlot ρ j) :: ρ, c.1 = j) by
              intro u v he; cases he; exact this
            refine ⟨.inr ⟨_, List.mem_cons_self, rfl⟩, ?_⟩
            rcases fixed_iff.mp hj with h | ⟨c, hc, hcv⟩
            · exact .inl h
            · exact .inr ⟨c, List.mem_cons_of_mem _ hc, hcv⟩
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨fun _ hk => hk, fun _ _ he => nomatch he⟩

/-- A binder bound stays bound where the bindings grow. -/
theorem bound_mono {is : List TimeMetaId} {ρ ρ' : List (TimeMetaId × TimeMetaId)}
    (h : ∀ k, (∃ c ∈ ρ, c.1 = k) → ∃ c ∈ ρ', c.1 = k) {u : TimeMetaId}
    (hu : u ∉ is ∨ ∃ c ∈ ρ, c.1 = u) : u ∉ is ∨ ∃ c ∈ ρ', c.1 = u :=
  hu.imp_right (h u)

/-- **A pass of the matcher keeps every binder bound, and binds both sides of every equation of
slots it reads.** -/
theorem matchEqGuardsPass_keys {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      ∀ r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ,
        (∀ k, (∃ c ∈ ρ, c.1 = k) → ∃ c ∈ r.2.2, c.1 = k) ∧
        ∀ e ∈ es, e ∈ r.1 ∨ ∀ u v, e = .tEq u v →
          (u ∉ is ∨ ∃ c ∈ r.2.2, c.1 = u) ∧ (v ∉ is ∨ ∃ c ∈ r.2.2, c.1 = v)
  | [], σ, ρ, r, hr => by
      simp only [matchEqGuardsPass, List.mem_singleton] at hr
      subst hr
      exact ⟨fun _ hk => hk, nofun⟩
  | e :: es, σ, ρ, r, hr => by
      cases hm : matchEqGuard T acs modE defs n xs is capped σ ρ e with
      | none =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          obtain ⟨hk, he⟩ := matchEqGuardsPass_keys es σ ρ r' hr'
          refine ⟨hk, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact .inl List.mem_cons_self
          · rcases he e' he' with h | h
            · exact .inl (List.mem_cons_of_mem _ h)
            · exact .inr h
      | some bs =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨hkb, heb⟩ := matchEqGuard_keys hm b hb
          obtain ⟨hk, he⟩ := matchEqGuardsPass_keys es b.1 b.2 r hr
          refine ⟨fun k hk' => hk k (hkb k hk'), fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · refine .inr fun u v huv => ?_
            obtain ⟨hu, hv⟩ := heb u v huv
            exact ⟨bound_mono hk hu, bound_mono hk hv⟩
          · exact he e' he'

/-- **The matcher's passes to a fixpoint keep every binder bound, and bind both sides of every
equation of slots among the guards**: a result has read every guard. -/
theorem matchEqGuardsFrom_keys {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)),
      ∀ r ∈ matchEqGuardsFrom T acs modE defs n xs is capped fuel es σ ρ,
        (∀ k, (∃ c ∈ ρ, c.1 = k) → ∃ c ∈ r.2, c.1 = k) ∧
        ∀ e ∈ es, ∀ u v, e = .tEq u v →
          (u ∉ is ∨ ∃ c ∈ r.2, c.1 = u) ∧ (v ∉ is ∨ ∃ c ∈ r.2, c.1 = v)
  | 0, _, _, _, r, hr => by simp [matchEqGuardsFrom] at hr
  | fuel + 1, es, σ, ρ, r, hr => by
      simp only [matchEqGuardsFrom] at hr
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨hk, he⟩ := matchEqGuardsPass_keys es σ ρ p hp
      split at hr
      · rename_i hnil
        rw [List.mem_singleton.mp hr]
        refine ⟨hk, fun e he' => ?_⟩
        rcases he e he' with h | h
        · rw [List.isEmpty_iff.mp hnil] at h
          cases h
        · exact h
      · split at hr
        · obtain ⟨hk', he''⟩ := matchEqGuardsFrom_keys fuel p.1 p.2.1 p.2.2 r hr
          refine ⟨fun k hk₀ => hk' k (hk k hk₀), fun e he' u v huv => ?_⟩
          rcases he e he' with h | h
          · exact he'' e h u v huv
          · obtain ⟨hu, hv⟩ := h u v huv
            exact ⟨bound_mono hk' hu, bound_mono hk' hv⟩
        · cases hr

/-- **The slots the matcher binds at an equation guard**, where its binders are slot binders:
slots it was given, or slots of the guard other than slot binders. -/
theorem matchEqGuard_vals {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop} {e : FormulaAtom Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (he : ∀ t ∈ (NNFFormula.atom false e).timeMetas, t ∈ is ∨ P t)
    (hρ : (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, (∀ c ∈ b.2, P c.2) ∧ ∀ c ∈ b.2, c.1 ∈ is := by
  -- a fixed side is bound to a slot `P` admits
  have hlook : ∀ k, (k ∈ is ∨ P k) → (!is.contains k || ρ.any (·.1 == k)) = true →
      P (lookupSlot ρ k) := by
    intro k hk hfix
    by_cases hkey : ∃ c ∈ ρ, c.1 = k
    · obtain ⟨c, hc, hck⟩ := lookupSlot_of_key hkey
      rw [hck]; exact hρ.1 c hc
    · have hk' : k ∉ is := (fixed_iff.mp hfix).resolve_right hkey
      have hP : P k := hk.resolve_left hk'
      rcases lookupSlot_cases ρ k with h | ⟨c, hc, h⟩
      · rw [h]; exact hP
      · rw [h]; exact hρ.1 c hc
  have hunfixed : ∀ k, ¬(!is.contains k || ρ.any (·.1 == k)) = true → k ∈ is := by
    intro k hk
    by_contra hk'
    exact hk (fixed_iff.mpr (.inl hk'))
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · cases h
        · cases h
          intro b hb
          obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hb
          exact hρ
  | tEq i j =>
      have hi : i ∈ is ∨ P i := he i (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      have hj : j ∈ is ∨ P j := he j (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · rename_i hij hfi
          cases h
          intro b hb
          rw [List.mem_singleton.mp hb]
          have hjs : j ∈ is := hunfixed j fun hfj => hij (by rw [hfi, hfj]; rfl)
          refine ⟨fun c hc => ?_, fun c hc => ?_⟩
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact hlook i hi hfi
            · exact hρ.1 c hc
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact hjs
            · exact hρ.2 c hc
        · split at h
          · rename_i hij hfi hfj
            cases h
            intro b hb
            rw [List.mem_singleton.mp hb]
            have his : i ∈ is := hunfixed i hfi
            refine ⟨fun c hc => ?_, fun c hc => ?_⟩
            · rcases List.mem_cons.mp hc with rfl | hc
              · exact hlook j hj hfj
              · exact hρ.1 c hc
            · rcases List.mem_cons.mp hc with rfl | hc
              · exact his
              · exact hρ.2 c hc
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      simpa using hρ

/-- **The slots the matching of equation guards binds**, where its binders are slot binders: slots
it was given, or slots of the guards other than slot binders (`matchEqGuard_vals`). -/
theorem matchEqGuards_vals {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop}
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (hρ : (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (hes : ∀ a ∈ es, ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ is ∨ P t)
    (σ' : Bindings Sig) (ρ' : List (TimeMetaId × TimeMetaId))
    (h : (σ', ρ') ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ) :
    (∀ c ∈ ρ', P c.2) ∧ ∀ c ∈ ρ', c.1 ∈ is :=
  matchEqGuards_inv (E := fun a => ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ is ∨ P t)
    (I := fun _ ρ => (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (fun _ _ _ _ he hρ hm => matchEqGuard_vals he hρ hm) es σ ρ hes hρ (σ', ρ') h

/-- A guarded universal's action guards are at its slot binders. -/
theorem guardedOf_guards_is {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    ∀ q ∈ g.guards, q.2 ∈ g.is := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  intro q hq
  obtain ⟨d, -, hdp⟩ := List.mem_filterMap.mp hq
  split at hdp
  · split at hdp
    · cases hdp
      simpa using ‹is.contains _ = true›
    · cases hdp
  · cases hdp

/-- **The slots of a guarded universal's equation guards are its slot binders, or free slots of
the formula.** -/
theorem guardedOf_eqs_free {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    ∀ a ∈ g.eqs, ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ g.is ∨ t ∈ φ.freeTimeMetas := by
  have his := guardedOf_is h
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  have hbody : ∀ t ∈ body.freeTimeMetas, t ∈ φ.freeTimeMetas ∨ t ∈ is := fun t ht => by
    have hb : body = (φ.peelAllAux [] []).2.2 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    have hi : is = (φ.peelAllAux [] []).2.1 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    rw [hb] at ht
    rw [hi]
    exact mem_freeTimeMetas_peelAllAux φ [] [] ht
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  have hfree : ∀ (a : FormulaAtom Sig) t, t ∈ (NNFFormula.atom false a).timeMetas →
      t ∈ (NNFFormula.atom false a).freeTimeMetas := fun a t ht => by
    simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
      NNFFormula.freeTimeMetas] using ht
  intro a ha t ht
  have ht := hfree a t ht
  have key : ∀ d ∈ body.disjuncts, negEqAtom? d = some a → t ∈ φ.freeTimeMetas ∨ t ∈ is :=
    fun d hd hda => by
      rw [← negEqAtom?_some hda] at ht
      exact hbody t (mem_freeTimeMetas_of_mem_disjuncts hd ht)
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp ha
    exact (key d (mem_disjuncts_of_split (.inl hd)) hda).symm
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp (mem_bindingEqs ha)
    exact (key d (mem_disjuncts_of_split (.inr hd)) hda).symm

/-- An observation of the saturation that comes from the context is an observation of the
context, at its slot. -/
theorem observed_of_mem_reuseObs {rc : Ctx Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {o : GActionPattern Sig × TimeMetaId × ObsSrc Sig × Bool}
    (h : o ∈ reuseObs rc defs n) (hr : o.2.2.1 = ObsSrc.real) :
    ∃ A, Constraint.observed A o.2.1 ∈ readCtx rc := by
  unfold reuseObs at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨A, s⟩, hAs, ho⟩ := List.mem_flatMap.mp h
    have hobs : Constraint.observed A s ∈ readCtx rc := by
      obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp hAs
      split at hcs
      · cases hcs; exact hc
      · cases hcs
    dsimp only at ho
    split at ho
    · rw [List.mem_singleton.mp ho]; exact ⟨A, hobs⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> exact ⟨A, hobs⟩
  · obtain ⟨⟨F, s⟩, -, ho⟩ := List.mem_flatMap.mp h
    dsimp only at ho
    split at ho
    · split at ho
      · cases ho
      · rw [List.mem_singleton.mp ho] at hr; cases hr
    · cases ho

/-- **The instance the saturation proposes binds slots of observations of the context, or of
the formula**: the guards match observations of the context, and only those, where the move is
the instance and not a logging (`findGuardMatch_spec`); the equation guards bind slots already
bound or slots of the guards (`matchEqGuards_slots`), which are the formula's (`guardedOf_eqs`),
free where they are no binder (`matchEqGuards_vals`, `guardedOf_eqs_free`).  Every action guard's
slot is bound by the match, and both sides of every equation guard of two slots by the passes,
which read every guard (`matchEqGuardsFrom_keys`). -/
theorem ia_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    InstanceOK ctx r := by
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨φ, g⟩, hcl, h⟩ := List.exists_of_findSome?_eq_some h
  have hg : guardedOf φ = some g := by
    obtain ⟨φ', -, hφg⟩ := List.mem_filterMap.mp (List.mem_filter.mp hcl).1
    obtain ⟨g', hg', heq⟩ := Option.map_eq_some_iff.mp hφg
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hg'
  dsimp only at h
  obtain ⟨σ', ρ', virt', hp, hvirt, hρ', hK, -, hgk⟩ := findGuardMatch_spec
    (P := fun t => (LoudIn ctx t ∨ t ∈ φ.timeMetas) ∧
      ((∃ A, Constraint.observed A t ∈ readCtx ctx) ∨ t ∈ φ.freeTimeMetas))
    (K := (· ∈ g.is)) (fun o ho hr => by
      obtain ⟨⟨A₀, s, src, e⟩, ho', rfl⟩ := List.mem_map.mp ho
      obtain ⟨A, hA⟩ := observed_of_mem_reuseObs (List.mem_filter.mp ho').1 hr
      rw [SolvedForm.readCtx_idem] at hA
      exact ⟨.inl (loudIn_observed hA), .inl ⟨A, hA⟩⟩) _ _ [] [] nofun nofun nofun
    (guardedOf_guards_is hg) h
  obtain ⟨⟨σ'', ρ''⟩, hm, hr⟩ := List.exists_of_findSome?_eq_some hp
  split at hr
  · split at hr
    · cases hr
    · split at hr
      · cases hr; trivial
      · cases hr
  · rename_i hku
    have hnil : virt' = [] := by
      rcases virt' with _ | ⟨v, rest⟩
      · rfl
      · cases v with
        | real => exact absurd rfl (hvirt _ List.mem_cons_self)
        | ku t s => exact (hku t s rest rfl).elim
    simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at hr
    obtain ⟨-, -, -, -, hr⟩ := hr
    cases hr
    obtain ⟨hk, hfix⟩ := matchEqGuardsFrom_keys _ g.eqs σ' ρ' (σ'', ρ'') hm
    exact ⟨.inl (guardedOf_keepsQuiet hg),
      matchEqGuards_slots (P := fun t => LoudIn ctx t ∨ t ∈ φ.timeMetas) g.eqs σ' ρ'
        (fun e he => (hρ' hnil e he).1)
        (fun a ha t ht => Or.inr (guardedOf_eqs hg a ha t ht)) σ'' ρ'' hm,
      (matchEqGuards_vals (P := fun t => (∃ A, Constraint.observed A t ∈ readCtx ctx) ∨
          t ∈ φ.freeTimeMetas) g.eqs σ' ρ' ⟨fun e he => (hρ' hnil e he).2, hK⟩
        (fun a ha t ht => (guardedOf_eqs_free hg a ha t ht).imp_right Or.inr) σ'' ρ'' hm).1,
      .inr ⟨g, hg, fun q hq => hk q.2 (hgk q hq), fun a ha u v hav => hfix a ha u v hav⟩⟩

theorem ia_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) : InstanceOK ctx r := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h1] at h
      cases h
      exact ia_of_saturationMove? h1
  | none =>
      rw [h1] at h
      exact ia_of_saturationMove? h

theorem ia_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) : InstanceOK ctx r := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial

theorem ia_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : InstanceOK ctx r := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial

theorem ia_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : InstanceOK ctx r := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; exact ⟨.inl rfl, nofun, nofun, .inl rfl⟩
  · cases h

theorem ia_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) : InstanceOK ctx r := by
  unfold chainMoves at h
  exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h

theorem ia_of_mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ formulaMoves ctx memo) : InstanceOK ctx r := by
  unfold formulaMoves at h
  refine ia_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  ia_cases ho

theorem ia_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : InstanceOK ctx r := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled (readCtx ctx) A s (.solveAction s A) kdF tab =
      some r → InstanceOK ctx r := by
    intro A s r h
    unfold originMove? at h
    ia_cases h
  rcases List.mem_append.mp h with h | h
  · exact ia_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact ia_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

theorem ia_of_mem_rewriteFactMoves {ctx : Ctx Sig} {renames : Bool}
    {ρ : List (TermMetaId × TermMetaId)} {explained : List (GFactPattern Sig)} {r : Reduction Sig}
    (h : r ∈ rewriteFactMoves ctx renames ρ explained) : InstanceOK ctx r := by
  unfold rewriteFactMoves at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
  split at h
  · cases h
  · exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h

theorem ia_premiseMove {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} :
    InstanceOK ctx (premiseMove refs ctx F s) := by
  unfold premiseMove
  split
  · trivial
  · split <;> trivial

theorem ia_of_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next bounded backstops) :
    InstanceOK ctx r := by
  unfold producerMoves at h
  dsimp only at h
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
  exact ia_premiseMove

theorem ia_of_mem_chaseMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry refs D ctx memo next) : InstanceOK ctx r := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → InstanceOK ctx x :=
    fun _ hx => ia_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins → InstanceOK ctx x :=
    fun _ hx => ia_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → InstanceOK ctx x := by
    intro x hx
    have hx := mem_of_partition hdg hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact ia_of_mem_rewriteFactMoves hx
    · exact ia_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact ia_of_mem_falsumMoves h
  · exact ia_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem ia_of_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ lastResortMoves registry refs D ctx memo next bounded backstops) :
    InstanceOK ctx r := by
  unfold lastResortMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial

theorem ia_of_mem_completionMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry refs ctx memo) :
    InstanceOK ctx r := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h

/-- The logging of a `KU` for a source table is no instance. -/
theorem ia_of_tableKuLog? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {s : TimeMetaId} {r : Reduction Sig}
    (h : tableKuLog? registry D next ctx t s = some (some r)) : InstanceOK ctx r := by
  unfold tableKuLog? at h
  ia_cases h

/-- A split on variants is no instance. -/
theorem ia_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) : InstanceOK ctx r := by
  unfold kuSplit? at h
  dsimp only at h
  repeat' split at h
  all_goals (try cases h)
  all_goals trivial

theorem ia_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry refs D ctx memo next bounded backstops) :
    InstanceOK ctx r := by
  unfold rawAttackerMoves at h
  rcases List.mem_append.mp h with h | h
  swap
  · exact AttackerMoves.of_mem_rawLogged (P := InstanceOK ctx) (fun _ _ => trivial)
      (fun _ _ h => ia_of_kuSplit? h) h
  refine ia_of_mem_filterMap (fun ⟨F, s⟩ r h => ?_) h
  have hraw : ∀ F s r, rawAttackerMove? registry refs D ctx F s = some r →
      InstanceOK ctx r := by
    intro F s r h
    unfold rawAttackerMove? at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          split
          · trivial
          · exact ia_premiseMove
    · cases h
  have hlog : ∀ t s r, tableKuLog? registry D next ctx t s = some (some r) →
      InstanceOK ctx r := fun _ _ _ h => ia_of_tableKuLog? h
  have hsplit : ∀ t r, kuSplit? registry D ctx memo t = some r → InstanceOK ctx r :=
    fun _ _ h => ia_of_kuSplit? h
  dsimp only at h
  simp only [Option.ite_none_left_eq_some] at h
  obtain ⟨-, -, h⟩ := h
  cases hr : rawAttackerMove? registry refs D ctx F s with
  | none => rw [hr] at h; cases F <;> cases h
  | some r' =>
      rw [hr] at h
      cases F with
      | KU t =>
          dsimp only at h
          cases hk : kuSplit? registry D ctx memo t with
          | some r₀ => rw [hk] at h; cases h; exact hsplit _ _ hk
          | none =>
              rw [hk] at h
              dsimp only at h
              cases ht : tableKuLog? registry D next ctx t s with
              | none => rw [ht] at h; cases h; exact hraw _ _ _ hr
              | some o =>
                  rw [ht] at h
                  cases o with
                  | none => cases h
                  | some r'' => cases h; exact hlog _ _ _ ht
      | _ => cases h; exact hraw _ _ _ hr

theorem ia_of_mem_backstopMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry refs D ctx memo next accept) :
    InstanceOK ctx m.1 := by
  unfold backstopMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, InstanceOK ctx r) →
      m ∈ rs.filterMap accept → InstanceOK ctx m.1 := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · rename_i m' hm'
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hm'
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact ia_of_saturationStep? hr
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · split at h
              · refine key _ (fun _ hr => ?_) h
                obtain ⟨_, _, _, -, rfl⟩ := AttackerMoves.mem_provenanceMoves hr
                trivial
              · refine key _ (fun _ hr => ?_) h
                rcases AttackerMoves.mem_explainMoves hr with
                  ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · trivial
                · exact ia_premiseMove
                · trivial
                · trivial
            · refine key _ (fun _ hr => ?_) h
              obtain ⟨_, _, rfl⟩ := AttackerMoves.mem_actionMoves hr
              trivial
          · refine key _ (fun _ hr => ?_) h
            rcases AttackerMoves.mem_supplyMoves hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · trivial
            · exact ia_premiseMove
        · exact key _ (fun _ hr => ia_of_mem_rawAttackerMoves hr) h
      · exact key _ (fun _ hr => ia_of_mem_lastResortMoves hr) h
    · exact key _ (fun _ hr => ia_of_mem_producerMoves hr) h
  · exact key _ (fun _ hr => ia_of_mem_chainMoves hr) h

theorem ia_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry refs D ctx memo next accept) :
    InstanceOK ctx m.1 := by
  unfold deferredMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, InstanceOK ctx r) →
      m ∈ rs.filterMap accept → InstanceOK ctx m.1 := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · split at h
    · split at h
      · exact ia_of_mem_backstopMoves ha h
      · exact key _ (fun _ hr => ia_of_mem_rawAttackerMoves hr) h
    · exact key _ (fun _ hr => ia_of_mem_lastResortMoves hr) h
  · exact key _ (fun _ hr => ia_of_mem_producerMoves hr) h

/-- The substitution the search takes is no instance. -/
theorem ia_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : InstanceOK ctx m.1 := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · split at hx
    · cases hx
    · cases hx; trivial
  · cases hx

/-- The rewriting the search takes is no instance. -/
theorem ia_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : normalizationMove? registry ctx memo next = some m) : InstanceOK ctx m.1 := by
  unfold normalizationMove? at h
  simp only at h
  split at h
  · cases h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  · cases hp
  split at hp
  · split at hp
    · cases hp
    · cases hp; trivial
  · cases hp

/-- **Every instance that `rankedMoves` offers binds slots of observations of the context or
of the formula** (`InstanceOK`), over a carrier without a group or a table of variants: the
tiers that rewrite the context offer a substitution or a rewriting, no instance, the saturation
binds such slots (`ia_of_saturationStep?`), the instance of `⊥` binds none, and every other
generator proposes no instance. -/
theorem instanceOK_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    (hg : registry.theory.groups = []) (hv : registry.theory.variants = [])
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rankedMoves registry refs D ctx memo next) : InstanceOK ctx m.1 := by
  have hacc : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, InstanceOK ctx r) →
      m ∈ rs.filterMap (searchAccept registry refs D next ctx) →
      InstanceOK ctx m.1 :=
    fun rs hrs hm => hrs _ (mem_of_mem_filterMap_searchAccept hm)
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact ia_of_substitutionMove? hm'
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact ia_of_normalizationMove? hm'
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact ia_of_mem_collisionMoves hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact ia_of_mem_eagerMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact ia_of_mem_eagerMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact ia_of_mem_equationMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact ia_of_mem_equationMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact ia_of_saturationStep? hr
  have hchase := hacc (chaseMoves registry refs D ctx memo next)
    fun _ hr => ia_of_mem_chaseMoves hr
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact hchase (List.mem_filter.mp h).1
    · exact hchase (List.mem_filter.mp h).1
  split at h
  · split at h
    · rename_i m' hm'
      rw [groupSolveMove?_eq_none hg] at hm'
      cases hm'
    split at h
    · split at h
      · rename_i m' hm'
        rw [evaluationMove?_eq_none hv] at hm'
        cases hm'
      split at h
      · split at h
        · split at h
          · exact ia_of_mem_deferredMoves (fun _ _ h => searchAccept_fst h) h
          · exact hacc _ (fun _ hr => ia_of_mem_rawAttackerMoves hr) h
        · exact hacc _ (fun _ hr => ia_of_mem_completionMoves hr) h
      · exact hacc _ (fun _ hr => ia_of_mem_lastResortMoves hr) h
    · exact hacc _ (fun _ hr => by rw [variantEquationMoves_eq_nil hv] at hr; cases hr) h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · exact hacc _ (fun _ hr => ia_of_mem_splitEqMoves hr) h
      · exact hacc _ (fun _ hr => ia_of_mem_splitAtomsMoves hr) h
    · exact hchase h


end QuietWalk


/-! ## The leaves the search reaches -/

/-- **Every fact that a leaf the search reaches places in a state is placed** (`FactsPlaced`):
it is a premise of a node at its slot, or the leaf observes a sending (`K`) at its slot, or its
slot is quiet.  This holds over a structural carrier without a group or a table of variants, and
without a source table, from a seed of formulas only, where no context the checker reaches has a
destructor.  A move that does not rewrite the context gives cases with constraints in front of
it: the search's instances bind slots of observations or of the formula
(`QuietWalk.instanceOK_of_mem_rankedMoves`), and every case of every such move keeps the facts
placed (`checkReductionFromR_placed`, `FactsPlaced.append`), with the supply bounding the leaf
(`SearchReachable.bounds`).  A move that rewrites it is a substitution, whose case substitutes
every constraint (`substitute_placed`), or a rewriting into a normal form (`normalize_placed`); a
carrier without a group has no solution in a group. -/
theorem SearchReachable.factsPlaced {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (hT : registry.theory.constructorStructural = true) (hg : registry.theory.groups = [])
    (hv : registry.theory.variants = []) (ht : D.table = []) (hS : D.graphSources = [])
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (hsn : SearchNamesUnprimed registry refs D ctx₀)
    (hseed : ctx₀.formulasOnlyB = true)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) : FactsPlaced l.ctx := by
  induction hl with
  | root => exact factsPlaced_of_formulasOnlyB hseed
  | @step l r cases k c hl' _ hhead hk ih =>
      have hm := List.mem_of_head? hhead
      have hmr : (r, cases) ∈ rankedMoves registry refs D l.ctx l.memo l.next := by
        rw [← AttackerMoves.acceptedMoves_eq_rankedMoves]; exact hm
      have hpr := mem_acceptedMoves_pruned hm
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hpr
      rw [checkReductionFromG_of_nil hS] at hcs
      have hc : c ∈ cs := (List.mem_filter.mp (List.mem_of_getElem? hk)).1
      dsimp only
      cases hnrw : r.rewritesCtx
      · -- the case puts constraints in front of the context
        have hi : InstanceOK l.ctx r :=
          QuietWalk.instanceOK_of_mem_rankedMoves hg hv hmr
        obtain ⟨X, hX, hkq, hp⟩ :=
          checkReductionFromR_placed registry hv refs D ht hl'.bounds ih hnrw hi hcs c hc
        rw [hX]
        exact FactsPlaced.append hl'.bounds ih hkq hp
      · -- the case rewrites the context: a substitution, or a rewriting into a normal form
        cases r <;> simp only [Reduction.rewritesCtx, reduceCtorEq] at hnrw
        case substitute x t =>
          have h' : checkSubstituteReduction registry l.next l.ctx x t = some cs := by
            simpa [checkReductionFromR, checkReductionFrom] using hcs
          exact substitute_placed registry ih h' c hc
        case solveFor a b x t =>
          have h' : checkSolveForReduction registry l.next l.ctx a b x t = some cs := by
            simpa [checkReductionFromR, checkReductionFrom] using hcs
          simp [checkSolveForReduction, hg] at h'
        case normalize p q =>
          have h' : checkNormalizeReduction registry l.next l.ctx p q = some cs := by
            simpa [checkReductionFromR, checkReductionFrom] using hcs
          exact normalize_placed registry hT (hnd _ (hl'.reached hsn))
            (dataConstructorOnly_of_mem_acceptedMoves hm) ih h' c hc

/-! ## What the condition on the steps' instances leaves -/

/-- **A constraint of a leaf that the condition on the steps' instances may report, as far as it
is known**, for the search with the source table `table` and the graph sources `graph`: the
constraint is a fact of no node at its slot (`OfNodeAt`), and it is either a conclusion, or, where
the search has a source table, on the table path or as graph sources (a model's tables reach the
search as graph sources, `SourceEntry.graphSources`), a fact in a state at a slot in the class of
the slot of a node. -/
def NotOfStepLeft (table : List (SourceEntry Sig)) (graph : List (GraphSource Sig)) (ctx : Ctx Sig)
    (c : Constraint Sig) : Prop :=
  ¬OfNodeAt ctx c ∧
    ((∃ F s, c = .factInState F s ∧ (∃ u n, Constraint.node u n ∈ ctx ∧
        classRep (slotClasses (readCtx ctx)) u.val = classRep (slotClasses (readCtx ctx)) s.val) ∧
        (table ≠ [] ∨ graph ≠ [])) ∨
      ∃ F s, c = .conclusionAt F s)

/-- **What the condition on the steps' instances can report at a leaf the search reaches** is a
constraint for which the gap is stated (`NotOfStepLeft`), where every premise the leaf records
loosely is a premise of a node at its slot (`ConsumptionsTied`), and, without a source table and
without graph sources, every fact it places in a state is placed (`FactsPlaced`).  A fact at a
quiet slot is in a class without a node (`QuietSlot.classRep_ne`), and a fact of a node at its
slot is not reported (`notOfStepUnanswered_of_leafFailure`); so without them no fact in a state
is left. -/
theorem notOfStepLeft_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (hT : registry.theory.constructorStructural = true) (hnd : NoDestructor l.ctx)
    (htied : ConsumptionsTied l.ctx)
    (hplaced : D.table = [] → D.graphSources = [] → FactsPlaced l.ctx) {c : Constraint Sig}
    (hf : leafFailure registry refs D lemmas l = .ok (some (.graph (.notOfStep c)))) :
    NotOfStepLeft D.table D.graphSources l.ctx c := by
  have hmem := mem_of_notOfStep hf
  obtain ⟨hno, h | h⟩ := notOfStepUnanswered_of_leafFailure hT hnd htied hf
  · obtain ⟨F, s, rfl, hcls⟩ := h
    refine ⟨hno, .inl ⟨F, s, rfl, hcls, ?_⟩⟩
    by_contra hne
    simp only [ne_eq, not_or, Decidable.not_not] at hne
    rcases hplaced hne.1 hne.2 F s hmem with htie | hq
    · exact absurd htie hno
    · obtain ⟨u, n, hn, hrep⟩ := hcls
      exact absurd hrep (hq.classRep_ne hn)
  · exact ⟨hno, .inr h⟩

end Tamalean.Core.Refutation.Search
