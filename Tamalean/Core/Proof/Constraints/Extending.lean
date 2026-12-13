module

public import Tamalean.Core.Proof.Constraints.ExpandSound
public import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Normalized.ConstraintNormalSound

/-!
# Extending a valuation above a context's supply

The soundness of the checker's reductions is stated in the form that **extends the valuation**:
from valuations `tv`, `iv` under which a context holds, valuations that agree with them below the
context's supply (`Supply`) and under which a case holds.  The reductions take their new
metavariables and slots from the supply up, and the supply bounds the context (`Supply.Bounds`),
so the extension is what their proofs have in hand.

`CaseExtends` says it of a case, a context with its supply: the case's supply is at least the
context's and bounds the case, and the case holds under valuations that agree with the context's
below the context's supply.  A supply only grows, so the agreements compose along a plan
(`CaseExtends.trans`), whatever a reduction drops from its context: a name stays below the
supply when its last occurrence is gone.  A case that adds constraints to the context
(`Supply.case`) is in that form when what it adds holds, under the context's valuations
(`CaseExtends.append`) or under valuations that agree with them below the supply
(`CaseExtends.append_agree`).

That a realized context has a realized case, which is what a refutation needs of a reduction, is a
corollary: a case in the extending form is realized (`CaseExtends.realized`,
`realized_of_caseExtends`).
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem metaCeil_le {ms : List TermMetaId} {b : Nat} (h : ∀ m ∈ ms, m.val < b) :
    metaCeil ms ≤ b := by
  induction ms with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
      show max (a.val + 1) (metaCeil as) ≤ b
      exact Nat.max_le.mpr ⟨h a (List.mem_cons_self ..),
        ih fun m hm => h m (List.mem_cons_of_mem _ hm)⟩

/-- A term ceiling is at most a bound above every metavariable of the context. -/
theorem ctxTermCeil_le_of {ctx : Ctx Sig} {b : Nat}
    (h : ∀ c ∈ ctx, ∀ m ∈ c.termMetas, m.val < b) : ctxTermCeil ctx ≤ b :=
  metaCeil_le fun m hm => by
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
    exact h c hc m hm

/-! ## A supply that bounds a context -/

/-- A supply above every metavariable and every slot of a context bounds it. -/
theorem Supply.Bounds.of_lt {next : Supply} {ctx : Ctx Sig}
    (hT : ∀ c ∈ ctx, ∀ m ∈ c.termMetas, m.val < next.term)
    (hS : ∀ c ∈ ctx, ∀ s ∈ c.timeMetas, s.val < next.slot) : next.Bounds ctx :=
  ⟨ctxTermCeil_le_of hT, ctxSlotCeil_le_of hS⟩

/-- A supply that bounds a context bounds every part of it. -/
theorem Supply.Bounds.of_subset {next : Supply} {ctx ctx' : Ctx Sig} (hnext : next.Bounds ctx)
    (h : ∀ c ∈ ctx', c ∈ ctx) : next.Bounds ctx' :=
  .of_lt (fun c hc _ hm => hnext.term_lt (h c hc) hm) (fun c hc _ hs => hnext.slot_lt (h c hc) hs)

/-- A metavariable of the expansion is below a supply that bounds the context. -/
theorem Supply.Bounds.term_lt_expand {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {c : Constraint Sig} (hc : c ∈ ctx.expand) {m : TermMetaId} (hm : m ∈ c.termMetas) :
    m.val < next.term :=
  Nat.lt_of_lt_of_le (le_ctxTermCeil_of_mem_expand hc hm) hnext.1

/-- A slot of the expansion is below a supply that bounds the context. -/
theorem Supply.Bounds.slot_lt_expand {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {c : Constraint Sig} (hc : c ∈ ctx.expand) {s : TimeMetaId} (hs : s ∈ c.timeMetas) :
    s.val < next.slot :=
  Nat.lt_of_lt_of_le (slot_lt_ctxSlotCeil_expand hc hs) hnext.2

/-- **A constraint of the context holds under valuations that agree below its supply.** -/
theorem holds_of_agree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {tv tv' : Sig.TermValuation} {iv iv' : TimeValuation}
    (htv : ∀ m : TermMetaId, m.val < next.term → tv' m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x)
    {c : Constraint Sig} (hc : c ∈ ctx) (h : c.holds registry dt tv iv π) :
    c.holds registry dt tv' iv' π :=
  (Constraint.holds_congr registry dt iv' c fun m hm => htv m (hnext.term_lt hc hm)).mpr
    ((Constraint.holds_congr_iv registry dt tv c fun x hx => hiv x (hnext.slot_lt hc hx)).mpr h)

/-! ## What a case adds -/

/-- **Over a carrier whose constructors have no equations, a case adds the constraints as
given.** -/
theorem Supply.case_of_structural {T : GTheory Sig} (h : T.constructorStructural = true)
    (next : Supply) (new ctx : Ctx Sig) :
    next.case T new ctx = (next.over new, dropKnownSorts ctx new ++ ctx) := by
  simp only [Supply.case, map_toNormal_of_structural h]

/-- **A case that adds no sort condition adds the constraints, in normal form, as they are.** -/
theorem Supply.case_of_noSort {T : GTheory Sig} {new : Ctx Sig} (h : ∀ c ∈ new, c.isSort = false)
    (next : Supply) (ctx : Ctx Sig) :
    next.case T new ctx = (next.over new, new.map (Constraint.toNormal T) ++ ctx) := by
  simp only [Supply.case]
  rw [dropKnownSorts_of_forall]
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rw [Constraint.isSort_toNormal]
  exact h c₀ hc₀

/-- **A case that adds one constraint other than a sort condition** adds it, in normal form. -/
theorem Supply.case_singleton {T : GTheory Sig} {c : Constraint Sig} (h : c.isSort = false)
    (next : Supply) (ctx : Ctx Sig) :
    next.case T [c] ctx = (next.over [c], c.toNormal T :: ctx) := by
  rw [Supply.case_of_noSort (by simpa using h)]
  rfl

/-- **A constraint of a case that adds `new`** is one of `new` in normal form, or one of the
context. -/
theorem Supply.mem_case {T : GTheory Sig} {next : Supply} {new ctx : Ctx Sig} {x : Constraint Sig}
    (h : x ∈ (next.case T new ctx).2) : (∃ c ∈ new, x = c.toNormal T) ∨ x ∈ ctx := by
  rcases List.mem_append.mp (mem_dropKnownSorts_append.mp h) with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact .inl ⟨c, hc, rfl⟩
  · exact .inr h

/-- **A case has each constraint it adds, in normal form**: one the case drops is a sort
condition the context has already. -/
theorem Supply.mem_case_of_mem {T : GTheory Sig} {next : Supply} {new ctx : Ctx Sig}
    {c : Constraint Sig} (h : c ∈ new) : c.toNormal T ∈ (next.case T new ctx).2 :=
  mem_dropKnownSorts_append.mpr (List.mem_append_left _ (List.mem_map_of_mem h))

/-- A case has its context. -/
theorem Supply.mem_case_of_mem_ctx {T : GTheory Sig} {next : Supply} {new ctx : Ctx Sig}
    {c : Constraint Sig} (h : c ∈ ctx) : c ∈ (next.case T new ctx).2 :=
  List.mem_append_right _ h

/-- **A case that adds `new` holds where `new` and the context do**: what it adds is written in
normal form, which holds where the constraints do (`Constraint.holds_toNormal`). -/
theorem Supply.case_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {new ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hnew : ∀ c ∈ new, c.holds registry dt tv iv π)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ x ∈ (next.case registry.theory new ctx).2, x.holds registry dt tv iv π := fun x hx => by
  rcases Supply.mem_case hx with ⟨c, hc, rfl⟩ | hx
  · exact (Constraint.holds_toNormal registry dt tv iv c).mpr (hnew c hc)
  · exact hctx x hx

/-- **What a case adds holds where it does in normal form**: the constraints of `new`, read off
the case. -/
theorem Supply.case_holds_new {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {new ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : ∀ x ∈ (next.case registry.theory new ctx).2, x.holds registry dt tv iv π) :
    ∀ c ∈ new, c.holds registry dt tv iv π := fun c hc =>
  (Constraint.holds_toNormal registry dt tv iv c).mp (h _ (Supply.mem_case_of_mem hc))

/-- The context's constraints, read off a case that adds constraints to it. -/
theorem Supply.case_holds_ctx {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {new ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : ∀ x ∈ (next.case registry.theory new ctx).2, x.holds registry dt tv iv π) :
    ∀ c ∈ ctx, c.holds registry dt tv iv π := fun c hc => h c (List.mem_append_right _ hc)

/-! ## A case in the extending form -/

/-- **A case in the extending form**, for a context whose supply is `next`: the case's supply is
at least `next` and bounds the case, and the case holds under valuations that agree with `tv` and
`iv` below `next`, with the provider assignment `π`. -/
def CaseExtends (registry : GRuleRegistry Sig) [RegistryCarrier registry] (dt : GDetailedTrace Sig)
    (π : Nat → Nat → Option (Nat × Nat)) (next : Supply) (tv : Sig.TermValuation)
    (iv : TimeValuation) (c : Supply × Ctx Sig) : Prop :=
  next.term ≤ c.1.term ∧ next.slot ≤ c.1.slot ∧ c.1.Bounds c.2 ∧
    ∃ tv' iv', (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x) ∧
      ∀ x ∈ c.2, x.holds registry dt tv' iv' π

/-- A case that adds constraints to the context, and holds whole under valuations that agree
with the context's below its supply, is in the extending form: what it adds is written in normal
form, which holds where the constraints do (`Constraint.holds_toNormal`). -/
theorem CaseExtends.of_agree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx new : Ctx Sig} (hnext : next.Bounds ctx)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : ∃ tv' iv', (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x) ∧
      ∀ x ∈ new ++ ctx, x.holds registry dt tv' iv' π) :
    CaseExtends registry dt π next tv iv (next.case registry.theory new ctx) := by
  obtain ⟨tv', iv', htv, hiv, hall⟩ := h
  exact ⟨(next.le_over new).1, (next.le_over new).2, hnext.case registry.theory new,
    tv', iv', htv, hiv, Supply.case_holds (fun c hc => hall c (List.mem_append_left _ hc))
      fun c hc => hall c (List.mem_append_right _ hc)⟩

/-- **A case in the extending form stays so with the record of an existential of the context
behind what it adds** (`Constraint.solved`): the record means what the existential means, which
holds under the case's valuations as the context's constraints do. -/
theorem CaseExtends.add_solved {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx new : Ctx Sig} (hnext : next.Bounds ctx)
    {tv : Sig.TermValuation} {iv : TimeValuation} {φ : NNFFormula Sig}
    (hm : Constraint.formula φ ∈ ctx)
    (h : CaseExtends registry dt π next tv iv (next.case registry.theory new ctx)) :
    CaseExtends registry dt π next tv iv (next.case registry.theory (new ++ [.solved φ]) ctx) := by
  obtain ⟨-, -, -, tv', iv', htv, hiv, hall⟩ := h
  refine .of_agree hnext ⟨tv', iv', htv, hiv, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact Supply.case_holds_new hall x hx
    · rw [List.mem_singleton.mp hx]
      exact Supply.case_holds_ctx hall (.formula φ) hm
  · exact Supply.case_holds_ctx hall x hx

/-- A case that adds constraints to the context, which hold under valuations that agree with the
context's below its supply, is in the extending form. -/
theorem CaseExtends.append_agree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx new : Ctx Sig} (hnext : next.Bounds ctx)
    {tv tv' : Sig.TermValuation} {iv iv' : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π)
    (htv : ∀ m : TermMetaId, m.val < next.term → tv' m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x)
    (h : ∀ x ∈ new, x.holds registry dt tv' iv' π) :
    CaseExtends registry dt π next tv iv (next.case registry.theory new ctx) :=
  .of_agree hnext ⟨tv', iv', htv, hiv, fun x hx =>
    (List.mem_append.mp hx).elim (h x) fun hx => holds_of_agree hnext htv hiv hx (henv x hx)⟩

/-- A case that adds one constraint to the context, which holds under valuations that agree with
the context's below its supply, is in the extending form. -/
theorem CaseExtends.cons_agree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {c : Constraint Sig}
    {tv tv' : Sig.TermValuation} {iv iv' : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π)
    (htv : ∀ m : TermMetaId, m.val < next.term → tv' m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x)
    (h : c.holds registry dt tv' iv' π) :
    CaseExtends registry dt π next tv iv (next.case registry.theory [c] ctx) :=
  .append_agree hnext henv htv hiv fun x hx => by
    rw [List.mem_singleton.mp hx]; exact h

/-- A case that adds constraints to the context, which hold under the context's valuations, is in
the extending form. -/
theorem CaseExtends.append {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx new : Ctx Sig} (hnext : next.Bounds ctx)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π)
    (h : ∀ x ∈ new, x.holds registry dt tv iv π) :
    CaseExtends registry dt π next tv iv (next.case registry.theory new ctx) :=
  .append_agree hnext henv (fun _ _ => rfl) (fun _ _ => rfl) h

/-- A case that adds one constraint to the context, which holds under the context's valuations,
is in the extending form. -/
theorem CaseExtends.cons {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {c : Constraint Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) (h : c.holds registry dt tv iv π) :
    CaseExtends registry dt π next tv iv (next.case registry.theory [c] ctx) :=
  .cons_agree hnext henv (fun _ _ => rfl) (fun _ _ => rfl) h

/-- **Two extensions compose**: a case in the extending form of a context whose supply is at
least the root's, under valuations that agree with the root's below the root's supply, is in the
extending form of the root. -/
theorem CaseExtends.trans {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next next' : Supply} {c : Supply × Ctx Sig}
    {tv tv₁ : Sig.TermValuation} {iv iv₁ : TimeValuation}
    (hT : next.term ≤ next'.term) (hS : next.slot ≤ next'.slot)
    (htv : ∀ m : TermMetaId, m.val < next.term → tv₁ m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < next.slot → iv₁ x = iv x)
    (h : CaseExtends registry dt π next' tv₁ iv₁ c) :
    CaseExtends registry dt π next tv iv c := by
  obtain ⟨hT', hS', hb, tv₂, iv₂, htv₂, hiv₂, hholds⟩ := h
  exact ⟨Nat.le_trans hT hT', Nat.le_trans hS hS', hb, tv₂, iv₂,
    fun m hm => (htv₂ m (Nat.lt_of_lt_of_le hm hT)).trans (htv m hm),
    fun x hx => (hiv₂ x (Nat.lt_of_lt_of_le hx hS)).trans (hiv x hx), hholds⟩

/-- **A case in the extending form is realized**, with the trace's provider assignment. -/
theorem CaseExtends.realized {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {c : Supply × Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hπ : Providers dt π) (h : CaseExtends registry dt π next tv iv c) :
    CtxRealized registry dt c.2 :=
  let ⟨_, _, _, tv', iv', _, _, h⟩ := h
  ⟨tv', iv', π, hπ, h⟩

/-- **A reduction with a case in the extending form has a realized case**: the soundness of a
reduction as a refutation reads it. -/
theorem realized_of_caseExtends {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {cases : List (Supply × Ctx Sig)} {tv : Sig.TermValuation}
    {iv : TimeValuation} (hπ : Providers dt π)
    (h : ∃ c ∈ cases, CaseExtends registry dt π next tv iv c) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨c, hmem, h⟩ := h
  ⟨c, hmem, h.realized hπ⟩

/-- **A case that is realized and bounded by its supply**: what the soundness of a plan carries
from a reduction to the next, of a case that the sources' certificate realizes by some
valuation. -/
theorem CaseExtends.bounds_realized {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {c : Supply × Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hπ : Providers dt π) (h : CaseExtends registry dt π next tv iv c) :
    c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 :=
  ⟨h.2.2.1, h.realized hπ⟩

/-- A case of a reduction, among the contexts of its cases. -/
theorem mem_caseCtxs {cases : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig} (h : c ∈ cases) :
    c.2 ∈ caseCtxs cases :=
  List.mem_map.mpr ⟨c, h, rfl⟩

/-- A realized case of a reduction is a realized context among the contexts of its cases. -/
theorem realized_caseCtxs {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {cases : List (Supply × Ctx Sig)} {ctxs : List (Ctx Sig)} (hctxs : caseCtxs cases = ctxs)
    (h : ∃ c ∈ cases, CtxRealized registry dt c.2) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨c, hmem, hreal⟩ := h
  ⟨c.2, hctxs ▸ mem_caseCtxs hmem, hreal⟩

/-- The slot `⟨next.slot⟩`, set to `j`, leaves every slot below the supply alone. -/
theorem set_next_agree (next : Supply) (iv : TimeValuation) (j : Nat) :
    ∀ x : TimeMetaId, x.val < next.slot → iv.set ⟨next.slot⟩ j x = iv x := by
  intro x hx
  have hne : x ≠ ⟨next.slot⟩ := fun h => by
    rw [h] at hx
    exact Nat.lt_irrefl _ hx
  simp [TimeValuation.set, hne]

end Tamalean.Core.Refutation.Checker
