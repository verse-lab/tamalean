import Tamalean.Core.Proof.Constraints.ExpandSound

/-!
# Extending a valuation above a context's ceilings

The soundness of the checker's reductions is stated in the form that **extends the valuation**:
from valuations `tv`, `iv` under which a context holds, valuations that agree with them below the
context's ceilings (`ctxTermCeil`, `ctxSlotCeil`) and under which a case holds.  The reductions
take their new metavariables and slots from the ceilings up, so the extension is what their proofs
have in hand.

Along a plan the agreements compose when every case has ceilings at least its context's
(`CaseExtends.trans`): a case that keeps every constraint of the context does
(`ctxTermCeil_le_of_subset`, `ctxSlotCeil_le_of_subset`).  `CaseExtends` says both of a case: its
ceilings are at least the context's, and it holds under valuations that agree with the context's
below the context's ceilings.  A case with every constraint of the context that holds under the
context's own valuations is one (`CaseExtends.of_holds`).

That a realized context has a realized case, which is what a refutation needs of a reduction, is a
corollary: a case in the extending form is realized (`CaseExtends.realized`,
`realized_of_caseExtends`).
-/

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

/-- **A context with every constraint of another has its term ceiling at least the other's.** -/
theorem ctxTermCeil_le_of_subset {ctx ctx' : Ctx Sig} (h : ∀ c ∈ ctx, c ∈ ctx') :
    ctxTermCeil ctx ≤ ctxTermCeil ctx' :=
  ctxTermCeil_le_of fun c hc _ hm => le_ctxTermCeil_of_mem (h c hc) hm

/-- **A context with every constraint of another has its slot ceiling at least the other's.** -/
theorem ctxSlotCeil_le_of_subset {ctx ctx' : Ctx Sig} (h : ∀ c ∈ ctx, c ∈ ctx') :
    ctxSlotCeil ctx ≤ ctxSlotCeil ctx' :=
  ctxSlotCeil_le_of fun c hc _ hs => slot_lt_ctxSlotCeil (h c hc) hs

/-! ## A supply that bounds a context -/

/-- A supply above every metavariable and every slot of a context bounds it. -/
theorem Supply.Bounds.of_lt {next : Supply} {ctx : Ctx Sig}
    (hT : ∀ c ∈ ctx, ∀ m ∈ c.termMetas, m.val < next.term)
    (hS : ∀ c ∈ ctx, ∀ s ∈ c.timeMetas, s.val < next.slot) : next.Bounds ctx :=
  ⟨ctxTermCeil_le_of hT, ctxSlotCeil_le_of hS⟩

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

/-- **A supply that bounds a context bounds its source view**: the constraints of the source view
are those of the context and of its expansion. -/
theorem Supply.Bounds.sourceView {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) :
    next.Bounds ctx.sourceView :=
  .of_lt
    (fun _ hc _ hm =>
      (Ctx.mem_sourceView hc).elim (hnext.term_lt_expand · hm) (hnext.term_lt · hm))
    (fun _ hc _ hs =>
      (Ctx.mem_sourceView hc).elim (hnext.slot_lt_expand · hs) (hnext.slot_lt · hs))

/-- **A case that holds under the context's valuations extends them**: with the same ones. -/
theorem extends_of_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx ctx' : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : ∀ x ∈ ctx', x.holds registry dt tv iv π) :
    ∃ tv' iv', (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ ctx', x.holds registry dt tv' iv' π :=
  ⟨tv, iv, fun _ _ => rfl, fun _ _ => rfl, h⟩

/-- **A constraint of the context holds under valuations that agree below its ceilings.** -/
theorem holds_of_agree {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv tv' : Sig.TermValuation} {iv iv' : TimeValuation}
    (htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x)
    {c : Constraint Sig} (hc : c ∈ ctx) (h : c.holds registry dt tv iv π) :
    c.holds registry dt tv' iv' π :=
  (Constraint.holds_congr registry dt iv' c fun m hm =>
      htv m (le_ctxTermCeil_of_mem hc hm)).mpr
    ((Constraint.holds_congr_iv registry dt tv c fun x hx =>
      hiv x (slot_lt_ctxSlotCeil hc hx)).mpr h)

/-- **A case in the extending form**: its ceilings are at least those of the context `ctx`, and
it holds under valuations that agree with `tv` and `iv` below the context's ceilings, with the
provider assignment `π`. -/
def CaseExtends (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (π : Nat → Nat → Option (Nat × Nat)) (ctx : Ctx Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) (ctx' : Ctx Sig) : Prop :=
  ctxTermCeil ctx ≤ ctxTermCeil ctx' ∧ ctxSlotCeil ctx ≤ ctxSlotCeil ctx' ∧
    ∃ tv' iv', (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ ctx', x.holds registry dt tv' iv' π

/-- A case with every constraint of the context, which holds under valuations that agree with
the context's below its ceilings, is in the extending form. -/
theorem CaseExtends.of_subset {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx ctx' : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hsub : ∀ c ∈ ctx, c ∈ ctx')
    (h : ∃ tv' iv', (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ ctx', x.holds registry dt tv' iv' π) :
    CaseExtends registry dt π ctx tv iv ctx' :=
  ⟨ctxTermCeil_le_of_subset hsub, ctxSlotCeil_le_of_subset hsub, h⟩

/-- A case with every constraint of the context, which holds under the context's valuations, is
in the extending form. -/
theorem CaseExtends.of_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx ctx' : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hsub : ∀ c ∈ ctx, c ∈ ctx') (h : ∀ x ∈ ctx', x.holds registry dt tv iv π) :
    CaseExtends registry dt π ctx tv iv ctx' :=
  .of_subset hsub (extends_of_holds h)

/-- A case `new ++ ctx` whose new constraints hold under the context's valuations is in the
extending form. -/
theorem CaseExtends.append {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx new : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π)
    (h : ∀ x ∈ new, x.holds registry dt tv iv π) :
    CaseExtends registry dt π ctx tv iv (new ++ ctx) :=
  .of_holds (fun _ hc => List.mem_append_right _ hc) fun x hx =>
    (List.mem_append.mp hx).elim (h x) (henv x)

/-- A case `c :: ctx` whose new constraint holds under the context's valuations is in the
extending form. -/
theorem CaseExtends.cons {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {c : Constraint Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) (h : c.holds registry dt tv iv π) :
    CaseExtends registry dt π ctx tv iv (c :: ctx) :=
  CaseExtends.append (new := [c]) henv fun x hx => by
    rw [List.mem_singleton.mp hx]; exact h

/-- A case `new ++ ctx` whose new constraints hold under valuations that agree with the
context's below its ceilings is in the extending form. -/
theorem CaseExtends.append_agree {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx new : Ctx Sig} {tv tv' : Sig.TermValuation} {iv iv' : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π)
    (htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x)
    (h : ∀ x ∈ new, x.holds registry dt tv' iv' π) :
    CaseExtends registry dt π ctx tv iv (new ++ ctx) :=
  .of_subset (fun _ hc => List.mem_append_right _ hc) ⟨tv', iv', htv, hiv, fun x hx =>
    (List.mem_append.mp hx).elim (h x) fun hx => holds_of_agree htv hiv hx (henv x hx)⟩

/-- A case `c :: ctx` whose new constraint holds under valuations that agree with the context's
below its ceilings is in the extending form. -/
theorem CaseExtends.cons_agree {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {c : Constraint Sig} {tv tv' : Sig.TermValuation} {iv iv' : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π)
    (htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x)
    (h : c.holds registry dt tv' iv' π) :
    CaseExtends registry dt π ctx tv iv (c :: ctx) :=
  CaseExtends.append_agree (new := [c]) henv htv hiv fun x hx => by
    rw [List.mem_singleton.mp hx]; exact h

/-- **Two extensions compose**: a case in the extending form of a context whose ceilings are at
least the root's, under valuations that agree with the root's below the root's ceilings, is in
the extending form of the root. -/
theorem CaseExtends.trans {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx ctx' ctx'' : Ctx Sig} {tv tv₁ : Sig.TermValuation} {iv iv₁ : TimeValuation}
    (hT : ctxTermCeil ctx ≤ ctxTermCeil ctx') (hS : ctxSlotCeil ctx ≤ ctxSlotCeil ctx')
    (htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv₁ m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv₁ x = iv x)
    (h : CaseExtends registry dt π ctx' tv₁ iv₁ ctx'') :
    CaseExtends registry dt π ctx tv iv ctx'' := by
  obtain ⟨hT', hS', tv₂, iv₂, htv₂, hiv₂, hholds⟩ := h
  exact ⟨Nat.le_trans hT hT', Nat.le_trans hS hS', tv₂, iv₂,
    fun m hm => (htv₂ m (Nat.lt_of_lt_of_le hm hT)).trans (htv m hm),
    fun x hx => (hiv₂ x (Nat.lt_of_lt_of_le hx hS)).trans (hiv x hx), hholds⟩

/-- **A case in the extending form is realized**, with the trace's provider assignment. -/
theorem CaseExtends.realized {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx ctx' : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation} (hπ : Providers dt π)
    (h : CaseExtends registry dt π ctx tv iv ctx') : CtxRealized registry dt ctx' :=
  let ⟨_, _, tv', iv', _, _, h⟩ := h
  ⟨tv', iv', π, hπ, h⟩

/-- **A reduction with a case in the extending form has a realized case**: the soundness of a
reduction as a refutation reads it. -/
theorem realized_of_caseExtends {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {ctxs : List (Ctx Sig)} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hπ : Providers dt π) (h : ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx') :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨ctx', hmem, h⟩ := h
  ⟨ctx', hmem, h.realized hπ⟩

/-- The slot `⟨ctxSlotCeil ctx⟩`, set to `j`, leaves every slot below the ceiling alone. -/
theorem set_ceil_agree (ctx : Ctx Sig) (iv : TimeValuation) (j : Nat) :
    ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv.set ⟨ctxSlotCeil ctx⟩ j x = iv x := by
  intro x hx
  have hne : x ≠ ⟨ctxSlotCeil ctx⟩ := fun h => by
    rw [h] at hx
    exact Nat.lt_irrefl _ hx
  simp [TimeValuation.set, hne]

end Tamalean.Core.Refutation.Checker
