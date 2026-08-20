import TamaleanCore.DHNormalizeSpec
import TamaleanCore.EqTheoryObstacles

/-!
# Routing a backward search modulo DH: where matching still determines the valuation

`EqTheoryObstacles.eval_determines_fails` shows that under normalized semantics the
matcher stops determining the valuation, so a backward search cannot invert blindly.
It does not follow that it cannot invert at all: the ambiguity is **positional**.

`Determinate` is the decidable criterion, and `evalN_determines` is the replacement for
`Determinacy.eval_determines` that holds wherever it does.  Only one shape is rejected —
an `exp` whose *base* could itself be a tower, which is exactly `key = Y^x`.  Everything
else, including `"g"^x`, is determinate, because normalization merges exponents only
into a spine and there is no spine to merge into.

This is the mechanism behind option (1), *route rather than guess*: a source refinement
that steers the search to determinate positions costs nothing, and that is what
`dh.spthy`'s `types [sources]` lemma is telling Tamarin to do.

The other half, option (2) *delay rather than enumerate*, is `MatchesN`: the equation a
match yields when it cannot pin.  `matchesN_determines` is the bridge — at a determinate
position the delayed form is already solved, so the two options compose rather than
compete, and enumeration is needed only where a carried equation must be solved.

**Not yet wired**, and two things about the wiring are worth recording, because both
were surprises when the code was actually read.

*No new constraint is needed.*  `Constraint.eqTerm` already exists as
`.formula (.atom true (.mEq a b))`, and `TraceFormula.lean` already documents `mEq` as
"syntactic for now; `=E` once the term theory is …".  The delayed match is representable
today; it *becomes* `=E` the moment evaluation normalizes.

*The normalizer belongs at fact level, not term level.*  Every trace term is built at
one of three definitions — `GStep.premise`, `.label`, `.conclusion` — so that is the
choke point.  But a normalizer derived from a term normalizer by mapping over a fact's
arguments is **not** definitionally the identity when the term normalizer is
(`List.map id args = args` is a theorem, not `rfl`), which would put a rewrite obligation
in front of every generic lemma about steps.  A fact-level field with default
`fun f => f` is definitionally the identity, so protocols with no theory pay nothing —
in proof obligations as well as in time.  Concrete goals are unaffected either way, since
`List.map id` on a literal list computes; it is only the generic lemmas that would have
needed the rewrite.
-/

namespace TamaleanCore.DH

open TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- The head shape `canonTop` leaves alone. -/
theorem not_expApp_func (exp f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = exp ∧ args.length = 2)) : ¬ Fix.IsExpApp exp (GTerm.func f args) := by
  by_cases hlen : args.length = 2
  · exact Fix.not_expApp_of_ne (fun hfe => h ⟨hfe, hlen⟩)
  · exact Fix.not_expApp_of_len hlen

theorem canonTop_id (exp f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = exp ∧ args.length = 2)) :
    canonTop exp (GTerm.func f args) = GTerm.func f args := by
  by_cases hlen : args.length = 2
  · have hf : f ≠ exp := fun hfe => h ⟨hfe, hlen⟩
    match args, hlen with
    | [a, b], _ => exact Fix.canonTop_ne exp f hf a b
  · exact Fix.canonTop_len exp f args hlen

/-- Away from a binary `exp`, `dhNorm` is argument-wise — hence injective there. -/
theorem dhNorm_func_id (exp f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = exp ∧ args.length = 2)) :
    dhNorm exp (GTerm.func f args) = .func f (args.map (dhNorm exp)) := by
  have h' : ¬ (f = exp ∧ (dhNormList exp args).length = 2) := by
    intro hc; exact h ⟨hc.1, by simpa [Fix.dhNormList_eq] using hc.2⟩
  rw [dhNorm, canonTop_id exp f _ h', Fix.dhNormList_eq]

/-- Normalizing preserves "is not a binary `exp` application". -/
theorem not_expApp_dhNorm (exp : TSig.FunSym) {t : GTerm TSig}
    (h : ¬ Fix.IsExpApp exp t) : ¬ Fix.IsExpApp exp (dhNorm exp t) := by
  cases t with
  | fresh n => simp only [dhNorm]; exact Fix.not_expApp_fresh n
  | const s => simp only [dhNorm]; exact Fix.not_expApp_const s
  | func f args =>
      have hcond : ¬ (f = exp ∧ args.length = 2) := by
        intro hc
        obtain ⟨rfl, hlen⟩ := hc
        exact h (match args, hlen with | [a, b], _ => ⟨a, b, rfl⟩)
      rw [dhNorm_func_id exp f args hcond]
      exact not_expApp_func exp f _ (by
        intro hc; exact hcond ⟨hc.1, by simpa using hc.2⟩)

/-- **The key step.**  When the base cannot itself be an `exp` tower, normalization
merges nothing, so it is argument-wise on `exp` too — and therefore injective. -/
theorem dhNorm_exp_of_base (exp : TSig.FunSym) (A B : GTerm TSig)
    (h : ¬ Fix.IsExpApp exp (dhNorm exp A)) :
    dhNorm exp (GTerm.func exp [A, B]) = .func exp [dhNorm exp A, dhNorm exp B] := by
  rw [dhNorm, Fix.dhNormList_eq]
  simp only [List.map_cons, List.map_nil]
  rw [Fix.canonTop_exp, Fix.spineOf_of_not_expApp _ h]
  rfl


/-- A pattern no instance of which can have a binary `exp` at the top.  A metavariable
fails it: it could be instantiated to anything. -/
def NoExpTop (exp : TSig.FunSym) : GTermPattern TSig → Bool
  | .metaVar _ => false
  | .concrete (.func f args) => !(decide (f = exp) && decide (args.length = 2))
  | .concrete _ => true
  | .func f args => !(decide (f = exp) && decide (args.length = 2))

mutual
/-- **The routing criterion.**  Positions where normalization cannot merge exponents,
so that matching still determines the valuation.  The only rejected shape is an `exp`
whose base could itself be a tower — which is exactly `key = Y^x`. -/
def Determinate (exp : TSig.FunSym) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete _ => true
  | .func f [a, b] =>
      if f = exp then NoExpTop exp a && Determinate exp a && Determinate exp b
      else Determinate exp a && Determinate exp b
  | .func _ args => DeterminateList exp args
def DeterminateList (exp : TSig.FunSym) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => Determinate exp p && DeterminateList exp ps
end

/-- Pointwise extraction from an equality of mapped lists. -/
theorem map_eq_pointwise {α β : Type _} {f g : α → β} :
    ∀ (l : List α), l.map f = l.map g → ∀ a ∈ l, f a = g a
  | [], _, _, ha => by simp at ha
  | x :: xs, h, a, ha => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact h.1
      · exact map_eq_pointwise xs h.2 a hmem

theorem noExpTop_sound (exp : TSig.FunSym) {p : GTermPattern TSig}
    (h : NoExpTop exp p = true) (v : TermValuation TSig) :
    ¬ Fix.IsExpApp exp (dhNorm exp (p.eval v)) := by
  refine not_expApp_dhNorm exp ?_
  cases p with
  | metaVar id => simp [NoExpTop] at h
  | concrete t =>
      cases t with
      | fresh n => exact Fix.not_expApp_fresh n
      | const s => exact Fix.not_expApp_const s
      | func f args =>
          simp only [NoExpTop, Bool.not_eq_true', Bool.and_eq_false_imp,
            decide_eq_true_eq, decide_eq_false_iff_not] at h
          exact not_expApp_func exp f args (fun hc => absurd hc.2 (h hc.1))
  | func f args =>
      simp only [NoExpTop, Bool.not_eq_true', Bool.and_eq_false_imp,
        decide_eq_true_eq, decide_eq_false_iff_not] at h
      rw [GTermPattern.eval_func]
      refine not_expApp_func exp f _ (fun hc => ?_)
      exact absurd (by simpa [GTermPattern.evalList_eq] using hc.2) (h hc.1)


theorem determinateList_mem (exp : TSig.FunSym) :
    ∀ {l : List (GTermPattern TSig)}, DeterminateList exp l = true →
      ∀ q ∈ l, Determinate exp q = true
  | [], _, _, hq => by simp at hq
  | x :: xs, h, q, hq => by
      simp only [DeterminateList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact h.1
      · exact determinateList_mem exp h.2 q hmem

theorem determinate_args (exp : TSig.FunSym) {f : TSig.FunSym}
    {args : List (GTermPattern TSig)} (h : Determinate exp (.func f args) = true) :
    ∀ q ∈ args, Determinate exp q = true := by
  match args with
  | [a, b] =>
      by_cases hf : f = exp
      · simp only [Determinate, if_pos hf, Bool.and_eq_true] at h
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact h.1.2
        · rcases List.mem_cons.mp hq' with rfl | hq'' 
          · exact h.2
          · simp at hq''
      · simp only [Determinate, if_neg hf, Bool.and_eq_true] at h
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact h.1
        · rcases List.mem_cons.mp hq' with rfl | hq''
          · exact h.2
          · simp at hq''
  | [] => intro q hq; simp at hq
  | [a] => simpa only [Determinate, DeterminateList, Bool.and_eq_true, and_true]
      using determinateList_mem exp (l := [a]) (by simpa [Determinate] using h)
  | a :: b :: c :: rest =>
      exact determinateList_mem exp (by simpa [Determinate] using h)

/-- At a determinate position, normalized evaluation is argument-wise. -/
theorem evalN_func_pointwise (exp : TSig.FunSym) {f : TSig.FunSym}
    {args : List (GTermPattern TSig)} {v₁ v₂ : TermValuation TSig}
    (hdet : Determinate exp (.func f args) = true)
    (heq : dhNorm exp ((GTermPattern.func f args).eval v₁)
      = dhNorm exp ((GTermPattern.func f args).eval v₂)) :
    ∀ q ∈ args, dhNorm exp (q.eval v₁) = dhNorm exp (q.eval v₂) := by
  simp only [GTermPattern.eval_func] at heq
  by_cases hshape : f = exp ∧ args.length = 2
  · obtain ⟨hf, hlen⟩ := hshape
    match args, hlen with
    | [a, b], _ =>
        simp only [Determinate, if_pos hf, Bool.and_eq_true] at hdet
        rw [hf] at heq
        simp only [List.map_cons, List.map_nil] at heq
        rw [dhNorm_exp_of_base exp _ _ (noExpTop_sound exp hdet.1.1 v₁),
          dhNorm_exp_of_base exp _ _ (noExpTop_sound exp hdet.1.1 v₂)] at heq
        simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at heq
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact heq.1
        · rcases List.mem_cons.mp hq' with rfl | hq''
          · exact heq.2
          · simp at hq''
  · rw [dhNorm_func_id exp f _ (by simpa using hshape),
      dhNorm_func_id exp f _ (by simpa using hshape)] at heq
    simp only [GTerm.func.injEq, true_and, List.map_map] at heq
    exact map_eq_pointwise args heq

/-- **Determinacy, modulo the DH theory, at determinate positions.**  The replacement
for `Determinacy.eval_determines`: it is false in general (see
`EqTheoryObstacles.eval_determines_fails`), but it holds wherever `Determinate` does —
which is where a routed backward search inverts. -/
theorem evalN_determines (exp : TSig.FunSym) {v₁ v₂ : TermValuation TSig}
    (h₁ : ∀ id, dhNorm exp (v₁ id) = v₁ id) (h₂ : ∀ id, dhNorm exp (v₂ id) = v₂ id) :
    ∀ (p : GTermPattern TSig), Determinate exp p = true →
      dhNorm exp (p.eval v₁) = dhNorm exp (p.eval v₂) →
      ∀ id ∈ p.metas, v₁ id = v₂ id := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar j =>
      intro _ heq id hid
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hid
      subst hid
      simp only [GTermPattern.eval_metaVar] at heq
      exact ((h₁ id).symm.trans heq).trans (h₂ id)
  | concrete t => intro _ _ id hid; simp [GTermPattern.metas_concrete] at hid
  | func f args ih =>
      intro hdet heq id hid
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hid
      obtain ⟨q, hq, hqid⟩ := hid
      exact ih q hq (determinate_args exp hdet q hq)
        (evalN_func_pointwise exp hdet heq q hq) id hqid

/-! ## The delayed form, and how the two options meet -/

/-- **Option (2)'s constraint.**  What a match yields when it cannot pin the valuation:
the pattern, normalized at the step's own valuation, equals the observed term.  This is
always available — it is just what matching means — and carrying it loses nothing. -/
def MatchesN (exp : TSig.FunSym) (p : GTermPattern TSig) (v : TermValuation TSig)
    (k : GTerm TSig) : Prop :=
  dhNorm exp (p.eval v) = dhNorm exp k

/-- **The two options compose.**  At a determinate position the carried equation is
already solved: any two runs explaining the same observation through that pattern agree
on its metavariables.  So routing (1) is not an alternative to delaying (2) — it is what
keeps (2)'s constraints in solved form, and enumeration is needed only where a carried
equation must actually be solved. -/
theorem matchesN_determines (exp : TSig.FunSym) {p : GTermPattern TSig}
    {v₁ v₂ : TermValuation TSig} {k : GTerm TSig}
    (h₁ : ∀ id, dhNorm exp (v₁ id) = v₁ id) (h₂ : ∀ id, dhNorm exp (v₂ id) = v₂ id)
    (hdet : Determinate exp p = true)
    (m₁ : MatchesN exp p v₁ k) (m₂ : MatchesN exp p v₂ k) :
    ∀ id ∈ p.metas, v₁ id = v₂ id :=
  evalN_determines exp h₁ h₂ p hdet (m₁.trans m₂.symm)

end TamaleanCore.DH
