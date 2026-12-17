module

public import Tamalean.Metatheory.Theory.NamesKept
public import Tamalean.Metatheory.Normalized.NodeNormalSound
public import Tamalean.Metatheory.Normalized.Constructible
public import Tamalean.Metatheory.Search.GraphProgress
public import Tamalean.Metatheory.Search.EquationMoves
public import Tamalean.Metatheory.Search.MatchModuloShapes

/-!
# The value of a variable in a normal form

The walk behind a `KD` of a message variable (`VariableWalk`) follows a variable `?m` back
through the facts a leaf links: an edge joins a conclusion and a premise that are one fact modulo
the theory, two nodes of one class have instances equal modulo the theory, and a logged `KU` is a
step's action modulo the theory.  Over a carrier whose constructors have equations these are not
one pattern: `exp(exp('g', ?a), ?b)` and `exp('g', ?a * ?b)` are one value.  So the walk reads
what survives normalization: `?m` is **carried** by a pattern `p` where it is a metavariable of
the open normal form of `p` (`Carries`, `normPat`), which depends only on the value of `p` modulo
the theory (`Carries.of_evalT`).

What the walk needs of the carrier:

* a carried metavariable is one of the pattern's own (`Carries.mem_metas`), where normalization
  invents no name (`GTheory.NamesKept`);
* at an argument-wise head, one of the arguments carries it (`carries_func_argwise`);
* a conclusion of a rule whose metavariables lie in subterms its premises keep
  (`GProtocolRule.argwiseGrounded`) carries it only through such a subterm
  (`Carries.covered`), and a premise carries what a subterm it keeps carries
  (`Carries.of_argwiseSubterms`): below a symbol of the gate the subterm's normal form is a
  subterm of the premise's, and below the carrier's union its elements are the union's;
* the engine reads a term without destructors in its open normal form
  (`normNodeTerm_eq_normPat`), where normalization invents no name and keeps the shape of
  constructor terms (`GTheory.ConstructionLaws`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The normalizer's atom of a metavariable -/

/-- The normalizer's atom that encodes the metavariable `m` (`GTermPattern.encode`). -/
abbrev metaAtom (m : TermMetaId) : Sig.GTerm := .fresh (OpenAtom.metaVar m.val).toNat

/-- A fresh atom is a subterm of a fresh atom only where they are one. -/
theorem fresh_subterm_fresh {a b : Nat} :
    (GTerm.fresh a : Sig.GTerm).IsSubterm (.fresh b) ↔ a = b := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .refl _

/-- A fresh atom is no subterm of a public name. -/
theorem not_fresh_subterm_const {a : Nat} {c : String} :
    ¬ (GTerm.fresh a : Sig.GTerm).IsSubterm (.const c) := by
  intro h
  cases h

/-- A fresh atom is a subterm of an application exactly where it is one of an argument. -/
theorem fresh_subterm_func {a : Nat} {f : Sig.FunSym} {args : List Sig.GTerm} :
    (GTerm.fresh a : Sig.GTerm).IsSubterm (.func f args) ↔
      ∃ x ∈ args, (GTerm.fresh a : Sig.GTerm).IsSubterm x := by
  constructor
  · exact GTerm.IsSubterm.fresh_func
  · rintro ⟨x, hx, h⟩
    exact .func hx h

/-- **A metavariable of a pattern is one whose atom its encoding has.** -/
theorem mem_metas_iff_encode {m : TermMetaId} :
    ∀ p : Sig.GTermPattern, m ∈ p.metas ↔ (metaAtom m : Sig.GTerm).IsSubterm p.encode := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar k =>
      simp only [GTermPattern.metas_metaVar, List.mem_singleton, metaAtom, GTermPattern.encode,
        fresh_subterm_fresh]
      constructor
      · rintro rfl; rfl
      · intro h
        have := congrArg OpenAtom.ofNat h
        simp only [OpenAtom.ofNat_toNat, OpenAtom.metaVar.injEq] at this
        cases m; cases k; simp_all
  | fresh k =>
      simp only [GTerm.metas, List.not_mem_nil, false_iff, metaAtom, GTermPattern.encode,
        fresh_subterm_fresh]
      intro h
      have := congrArg OpenAtom.ofNat h
      simp only [OpenAtom.ofNat_toNat, reduceCtorEq] at this
  | const c =>
      simp only [GTerm.metas, List.not_mem_nil, false_iff, GTermPattern.encode]
      exact not_fresh_subterm_const
  | func f args ih =>
      rw [GTermPattern.metas_func, GTermPattern.encode_func, fresh_subterm_func]
      simp only [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨a, ha, hm⟩
        exact ⟨_, ⟨a, ha, rfl⟩, (ih a ha).mp hm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, hm⟩
        exact ⟨a, ha, (ih a ha).mpr hm⟩

/-! ## Carried metavariables -/

/-- **The pattern `p` carries the metavariable `m`**: `m` is a metavariable of its open normal
form (`normPat`), what survives of `p` modulo the theory. -/
def Carries (T : GTheory Sig) (m : TermMetaId) (p : Sig.GTermPattern) : Prop :=
  m ∈ (normPat T p).metas

/-- A pattern carries `m` where `m`'s atom is in its normalized encoding. -/
theorem carries_iff {T : GTheory Sig} {m : TermMetaId} {p : Sig.GTermPattern} :
    Carries T m p ↔ (metaAtom m : Sig.GTerm).IsSubterm (T.normTerm p.encode) := by
  unfold Carries normPat
  rw [mem_metas_iff_encode, GTermPattern.encode_decode]

/-- **Two patterns of one value modulo the theory carry the same metavariables.** -/
theorem Carries.of_evalT {T : GTheory Sig} {m : TermMetaId} {p q : Sig.GTermPattern}
    (h : ∀ θ, p.evalT T θ = q.evalT T θ) (hc : Carries T m p) : Carries T m q := by
  unfold Carries at hc ⊢
  rwa [← normPat_eq_of_openEq (SolvedForm.openEq_of_evalT_eq h)]

/-- The open normal form of a metavariable is the metavariable. -/
theorem normPat_metaVar (T : GTheory Sig) (k : TermMetaId) :
    normPat T (.metaVar k : Sig.GTermPattern) = .metaVar k := by
  unfold normPat
  simp only [GTermPattern.encode, T.atomsFixed.1, GTermPattern.decode, GTermPattern.decodeAtom,
    OpenAtom.ofNat_toNat]

/-- **A metavariable carries exactly itself.** -/
theorem carries_metaVar {T : GTheory Sig} {m k : TermMetaId} :
    Carries T m (.metaVar k) ↔ m = k := by
  unfold Carries
  rw [normPat_metaVar]
  simp

/-- A name carries no metavariable. -/
theorem not_carries_fresh {T : GTheory Sig} {m : TermMetaId} {n : Nat} :
    ¬ Carries T m (.fresh n) := by
  rw [carries_iff]
  simp only [GTermPattern.encode, T.atomsFixed.1, metaAtom, fresh_subterm_fresh]
  intro h
  have := congrArg OpenAtom.ofNat h
  simp only [OpenAtom.ofNat_toNat, reduceCtorEq] at this

theorem not_carries_const {T : GTheory Sig} {m : TermMetaId} {c : String} :
    ¬ Carries T m (.const c) := by
  rw [carries_iff]
  simp only [GTermPattern.encode, T.atomsFixed.2]
  exact not_fresh_subterm_const

/-- **A pattern without destructors carries only its own metavariables**, over a carrier that
invents no name. -/
theorem Carries.mem_metas {T : GTheory Sig} (hK : T.NamesKept) {m : TermMetaId}
    {p : Sig.GTermPattern} (hco : p.constructorOnly = true) (h : Carries T m p) : m ∈ p.metas := by
  rw [carries_iff] at h
  rw [mem_metas_iff_encode]
  exact hK.fresh_subterm _ (encode_constructorOnly p hco) h

/-- **At an argument-wise head, a pattern carries what one of its arguments carries.** -/
theorem carries_func_argwise {T : GTheory Sig} {m : TermMetaId} {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (hf : T.argwise f = true) :
    Carries T m (.func f args) ↔ ∃ a ∈ args, Carries T m a := by
  rw [carries_iff, GTermPattern.encode_func, T.argwise_sound f hf, fresh_subterm_func]
  simp only [List.map_map, List.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, carries_iff.mpr h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, carries_iff.mp h⟩

/-- **A pattern covered by kept subterms carries a metavariable through one of them**
(`GTermPattern.coveredBy`): the pattern is kept, or an application whose normal form has the
metavariable's atom only where an argument's has it, since normalization invents no name; an atom
carries nothing. -/
theorem Carries.covered {T : GTheory Sig} (hK : T.NamesKept) {m : TermMetaId}
    {keep : Sig.GTermPattern → Bool} {τ : TermMetaId → Sig.GTermPattern} :
    ∀ C : Sig.GTermPattern, (C.subst τ).constructorOnly = true → C.coveredBy keep = true →
      Carries T m (C.subst τ) → ∃ q, keep q = true ∧ Carries T m (q.subst τ) := by
  intro C
  induction C using GTermPattern.inductionOn with
  | metaVar y => intro _ hcov hc; exact ⟨.metaVar y, hcov, hc⟩
  | fresh n => intro _ _ hc; exact absurd hc not_carries_fresh
  | const c => intro _ _ hc; exact absurd hc not_carries_const
  | func f args ih =>
      intro hco hcov hc
      rw [GTermPattern.coveredBy_func, Bool.or_eq_true] at hcov
      rcases hcov with hkeep | hcov
      · exact ⟨_, hkeep, hc⟩
      rw [List.all_eq_true] at hcov
      rw [GTermPattern.subst_func] at hco hc
      rw [carries_iff, GTermPattern.encode_func] at hc
      have hco' := encode_constructorOnly _ hco
      rw [GTermPattern.encode_func] at hco'
      obtain ⟨x, hx, hsub⟩ := hK.fresh f _ hco' _ hc
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      exact ih a ha (hco.2 _ (List.mem_map_of_mem ha)) (hcov a ha) (carries_iff.mpr hsub)

/-- **A pattern carries what a subterm it keeps carries** (`GTermPattern.argwiseSubterms` at the
symbols `GTheory.keptAt` admits): below a symbol of the gate the subterm's normal form is a
subterm of the pattern's (`GTheory.argwiseAt_sound`), and below the carrier's union every element
of a part's normal form is one of the union's (`GTheory.UnionGate.transfer`). -/
theorem Carries.of_argwiseSubterms {T : GTheory Sig} {union : Option Sig.FunSym}
    (hgate : ∀ u ∈ union, T.UnionGate u) {m : TermMetaId} {τ : TermMetaId → Sig.GTermPattern}
    {q : Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, p.wellFormed = true → q ∈ p.argwiseSubterms (T.keptAt union) →
      Carries T m (q.subst τ) → Carries T m (p.subst τ) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro _ hq hc
      simp only [GTermPattern.argwiseSubterms, List.mem_singleton] at hq
      subst hq
      exact hc
  | func f args ih =>
      intro hwf hq hc
      rw [GTermPattern.argwiseSubterms_func, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hc
      split at hq
      · rename_i hf
        obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
        rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hca := ih a ha (hwf.2 a ha) hqa hc
        rw [carries_iff] at hca ⊢
        rw [GTermPattern.subst_func, GTermPattern.encode_func]
        rcases GTheory.keptAt_cases hf with hu | ⟨-, hgf⟩
        · -- below the union: the elements of each part's normal form are the union's
          have hg := hgate f hu
          match args, hwf, ha with
          | [x, y], _, ha =>
              by_contra hn
              have := hg.transfer (P := fun t => ¬ (metaAtom m : Sig.GTerm).IsSubterm t)
                (fun hst hpt hps => hpt (hps.trans hst))
                (fun a b ha hb hab => by
                  obtain ⟨z, hz, hsz⟩ := GTerm.IsSubterm.fresh_func hab
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl
                  · exact ha hsz
                  · exact hb hsz)
                (x := (x.subst τ).encode) (y := (y.subst τ).encode) (by simpa using hn)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact this.1 hca
              · exact this.2 hca
          | [], hwf, _ => simp [hg.binary] at hwf
          | [_], hwf, _ => simp [hg.binary] at hwf
          | _ :: _ :: _ :: _, hwf, _ => simp [hg.binary] at hwf
        · -- below a symbol of the gate: a subterm of the pattern's normal form
          rw [T.argwiseAt_sound hgf, fresh_subterm_func]
          simp only [List.map_map, List.mem_map, Function.comp_apply]
          exact ⟨_, ⟨a, ha, rfl⟩, hca⟩
      · simp at hq

/-! ## The engine's reading of a term -/

/-- Reading a term back keeps its constructors and its arities. -/
theorem decode_constructorOnly_wellFormed :
    ∀ t : Sig.GTerm, t.constructorOnly = true → t.wellFormed = true →
      (GTermPattern.decode t).constructorOnly = true ∧
        (GTermPattern.decode t).wellFormed = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh k =>
      intro _ _
      simp only [GTermPattern.decode]
      cases OpenAtom.ofNat k <;> exact ⟨rfl, rfl⟩
  | const c => intro _ _; exact ⟨rfl, rfl⟩
  | func f args ih =>
      intro hco hwf
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
      rw [GTermPattern.decode_func, GTermPattern.constructorOnly_func,
        GTermPattern.wellFormed_func]
      simp only [hco.1, Bool.true_and, List.length_map, hwf.1, beq_self_eq_true,
        List.all_map, List.all_eq_true, Function.comp_apply]
      exact ⟨fun a ha => (ih a ha (hco.2 a ha) (hwf.2 a ha)).1,
        fun a ha => (ih a ha (hco.2 a ha) (hwf.2 a ha)).2⟩

/-- The encoding of a pattern keeps its arities. -/
theorem encode_wellFormed :
    ∀ p : Sig.GTermPattern, p.wellFormed = true → p.encode.wellFormed = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      rw [GTermPattern.encode_func, GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true,
        beq_iff_eq, List.length_map]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h.2 a₀ ha₀)

/-- **A name of a pattern is one whose encoding its encoding has.** -/
theorem mem_leaves_iff_encode {x : Sig.GTerm} :
    ∀ p : Sig.GTermPattern, x ∈ p.leaves ↔
      ((∃ k, x = .fresh k ∧ (GTerm.fresh (OpenAtom.name k).toNat : Sig.GTerm).IsSubterm p.encode) ∨
        ∃ c, x = .const c ∧ (GTerm.const c : Sig.GTerm).IsSubterm p.encode) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar k =>
      simp only [GTermPattern.leaves, List.not_mem_nil, false_iff, not_or, not_exists, not_and,
        GTermPattern.encode, fresh_subterm_fresh]
      refine ⟨fun k' _ h => ?_, fun c _ h => by cases h⟩
      have := congrArg OpenAtom.ofNat h
      simp only [OpenAtom.ofNat_toNat, reduceCtorEq] at this
  | fresh n =>
      simp only [GTermPattern.leaves, List.mem_singleton, GTermPattern.encode, fresh_subterm_fresh]
      constructor
      · rintro rfl; exact .inl ⟨n, rfl, rfl⟩
      · rintro (⟨k, rfl, h⟩ | ⟨c, rfl, h⟩)
        · have := congrArg OpenAtom.ofNat h
          simp only [OpenAtom.ofNat_toNat, OpenAtom.name.injEq] at this
          rw [this]
        · cases h
  | const c =>
      simp only [GTermPattern.leaves, List.mem_singleton, GTermPattern.encode]
      constructor
      · rintro rfl; exact .inr ⟨c, rfl, .refl _⟩
      · rintro (⟨k, rfl, h⟩ | ⟨c', rfl, h⟩)
        · cases h
        · cases h; rfl
  | func f args ih =>
      rw [GTermPattern.leaves_func, GTermPattern.encode_func]
      simp only [List.mem_flatMap]
      constructor
      · rintro ⟨a, ha, hx⟩
        rcases (ih a ha).mp hx with ⟨k, rfl, h⟩ | ⟨c, rfl, h⟩
        · exact .inl ⟨k, rfl, .func (List.mem_map_of_mem ha) h⟩
        · exact .inr ⟨c, rfl, .func (List.mem_map_of_mem ha) h⟩
      · rintro (⟨k, rfl, h⟩ | ⟨c, rfl, h⟩)
        · obtain ⟨y, hy, hs⟩ := GTerm.IsSubterm.fresh_func h
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
          exact ⟨a, ha, (ih a ha).mpr (.inl ⟨k, rfl, hs⟩)⟩
        · obtain ⟨y, hy, hs⟩ := GTerm.IsSubterm.const_func h
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
          exact ⟨a, ha, (ih a ha).mpr (.inr ⟨c, rfl, hs⟩)⟩

/-- **The engine reads a term without destructors as its open normal form**, over a carrier that
invents no name and normalizes constructor terms into constructor terms of the same arities: the
normal form names nothing the term does not, so it is taken for it (`normAccepts`). -/
theorem normNodeTerm_eq_normPat {T : GTheory Sig} (hK : T.NamesKept) (hL : T.ConstructionLaws)
    {p : Sig.GTermPattern} (hco : p.constructorOnly = true) (hwf : p.wellFormed = true) :
    normNodeTerm T p = normPat T p := by
  unfold normNodeTerm
  split
  · rename_i hs
    exact (normPat_of_constructorOnly (T.constructorStructural_sound hs).2.2 hco).symm
  · refine normBelow_of_accepts ?_
    obtain ⟨hco', hwf'⟩ := hL.constructible _ (encode_constructorOnly p hco)
      (encode_wellFormed p hwf)
    obtain ⟨hc, hw⟩ := decode_constructorOnly_wellFormed _ hco' hwf'
    simp only [normAccepts, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
      GTermPattern.passes_inf, GTermPattern.passes_noDestructor, GTermPattern.passes_wellFormed]
    refine ⟨⟨⟨hc, hw⟩, fun m hm => Carries.mem_metas hK hco hm⟩, fun x hx => ?_⟩
    have hx' := (mem_leaves_iff_encode (normPat T p)).mp hx
    rw [show (normPat T p).encode = T.normTerm p.encode from GTermPattern.encode_decode _] at hx'
    refine (mem_leaves_iff_encode p).mpr ?_
    rcases hx' with ⟨k, rfl, h⟩ | ⟨c, rfl, h⟩
    · exact .inl ⟨k, rfl, hK.fresh_subterm _ (encode_constructorOnly p hco) h⟩
    · exact .inr ⟨c, rfl, hK.const_subterm _ (encode_constructorOnly p hco) h⟩

/-! ## Facts -/

/-- **The fact `F` carries the metavariable `m`**: one of its terms does. -/
def CarriesF (T : GTheory Sig) (m : TermMetaId) (F : GFactPattern Sig) : Prop :=
  ∃ t ∈ F.termArgs, Carries T m t

/-- The terms of a fact with a substitution put in are the fact's, with it put in. -/
theorem GFactPattern.termArgs_subst (σ : TermMetaId → Sig.GTermPattern) (F : GFactPattern Sig) :
    (F.subst σ).termArgs = F.termArgs.map (·.subst σ) := by
  cases F <;> rfl

/-- A term of a fact that passes a test passes it. -/
theorem passes_of_mem_termArgs {P : ShapeTest Sig} {F : GFactPattern Sig} (h : F.passes P = true)
    {t : Sig.GTermPattern} (ht : t ∈ F.termArgs) : t.passes P = true := by
  cases F with
  | ProtoFact s args =>
      simp only [GFactPattern.passes_ProtoFact, Bool.and_eq_true, List.all_eq_true] at h
      exact h.2 t ht
  | _ =>
      simp only [GFactPattern.termArgs, List.mem_singleton] at ht
      subst ht
      exact h

/-- **Two facts of one value modulo the theory carry the same metavariables.** -/
theorem CarriesF.of_evalT {T : GTheory Sig} {m : TermMetaId} {F G : GFactPattern Sig}
    (h : ∀ θ, F.evalT T θ = G.evalT T θ) (hc : CarriesF T m F) : CarriesF T m G := by
  obtain ⟨t, ht, hct⟩ := hc
  have hθ : ∀ θ, (F.eval θ).mapTerms T.normTerm = (G.eval θ).mapTerms T.normTerm := fun θ => by
    have := h θ
    simp only [GFactPattern.evalT, T.normFact_eq] at this
    exact this
  cases F <;> cases G
  all_goals
    try first
    | (exfalso
       have h₀ := hθ (fun _ => .const "")
       simp [GFact.eval, GFact.mapTerms] at h₀
       done)
    | (simp only [GFactPattern.termArgs, List.mem_singleton] at ht
       subst ht
       refine ⟨_, List.mem_singleton_self _, Carries.of_evalT (fun θ => ?_) hct⟩
       have := hθ θ
       simpa [GFact.eval, GFact.mapTerms, GTermPattern.evalT] using this)

  rename_i s₁ as s₂ bs
  simp only [GFactPattern.termArgs] at ht ⊢
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hlen : as.length = bs.length := by
    have := hθ (fun _ => .const "")
    simp only [GFact.eval, GFact.mapTerms, GFact.ProtoFact.injEq] at this
    simpa using congrArg List.length this.2
  refine ⟨bs[i]'(hlen ▸ hi), List.getElem_mem _, Carries.of_evalT (fun θ => ?_) hct⟩
  have := hθ θ
  simp only [GFact.eval, GFact.mapTerms, GFact.ProtoFact.injEq, List.map_map] at this
  have := congrArg (·[i]?) this.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (hlen ▸ hi), Option.map_some, Option.some.injEq,
    Function.comp_apply] at this
  exact this

end Tamalean.Metatheory.Refutation.Search
