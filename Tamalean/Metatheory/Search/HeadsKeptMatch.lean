module

public import Tamalean.Metatheory.Search.RenamingKeeps
public import Tamalean.Metatheory.Search.EquationMoves
public import Tamalean.Metatheory.Theory.ShapeLaw
public import Tamalean.Metatheory.Normalized.ConstraintNormalSound
public import Tamalean.Metatheory.Normalized.Constructible
import Tamalean.Metatheory.Search.RenamedNormal
import Tamalean.Metatheory.Search.PairProgress
import Tamalean.Metatheory.Search.VariableCarry
import Tamalean.Metatheory.Search.EvaluationProgress
import Tamalean.Metatheory.Search.FreshMoves
import Tamalean.Metatheory.Search.Genericity
import Tamalean.Metatheory.Search.Invariant.Shape
import Tamalean.Metatheory.Search.Invariant.Unifiers
import Tamalean.Metatheory.Search.GoalReader
import Tamalean.Metatheory.Search.Resolution
import Tamalean.Metatheory.Theory.FreshSubstSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound

/-!
# A case's argument patterns at heads that renaming keeps, read with the check's names

The check reads a normal-form condition `irreducible f(ps)` at values that encode the variables
the definitions leave open as fresh names above every name of the condition, normalized
(`normalValues`), and the carrier's covering law gives the case of `f`'s table for those values.
The closer of irreducible applications reads the resolved arguments as they stand
(`rewritingVariant`).  The two readings differ where the check's names reorder an argument: a
product's normal form orders its factors by their names, so `?3·~4` is read as `~4·?3`.

The lemmas here show that the case matches the resolved arguments all the same where each of its
argument patterns has every application at a head where the carrier keeps a normal application
under renaming (`headsKept`): a nullary symbol, a symbol at which the carrier is argument-wise, or
the head of a normal-form pattern of one of its tables, where the certificate's law
`GTheory.TableHeadsKept` says so.

* A resolved argument encodes an open normal form (`normTerm_encode_resolvedIn`): it is an
  argument-wise skeleton over the definitions of the condition's metavariables, which eager
  substitution leaves with undefined metavariables of their own, and each definition is read off an
  equation of the leaf, which is in normal form (`normNodeTerm_of_mem_ctxDefs`).
* The encoding of the argument is the renaming of the check's names into the atoms they encode
  (`GTermPattern.encodeMetas_substFresh_encode`), so by the open-comparison law its normal form is
  the normal form of the renamed check's value, the instance of the case's argument pattern.  At
  heads that renaming keeps, that normal form is the pattern's instance at the renamed and
  normalized values (`norm_substFresh_eval_of_headsKept`).
* Renaming back gives values at which the case's argument patterns are the resolved arguments read
  with the check's names (`map_eval_atomsToOffset_of_headsKept`), so the case matches them
  (`matchTermPatList_of_encode`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Heads where the carrier keeps a normal application under renaming -/

/-- **The head of a normal-form pattern of a case of one of the carrier's tables**, where the
certificate's law `GTheory.TableHeadsKept` says that renaming keeps a normal application, such as
Diffie–Hellman's `exp`. -/
@[expose] def tableNormalHead (T : GTheory Sig) (h : Sig.FunSym) : Bool :=
  T.variants.any fun V => V.cases.any fun c => c.normal.any fun
    | .func g _ => decide (g = h)
    | _ => false

mutual

/-- **Every application of the pattern is at a head where the carrier keeps a normal application
under renaming**: a nullary symbol, a symbol at which the carrier is argument-wise, or the head of
a normal-form pattern of one of its tables (`tableNormalHead`).  Diffie–Hellman's `exp(?0, ?1)` is
such a pattern; a product `inv(?0)·?1` is not. -/
@[expose] def headsKept (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func h qs => (qs.isEmpty || T.argwise h || tableNormalHead T h) && headsKeptList T qs

/-- `headsKept` on a list of patterns. -/
@[expose] def headsKeptList (T : GTheory Sig) : List Sig.GTermPattern → Bool
  | [] => true
  | q :: qs => headsKept T q && headsKeptList T qs

end

theorem headsKeptList_eq (T : GTheory Sig) :
    ∀ qs : List Sig.GTermPattern, headsKeptList T qs = qs.all (headsKept T)
  | [] => rfl
  | q :: qs => by simp [headsKeptList, headsKeptList_eq T qs]

theorem headsKept_func (T : GTheory Sig) (h : Sig.FunSym) (qs : List Sig.GTermPattern) :
    headsKept T (.func h qs) =
      ((qs.isEmpty || T.argwise h || tableNormalHead T h) && qs.all (headsKept T)) := by
  rw [show headsKept T (.func h qs) =
    ((qs.isEmpty || T.argwise h || tableNormalHead T h) && headsKeptList T qs) from rfl,
    headsKeptList_eq]

/-- **At the head of a normal-form pattern of a table, renaming keeps a normal application**: the
certificate's law. -/
theorem renamingKeeps_of_tableNormalHead {T : GTheory Sig} (hT : T.TableHeadsKept)
    {h : Sig.FunSym} (hh : tableNormalHead T h = true) :
    Normalization.RenamingKeeps T.normTerm id h := by
  simp only [tableNormalHead, List.any_eq_true] at hh
  obtain ⟨V, hV, c, hc, p, hp, hph⟩ := hh
  obtain ⟨g, ps, rfl, hlaw⟩ := hT V hV c hc p hp
  simp only [decide_eq_true_eq] at hph
  subst hph
  exact hlaw

/-- **Renaming an instance of a pattern at heads that renaming keeps, and normalizing, is the
pattern's instance at the renamed and normalized values**, where the instance is a normal form
without destructors and the renaming is injective into fresh atoms.  At each application the
renamed arguments normalize to the argument patterns' instances, and the application of these is
a normal form: at a nullary symbol it is the instance itself, at an argument-wise symbol it is the
normal form of its arguments, and at the head of a table's normal-form pattern the certificate's
law says so (`Normalization.RenamingKeeps`). -/
theorem norm_substFresh_eval_of_headsKept {T : GTheory Sig} (hT : T.TableHeadsKept)
    {ρ : Nat → Sig.GTerm} (hinj : ∀ k k', ρ k = ρ k' → k = k') (hfr : ∀ k, ∃ n, ρ k = .fresh n)
    (σ : Sig.TermValuation) :
    ∀ q : Sig.GTermPattern, headsKept T q = true → q.freshFree = true →
      T.normTerm (q.eval σ) = q.eval σ → (q.eval σ).constructorOnly = true →
      T.normTerm ((q.eval σ).substFresh ρ) = q.eval fun m => T.normTerm ((σ m).substFresh ρ) := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar m => intro _ _ _ _; rfl
  | fresh n => intro _ h; simp [GTerm.freshFree] at h
  | const c => intro _ _ _ _; exact T.atomsFixed.2 c
  | func h qs ih =>
      intro hk hff hn hco
      rw [headsKept_func, Bool.and_eq_true, List.all_eq_true] at hk
      rw [GTermPattern.freshFree_func, List.all_eq_true] at hff
      simp only [GTermPattern.eval_func] at hn hco ⊢
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      -- the arguments are normal forms without destructors
      have hun : ∀ u ∈ qs.map (·.eval σ), T.normTerm u = u := fun u hu =>
        T.subtermNormal _ u hn (.func hu (.refl u))
      have huc : ∀ u ∈ qs.map (·.eval σ), u.constructorOnly = true := hco.2
      -- each renamed argument normalizes to the argument pattern's instance
      have hargs : (qs.map (·.eval σ)).map (fun u => T.normTerm (u.substFresh ρ)) =
          qs.map (·.eval fun m => T.normTerm ((σ m).substFresh ρ)) := by
        rw [List.map_map]
        refine List.map_congr_left fun q hq => ?_
        have hqu : q.eval σ ∈ qs.map (·.eval σ) := List.mem_map_of_mem hq
        exact ih q hq (hk.2 q hq) (hff q hq) (hun _ hqu) (huc _ hqu)
      rw [GTerm.substFresh_func, ← hargs]
      have hcongr : T.normTerm (.func h ((qs.map (·.eval σ)).map (·.substFresh ρ))) =
          T.normTerm (.func h ((qs.map (·.eval σ)).map fun u => T.normTerm (u.substFresh ρ))) :=
        T.normFunc_congr h _ _ (by
          simp only [List.map_map]
          exact List.map_congr_left fun u _ => (T.normTerm_idempotent _).symm)
      rw [hcongr]
      -- the application of the renamed and normalized arguments is a normal form
      have hk₁ := hk.1
      simp only [Bool.or_eq_true] at hk₁
      rcases hk₁ with (he | hw) | ht
      · have hqs : qs = [] := List.isEmpty_iff.mp he
        subst hqs
        simp only [List.map_nil] at hn ⊢
        exact hn
      · rw [T.argwise_sound h hw]
        congr 1
        refine (List.map_congr_left fun u hu => ?_).trans (List.map_id _)
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
        exact T.normTerm_idempotent _
      · have hfix : (qs.map (·.eval σ)).map T.normTerm = qs.map (·.eval σ) :=
          (List.map_congr_left fun u hu => hun u hu).trans (List.map_id _)
        exact renamingKeeps_of_tableNormalHead hT ht ρ hinj (fun k => .inl (hfr k)) _ huc
          (fun k c hk _ => by obtain ⟨n, hn⟩ := hfr k; rw [hn] at hk; cases hk)
          (by rw [hfix]; exact hn)

/-! ## The check's names and the atoms they encode -/

/-- **The check's names as the normalizer's atoms of the atoms they encode**: below the offset a
name, at or above it the metavariable it encodes (`GTermPattern.encodeMetas_substFresh_encode`). -/
@[expose] def offsetToAtoms (off : Nat) : Nat → Sig.GTerm := fun a =>
  .fresh (if off ≤ a then OpenAtom.metaVar (a - off) else OpenAtom.name a).toNat

/-- **The normalizer's atoms of the atoms back as the check's names**: a name is itself, a
metavariable the name above the offset that encodes it. -/
@[expose] def atomsToOffset (off : Nat) : Nat → Sig.GTerm := fun a =>
  (OpenAtom.ofNat a).value fun m => .fresh (off + m.val)

/-- The renaming of the check's names into the atoms they encode is injective. -/
theorem offsetToAtoms_injective (off : Nat) :
    ∀ k k', (offsetToAtoms off k : Sig.GTerm) = offsetToAtoms off k' → k = k' := by
  intro k k' h
  simp only [offsetToAtoms, GTerm.fresh.injEq] at h
  have h' := congrArg OpenAtom.ofNat h
  simp only [OpenAtom.ofNat_toNat] at h'
  by_cases hk : off ≤ k <;> by_cases hk' : off ≤ k' <;> simp [hk, hk'] at h' <;> omega

/-- **Renaming a pattern's encoding back gives its encoding with the check's names.** -/
theorem encode_substFresh_atomsToOffset (off : Nat) (p : Sig.GTermPattern) :
    p.encode.substFresh (atomsToOffset off) = p.encodeMetas off := by
  show p.encode.substFresh (fun a => (OpenAtom.ofNat a).value fun m => .fresh (off + m.val)) = _
  rw [GTermPattern.encode_substFresh, GTermPattern.encodeMetas_eq_eval]

/-- The encoding with the check's names of a pattern without a public name with a prime has none. -/
theorem unprimed_encodeMetas (off : Nat) :
    ∀ p : Sig.GTermPattern, p.passes (.concrete GTerm.unprimed) = true →
      (p.encodeMetas off).unprimed = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ => intro _; rfl
  | const _ => intro h; exact h
  | func f args ih =>
      intro h
      simp only [GTermPattern.passes_func, ShapeTest.concrete_app, Bool.true_and,
        List.all_eq_true] at h
      rw [GTermPattern.encodeMetas_func, GTerm.unprimed_func, List.all_eq_true]
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h a₀ ha₀)

/-- **A pattern at heads that renaming keeps, whose instance is the check's value of an open normal
form, is that open normal form read with the check's names, at values that do not depend on it**:
the check's value of `a` is the normal form of `a` read with the check's names; renamed into the
atoms those names encode, it has the normal form of `a`'s encoding (the open-comparison law,
`GTheory.freshSubstStable`), which is the encoding itself; so the encoding is the normal form of
the renamed instance of `q`, which is `q`'s instance at the renamed and normalized values
(`norm_substFresh_eval_of_headsKept`); renaming back gives the claim. -/
theorem eval_atomsToOffset_of_headsKept {T : GTheory Sig} (hT : T.TableHeadsKept)
    (hS : T.ShapeLaw) (off : Nat) (σ : Sig.TermValuation) {q a : Sig.GTermPattern}
    (hk : headsKept T q = true) (hff : q.freshFree = true) (hceil : a.freshCeil ≤ off)
    (hco : a.constructorOnly = true) (hun : a.passes (.concrete GTerm.unprimed) = true)
    (hfix : T.normTerm a.encode = a.encode) (hq : q.eval σ = T.normTerm (a.encodeMetas off)) :
    q.eval (fun m => (T.normTerm ((σ m).substFresh (offsetToAtoms off))).substFresh
      (atomsToOffset off)) = a.encodeMetas off := by
  have he : (a.encodeMetas off).substFresh (offsetToAtoms off) = a.encode :=
    GTermPattern.encodeMetas_substFresh_encode off a
      (GTermPattern.freshBelow_of_freshCeil_le _ hceil)
  -- the encoding is the normal form of the renamed instance
  have hren : T.normTerm ((q.eval σ).substFresh (offsetToAtoms off)) = a.encode := by
    rw [hq, T.freshSubstStable _ _ _ (T.normTerm_idempotent _), he, hfix]
  have hnq : T.normTerm (q.eval σ) = q.eval σ := by rw [hq, T.normTerm_idempotent]
  have hcq : (q.eval σ).constructorOnly = true := by
    rw [hq]
    exact (hS.norm _ (GTermPattern.constructorOnly_encodeMetas off a hco)
      (unprimed_encodeMetas off a hun)).1
  have hθ := norm_substFresh_eval_of_headsKept hT (offsetToAtoms_injective off)
    (fun k => ⟨_, rfl⟩) σ q hk hff hnq hcq
  rw [hren] at hθ
  refine (GTermPattern.eval_substFresh (atomsToOffset off)
    (fun m => T.normTerm ((σ m).substFresh (offsetToAtoms off))) q hff).symm.trans ?_
  rw [← hθ, encode_substFresh_atomsToOffset]

/-- `eval_atomsToOffset_of_headsKept`, argument by argument. -/
theorem map_eval_atomsToOffset_of_headsKept {T : GTheory Sig} (hT : T.TableHeadsKept)
    (hS : T.ShapeLaw) (off : Nat) (σ : Sig.TermValuation) :
    ∀ (qs as : List Sig.GTermPattern), (∀ q ∈ qs, headsKept T q = true ∧ q.freshFree = true) →
      (∀ a ∈ as, a.freshCeil ≤ off ∧ a.constructorOnly = true ∧
        a.passes (.concrete GTerm.unprimed) = true ∧ T.normTerm a.encode = a.encode) →
      qs.map (·.eval σ) = as.map (fun a => T.normTerm (a.encodeMetas off)) →
      qs.map (·.eval fun m => (T.normTerm ((σ m).substFresh (offsetToAtoms off))).substFresh
        (atomsToOffset off)) = as.map (·.encodeMetas off)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | q :: qs, a :: as, hq, ha, h => by
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      obtain ⟨hk, hff⟩ := hq q List.mem_cons_self
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ha a List.mem_cons_self
      exact ⟨eval_atomsToOffset_of_headsKept hT hS off σ hk hff h₁ h₂ h₃ h₄ h.1,
        map_eval_atomsToOffset_of_headsKept hT hS off σ qs as
          (fun x hx => hq x (List.mem_cons_of_mem _ hx))
          (fun x hx => ha x (List.mem_cons_of_mem _ hx)) h.2⟩

/-! ## The resolved arguments are open normal forms -/

/-- **Both sides of an equation the alignment of an equation in normal form reads are in normal
form**, as the check reads a node's term: below an argument-wise head the arguments of an
application in normal form are (`toNormal_eqTerm_arg`). -/
theorem normNodeTerm_of_mem_alignArgwise {T : GTheory Sig} :
    ∀ (n : Nat) (L R : Sig.GTermPattern) {p q : Sig.GTermPattern},
      (Constraint.eqTerm L R).toNormal T = Constraint.eqTerm L R →
      (p, q) ∈ alignArgwise T.argwise n L R → normNodeTerm T p = p ∧ normNodeTerm T q = q
  | 0, L, R, p, q, hN, h => by
      simp only [alignArgwise, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact normNodeTerm_of_toNormal_eqTerm hN
  | n + 1, L, R, p, q, hN, h => by
      simp only [alignArgwise] at h
      rcases List.mem_cons.mp h with h' | h'
      · simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact normNodeTerm_of_toNormal_eqTerm hN
      cases L with
      | metaVar _ | fresh _ | const _ => simp at h'
      | func f as =>
      cases R with
      | metaVar _ | fresh _ | const _ => simp at h'
      | func g bs =>
        simp only at h'
        split at h'
        · rename_i hcond
          obtain ⟨rfl, hf, -⟩ := hcond
          obtain ⟨⟨a, b⟩, hab, h⟩ := List.mem_flatMap.mp h'
          exact normNodeTerm_of_mem_alignArgwise n a b (toNormal_eqTerm_arg hf hN hab) h
        · cases h'

/-- **A definition of a context in normal form is in normal form**, as the check reads a node's
term: it is read off an equation of the context, aligned below argument-wise heads. -/
theorem normNodeTerm_of_mem_ctxDefs {T : GTheory Sig} {ctx : Ctx Sig} (hN : Ctx.Normal T ctx)
    {x : TermMetaId} {t : Sig.GTermPattern} (h : (x, t) ∈ ctxDefs T ctx) :
    normNodeTerm T t = t := by
  have hpair : ∃ p q, ((p = .metaVar x ∧ q = t) ∨ (p = t ∧ q = .metaVar x)) ∧
      (p, q) ∈ ctxEqPairs T ctx := by
    rcases mem_ctxEqPairs_of_mem_ctxDefs h with hm | hm
    · exact ⟨_, _, .inl ⟨rfl, rfl⟩, hm⟩
    · exact ⟨_, _, .inr ⟨rfl, rfl⟩, hm⟩
  obtain ⟨p, q, hpq, hm⟩ := hpair
  obtain ⟨c, hc, hcm⟩ := List.mem_flatMap.mp hm
  split at hcm
  · rename_i L R
    have hb := normNodeTerm_of_mem_alignArgwise _ L R (hN _ hc) hcm
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb.2
    · exact hb.1
  · cases hcm

/-- **An argument of a normal-form condition, resolved where eager substitution leaves nothing to
substitute, encodes an open normal form**: the argument is an argument-wise skeleton
(`evalNormal`) over metavariables that are undefined, or defined by an application whose own
metavariables are undefined, so each resolves to itself or to its definition, which is in normal
form (`normNodeTerm_of_mem_ctxDefs`, `normNodeTerm_eq_normPat`). -/
theorem normTerm_encode_resolvedIn {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hN : Ctx.Normal registry.theory ctx) (hsh : Passes ShapeTest.scope ctx)
    {a : Sig.GTermPattern} (ha : evalNormal registry.theory a = true)
    (hdefs : ∀ m ∈ a.metas, hasDef (ctxDefs registry.theory ctx) m = true →
      evalNormal registry.theory (defsSubst (ctxDefs registry.theory ctx) m) = false ∧
        ∀ y ∈ (defsSubst (ctxDefs registry.theory ctx) m).metas,
          hasDef (ctxDefs registry.theory ctx) y = false) :
    registry.theory.normTerm (resolvedIn registry ctx a).encode =
      (resolvedIn registry ctx a).encode := by
  have hd : ctxDefs registry.theory (readCtx ctx) = ctxDefs registry.theory ctx :=
    ctxDefs_expand _ _
  -- each metavariable of the argument resolves to an open normal form
  have hmeta : ∀ m ∈ a.metas, registry.theory.normTerm
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        (.metaVar m)).encode =
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        (.metaVar m)).encode := by
    intro m hm
    cases hmd : hasDef (ctxDefs registry.theory ctx) m with
    | false =>
        rw [resolveN_of_undefined (R := .metaVar m) (by simpa [GTerm.metas] using hmd)]
        exact registry.theory.atomsFixed.1 _
    | true =>
        obtain ⟨hen, hund⟩ := hdefs m hm hmd
        rw [resolveN_metaVar_step (ctxDefs_acyclic _ _) m, resolveN_of_undefined hund]
        generalize ht : defsSubst (ctxDefs registry.theory ctx) m = t at hen ⊢
        cases t with
        | metaVar _ | fresh _ | const _ => simp [evalNormal] at hen
        | func h bs =>
            have hmem := mem_of_defsSubst_eq_func ht
            have hpass := ctxDefs_passes registry.theory hsh _ hmem
            have hnn := normNodeTerm_of_mem_ctxDefs hN hmem
            rw [normNodeTerm_eq_normPat hK hL (GTermPattern.constructorOnly_of_scope hpass)
              (GTermPattern.wellFormed_of_scope hpass)] at hnn
            have := congrArg GTermPattern.encode hnn
            rwa [normPat, GTermPattern.encode_decode] at this
  -- the argument is an argument-wise skeleton over them
  rw [resolvedIn, hd, resolveN_eq_subst]
  clear hdefs
  induction a using GTermPattern.inductionOn with
  | metaVar m => exact hmeta m (by simp [GTerm.metas])
  | fresh n => exact registry.theory.atomsFixed.1 _
  | const c => exact registry.theory.atomsFixed.2 c
  | func g as ih =>
      rw [evalNormal_func, Bool.and_eq_true, List.all_eq_true] at ha
      rw [GTermPattern.subst_func, GTermPattern.encode_func, registry.theory.argwise_sound g ha.1]
      simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun b hb => ih b hb (ha.2 b hb) fun m hm => hmeta m ?_
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨b, hb, hm⟩

end Tamalean.Metatheory.Refutation.Search
