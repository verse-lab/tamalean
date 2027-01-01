module

public import Tamalean.Engine.Textbook.RenamingInvariance
public import Tamalean.Metatheory.NonRedundant.GuardedInvarianceSound
public import Tamalean.Metatheory.Normalized.DestructorFreeSound

/-!
# Formulas under a renaming of normal forms: the proofs

A stuck-invariant formula (`TraceFormula.stuckInvariantB`, in `RenamingInvariance.lean`) has the
same value on two traces whose labels without `KU` actions correspond under a renaming of normal
forms (`TraceFormula.evalT_congr_renaming`).  The bridge to the split attacker with destructor
constructions, which applies destructors too, is to apply it to a counterexample and the trace
built from it by swapping every stuck term with its stand-in; the bridge itself is not proved yet.

**The renaming** (`NormalRenaming`) is a function on terms with four laws, which are exactly what
the formula needs:

* it is an involution, hence a bijection: an equality, a disequality and the membership of an
  action in a label hold of terms and of their images together;
* it maps normal forms to normal forms, so every normal form is the image of one, and a message
  quantifier, which ranges over normal forms, has a counterpart value on the other trace for
  each value on one;
* it maps fresh names to fresh names, so a quantifier over fresh names keeps its range.  Nothing
  is asked of public names, whence the exclusion of quantifiers over them;
* it commutes with normalization at every symbol that is not a destructor: so a constructor-only
  pattern evaluated at renamed values normalizes to the renamed normal form
  (`NormalRenaming.normTerm_eval`).

What it asks of the formula's concrete terms depends on the formula: it must fix their normal
forms (the hypothesis `hfix` of `TraceFormula.evalT_congr_renaming`, over `TraceFormula.concretes`).
The swap of the bridge fixes every constructor-only term without a stand-in, so it suffices that
the stand-ins avoid the formula's constants.

For a carrier that is structural at constructors (normalization fixes atoms and is argument-wise
at every symbol that is not a destructor, `GTheory.ConstructorStructural`),
`NormalRenaming.ofStructural` builds a renaming from syntactic laws: an involution that fixes fresh
names, commutes with every constructor, and maps every normal form that is not a constructor
application to a normal form.

**The invariance** is proved as Tamarin's Lemma 19 is, by induction over the negation normal
form, with the time points at corresponding positions of the two traces (the guard lemmas are in
`GuardedInvarianceSound.lean`).  The atoms read terms (an action and an equality read the renamed
normal forms on the other trace), and the message quantifiers use the bijection.  The values of
the free message variables are normal on the left and renamed on the right; a closed formula has
none.  Lemma 19 is the case of the identity renaming (`NormalRenaming.id`,
`TraceFormula.evalT_congr_kuFreeLabels`), which needs neither condition on the formula's terms.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The concrete terms of a formula -/

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

variable {TSig : GTermSignature} [Destructors TSig]

mutual

/-- The concrete terms at the leaves of a pattern: its names. -/
@[expose] def concretes : GTermPattern TSig → List (GTerm TSig)
  | .metaVar _ => []
  | .fresh n => [.fresh n]
  | .const c => [.const c]
  | .func _ args => concretesList args

def concretesList : List (GTermPattern TSig) → List (GTerm TSig)
  | [] => []
  | p :: ps => concretes p ++ concretesList ps

end

@[simp] theorem concretesList_eq (ps : List (GTermPattern TSig)) :
    concretesList ps = ps.flatMap concretes := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [concretesList, ih]

@[simp] theorem concretes_metaVar (id : TermMetaId) :
    concretes (metaVar (TSig := TSig) id) = [] := rfl

@[simp] theorem concretes_fresh (n : Nat) : concretes (fresh (TSig := TSig) n) = [.fresh n] :=
  rfl

@[simp] theorem concretes_const (c : String) :
    concretes (const (TSig := TSig) c) = [.const c] := rfl

@[simp] theorem concretes_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    concretes (func f args) = args.flatMap concretes := by
  rw [show concretes (func f args) = concretesList args from rfl, concretesList_eq]

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (concretes concretesList)
end GTerm

/-- The concrete terms of an action pattern's arguments. -/
@[expose] def GActionPattern.concretes : GActionPattern Sig → List Sig.GTerm
  | .Fresh t | .K t | .KU t => t.concretes
  | .ProtoAction _ args => args.flatMap GTermPattern.concretes

/-- The concrete terms of a formula's term patterns: the terms a renaming has to fix for the
formula to keep its value (`TraceFormula.evalT_congr_renaming`). -/
@[expose] def TraceFormula.concretes : TraceFormula Sig → List Sig.GTerm
  | .tt | .ff | .tLt _ _ | .tEq _ _ => []
  | .action A _ => A.concretes
  | .mEq a b => a.concretes ++ b.concretes
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.concretes
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.concretes ++ ψ.concretes

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The conditions on the negation normal form -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace NNFFormula

/-- The formula has a message quantifier over public names. -/
def quantifiesPub : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => false
  | .and a b | .or a b => a.quantifiesPub || b.quantifiesPub
  | .allM s _ b | .exM s _ b => s.isPub || b.quantifiesPub
  | .allT _ b | .exT _ b => b.quantifiesPub

/-- The concrete terms of the formula's term patterns. -/
@[expose] def concretes : NNFFormula Sig → List Sig.GTerm
  | .tt | .ff => []
  | .atom _ a => a.toTrace.concretes
  | .and a b | .or a b => a.concretes ++ b.concretes
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.concretes

end NNFFormula

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace TraceFormula

theorem constructorOnly_toNNF :
    ∀ (φ : TraceFormula Sig) (b : Bool), (φ.toNNF b).constructorOnly = φ.constructorOnly := by
  intro φ
  induction φ with
  | tt | ff => intro b; cases b <;> rfl
  | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; rfl
  | neg φ ih => intro b; simpa [toNNF, constructorOnly] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b
      cases b <;> simp [toNNF, NNFFormula.constructorOnly, constructorOnly, iha, ihc]
  | allM _ _ φ ih | exM _ _ φ ih | allT _ φ ih | exT _ φ ih =>
      intro b; cases b <;> simp [toNNF, NNFFormula.constructorOnly, constructorOnly, ih]

theorem quantifiesPub_toNNF :
    ∀ (φ : TraceFormula Sig) (b : Bool), (φ.toNNF b).quantifiesPub = φ.quantifiesPub := by
  intro φ
  induction φ with
  | tt | ff => intro b; cases b <;> rfl
  | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; rfl
  | neg φ ih => intro b; simpa [toNNF, quantifiesPub] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b
      cases b <;> simp [toNNF, NNFFormula.quantifiesPub, quantifiesPub, iha, ihc]
  | allM _ _ φ ih | exM _ _ φ ih | allT _ φ ih | exT _ φ ih =>
      intro b; cases b <;> simp [toNNF, NNFFormula.quantifiesPub, quantifiesPub, ih]

theorem concretes_toNNF :
    ∀ (φ : TraceFormula Sig) (b : Bool), (φ.toNNF b).concretes = φ.concretes := by
  intro φ
  induction φ with
  | tt | ff => intro b; cases b <;> rfl
  | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; rfl
  | neg φ ih => intro b; simpa [toNNF, concretes] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b
      cases b <;> simp [toNNF, NNFFormula.concretes, concretes, iha, ihc]
  | allM _ _ φ ih | exM _ _ φ ih | allT _ φ ih | exT _ φ ih =>
      intro b; cases b <;> simp [toNNF, NNFFormula.concretes, concretes, ih]

/-- **The negation of a stuck-invariant formula is stuck-invariant**: a counterexample to a
stuck-invariant lemma is a witness of a stuck-invariant formula. -/
@[simp] theorem stuckInvariantB_neg (φ : TraceFormula Sig) :
    φ.neg.stuckInvariantB = φ.stuckInvariantB := by
  simp only [stuckInvariantB, bridgeableB_neg, constructorOnly, quantifiesPub]

end TraceFormula

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Renamings of normal forms -/

/-- **A renaming of the normal forms of the carrier `T`**: the four laws under which a formula that
meets the side condition keeps its value (`TraceFormula.evalT_congr_renaming`).  In the bridge to
the split attacker with destructor constructions it swaps each stuck term of a trace with its
stand-in. -/
structure NormalRenaming (T : GTheory Sig) where
  /-- The renaming. -/
  ren : Sig.GTerm → Sig.GTerm
  /-- It is an involution, hence a bijection.  Only its values at normal forms matter: an
  involution of the normal forms is one of every term once extended by the identity. -/
  ren_ren : ∀ t, ren (ren t) = t
  /-- It maps normal forms to normal forms; by `ren_ren`, onto them. -/
  normal : ∀ t, T.normTerm t = t → T.normTerm (ren t) = ren t
  /-- It maps fresh names to fresh names. -/
  fresh : ∀ t, T.normTerm t = t → t.IsFresh → (ren t).IsFresh
  /-- It commutes with normalization at every symbol that is not a destructor, on normal
  arguments: normalizing the application to the renamed arguments gives the renamed normal form
  of the application. -/
  func : ∀ f, Sig.isDestructor f = false → ∀ args : List Sig.GTerm,
    (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func f (args.map ren)) = ren (T.normTerm (.func f args))

namespace NormalRenaming

variable {T : GTheory Sig} (β : NormalRenaming T)

theorem injective : Function.Injective β.ren :=
  Function.LeftInverse.injective β.ren_ren

/-- The renaming of the terms of an action is an involution of actions. -/
theorem mapTerms_mapTerms (a : GAction Sig) :
    (a.mapTerms β.ren).mapTerms β.ren = a := by
  cases a <;> simp [GAction.mapTerms, List.map_map, Function.comp_def, β.ren_ren]

theorem mapTerms_injective : Function.Injective (GAction.mapTerms β.ren) :=
  Function.LeftInverse.injective β.mapTerms_mapTerms

theorem isKU_mapTerms (a : GAction Sig) : (a.mapTerms β.ren).isKU = a.isKU := by
  cases a <;> rfl

/-- A sort other than the public names holds of a normal form and of its image together. -/
theorem ok_iff {s : VarSort} (hs : s.isPub = false) {t : Sig.GTerm} (ht : T.normTerm t = t) :
    s.ok (β.ren t) ↔ s.ok t := by
  cases s with
  | msg => exact Iff.rfl
  | fresh =>
      constructor
      · intro h
        have := β.fresh _ (β.normal t ht) h
        rwa [β.ren_ren] at this
      · exact β.fresh t ht
  | pub => simp [VarSort.isPub] at hs

/-- **Renaming commutes with the normalized evaluation of a constructor-only pattern**, at
valuations related by the renaming on the pattern's variables (normal values on the left, their
images on the right), when the renaming fixes the normal forms of the pattern's concrete terms. -/
theorem normTerm_eval {tv tv' : Sig.TermValuation} :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true →
      (∀ x ∈ p.metas, T.normTerm (tv x) = tv x ∧ tv' x = β.ren (tv x)) →
      (∀ t ∈ p.concretes, β.ren (T.normTerm t) = T.normTerm t) →
      T.normTerm (p.eval tv') = β.ren (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x =>
      intro _ htv _
      obtain ⟨hn, he⟩ := htv x (by simp)
      simp only [GTermPattern.eval_metaVar, he, hn, β.normal _ hn]
  | fresh n =>
      intro _ _ hfix
      simpa using (hfix (.fresh n) (by simp)).symm
  | const c =>
      intro _ _ hfix
      simpa using (hfix (.const c) (by simp)).symm
  | func f args ih =>
      intro hp htv hfix
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hp
      have hf : Sig.isDestructor f = false := by simpa using hp.1
      have ih' : ∀ q ∈ args, T.normTerm (q.eval tv') = β.ren (T.normTerm (q.eval tv)) :=
        fun q hq => ih q hq (hp.2 q hq)
          (fun x hx => htv x (by
            simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hx⟩))
          (fun t ht => hfix t (by
            simp only [GTermPattern.concretes_func, List.mem_flatMap]; exact ⟨q, hq, ht⟩))
      have hns : ∀ a ∈ args.map (fun q => T.normTerm (q.eval tv)), T.normTerm a = a := by
        intro a ha
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
        exact T.normTerm_idempotent _
      simp only [GTermPattern.eval_func]
      calc T.normTerm (.func f (args.map (·.eval tv')))
          = T.normTerm (.func f ((args.map fun q => T.normTerm (q.eval tv)).map β.ren)) := by
            apply T.normFunc_congr
            simp only [List.map_map]
            apply List.map_congr_left
            intro q hq
            simp only [Function.comp_apply]
            rw [ih' q hq, β.normal _ (T.normTerm_idempotent _)]
        _ = β.ren (T.normTerm (.func f (args.map fun q => T.normTerm (q.eval tv)))) :=
            β.func f hf _ hns
        _ = β.ren (T.normTerm (.func f (args.map (·.eval tv)))) := by
            congr 1
            apply T.normFunc_congr
            simp only [List.map_map]
            apply List.map_congr_left
            intro q _
            simp [T.normTerm_idempotent]

/-- **The same for a constructor-only action pattern**: the normalized action at renamed values is
the renamed normalized action. -/
theorem evalT_action {tv tv' : Sig.TermValuation} (A : GActionPattern Sig)
    (hA : A.constructorOnly = true)
    (htv : ∀ x ∈ A.metas, T.normTerm (tv x) = tv x ∧ tv' x = β.ren (tv x))
    (hfix : ∀ t ∈ A.concretes, β.ren (T.normTerm t) = T.normTerm t) :
    A.evalT T tv' = (A.evalT T tv).mapTerms β.ren := by
  simp only [GActionPattern.evalT, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GAction.eval, GAction.mapTerms]
      rw [β.normTerm_eval p hA htv hfix]
  | ProtoAction a args =>
      simp only [GAction.eval, GAction.mapTerms, List.map_map]
      congr 1
      apply List.map_congr_left
      intro q hq
      simp only [Function.comp_apply]
      refine β.normTerm_eval q ((List.all_eq_true.mp hA) q hq) (fun x hx => htv x ?_)
        (fun t ht => hfix t ?_)
      · simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]; exact ⟨q, hq, hx⟩
      · simp only [GActionPattern.concretes, List.mem_flatMap]; exact ⟨q, hq, ht⟩

/-- **The identity**, a renaming of every carrier. -/
@[expose] def id (T : GTheory Sig) : NormalRenaming T where
  ren t := t
  ren_ren _ := rfl
  normal _ h := h
  fresh _ _ h := h
  func _ _ _ _ := by simp

/-- `normTerm_eval` for every pattern, when the renaming fixes every term. -/
theorem normTerm_eval_of_id (hid : ∀ t, β.ren t = t) {tv tv' : Sig.TermValuation}
    (p : Sig.GTermPattern) (htv : ∀ x ∈ p.metas, T.normTerm (tv x) = tv x ∧ tv' x = β.ren (tv x)) :
    T.normTerm (p.eval tv') = β.ren (T.normTerm (p.eval tv)) := by
  rw [hid, GTermPattern.eval_congr (tv₁ := tv') (tv₂ := tv) p fun x hx => by
    rw [(htv x hx).2, hid]]

/-- `evalT_action` for every action pattern, when the renaming fixes every term. -/
theorem evalT_action_of_id (hid : ∀ t, β.ren t = t) {tv tv' : Sig.TermValuation}
    (A : GActionPattern Sig) (htv : ∀ x ∈ A.metas, T.normTerm (tv x) = tv x ∧ tv' x = β.ren (tv x)) :
    A.evalT T tv' = (A.evalT T tv).mapTerms β.ren := by
  have e : β.ren = fun t => t := funext hid
  have hA : A.eval tv' = A.eval tv :=
    GActionPattern.eval_congr A fun x hx => by rw [(htv x hx).2, hid]
  simp only [GActionPattern.evalT, hA, e]
  cases T.normAction (A.eval tv) <;> simp [GAction.mapTerms]

private theorem fixed_of_map_eq {α : Type _} {f : α → α} :
    ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact fixed_of_map_eq h.2 a ha

/-- Over a carrier that is structural at constructors, a renaming that commutes with every
constructor maps every normal form to a normal form once it maps those that are no constructor
application (the atoms and the stuck terms) to normal forms. -/
theorem normal_of_structural {T : GTheory Sig} (hs : T.ConstructorStructural)
    {ren : Sig.GTerm → Sig.GTerm}
    (ctor : ∀ f, Sig.isDestructor f = false →
      ∀ args, ren (.func f args) = .func f (args.map ren))
    (normal_atom : ∀ t, T.normTerm t = t →
      (∀ f args, t = .func f args → Sig.isDestructor f = true) → T.normTerm (ren t) = ren t) :
    ∀ t, T.normTerm t = t → T.normTerm (ren t) = ren t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro h; exact normal_atom _ h (fun _ _ h' => by cases h')
  | const c => intro h; exact normal_atom _ h (fun _ _ h' => by cases h')
  | func f args ih =>
      intro h
      cases hf : Sig.isDestructor f with
      | true =>
          exact normal_atom _ h (fun g bs h' => by
            simp only [GTerm.func.injEq] at h'
            obtain ⟨rfl, -⟩ := h'
            exact hf)
      | false =>
          have hargs : ∀ a ∈ args, T.normTerm a = a := by
            rw [hs.argwise f hf] at h
            simp only [GTerm.func.injEq, true_and] at h
            exact fixed_of_map_eq h
          rw [ctor f hf, hs.argwise f hf, List.map_map]
          congr 1
          apply List.map_congr_left
          intro a ha
          exact ih a ha (hargs a ha)

/-- **A renaming of a carrier that is structural at constructors** (`GTheory.ConstructorStructural`:
normalization fixes atoms and is argument-wise at every symbol that is not a destructor), from
syntactic laws: an involution that fixes fresh names, commutes with every constructor, and maps
every normal form that is no constructor application (an atom, or a stuck term) to a normal form. -/
@[expose] def ofStructural {T : GTheory Sig} (hs : T.ConstructorStructural) (ren : Sig.GTerm → Sig.GTerm)
    (ren_ren : ∀ t, ren (ren t) = t) (fresh : ∀ n, ren (.fresh n) = .fresh n)
    (ctor : ∀ f, Sig.isDestructor f = false →
      ∀ args, ren (.func f args) = .func f (args.map ren))
    (normal_atom : ∀ t, T.normTerm t = t →
      (∀ f args, t = .func f args → Sig.isDestructor f = true) → T.normTerm (ren t) = ren t) :
    NormalRenaming T where
  ren := ren
  ren_ren := ren_ren
  normal := normal_of_structural hs ctor normal_atom
  fresh t _ ht := by
    cases t with
    | metaVar e => exact e.elim
    | fresh n => rw [fresh n]; trivial
    | const _ | func _ _ => exact absurd ht (fun h => h)
  func f hf args hargs := by
    rw [hs.argwise f hf, hs.argwise f hf, ctor f hf, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp_apply, hargs a ha]
    exact normal_of_structural hs ctor normal_atom a (hargs a ha)

end NormalRenaming

/-! ## Corresponding positions of traces whose labels correspond under a map -/

namespace GDetailedTrace

variable {dt dt' : GDetailedTrace Sig}

/-- A visible position of one trace has a counterpart in every trace with as many entries in
`kuFreeLabels`. -/
theorem exists_corresponding_of_length (h : dt.kuFreeLabels.length = dt'.kuFreeLabels.length)
    {k : Nat} (hv : dt.Visible k) : ∃ k', dt.Corresponding dt' k k' := by
  obtain ⟨hk, hne⟩ := hv
  have hget := getElem?_kuFreeLabels_visibleRank hk hne
  have hlt : dt.visibleRank k < ((dt'.map GStep.kuFreeLabel).filter (· ≠ 0)).length := by
    rw [← kuFreeLabels_eq, ← h]
    exact (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨k', hk', hp, hr⟩ := exists_rank_eq (fun l : ActionLabel Sig => decide (l ≠ 0)) hlt
  exact ⟨k', hk, by simpa using hk', hne, by simpa using hp, hr.symm⟩

theorem exists_corresponding_left_of_length
    (h : dt.kuFreeLabels.length = dt'.kuFreeLabels.length) {k' : Nat} (hv : dt'.Visible k') :
    ∃ k, dt.Corresponding dt' k k' :=
  let ⟨k, hk⟩ := exists_corresponding_of_length h.symm hv
  ⟨k, hk.symm⟩

/-- When the entries of `dt'.kuFreeLabels` are those of `dt.kuFreeLabels` under `F`,
corresponding positions carry labels related by `F`, once `KU` actions are dropped. -/
theorem Corresponding.kuFreeLabel_map {F : ActionLabel Sig → ActionLabel Sig}
    (h : dt'.kuFreeLabels = dt.kuFreeLabels.map F) {k k' : Nat}
    (hc : dt.Corresponding dt' k k') :
    ∃ (hk : k < dt.length) (hk' : k' < dt'.length),
      dt'[k'].kuFreeLabel = F dt[k].kuFreeLabel := by
  obtain ⟨hk, hk', h₁, h₂, hr⟩ := hc
  refine ⟨hk, hk', ?_⟩
  have e₁ := getElem?_kuFreeLabels_visibleRank hk h₁
  have e₂ := getElem?_kuFreeLabels_visibleRank hk' h₂
  rw [h, ← hr, List.getElem?_map, e₁] at e₂
  exact (Option.some.inj e₂).symm

/-- **Corresponding positions have corresponding actions other than `KU`**, when the labels of
the two traces correspond under an injective map of actions that keeps `KU` actions apart from
the others. -/
theorem Corresponding.actionAtIdx_map {g : GAction Sig → GAction Sig}
    (hg : Function.Injective g) (hKU : ∀ a, (g a).isKU = a.isKU)
    (h : dt'.kuFreeLabels = dt.kuFreeLabels.map (Multiset.map g)) {k k' : Nat}
    (hc : dt.Corresponding dt' k k') {a : GAction Sig} (ha : a.isKU = false) :
    dt.actionAtIdx a k ↔ dt'.actionAtIdx (g a) k' := by
  obtain ⟨hk, hk', heq⟩ := hc.kuFreeLabel_map h
  have key : ∀ (st : GStep Sig) (b : GAction Sig), b.isKU = false →
      (b ∈ st.label ↔ b ∈ st.kuFreeLabel) := fun st b hb => by
    simp [GStep.kuFreeLabel, Multiset.mem_filter, hb]
  have hga : (g a).isKU = false := by rw [hKU]; exact ha
  constructor
  · rintro ⟨_, hm⟩
    refine ⟨hk', (key _ _ hga).mpr ?_⟩
    rw [heq]
    exact Multiset.mem_map_of_mem g ((key _ _ ha).mp hm)
  · rintro ⟨_, hm⟩
    refine ⟨hk, (key _ _ ha).mpr ?_⟩
    have hm' := (key _ _ hga).mp hm
    rw [heq] at hm'
    exact (Multiset.mem_map_of_injective hg).mp hm'

end GDetailedTrace

/-! ## The invariance -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace NNFFormula

variable {T : GTheory Sig} {dt : GDetailedTrace Sig}

/-- **Lemma 19 under a renaming, for formulas in negation normal form.**  A formula without `KU`
atoms whose time quantifiers are guarded has the same value on two traces whose `kuFreeLabels`
correspond under a renaming of normal forms `β`, when the formula's term patterns are
constructor-only and it does not quantify over public names, or `β` fixes every term; when `β`
fixes the normal forms of the formula's concrete terms, the free message variables have normal
values on the left and their images on the right, and the free time variables are at
corresponding positions.  With the identity renaming this is Tamarin's Lemma 19. -/
theorem evalT_congr_renaming (β : NormalRenaming T) {dt' : GDetailedTrace Sig}
    (h : dt'.kuFreeLabels = dt.kuFreeLabels.map (Multiset.map (GAction.mapTerms β.ren))) :
    ∀ (ψ : NNFFormula Sig) {blockA blockE : List TimeMetaId} {tv tv' : Sig.TermValuation}
      {iv iv' : TimeValuation},
      ψ.kuFree = true → ψ.timeGuardedIn blockA blockE = true →
      (∀ t, β.ren t = t) ∨ (ψ.constructorOnly = true ∧ ψ.quantifiesPub = false) →
      (∀ t ∈ ψ.concretes, β.ren (T.normTerm t) = T.normTerm t) →
      (∀ x ∈ ψ.freeTermMetas, T.normTerm (tv x) = tv x ∧ tv' x = β.ren (tv x)) →
      (∀ j ∈ ψ.freeTimeMetas, dt.Corresponding dt' (iv j) (iv' j)) →
      (ψ.evalT T dt tv iv ↔ ψ.evalT T dt' tv' iv') := by
  have hlen : dt.kuFreeLabels.length = dt'.kuFreeLabels.length := by rw [h, List.length_map]
  intro ψ
  induction ψ with
  | tt | ff => intros; exact Iff.rfl
  | atom b a =>
      intro _ _ tv tv' iv iv' hK _ hR hfix htv hC
      cases a with
      | action A j =>
          have hc := hC j (by simp [freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
          have hA : (A.evalT T tv).isKU = false := by simpa [kuFree] using hK
          have htv' : ∀ x ∈ A.metas, T.normTerm (tv x) = tv x ∧ tv' x = β.ren (tv x) :=
            fun x hx => htv x (by
              simpa [freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas] using hx)
          have hev : A.evalT T tv' = (A.evalT T tv).mapTerms β.ren := by
            rcases hR with hid | ⟨hCO, -⟩
            · exact β.evalT_action_of_id hid A htv'
            · exact β.evalT_action A
                (by simpa [constructorOnly, FormulaAtom.toTrace, TraceFormula.constructorOnly]
                  using hCO) htv'
                (fun t ht => hfix t (by
                  simpa [concretes, FormulaAtom.toTrace, TraceFormula.concretes] using ht))
          have e : dt.actionAtIdx (A.evalT T tv) (iv j) ↔
              dt'.actionAtIdx (A.evalT T tv') (iv' j) := by
            rw [hev]
            exact hc.actionAtIdx_map β.mapTerms_injective β.isKU_mapTerms h hA
          cases b <;> simp only [NNFFormula.evalT, FormulaAtom.evalT, e]
      | tLt i j =>
          have e := (hC i (by simp [freeTimeMetas, FormulaAtom.toTrace,
            TraceFormula.timeMetas])).lt_iff
            (hC j (by simp [freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]))
          cases b <;> simp only [NNFFormula.evalT, FormulaAtom.evalT, e]
      | tEq i j =>
          have e := (hC i (by simp [freeTimeMetas, FormulaAtom.toTrace,
            TraceFormula.timeMetas])).eq_iff
            (hC j (by simp [freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]))
          cases b <;> simp only [NNFFormula.evalT, FormulaAtom.evalT, e]
      | mEq p q =>
          have hv : ∀ r : Sig.GTermPattern, (∀ x ∈ r.metas, x ∈ p.metas ∨ x ∈ q.metas) →
              ∀ x ∈ r.metas, T.normTerm (tv x) = tv x ∧ tv' x = β.ren (tv x) :=
            fun r hr x hx => htv x (by
              simp [freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas, hr x hx])
          have hev : ∀ r : Sig.GTermPattern, (∀ x ∈ r.metas, x ∈ p.metas ∨ x ∈ q.metas) →
              (∀ t ∈ r.concretes, t ∈ p.concretes ∨ t ∈ q.concretes) →
              ((∀ t, β.ren t = t) ∨ r.constructorOnly = true) →
              T.normTerm (r.eval tv') = β.ren (T.normTerm (r.eval tv)) := by
            intro r hr hc hR
            rcases hR with hid | hCO
            · exact β.normTerm_eval_of_id hid r (hv r hr)
            · exact β.normTerm_eval r hCO (hv r hr) (fun t ht => hfix t (by
                simp [concretes, FormulaAtom.toTrace, TraceFormula.concretes, hc t ht]))
          simp only [constructorOnly, FormulaAtom.toTrace, TraceFormula.constructorOnly,
            Bool.and_eq_true] at hR
          have ep := hev p (fun _ hx => .inl hx) (fun _ ht => .inl ht) (hR.imp_right (·.1.1))
          have eq := hev q (fun _ hx => .inr hx) (fun _ ht => .inr ht) (hR.imp_right (·.1.2))
          have e : T.TermEq (p.eval tv) (q.eval tv) ↔ T.TermEq (p.eval tv') (q.eval tv') := by
            simp only [GTheory.TermEq, ep, eq, β.injective.eq_iff]
          cases b <;> simp only [NNFFormula.evalT, FormulaAtom.evalT, e]
  | and a c iha ihc | or a c iha ihc =>
      intro _ _ tv tv' iv iv' hK hG hR hfix htv hC
      simp only [kuFree, timeGuardedIn, constructorOnly, quantifiesPub, Bool.and_eq_true,
        Bool.or_eq_false_iff] at hK hG hR
      have ea := iha (tv := tv) (tv' := tv') (iv := iv) (iv' := iv') hK.1 hG.1
        (hR.imp_right fun h => ⟨h.1.1, h.2.1⟩)
        (fun t ht => hfix t (by simp [concretes, ht]))
        (fun x hx => htv x (by simp [freeTermMetas, hx]))
        (fun j hj => hC j (by simp [freeTimeMetas, hj]))
      have ec := ihc (tv := tv) (tv' := tv') (iv := iv) (iv' := iv') hK.2 hG.2
        (hR.imp_right fun h => ⟨h.1.2, h.2.2⟩)
        (fun t ht => hfix t (by simp [concretes, ht]))
        (fun x hx => htv x (by simp [freeTermMetas, hx]))
        (fun j hj => hC j (by simp [freeTimeMetas, hj]))
      simp only [NNFFormula.evalT, ea, ec]
  | allM s x body ih | exM s x body ih =>
      intro _ _ tv tv' iv iv' hK hG hR hfix htv hC
      simp only [kuFree, timeGuardedIn, constructorOnly, quantifiesPub,
        Bool.or_eq_false_iff] at hK hG hR
      simp only [concretes] at hfix
      simp only [freeTimeMetas] at hC
      -- a sort other than the public names holds of a normal form and of its image together
      have hok : ∀ {t : Sig.GTerm}, T.normTerm t = t → (s.ok (β.ren t) ↔ s.ok t) := by
        intro t ht
        rcases hR with hid | ⟨-, hP, -⟩
        · rw [hid]
        · exact β.ok_iff hP ht
      have hR' : (∀ t, β.ren t = t) ∨
          (body.constructorOnly = true ∧ body.quantifiesPub = false) :=
        hR.imp_right fun h => ⟨h.1, h.2.2⟩
      -- the values of `x` on the two sides: a normal form and its image
      have hrel : ∀ {n n' : Sig.GTerm}, T.normTerm n = n → n' = β.ren n →
          ∀ y ∈ body.freeTermMetas, T.normTerm ((tv.set x n) y) = (tv.set x n) y ∧
            (tv'.set x n') y = β.ren ((tv.set x n) y) := by
        intro n n' hn hn' y hy
        by_cases hyx : y = x
        · subst hyx; simp [TermValuation.set, hn, hn']
        · simpa [TermValuation.set, hyx] using htv y (by simp [freeTermMetas, hy, hyx])
      have ihn := fun {n n' : Sig.GTerm} (hn : T.normTerm n = n) (hn' : n' = β.ren n) =>
        ih (tv := tv.set x n) (tv' := tv'.set x n') (iv := iv) (iv' := iv') hK hG hR' hfix
          (hrel hn hn') hC
      simp only [NNFFormula.evalT]
      first
        | constructor
          · intro hall t' hs'
            have hn' := T.normTerm_idempotent t'
            have hn := β.normal _ hn'
            have hall' := hall (β.ren (T.normTerm t')) (by rw [hn, hok hn']; exact hs')
            rw [hn] at hall'
            exact (ihn hn (β.ren_ren _).symm).mp hall'
          · intro hall' t hs
            have hn := T.normTerm_idempotent t
            have hn' := β.normal _ hn
            have h' := hall' (β.ren (T.normTerm t)) (by rw [hn', hok hn]; exact hs)
            rw [hn'] at h'
            exact (ihn hn rfl).mpr h'
        | constructor
          · rintro ⟨t, hs, hb⟩
            have hn := T.normTerm_idempotent t
            have hn' := β.normal _ hn
            refine ⟨β.ren (T.normTerm t), by rw [hn', hok hn]; exact hs, ?_⟩
            rw [hn']
            exact (ihn hn rfl).mp hb
          · rintro ⟨t', hs', hb'⟩
            have hn' := T.normTerm_idempotent t'
            have hn := β.normal _ hn'
            refine ⟨β.ren (T.normTerm t'), by rw [hn, hok hn']; exact hs', ?_⟩
            rw [hn]
            exact (ihn hn (β.ren_ren _).symm).mpr hb'
  | allT i body ih =>
      intro _ _ tv tv' iv iv' hK hG hR hfix htv hC
      simp only [kuFree, constructorOnly, quantifiesPub, concretes] at hK hR hfix
      simp only [timeGuardedIn, Bool.and_eq_true, Bool.or_eq_true] at hG
      -- the free time points of `∀ #i. body` are visible on both traces
      have hv₁ := fun x hx => (hC x hx).visible
      have hv₂ := fun x hx => (hC x hx).symm.visible
      simp only [freeTimeMetas] at hC
      simp only [freeTermMetas] at htv
      simp only [NNFFormula.evalT]
      constructor
      · intro hall k'
        by_cases hv : dt'.Visible k'
        · obtain ⟨k, hk⟩ := GDetailedTrace.exists_corresponding_left_of_length hlen hv
          exact (ih hK hG.2 hR hfix htv (corresponding_set hC hk)).mp (hall k)
        · exact evalT_of_allT_guarded hK hG.1 hv₂ hv
      · intro hall k
        by_cases hv : dt.Visible k
        · obtain ⟨k', hk⟩ := GDetailedTrace.exists_corresponding_of_length hlen hv
          exact (ih hK hG.2 hR hfix htv (corresponding_set hC hk)).mpr (hall k')
        · exact evalT_of_allT_guarded hK hG.1 hv₁ hv
  | exT i body ih =>
      intro _ _ tv tv' iv iv' hK hG hR hfix htv hC
      simp only [kuFree, constructorOnly, quantifiesPub, concretes] at hK hR hfix
      simp only [timeGuardedIn, Bool.and_eq_true, Bool.or_eq_true] at hG
      have hv₁ := fun x hx => (hC x hx).visible
      have hv₂ := fun x hx => (hC x hx).symm.visible
      simp only [freeTimeMetas] at hC
      simp only [freeTermMetas] at htv
      simp only [NNFFormula.evalT]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨k', hc⟩ := GDetailedTrace.exists_corresponding_of_length hlen
          (visible_of_exT_guarded hK hG.1 hv₁ hk)
        exact ⟨k', (ih hK hG.2 hR hfix htv (corresponding_set hC hc)).mp hk⟩
      · rintro ⟨k', hk'⟩
        obtain ⟨k, hc⟩ := GDetailedTrace.exists_corresponding_left_of_length hlen
          (visible_of_exT_guarded hK hG.1 hv₂ hk')
        exact ⟨k, (ih hK hG.2 hR hfix htv (corresponding_set hC hc)).mpr hk'⟩

end NNFFormula

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A stuck-invariant formula has the same value on two traces whose labels correspond under a
renaming of normal forms.**  The labels are compared once `KU` actions and silent steps are dropped
(`kuFreeLabels`), and the renaming has to fix the normal forms of the formula's concrete terms. The
formula is closed, so the valuations do not matter.  This is what the bridge to the split attacker
with destructor constructions, which applies destructors too, needs of the formula: a
counterexample against the split attacker with destructor constructions and the trace built from it
by swapping every stuck term with its stand-in, a public constant the formula does not name, are
counterexamples together. -/
theorem TraceFormula.evalT_congr_renaming {φ : TraceFormula Sig} (hφ : φ.stuckInvariantB = true)
    {T : GTheory Sig} (β : NormalRenaming T)
    (hfix : ∀ t ∈ φ.concretes, β.ren (T.normTerm t) = T.normTerm t)
    {dt dt' : GDetailedTrace Sig}
    (h : dt'.kuFreeLabels = dt.kuFreeLabels.map (Multiset.map (GAction.mapTerms β.ren)))
    (tv tv' : Sig.TermValuation) (iv iv' : TimeValuation) :
    φ.evalT T dt tv iv ↔ φ.evalT T dt' tv' iv' := by
  simp only [stuckInvariantB, bridgeableB, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hφ
  obtain ⟨⟨⟨⟨hK, hG⟩, hC⟩, hCO⟩, hP⟩ := hφ
  have h₁ := φ.toNNF_evalT T true dt tv iv
  have h₂ := φ.toNNF_evalT T true dt' tv' iv'
  simp only [↓reduceIte] at h₁ h₂
  rw [← h₁, ← h₂]
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hC
  refine NNFFormula.evalT_congr_renaming β h _ (kuFree_toNNF hK true) hG
    (.inr ⟨by rw [constructorOnly_toNNF]; exact hCO, by rw [quantifiesPub_toNNF]; exact hP⟩)
    (by rw [concretes_toNNF]; exact hfix) (fun x hx => ?_) (fun j hj => ?_)
  · simp [hC.1] at hx
  · simp [hC.2] at hj

/-- **Tamarin's Lemma 19** (CSF'12, extended version, Lemma 19): a bridgeable formula has the
same value on any two traces with the same labels once `KU` actions and silent steps are
dropped, whatever the valuations.  It is the invariance under the identity renaming. -/
theorem TraceFormula.evalT_congr_kuFreeLabels {φ : TraceFormula Sig}
    (hb : φ.bridgeableB = true) {T : GTheory Sig} {dt dt' : GDetailedTrace Sig}
    (h : dt.kuFreeLabels = dt'.kuFreeLabels) (tv : Sig.TermValuation) (iv iv' : TimeValuation) :
    φ.evalT T dt tv iv ↔ φ.evalT T dt' tv iv' := by
  simp only [bridgeableB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
  obtain ⟨⟨hK, hG⟩, hC⟩ := hb
  have h₁ := φ.toNNF_evalT T true dt tv iv
  have h₂ := φ.toNNF_evalT T true dt' tv iv'
  simp only [↓reduceIte] at h₁ h₂
  rw [← h₁, ← h₂]
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hC
  refine NNFFormula.evalT_congr_renaming (NormalRenaming.id T) ?_ _ (kuFree_toNNF hK true) hG
    (.inl fun _ => rfl) (fun _ _ => rfl) (fun x hx => ?_) (fun j hj => ?_)
  · rw [h]
    conv_lhs => rw [← List.map_id dt'.kuFreeLabels]
    refine List.map_congr_left fun l _ => ?_
    conv_lhs => rw [← Multiset.map_id l]
    refine Multiset.map_congr rfl fun a _ => ?_
    cases a <;> simp [GAction.mapTerms, NormalRenaming.id]
  · simp [hC.1] at hx
  · simp [hC.2] at hj

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GAction
export Tamalean.Spec.GActionPattern (concretes)
end GAction

end Tamalean.Spec
