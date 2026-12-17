module

public import Tamalean.Metatheory.Normalized.DestructorFreeSound
import Tamalean.Metatheory.Theory.DestructorConservativeSound
public import Tamalean.Engine.Theory.DestructorConservative

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {TSig : GTermSignature} [Destructors TSig]

/-- Evaluating a constructor-only pattern under a constructor-only valuation stays
constructor-only.  (The valuation side is what the trace invariant supplies.) -/
theorem GTermPattern.eval_constructorOnly {tv : Sig.TermValuation}
    (htv : ∀ id, (tv id).constructorOnly = true) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → (p.eval tv).constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; simpa [GTerm.eval] using htv id
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro hp
      rw [GTermPattern.constructorOnly_func] at hp
      simp only [Bool.and_eq_true] at hp
      rw [GTermPattern.eval_func, GTerm.constructorOnly_func]
      simp only [Bool.and_eq_true]
      refine ⟨hp.1, ?_⟩
      rw [List.all_eq_true]
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ih a ha ((List.all_eq_true.mp hp.2) a ha)

/-- **The conditional law.**  If the carrier is the identity on constructor-only terms, then on
constructor-only patterns under a constructor-only valuation, theory evaluation is plain
evaluation — what the five checker gates are really asking for. -/
theorem GTermPattern.evalT_eq_eval_of_constructorId (T : GTheory Sig)
    (hid : ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t)
    {p : Sig.GTermPattern} (hp : p.constructorOnly = true)
    {tv : Sig.TermValuation} (htv : ∀ id, (tv id).constructorOnly = true) :
    p.evalT T tv = p.eval tv :=
  hid _ (GTermPattern.eval_constructorOnly htv p hp)

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {TSig : GTermSignature} [Destructors TSig]

/-! ### Fact and action levels: the carrier is the identity on constructor-only facts -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {TSig : GTermSignature} [Destructors TSig]

theorem GTheory.normFact_eq_self_of_constructorId (T : GTheory Sig)
    (hid : ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t)
    {F : GFact Sig} (hF : F.constructorOnly = true) : T.normFact F = F := by
  rw [T.normFact_eq]
  cases F with
  | In t | Out t | Fr t | KD t | KU t | K t =>
      simp only [GFact.mapTerms, hid t hF]
  | ProtoFact s args =>
      simp only [GFact.mapTerms]
      congr 1
      have : args.map T.normTerm = args.map id :=
        List.map_congr_left (fun t ht => hid t ((List.all_eq_true.mp hF) t ht))
      simpa using this

theorem GTheory.normAction_eq_self_of_constructorId (T : GTheory Sig)
    (hid : ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t)
    {A : GAction Sig} (hA : A.constructorOnly = true) : T.normAction A = A := by
  rw [T.normAction_eq]
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GAction.mapTerms, hid t hA]
  | ProtoAction s args =>
      simp only [GAction.mapTerms]
      congr 1
      have : args.map T.normTerm = args.map id :=
        List.map_congr_left (fun t ht => hid t ((List.all_eq_true.mp hA) t ht))
      simpa using this

/-! ## Bridging the signature split and the destructor rules -/

/-- `ruleFor` finds a rule for its own head. -/
theorem DestructorRules.ruleFor_head {D : DestructorRules TSig} {f : TSig.FunSym}
    {r : GRewriteRule TSig} (h : D.ruleFor f = some r) : r.head = f := by
  have := List.find?_some h
  simpa using this

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {TSig : GTermSignature} [Destructors TSig]

/-- **The bridge.**  Every destructor rule's head is a destructor — which is the first conjunct of
`GRewriteRule.valid`, and holds by definition for a generated model, whose destructors are the
heads of its destructor equations (`DestructorRules.isDestructor`).  Hence the signature's
`constructorOnly` implies the destructor layer's `destrFree`. -/
theorem destrFree_of_constructorOnly (D : DestructorRules TSig)
    (hheads : ∀ r ∈ D.rules, TSig.isDestructor r.head = true) :
    ∀ t : GTerm TSig, t.constructorOnly = true → destrFree D t = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rfl
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      rw [show (GTerm.func f args).constructorOnly
            = (!TSig.isDestructor f && GTerm.constructorOnlyList args) from rfl] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      show ((D.ruleFor f).isNone && destrFreeList D args) = true
      simp only [Bool.and_eq_true]
      constructor
      · -- `f` is not a destructor, so no rule has it as head
        cases hr : D.ruleFor f with
        | none => rfl
        | some r =>
            exfalso
            have hmem : r ∈ D.rules := List.mem_of_find?_eq_some hr
            have := hheads r hmem
            rw [DestructorRules.ruleFor_head hr] at this
            rw [this] at h
            exact absurd h.1 (by simp)
      · -- and every argument is constructor-only
        have hargs : ∀ a ∈ args, a.constructorOnly = true := by
          intro a ha
          rw [GTerm.constructorOnlyList_eq] at h
          exact (List.all_eq_true.mp h.2) a ha
        clear h
        induction args with
        | nil => rfl
        | cons a as ihl =>
            show (destrFree D a && destrFreeList D as) = true
            simp only [Bool.and_eq_true]
            exact ⟨ih a (by simp) (hargs a (by simp)),
                   ihl (fun b hb => ih b (by simp [hb])) (fun b hb => hargs b (by simp [hb]))⟩

/-! ## Carriers that satisfy the conditional law -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {TSig : GTermSignature} [Destructors TSig]

/-- The flag unpacks to the structural law. -/
theorem GTheory.constructorStructural_spec (T : GTheory Sig)
    (h : T.constructorStructural = true) : T.ConstructorStructural :=
  ⟨(T.constructorStructural_sound h).1, (T.constructorStructural_sound h).2.1,
   (T.constructorStructural_sound h).2.2⟩

/-- **Argument-wise + fixed atoms gives the identity on destructor-free terms.**  This is the
step the reduction gates take. -/
theorem GTheory.ConstructorStructural.normTerm_id (T : GTheory Sig)
    (h : T.ConstructorStructural) :
    ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; exact h.fresh n
  | const c => intro _; exact h.const c
  | func f args ih =>
      intro hco
      rw [GTerm.constructorOnly_func] at hco
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hco
      rw [h.argwise f hco.1 args]
      congr 1
      have : args.map T.normTerm = args.map id :=
        List.map_congr_left fun a ha => ih a ha ((List.all_eq_true.mp hco.2) a ha)
      simpa using this

theorem GTheory.normTerm_id_of_constructorStructural (T : GTheory Sig)
    (h : T.constructorStructural = true) :
    ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t :=
  GTheory.ConstructorStructural.normTerm_id T (T.constructorStructural_spec h)

/-- A rewrite-theory carrier whose normalizer is structural, so the reduction gates stay
sharp.  Everything but the flag is `GTheory.ofRTheory`. -/
def GTheory.ofRTheoryCS (R : RTheory Sig.toGTermSignature)
    (hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false → R.isOpaque f = true) : GTheory Sig :=
  { GTheory.ofRTheory R with
      constructorStructural := true
      constructorStructural_sound := fun _ =>
        ⟨R.gated.fresh, R.gated.const, fun f hf args => R.gated.argwise f (hop f hf) args⟩ }

@[simp] theorem GTheory.ofRTheoryCS_normTerm (R : RTheory Sig.toGTermSignature) (hop) :
    (GTheory.ofRTheoryCS R hop).normTerm = (GTheory.ofRTheory R).normTerm := rfl

@[simp] theorem GTheory.ofRTheoryCS_normFact (R : RTheory Sig.toGTermSignature) (hop) :
    (GTheory.ofRTheoryCS R hop).normFact = (GTheory.ofRTheory R).normFact := rfl

@[simp] theorem GTheory.ofRTheoryCS_normAction (R : RTheory Sig.toGTermSignature) (hop) :
    (GTheory.ofRTheoryCS R hop).normAction = (GTheory.ofRTheory R).normAction := rfl

theorem GTheory.ofRTheoryCS_constructorStructural (R : RTheory Sig.toGTermSignature) (hop) :
    (GTheory.ofRTheoryCS R hop).constructorStructural = true := rfl

theorem GTheory.ofRTheoryCS_structural (R : RTheory Sig.toGTermSignature) (hop) :
    (GTheory.ofRTheoryCS R hop).ConstructorStructural :=
  GTheory.constructorStructural_spec _ (GTheory.ofRTheoryCS_constructorStructural R hop)

end Tamalean.Engine
