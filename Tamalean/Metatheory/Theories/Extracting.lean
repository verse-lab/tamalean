module

public import Tamalean.Metatheory.Theories.NonCancelling
public import Tamalean.Engine.Proof.Checker.ExtractingShapes
import Tamalean.Metatheory.Proof.Sources.Deduction

/-!
# The built-in redundancy criteria over a theory with a rule that extracts

A theory whose symbols cancel at most to an argument but one, `d`, whose rule extracts from its
first argument: `hdec(henc(m, pk(s)), s) ⇒ m`.  Normal deduction over it (`deduction`):

* **a normal application** at `d` is one where the rule does not fire (Tamarin's N1); elsewhere,
  one whose normal form is on the layer;
* **`d`'s deconstruction at its first argument is admitted where the rule fires**; no other
  deconstruction at a theory symbol is;
* **no symbol is `single`**.

The theory's laws (`Laws`) say how what the rule extracts from a term built by a normal
application is made from the application's arguments (`Route`): one of them, what the rule
extracts from one of them, or a theory application of such parts.  For `hdec`, a ciphertext
`henc(m, k)` built by `henc` gives `m`, and one merged by `hadd` from `henc(m₁, k)` and
`henc(m₂, k)` gives `padd(m₁, m₂)`.  Both closures follow that recursion back through the run
(`extBlock`): where the run has the ciphertext as `KD`, `d`'s deconstruction; where it has it only
as `KU`, the parts from the construction that made it, then their application by a block it is
given, here the construction (`kuCons`).  The block's proofs read the theory only through where
the rule fires (`Fires`), what the tests say at `d` (`AtD`) and the routes, so a slice of `d` over
slices that cancel uses them too (`ExtractingOver.lean`).

The search reads which patterns `d`'s deconstruction never fires on (`patterns`): a fresh or public
name, an application of a constructor off the theory, or of a symbol of the laws' `stuck`, and an
application of `d` to such a pattern, or to an application from whose argument, such a pattern, the
rule extracts (the laws' `ext`).  A model
gets the criteria from `Requirements`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Extracting
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
  Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.StandardRegistry
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Routes -/

/-- **What the rule extracts from `c`** with the keys. -/
abbrev extract (T : GTheory Sig) (d : Sig.FunSym) (c : Sig.GTerm) (keys : List Sig.GTerm) :
    Sig.GTerm :=
  T.normTerm (.func d (c :: keys))

/-- A part read off the arguments of a construction: the `k`-th argument, or what the rule
extracts from it. -/
inductive Part where
  | arg (k : Nat)
  | ext (k : Nat)

/-- **How what the rule extracts from a term built by a normal application is made** from the
application's arguments: a part, or an application of a theory symbol to parts. -/
inductive Route (Sig : GProtocolSignature) where
  | part (p : Part)
  | app (h : Sig.FunSym) (ps : List Part)

section Routes

variable (T : GTheory Sig) (inT : Sig.FunSym → Bool) (d : Sig.FunSym) (gargs keys : List Sig.GTerm)

/-- The value of a part. -/
def Part.value : Part → Sig.GTerm
  | .arg k => gargs.getD k (.const "")
  | .ext k => extract T d (gargs.getD k (.const "")) keys

/-- The part's argument exists, and the rule fires where the part extracts. -/
def Part.Ok : Part → Prop
  | .arg k => k < gargs.length
  | .ext k => k < gargs.length ∧ extractingFires T d (gargs.getD k (.const "") :: keys) = true

/-- **The route makes `x`.** -/
def Route.Ok (x : Sig.GTerm) : Route Sig → Prop
  | .part p => p.Ok T d gargs keys ∧ p.value T d gargs keys = x
  | .app h ps => inT h = true ∧ h ≠ d ∧ ps.length = Sig.funArity h ∧
      (∀ p ∈ ps, p.Ok T d gargs keys) ∧
      T.normTerm (.func h (ps.map (Part.value T d gargs keys))) = x

end Routes

/-- **The rule extracts the `k`-th argument** of what an application at `g` makes, where
`ext g = some k` and the rule fires on it. -/
def ExtractsAt (T : GTheory Sig) (d : Sig.FunSym) (ext : Sig.FunSym → Option Nat) : Prop :=
  ∀ g k, ext g = some k → ∀ gargs keys : List Sig.GTerm, (∀ a ∈ gargs, T.normTerm a = a) →
    (∀ k ∈ keys, T.normTerm k = k) →
    extractingFires T d (T.normTerm (.func g gargs) :: keys) = true →
    gargs[k]? = some (extract T d (T.normTerm (.func g gargs)) keys)

/-- **The laws of a theory with a rule at `d` that extracts**, with the theory symbols `inT`:
the other symbols cancel at most to an argument (`offLayer`); the rule fires only on a term on
the layer (`fires_onLayer`), not on an application of `d` where it does not fire
(`fires_not_d`), nor on an application of a symbol of `stuck` (`stuck_spec`); where it fires
on what a normal application at another symbol made, `route` says how that is made from the
application's arguments (`route_ok`); and at a symbol of `ext` it extracts an argument
(`extracts`), none by default. -/
structure Laws (T : GTheory Sig) (inT : Sig.FunSym → Bool) (d : Sig.FunSym) where
  route : Sig.FunSym → List Sig.GTerm → List Sig.GTerm → Route Sig
  stuck : Sig.FunSym → Bool
  inT_d : inT d = true
  arity_d : 0 < Sig.funArity d
  offLayer : ∀ g, inT g = true → g ≠ d → ∀ args : List Sig.GTerm,
    (∀ a ∈ args, T.normTerm a = a) → onLayer inT (T.normTerm (.func g args)) = false →
    T.normTerm (.func g args) ∈ args
  fires_onLayer : ∀ c keys, T.normTerm c = c → (∀ k ∈ keys, T.normTerm k = k) →
    extractingFires T d (c :: keys) = true → onLayer inT c = true
  fires_not_d : ∀ args keys, (∀ a ∈ args, T.normTerm a = a) → (∀ k ∈ keys, T.normTerm k = k) →
    extractingFires T d args = false → extractingFires T d (.func d args :: keys) = false
  stuck_spec : ∀ g, stuck g = true → ∀ args keys, (∀ k ∈ keys, T.normTerm k = k) →
    extractingFires T d (T.normTerm (.func g args) :: keys) = false
  route_ok : ∀ g, inT g = true → g ≠ d → ∀ gargs : List Sig.GTerm,
    gargs.length = Sig.funArity g → (∀ a ∈ gargs, T.normTerm a = a) →
    onLayer inT (T.normTerm (.func g gargs)) = true → ∀ keys : List Sig.GTerm,
    (∀ k ∈ keys, T.normTerm k = k) → keys.length + 1 = Sig.funArity d →
    extractingFires T d (T.normTerm (.func g gargs) :: keys) = true →
    (route g gargs keys).Ok T inT d gargs keys (extract T d (T.normTerm (.func g gargs)) keys)
  ext : Sig.FunSym → Option Nat := fun _ => none
  extracts : ExtractsAt T d ext := by intro _ _ h; cases h

/-! ## The tests -/

/-- **Normal deduction over the theory**, with the carrier `T`. -/
def deduction (T : GTheory Sig) (inT : Sig.FunSym → Bool) (d : Sig.FunSym) : TheoryDeduction Sig where
  inT := inT
  normalApp := extractingNormalApp T inT d
  admits := extractingAdmits T d
  single := []

/-- Off a layer, off any of its parts. -/
theorem onLayer_of_le {inT inJ : Sig.FunSym → Bool} (hJ : ∀ g, inT g = true → inJ g = true)
    {t : Sig.GTerm} (h : onLayer inJ t = false) : onLayer inT t = false := by
  cases t with
  | func g _ =>
      cases hg : inT g
      · simp [onLayer, hg]
      · simp [onLayer, hJ g hg] at h
  | _ => rfl

/-- **Where the rule at `d` fires**, with the layer `inT` it reads: on a term on the layer only,
and not on an application of `d` where it does not fire.  A theory's laws give it
(`Laws.fires`); so does a slice for `d` over the slices below it. -/
structure Fires (T : GTheory Sig) (inT : Sig.FunSym → Bool) (d : Sig.FunSym) : Prop where
  inT_d : inT d = true
  arity_d : 0 < Sig.funArity d
  onLayer : ∀ c keys, T.normTerm c = c → (∀ k ∈ keys, T.normTerm k = k) →
    extractingFires T d (c :: keys) = true → onLayer inT c = true
  not_d : ∀ args keys, (∀ a ∈ args, T.normTerm a = a) → (∀ k ∈ keys, T.normTerm k = k) →
    extractingFires T d args = false → extractingFires T d (.func d args :: keys) = false

theorem Laws.fires {T : GTheory Sig} {inT : Sig.FunSym → Bool} {d : Sig.FunSym}
    (L : Laws T inT d) : Fires T inT d :=
  ⟨L.inT_d, L.arity_d, L.fires_onLayer, L.fires_not_d⟩

/-- **What tests `D` say at `d`**: the layer's symbols are theirs, a normal application at `d` is
one where the rule does not fire, `d`'s deconstruction is admitted where it fires, and `d` is not
`single`. -/
structure AtD (T : GTheory Sig) (inT : Sig.FunSym → Bool) (d : Sig.FunSym)
    (D : TheoryDeduction Sig) : Prop where
  inT : ∀ g, inT g = true → D.inT g = true
  normalApp : ∀ args, D.normalApp d args = !extractingFires T d args
  admits : ∀ i t keys, D.admits d i t keys = extractingAdmits T d d i t keys
  single : d ∉ D.single

/-- Tests that agree with the theory's say at `d` what its tests say. -/
theorem AtD.of_agrees {T : GTheory Sig} {inT : Sig.FunSym → Bool} {d : Sig.FunSym}
    (hdT : inT d = true) {D : TheoryDeduction Sig} (hD : D.AgreesOn (deduction T inT d)) :
    AtD T inT d D where
  inT g hg := hD.inT g hg
  normalApp args := by rw [hD.normalApp d hdT]; simp [deduction, extractingNormalApp]
  admits i t keys := by rw [hD.admits d hdT]; rfl
  single h := by have := (hD.single d hdT).mp h; cases this

/-- The `k`-th pattern is one the rule never fires on. -/
theorem neverFiresAt_some {inT stuck : Sig.FunSym → Bool} {ext : Sig.FunSym → Option Nat}
    {d : Sig.FunSym} {sorted : Sig.GTermPattern → Bool} :
    ∀ {ps : List Sig.GTermPattern} {k : Nat},
      extractingNeverFiresAt inT stuck ext d sorted ps k = true →
      ∃ q, ps[k]? = some q ∧ extractingNeverFires inT stuck ext d sorted q = true
  | p :: _, 0, h => ⟨p, rfl, by simpa [extractingNeverFiresAt] using h⟩
  | _ :: _, _ + 1, h => by
      simp only [extractingNeverFiresAt] at h
      simpa using neverFiresAt_some h
  | [], _, h => by simp [extractingNeverFiresAt] at h

/-- `neverFires_sound`, on patterns of size below `n`. -/
theorem neverFires_sound_lt {T : GTheory Sig} {inT inJ : Sig.FunSym → Bool} {d : Sig.FunSym}
    (F : Fires T inT d) (hJ : ∀ g, inT g = true → inJ g = true) (hroots : T.OffLayerRoots inJ)
    {stuck : Sig.FunSym → Bool}
    (hstuck : ∀ g, stuck g = true → ∀ args keys, (∀ k ∈ keys, T.normTerm k = k) →
      extractingFires T d (T.normTerm (.func g args) :: keys) = false)
    {ext : Sig.FunSym → Option Nat} (hext : ExtractsAt T d ext)
    {sorted : Sig.GTermPattern → Bool} {tv : Sig.TermValuation}
    (hsorted : ∀ q, sorted q = true →
      (T.normTerm (q.eval tv)).IsFresh ∨ (T.normTerm (q.eval tv)).IsConst)
    (n : Nat) : ∀ p : Sig.GTermPattern, sizeOf p < n →
      extractingNeverFires inJ stuck ext d sorted p = true →
      ∀ keys : List Sig.GTerm, (∀ k ∈ keys, T.normTerm k = k) →
      extractingFires T d (T.normTerm (p.eval tv) :: keys) = false := by
  induction n with
  | zero => intro p hsz; omega
  | succ n ih =>
    intro p hsz hp keys hkn
    have hcn := T.normTerm_idempotent (p.eval tv)
    -- off the layer, the rule does not fire
    have hoff : onLayer inT (T.normTerm (p.eval tv)) = false →
        extractingFires T d (T.normTerm (p.eval tv) :: keys) = false := fun ho => by
      cases hf : extractingFires T d _
      · rfl
      · rw [F.onLayer _ _ hcn hkn hf] at ho
        cases ho
    have hsort : sorted p = true → extractingFires T d (T.normTerm (p.eval tv) :: keys) = false :=
      fun hs => hoff (by
        rcases hsorted p hs with hf | hf <;>
          · revert hf
            cases T.normTerm (p.eval tv) <;> simp [GTerm.IsFresh, GTerm.IsConst, onLayer])
    cases p with
    | func h ps =>
        simp only [extractingNeverFires, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_true_eq] at hp
        rcases hp with ((hs | ⟨hd, hn⟩) | hs) | ⟨hhd, hfirst⟩
        · exact hsort hs
        · refine hoff (onLayer_of_le hJ ?_)
          rw [GTermPattern.eval_func]
          exact (hroots h hd hn _).1
        · rw [GTermPattern.eval_func]
          exact hstuck h hs _ _ hkn
        · rw [hhd]
          obtain _ | ⟨p₁, rest⟩ := ps
          · simp [extractingNeverFiresFirst] at hfirst
          have hvs : T.normTerm ((GTerm.func d (p₁ :: rest)).eval tv) =
              T.normTerm (.func d (T.normTerm (p₁.eval tv) ::
                rest.map fun q => T.normTerm (q.eval tv))) := by
            rw [GTermPattern.eval_func]
            exact T.normFunc_congr d _ _ (by simp [Function.comp_def, T.normTerm_idempotent])
          have hks : ∀ k ∈ rest.map (fun q => T.normTerm (q.eval tv)), T.normTerm k = k := by
            intro k hk
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp hk
            exact T.normTerm_idempotent _
          -- `d` either stays as it is, or is what the rule extracts
          have hstep : (extractingFires T d (T.normTerm (p₁.eval tv) ::
                rest.map fun q => T.normTerm (q.eval tv)) = true →
              extractingFires T d (extract T d (T.normTerm (p₁.eval tv))
                (rest.map fun q => T.normTerm (q.eval tv)) :: keys) = false) →
              extractingFires T d (T.normTerm ((GTerm.func d (p₁ :: rest)).eval tv) :: keys) =
                false := fun hx => by
            rw [hvs]
            cases hf : extractingFires T d (T.normTerm (p₁.eval tv) ::
                rest.map fun q => T.normTerm (q.eval tv)) with
            | false =>
                have hn : T.normTerm (.func d (T.normTerm (p₁.eval tv) ::
                    rest.map fun q => T.normTerm (q.eval tv))) =
                    .func d (T.normTerm (p₁.eval tv) ::
                      rest.map fun q => T.normTerm (q.eval tv)) := by
                  simpa [extractingFires] using hf
                rw [hn]
                exact F.not_d _ keys (fun a ha => by
                  rcases List.mem_cons.mp ha with rfl | ha
                  · exact T.normTerm_idempotent _
                  · exact hks a ha) hkn hf
            | true => exact hx hf
          have hone : extractingNeverFires inJ stuck ext d sorted p₁ = true →
              extractingFires T d (T.normTerm ((GTerm.func d (p₁ :: rest)).eval tv) :: keys) =
                false := fun h₁ => hstep fun hf => by
            have hlt : sizeOf p₁ < n := by
              simp only [GTerm.func.sizeOf_spec, List.cons.sizeOf_spec] at hsz
              omega
            rw [ih p₁ hlt h₁ _ hks] at hf
            cases hf
          cases p₁ with
          | func C qs =>
              simp only [extractingNeverFiresFirst, Bool.or_eq_true] at hfirst
              rcases hfirst with h₁ | hC
              · exact hone h₁
              · cases hk : ext C with
                | none => rw [hk] at hC; cases hC
                | some k =>
                    rw [hk] at hC
                    obtain ⟨q, hq, hnq⟩ := neverFiresAt_some hC
                    refine hstep fun hf => ?_
                    have hc : T.normTerm ((GTerm.func C qs).eval tv) =
                        T.normTerm (.func C (qs.map fun q => T.normTerm (q.eval tv))) := by
                      rw [GTermPattern.eval_func]
                      exact T.normFunc_congr C _ _
                        (by simp [Function.comp_def, T.normTerm_idempotent])
                    rw [hc] at hf ⊢
                    have hx := hext C k hk _ _ (fun a ha => by
                      obtain ⟨q', -, rfl⟩ := List.mem_map.mp ha
                      exact T.normTerm_idempotent _) hks hf
                    rw [List.getElem?_map, hq] at hx
                    rw [← Option.some.inj hx]
                    have hlt : sizeOf q < n := by
                      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hq)
                      simp only [GTerm.func.sizeOf_spec, List.cons.sizeOf_spec] at hsz
                      omega
                    exact ih q hlt hnq keys hkn
          | _ =>
              simp only [extractingNeverFiresFirst] at hfirst
              exact hone hfirst
    | _ => exact hsort (by simpa [extractingNeverFires] using hp)

/-- **The rule never fires where `extractingNeverFires` says so**: on a name, off the layer, at a
symbol of `stuck`, and at an application of `d` that stays (`Fires.not_d`) or is what the rule
extracts from its first argument. -/
theorem neverFires_sound {T : GTheory Sig} {inT inJ : Sig.FunSym → Bool} {d : Sig.FunSym}
    (F : Fires T inT d) (hJ : ∀ g, inT g = true → inJ g = true) (hroots : T.OffLayerRoots inJ)
    {stuck : Sig.FunSym → Bool}
    (hstuck : ∀ g, stuck g = true → ∀ args keys, (∀ k ∈ keys, T.normTerm k = k) →
      extractingFires T d (T.normTerm (.func g args) :: keys) = false)
    {ext : Sig.FunSym → Option Nat} (hext : ExtractsAt T d ext)
    {sorted : Sig.GTermPattern → Bool} {tv : Sig.TermValuation}
    (hsorted : ∀ q, sorted q = true →
      (T.normTerm (q.eval tv)).IsFresh ∨ (T.normTerm (q.eval tv)).IsConst)
    (p : Sig.GTermPattern) (hp : extractingNeverFires inJ stuck ext d sorted p = true)
    (keys : List Sig.GTerm) (hkn : ∀ k ∈ keys, T.normTerm k = k) :
    extractingFires T d (T.normTerm (p.eval tv) :: keys) = false :=
  neverFires_sound_lt F hJ hroots hstuck hext hsorted _ p (Nat.lt_succ_self _) hp keys hkn

/-- **The tests on the patterns of a context**: no deconstruction at a theory symbol has an
admitted instance, but `d`'s at its first argument, and that one has none on a pattern the rule
never fires on (`extractingUnadmitted`, `neverFires_sound`): among them a pattern at a constructor
outside the model's theory symbols `inJ`, among them the theory's, whose roots the carrier keeps off
their layer. -/
def patterns (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)
    (d : Sig.FunSym) (L : Laws registry.theory inT d) {inJ : Sig.FunSym → Bool}
    (hJ : ∀ g, inT g = true → inJ g = true) (hroots : registry.theory.OffLayerRoots inJ) :
    NormalDeduction.PatternTests registry (deduction registry.theory inT d) where
  never := extractingNever d
  unadmitted := extractingUnadmitted inJ L.stuck L.ext d
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound {g i} h _ _ := by
    simp only [extractingNever, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at h
    simp only [deduction, extractingAdmits, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq]
    rcases h with h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
  unadmitted_sound {g i sorted p tv} hsorted h keys := by
    simp only [extractingUnadmitted, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    simp only [deduction, extractingAdmits, decide_true, beq_self_eq_true, Bool.true_and]
    exact neverFires_sound L.fires hJ hroots L.stuck_spec L.extracts hsorted p h _ fun k hk => by
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hk
      exact registry.theory.normTerm_idempotent k'
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-! ## The construction that made a term -/

section Producer

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)

/-- **The construction that made `c`**, read off the steps (last step first): the last step that
concludes `KU c`, when it is a construction at a theory symbol, with the symbol, its normalized
arguments and the steps before it. -/
def producer : List (GStep Sig) → Sig.GTerm →
    Option (Sig.FunSym × List Sig.GTerm × List (GStep Sig))
  | [], _ => none
  | st :: rest, c =>
      if GFact.KU c ∈ st.conclusion then
        (theoryConstruction? inT st).map fun g =>
          (g, (constructionArgs st.valuation g).map registry.theory.normTerm, rest)
      else producer rest c

variable {registry inT} {d : Sig.FunSym}

theorem producer_reverse_snoc (dt : GDetailedTrace Sig) (ra : GStep Sig) (c : Sig.GTerm) :
    producer registry inT (dt ++ [ra]).reverse c =
      if GFact.KU c ∈ ra.conclusion then
        (theoryConstruction? inT ra).map fun g =>
          (g, (constructionArgs ra.valuation g).map registry.theory.normTerm, dt.reverse)
      else producer registry inT dt.reverse c := by
  rw [List.reverse_append]
  rfl

/-- **What made a term the run has only as `KU`, where the rule fires on it**: a normal
application at a theory symbol other than `d`, from arguments the run had as `KU` before it.  A
`coerce` would have read its `KD`; a public or fresh name is off the layer, and so is what a
normal application of another theory concludes (`TheoryDeduction.LandsOff`); at `d`, the rule
does not fire on a normal application, and then not on the term. -/
theorem producer_spec (F : Fires registry.theory inT d) {D : TheoryDeduction Sig}
    (hA : AtD registry.theory inT d D)
    (hl : D.LandsOff registry.theory (deduction registry.theory inT d))
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys unions : List Sig.FunSym} (hs : ProtocolSplit registry axioms ps thys unions)
    (hpay : registry.freshPayloadCheck = true) {keys : List Sig.GTerm}
    (hkeys : ∀ k ∈ keys, registry.theory.normTerm k = k) :
    ∀ {pre : GDetailedTrace Sig} {s : GState Sig}, GSteps registry initialState pre s →
    normalDeduction D pre → ∀ {c : Sig.GTerm}, GFact.KU c ∈ s.persistent →
    GFact.KD c ∉ s.persistent → extractingFires registry.theory d (c :: keys) = true →
    ∃ g gargs rest s₁, producer registry inT pre.reverse c = some (g, gargs, rest) ∧
      rest.length < pre.length ∧ GSteps registry initialState rest.reverse s₁ ∧
      s₁.persistent ⊆ s.persistent ∧ normalDeduction D rest.reverse ∧
      inT g = true ∧ g ≠ d ∧ gargs.length = Sig.funArity g ∧
      (∀ a ∈ gargs, registry.theory.normTerm a = a ∧ GFact.KU a ∈ s₁.persistent) ∧
      registry.theory.normTerm (.func g gargs) = c ∧ onLayer inT c = true ∧
      D.normalApp g gargs = true := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro s hpre _ c hku; rw [hpre.nil_inv] at hku; simp at hku
  | append_singleton dt ra ih =>
      intro s hpre hnd c hku hkd hfire
      obtain ⟨s₁, hdt, hra⟩ := hpre.snoc_inv
      have hth : ra.theory = registry.theory := hra.theory_eq
      have hc : registry.theory.normTerm c = c := Known.normal hpre (.inl hku)
      have hon : onLayer inT c = true := F.onLayer c keys hc hkeys hfire
      have hnd₁ : normalDeduction D dt := hnd.sublist (List.sublist_append_left _ _)
      rw [producer_reverse_snoc]
      by_cases hcon : GFact.KU c ∈ ra.conclusion
      · rw [ite_eq_left hcon]
        rcases ku_producer hs hra.rule_mem hcon with hco | hp | hgf | ⟨g, hgd, hr⟩
        · exfalso
          rw [coerce_mem_conclusion hco, GFact.KU.injEq] at hcon
          subst hcon
          exact hkd (hra.persistent_subset (hra.persistent_premise (coerce_mem_premise hco) rfl))
        · exfalso
          have := AttackerRules.pub_concludes_const (dt := [ra]) (p := 0) (by simp) hp hcon
            hra.side
          rcases c with e | _ | _ | ⟨_, _⟩
          · exact e.elim
          · simp [GTerm.IsConst] at this
          · cases hon
          · simp [GTerm.IsConst] at this
        · exfalso
          have hFr := AttackerRules.genFresh_consumes_fresh (dt := [ra]) (p := 0) (by simp) hgf hcon
          have hFrs : GFact.Fr c ∈ s₁ := hra.premise_avail _ (Multiset.mem_of_mem_filter hFr)
          have := reachable_Fr_isFresh registry hpay (dt := dt) (i := dt.length)
            (by rwa [List.take_length]) hFrs
          rcases c with e | _ | _ | ⟨_, _⟩
          · exact e.elim
          · cases hon
          · simp [GTerm.IsFresh] at this
          · simp [GTerm.IsFresh] at this
        · rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hcon
          set gargs := (constructionArgs ra.valuation g).map registry.theory.normTerm with hgargs
          have hgn : ∀ a ∈ gargs, registry.theory.normTerm a = a := fun a ha => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
            exact registry.theory.normTerm_idempotent b
          have hceq : registry.theory.normTerm (.func g gargs) = c := by
            rw [hcon]
            exact (registry.theory.normFunc_congr g _ _ (by
              simp [gargs, registry.theory.normTerm_idempotent])).symm
          have hlen : gargs.length = Sig.funArity g := by simp [gargs, constructionArgs]
          have hnorm : D.inT g = true → D.normalApp g gargs = true := fun hDg => by
            have := (hnd.1 ra (by simp)).1 g hDg hr
            rwa [hth] at this
          cases hgT : inT g with
          | false =>
              exfalso
              have := hl g hgd hgT gargs hlen hgn hnorm
              rw [hceq] at this
              change onLayer inT c = false at this
              rw [hon] at this
              cases this
          | true =>
              have hDg : D.inT g = true := hA.inT g hgT
              have hn := hnorm hDg
              by_cases hgd' : g = d
              · exfalso
                subst hgd'
                rw [hA.normalApp] at hn
                simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hn
                have he : registry.theory.normTerm (.func g gargs) = .func g gargs := by
                  simpa [extractingFires] using hn
                rw [he] at hceq
                subst hceq
                rw [F.not_d gargs keys hgn hkeys hn] at hfire
                cases hfire
              · refine ⟨g, gargs, dt.reverse, s₁, ?_, by simp, by simpa using hdt,
                  hra.persistent_subset, by simpa using hnd₁, hgT, hgd', hlen, fun a ha => ⟨hgn a ha,
                    ?_⟩, hceq, hon, hn⟩
                · rw [theoryConstruction?_eq_some.mpr ⟨hgT, hr⟩]
                  rfl
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
                  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
                  have := construction_mem_premise hr (List.mem_range.mp hk)
                  rw [hth] at this
                  exact hra.persistent_premise this rfl
      · rw [ite_eq_right hcon]
        have hku₁ : GFact.KU c ∈ s₁.persistent := by
          rcases hra.persistent_origin hku with h | h
          · exact h
          · exact absurd h hcon
        obtain ⟨g, gargs, rest, s₂, hp, hlt, hrest, hsub, hndr, h⟩ :=
          ih hdt hnd₁ hku₁ (fun h => hkd (hra.persistent_subset h)) hfire
        exact ⟨g, gargs, rest, s₂, hp, by simp; omega, hrest,
          fun _ hf => hra.persistent_subset (hsub hf), hndr, h⟩

end Producer

/-! ## The block -/

section Block

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)
  (d : Sig.FunSym) (hd : Sig.isDestructor d = false)
  (route : Sig.FunSym → List Sig.GTerm → List Sig.GTerm → Route Sig)
  (ku : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig)
  (cb : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig) (fresh : Bool)

/-- `KU` of each of a list of known terms by `ku`, one after the other. -/
def kuAll : GDetailedTrace Sig → List Sig.GTerm → GDetailedTrace Sig
  | _, [] => []
  | cur, v :: vs => ku cur v ++ kuAll (cur ++ ku cur v) vs

/-- The blocks of the parts that extract, by `ext`, one after the other. -/
def partsBlock (ext : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig) (gargs : List Sig.GTerm) :
    GDetailedTrace Sig → List Part → GDetailedTrace Sig
  | _, [] => []
  | cur, .arg _ :: ps => partsBlock ext gargs cur ps
  | cur, .ext k :: ps =>
      ext cur (gargs.getD k (.const "")) ++
        partsBlock ext gargs (cur ++ ext cur (gargs.getD k (.const ""))) ps

/-- What `extBlock` does before it reads the run: nothing new where what the rule extracts is
known; with `fresh`, its construction from public names where it has no fresh name; where the
run has `c` as `KD`, `d`'s deconstruction after `KU` of the keys; and `rec` otherwise.  Then its
`KU`, by `ku`. -/
def extHead (cur : GDetailedTrace Sig) (c : Sig.GTerm) (keys : List Sig.GTerm)
    (rec : GDetailedTrace Sig) : GDetailedTrace Sig :=
  if knownIn cur (extract registry.theory d c keys) then ku cur (extract registry.theory d c keys)
  else if fresh && (extract registry.theory d c keys).freshFree then
    constructKU registry (extract registry.theory d c keys)
  else if kdConcludedIn cur c then
    kuAll ku cur keys ++
      if knownIn (cur ++ kuAll ku cur keys) (extract registry.theory d c keys) then
        ku (cur ++ kuAll ku cur keys) (extract registry.theory d c keys)
      else deconstructionStep registry d 0 hd (c :: keys) ::
        ku (cur ++ kuAll ku cur keys ++ [deconstructionStep registry d 0 hd (c :: keys)])
          (extract registry.theory d c keys)
  else rec

/-- **The block that makes what the rule extracts from `c` with the keys known as `KU`**, after
the run `cur`, with the fuel `n` and the steps `rev` (last first) before the one that made `c`:
as `extHead`, and where the run has `c` only as `KU`, the parts of what made it (`producer`,
`route`), then their application by `cb`. -/
def extBlock : Nat → List (GStep Sig) → GDetailedTrace Sig → Sig.GTerm → List Sig.GTerm →
    GDetailedTrace Sig
  | 0, _, cur, c, keys => extHead registry d hd ku fresh cur c keys []
  | n + 1, rev, cur, c, keys =>
      extHead registry d hd ku fresh cur c keys <|
        match producer registry inT rev c with
        | none => []
        | some (g, gargs, rest) =>
            match route g gargs keys with
            | .part (.arg _) => []
            | .part (.ext k) => extBlock n rest cur (gargs.getD k (.const "")) keys
            | .app h ps =>
                partsBlock (fun cur' a => extBlock n rest cur' a keys) gargs cur ps ++
                  cb (cur ++ partsBlock (fun cur' a => extBlock n rest cur' a keys) gargs cur ps) h
                    (ps.map (Part.value registry.theory d gargs keys))

/-- An application at a theory symbol by its construction, where its normal form is on the layer;
nothing otherwise, as for a theory that cancels at most to an argument. -/
def kuCons (_ : GDetailedTrace Sig) (h : Sig.FunSym) (bs : List Sig.GTerm) : GDetailedTrace Sig :=
  if hh : Sig.isDestructor h = false then
    if onLayer inT (registry.theory.normTerm (.func h bs)) then [kuStep registry h hh bs] else []
  else []

end Block

/-! ## The block makes what the rule extracts known -/

section BlockSpec

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {inT : Sig.FunSym → Bool}
  {d : Sig.FunSym} {hd : Sig.isDestructor d = false}
  {ku : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig} {fresh : Bool}

variable (registry inT d hd ku fresh) in
/-- **What the block needs of a way of extending a run**: `P cur t blk t'` says that `blk`
extends the run `cur`, which ends in `t`, to `t'`, keeping `Inv`; `ku` makes a known term known
as `KU`; `d`'s deconstruction where the rule fires and concludes what is not known (with `fresh`,
a term with a fresh name), extend a run; with `fresh`, so does the construction from public names of
what the rule extracts, where it has no fresh name. -/
structure Moves (P : GDetailedTrace Sig → GState Sig → GDetailedTrace Sig → GState Sig → Prop)
    (Inv : GDetailedTrace Sig → Prop) : Prop where
  refl : ∀ {cur t}, Inv cur → P cur t [] t
  trans : ∀ {cur b₁ b₂ t t₁ t₂}, P cur t b₁ t₁ → P (cur ++ b₁) t₁ b₂ t₂ → P cur t (b₁ ++ b₂) t₂
  run : ∀ {cur b t t'}, P cur t b t' → GSteps registry t b t'
  le : ∀ {cur b t t'}, P cur t b t' → t.Le t'
  inv : ∀ {cur b t t'}, P cur t b t' → Inv (cur ++ b)
  ku : ∀ {cur t v}, GSteps registry initialState cur t → Inv cur → Known t v →
    ∃ t', P cur t (ku cur v) t' ∧ GFact.KU v ∈ t'.persistent
  deconstruct : ∀ {cur t c keys}, GSteps registry initialState cur t → Inv cur →
    GFact.KD c ∈ t.persistent → (∀ k ∈ keys, GFact.KU k ∈ t.persistent) →
    keys.length + 1 = Sig.funArity d → extractingFires registry.theory d (c :: keys) = true →
    ¬ Known t (extract registry.theory d c keys) →
    (fresh = true → (extract registry.theory d c keys).freshFree = false) →
    ∃ t', P cur t [deconstructionStep registry d 0 hd (c :: keys)] t' ∧
      GFact.KD (extract registry.theory d c keys) ∈ t'.persistent
  constructFresh : fresh = true → ∀ {cur t c keys}, GSteps registry initialState cur t →
    Inv cur → Known t c → (∀ k ∈ keys, Known t k) → keys.length + 1 = Sig.funArity d →
    (extract registry.theory d c keys).freshFree = true →
    ∃ t', P cur t (constructKU registry (extract registry.theory d c keys)) t' ∧
      GFact.KU (extract registry.theory d c keys) ∈ t'.persistent

variable {P : GDetailedTrace Sig → GState Sig → GDetailedTrace Sig → GState Sig → Prop}
  {Inv : GDetailedTrace Sig → Prop}

theorem Moves.steps (M : Moves registry d hd ku fresh P Inv) {cur b : GDetailedTrace Sig}
    {t t' : GState Sig} (h : P cur t b t') (hcur : GSteps registry initialState cur t) :
    GSteps registry initialState (cur ++ b) t' :=
  hcur.append (M.run h)

/-- **`KU` of known terms**, one after the other. -/
theorem kuAll_spec (M : Moves registry d hd ku fresh P Inv) :
    ∀ (vs : List Sig.GTerm) {cur : GDetailedTrace Sig} {t : GState Sig},
    GSteps registry initialState cur t → Inv cur → (∀ v ∈ vs, Known t v) →
    ∃ t', P cur t (kuAll ku cur vs) t' ∧ ∀ v ∈ vs, GFact.KU v ∈ t'.persistent
  | [], _, t, _, hi, _ => ⟨t, M.refl hi, fun _ h => absurd h List.not_mem_nil⟩
  | v :: vs, cur, t, hcur, hi, hk => by
      obtain ⟨t₁, h₁, hv⟩ := M.ku hcur hi (hk v (by simp))
      obtain ⟨t₂, h₂, hvs⟩ := kuAll_spec M vs (M.steps h₁ hcur) (M.inv h₁)
        fun w hw => (hk w (by simp [hw])).mono (M.le h₁).2
      refine ⟨t₂, M.trans h₁ h₂, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (M.le h₂).2 hv
      · exact hvs w hw

/-- **The blocks of the parts**: after them, the value of every part is known as `KU`, where
the arguments are, and each extracting part's block makes its value known. -/
theorem partsBlock_spec (M : Moves registry d hd ku fresh P Inv)
    {ext : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig} {gargs keys : List Sig.GTerm}
    {t₀ : GState Sig} (hargs : ∀ a ∈ gargs, GFact.KU a ∈ t₀.persistent)
    (hext : ∀ k {cur t}, k < gargs.length →
      extractingFires registry.theory d (gargs.getD k (.const "") :: keys) = true →
      GSteps registry initialState cur t → Inv cur → t₀.persistent ⊆ t.persistent →
      ∃ t', P cur t (ext cur (gargs.getD k (.const ""))) t' ∧
        GFact.KU (extract registry.theory d (gargs.getD k (.const "")) keys) ∈ t'.persistent) :
    ∀ (ps : List Part) {cur : GDetailedTrace Sig} {t : GState Sig},
    (∀ p ∈ ps, p.Ok registry.theory d gargs keys) → GSteps registry initialState cur t → Inv cur →
    t₀.persistent ⊆ t.persistent →
    ∃ t', P cur t (partsBlock ext gargs cur ps) t' ∧
      ∀ p ∈ ps, GFact.KU (p.value registry.theory d gargs keys) ∈ t'.persistent
  | [], _, t, _, _, hi, _ => ⟨t, M.refl hi, fun _ h => absurd h List.not_mem_nil⟩
  | .arg k :: ps, cur, t, hok, hcur, hi, hsub => by
      obtain ⟨t', h, hps⟩ := partsBlock_spec M hargs hext ps (fun p hp => hok p (by simp [hp]))
        hcur hi hsub
      refine ⟨t', h, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · have hk : k < gargs.length := hok (.arg k) (by simp)
        refine (M.le h).2 (hsub ?_)
        simp only [Part.value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          Option.getD_some]
        exact hargs _ (List.getElem_mem hk)
      · exact hps p hp
  | .ext k :: ps, cur, t, hok, hcur, hi, hsub => by
      obtain ⟨hk, hf⟩ := hok (.ext k) (by simp)
      obtain ⟨t₁, h₁, hv⟩ := hext k hk hf hcur hi hsub
      obtain ⟨t₂, h₂, hps⟩ := partsBlock_spec M hargs hext ps (fun p hp => hok p (by simp [hp]))
        (M.steps h₁ hcur) (M.inv h₁) (fun _ hf => (M.le h₁).2 (hsub hf))
      refine ⟨t₂, M.trans h₁ h₂, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (M.le h₂).2 hv
      · exact hps p hp

/-- **What `extBlock` does before it reads the run makes what the rule extracts known**, given
what `rec` does where the run has `c` only as `KU` and does not know what the rule extracts. -/
theorem extHead_spec (M : Moves registry d hd ku fresh P Inv) {cur : GDetailedTrace Sig}
    {t : GState Sig} {c : Sig.GTerm} {keys : List Sig.GTerm} {rec : GDetailedTrace Sig}
    (hcur : GSteps registry initialState cur t) (hi : Inv cur) (hc : Known t c)
    (hkeys : ∀ k ∈ keys, Known t k) (hlen : keys.length + 1 = Sig.funArity d)
    (hfire : extractingFires registry.theory d (c :: keys) = true)
    (hrec : GFact.KD c ∉ t.persistent → ¬ Known t (extract registry.theory d c keys) →
      ∃ t', P cur t rec t' ∧ GFact.KU (extract registry.theory d c keys) ∈ t'.persistent) :
    ∃ t', P cur t (extHead registry d hd ku fresh cur c keys rec) t' ∧
      GFact.KU (extract registry.theory d c keys) ∈ t'.persistent := by
  unfold extHead
  by_cases hkn : knownIn cur (extract registry.theory d c keys) = true
  · rw [ite_eq_left hkn]
    exact M.ku hcur hi ((known_iff hcur).mpr hkn)
  rw [ite_eq_right hkn]
  by_cases hfr : (fresh && (extract registry.theory d c keys).freshFree) = true
  · rw [ite_eq_left hfr]
    rw [Bool.and_eq_true] at hfr
    exact M.constructFresh hfr.1 hcur hi hc hkeys hlen hfr.2
  rw [ite_eq_right hfr]
  have hfr' : fresh = true → (extract registry.theory d c keys).freshFree = false := by
    intro hf
    simpa [hf] using hfr
  by_cases hkd : kdConcludedIn cur c = true
  · rw [ite_eq_left hkd]
    have hKD : GFact.KD c ∈ t.persistent := (kd_mem_iff hcur).mpr hkd
    obtain ⟨t₁, h₁, hku⟩ := kuAll_spec M keys hcur hi hkeys
    have hcur₁ := M.steps h₁ hcur
    by_cases hkn₁ : knownIn (cur ++ kuAll ku cur keys) (extract registry.theory d c keys) = true
    · rw [ite_eq_left hkn₁]
      obtain ⟨t₂, h₂, hx⟩ := M.ku hcur₁ (M.inv h₁) ((known_iff hcur₁).mpr hkn₁)
      exact ⟨t₂, M.trans h₁ h₂, hx⟩
    · rw [ite_eq_right hkn₁]
      obtain ⟨t₂, h₂, hKDx⟩ := M.deconstruct hcur₁ (M.inv h₁) ((M.le h₁).2 hKD) hku hlen hfire
        (fun h => hkn₁ ((known_iff hcur₁).mp h)) hfr'
      obtain ⟨t₃, h₃, hx⟩ := M.ku (M.steps h₂ hcur₁) (M.inv h₂) (.inr hKDx)
      exact ⟨t₃, M.trans h₁ (M.trans h₂ h₃), hx⟩
  · rw [ite_eq_right hkd]
    exact hrec (fun h => hkd ((kd_mem_iff hcur).mp h)) (fun h => hkn ((known_iff hcur).mp h))

/-- **The block makes what the rule extracts from `c` known as `KU`**, after a run `cur` that
keeps `Inv`, where the keys are known and the run has `c` as `KD` or, before the steps `rev`,
as `KU`; `rev` meets normal deduction under tests that agree with the theory's at its symbols and
land off its layer elsewhere. -/
theorem extBlock_spec (F : Fires registry.theory inT d)
    (M : Moves registry d hd ku fresh P Inv)
    {D : TheoryDeduction Sig} (hA : AtD registry.theory inT d D)
    (hl : D.LandsOff registry.theory (deduction registry.theory inT d))
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys unions : List Sig.FunSym} (hs : ProtocolSplit registry axioms ps thys unions)
    (hpay : registry.freshPayloadCheck = true)
    {route : Sig.FunSym → List Sig.GTerm → List Sig.GTerm → Route Sig}
    (hroute : ∀ g gargs keys, inT g = true → g ≠ d → gargs.length = Sig.funArity g →
      (∀ a ∈ gargs, registry.theory.normTerm a = a) → D.normalApp g gargs = true →
      onLayer inT (registry.theory.normTerm (.func g gargs)) = true →
      (∀ k ∈ keys, registry.theory.normTerm k = k) → keys.length + 1 = Sig.funArity d →
      extractingFires registry.theory d (registry.theory.normTerm (.func g gargs) :: keys) = true →
      (route g gargs keys).Ok registry.theory inT d gargs keys
        (extract registry.theory d (registry.theory.normTerm (.func g gargs)) keys))
    {cb : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig}
    (hcb : ∀ {cur : GDetailedTrace Sig} {t : GState Sig} {h : Sig.FunSym} {bs : List Sig.GTerm},
      GSteps registry initialState cur t → Inv cur → inT h = true → h ≠ d →
      bs.length = Sig.funArity h →
      (∀ b ∈ bs, registry.theory.normTerm b = b ∧ GFact.KU b ∈ t.persistent) →
      ∃ t', P cur t (cb cur h bs) t' ∧
        GFact.KU (registry.theory.normTerm (.func h bs)) ∈ t'.persistent) :
    ∀ (n : Nat) (rev : List (GStep Sig)) {s₀ : GState Sig} {c : Sig.GTerm}
      {keys : List Sig.GTerm} {cur : GDetailedTrace Sig} {t : GState Sig},
    rev.length ≤ n → GSteps registry initialState rev.reverse s₀ → normalDeduction D rev.reverse →
    s₀.persistent ⊆ t.persistent → GSteps registry initialState cur t → Inv cur →
    (∀ k ∈ keys, Known t k) → keys.length + 1 = Sig.funArity d →
    (GFact.KU c ∈ s₀.persistent ∨ GFact.KD c ∈ t.persistent) →
    extractingFires registry.theory d (c :: keys) = true →
    ∃ t', P cur t (extBlock registry inT d hd route ku cb fresh n rev cur c keys) t' ∧
      GFact.KU (extract registry.theory d c keys) ∈ t'.persistent := by
  intro n
  induction n with
  | zero =>
      intro rev s₀ c keys cur t hn hrev hndr hsub hcur hi hkeys hlen hc hfire
      have hkc : Known t c := hc.elim (fun h => .inl (hsub h)) .inr
      refine extHead_spec M hcur hi hkc hkeys hlen hfire fun hkd _ => ?_
      exfalso
      have hku : GFact.KU c ∈ s₀.persistent := hc.resolve_right hkd
      obtain ⟨_, _, rest, _, -, hlt, -⟩ := producer_spec F hA hl hs hpay
        (fun k hk => Known.normal hcur (hkeys k hk)) hrev hndr hku (fun h => hkd (hsub h)) hfire
      simp at hlt
      omega
  | succ n ih =>
      intro rev s₀ c keys cur t hn hrev hndr hsub hcur hi hkeys hlen hc hfire
      have hkc : Known t c := hc.elim (fun h => .inl (hsub h)) .inr
      have hkn : ∀ k ∈ keys, registry.theory.normTerm k = k := fun k hk =>
        Known.normal hcur (hkeys k hk)
      refine extHead_spec M hcur hi hkc hkeys hlen hfire fun hkd hnk => ?_
      have hku : GFact.KU c ∈ s₀.persistent := hc.resolve_right hkd
      obtain ⟨g, gargs, rest, s₁, hp, hlt, hrest, hsub₁, hndrest, hgT, hgd, hglen, hgargs, hceq,
        hon, hgn⟩ := producer_spec F hA hl hs hpay hkn hrev hndr hku (fun h => hkd (hsub h)) hfire
      rw [List.reverse_reverse] at hp
      simp only [List.length_reverse] at hlt
      rw [hp]
      dsimp only
      have hok := hroute g gargs keys hgT hgd hglen (fun a ha => (hgargs a ha).1) hgn
        (by rw [hceq]; exact hon) hkn hlen (by rw [hceq]; exact hfire)
      rw [hceq] at hok
      have hgt : ∀ a ∈ gargs, GFact.KU a ∈ t.persistent := fun a ha =>
        hsub (hsub₁ (hgargs a ha).2)
      generalize route g gargs keys = r at hok ⊢
      cases r with
      | part p =>
          cases p with
          | arg k =>
              exfalso
              obtain ⟨hk, hv⟩ := hok
              apply hnk
              rw [← hv]
              simp only [Part.value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
                Option.getD_some]
              exact .inl (hgt _ (List.getElem_mem hk))
          | ext k =>
              obtain ⟨⟨hk, hf⟩, hv⟩ := hok
              have hv' : extract registry.theory d (gargs.getD k (.const "")) keys =
                  extract registry.theory d c keys := hv
              rw [← hv']
              refine ih rest (by omega) hrest hndrest (fun _ h => hsub (hsub₁ h)) hcur hi hkeys hlen
                (.inl ?_) hf
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
              exact (hgargs _ (List.getElem_mem hk)).2
      | app h qs =>
          dsimp only
          obtain ⟨hhT, hhd, hqlen, hqok, hval⟩ := hok
          obtain ⟨t₁, h₁, hvals⟩ := partsBlock_spec M (t₀ := t)
            (ext := fun cur' a => extBlock registry inT d hd route ku cb fresh n rest cur' a keys)
            hgt
            (fun k cur' t' hk hf hcur' hi' hsub' => by
              refine ih rest (by omega) hrest hndrest (fun _ h => hsub' (hsub (hsub₁ h))) hcur' hi'
                (fun k' hk' => (hkeys k' hk').mono hsub') hlen (.inl ?_) hf
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
                Option.getD_some]
              exact (hgargs _ (List.getElem_mem hk)).2)
            qs hqok hcur hi (fun _ h => h)
          have hcur₁ := M.steps h₁ hcur
          have hbs : ∀ b ∈ qs.map (Part.value registry.theory d gargs keys),
              registry.theory.normTerm b = b ∧ GFact.KU b ∈ t₁.persistent := by
            intro b hb
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
            exact ⟨Known.normal hcur₁ (.inl (hvals q hq)), hvals q hq⟩
          obtain ⟨t₂, h₂, hx⟩ := hcb hcur₁ (M.inv h₁) hhT hhd (by simpa using hqlen) hbs
          refine ⟨t₂, M.trans h₁ h₂, ?_⟩
          rw [← hval]
          exact hx

end BlockSpec

/-! ## The closure of normal deduction -/

section Closure

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {inT : Sig.FunSym → Bool}
  {d : Sig.FunSym}

omit [Destructors Sig.toGTermSignature] in
/-- The keys of a deconstruction at the first argument, normalized. -/
theorem keys_argVal (c : Sig.GTerm) (keys : List Sig.GTerm) (f : Sig.GTerm → Sig.GTerm) :
    ((List.range (keys.length + 1)).erase 0).map (fun k => f (argVal (c :: keys) ⟨k⟩)) =
      keys.map f := by
  rw [List.range_succ_eq_map, List.erase_cons_head, List.map_map]
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp [argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h₂)]

/-- **`d`'s deconstruction at the first argument is admitted where the rule fires**, by tests
that say at `d` what the theory's say, and it is no `single` deconstruction. -/
theorem deconstruction_extends (hok : NormalConstruction.okB registry inT = true)
    (hdT : inT d = true) (hd : Sig.isDestructor d = false) {D : TheoryDeduction Sig}
    (hA : AtD registry.theory inT d D) {cur : GDetailedTrace Sig}
    {t : GState Sig} (hi : normalDeduction D cur) {c : Sig.GTerm} {keys : List Sig.GTerm}
    (hc : registry.theory.normTerm c = c) (hKD : GFact.KD c ∈ t.persistent)
    (hkeys : ∀ k ∈ keys, registry.theory.normTerm k = k ∧ GFact.KU k ∈ t.persistent)
    (hlen : keys.length + 1 = Sig.funArity d)
    (hfire : extractingFires registry.theory d (c :: keys) = true) :
    ∃ t', Extends registry D cur t [deconstructionStep registry d 0 hd (c :: keys)] t' ∧
      GFact.KD (extract registry.theory d c keys) ∈ t'.persistent := by
  have h0 : 0 < Sig.funArity d := by omega
  have hkn : keys.map registry.theory.normTerm = keys :=
    (List.map_congr_left fun k hk => (hkeys k hk).1).trans (List.map_id _)
  refine Extends.deconstruction (NormalConstruction.okB_kdTheory_mem hok hdT hd h0) hi
    (by simpa using hlen) h0 (fun k hk => ?_) ?_ fun hs => absurd hs hA.single
  · cases k with
    | zero => simpa [hc] using hKD
    | succ k =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, List.getElem_cons_succ]
        have hk' : k < keys.length := by simpa using hk
        rw [(hkeys _ (List.getElem_mem hk')).1]
        exact (hkeys _ (List.getElem_mem hk')).2
  · rw [← hlen, keys_argVal c keys registry.theory.normTerm, hkn, hA.admits]
    simpa [extractingAdmits, argVal, hc, hkn] using hfire

/-- **The ways of normal deduction's closure**: blocks that extend a run under tests that say at
`d` what the theory's say, `coerce` for `KU` of a known term. -/
theorem extendsMoves (hdT : inT d = true) (hd : Sig.isDestructor d = false)
    (hok : NormalConstruction.okB registry inT = true) {D : TheoryDeduction Sig}
    (hA : AtD registry.theory inT d D) :
    Moves registry d hd (coerceTo registry) false (Extends registry D) (normalDeduction D) where
  refl hi := Extends.refl hi _
  trans h₁ h₂ := h₁.trans h₂
  run h := h.run
  le h := h.le
  inv h := h.criterion
  ku hcur hi hk := coerceTo_extends (NormalConstruction.okB_parts hok).1 hcur hk hi fun _ h => h
  deconstruct hcur hi hKD hkeys hlen hfire _ _ :=
    deconstruction_extends hok hdT hd hA hi (Known.normal hcur (.inr hKD)) hKD
      (fun k hk => ⟨Known.normal hcur (.inl (hkeys k hk)), hkeys k hk⟩) hlen hfire
  constructFresh h := absurd h Bool.false_ne_true

/-- **An application at a theory symbol other than `d`** is made known as `KU` by `kuCons`: its
construction where its normal form is on the layer, and otherwise it is an argument. -/
theorem kuCons_extends (L : Laws registry.theory inT d)
    (hok : NormalConstruction.okB registry inT = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys) {D : TheoryDeduction Sig}
    (hD : D.AgreesOn (deduction registry.theory inT d)) {cur : GDetailedTrace Sig}
    {t : GState Sig} (hi : normalDeduction D cur) {h : Sig.FunSym} {bs : List Sig.GTerm}
    (hhT : inT h = true) (hhd : h ≠ d) (hlen : bs.length = Sig.funArity h)
    (hbs : ∀ b ∈ bs, registry.theory.normTerm b = b ∧ GFact.KU b ∈ t.persistent) :
    ∃ t', Extends registry D cur t (kuCons registry inT cur h bs) t' ∧
      GFact.KU (registry.theory.normTerm (.func h bs)) ∈ t'.persistent := by
  have hh := NormalConstruction.okB_not_destructor hok hhT
  unfold kuCons
  rw [dite_eq_left hh]
  by_cases hon : onLayer inT (registry.theory.normTerm (.func h bs)) = true
  · rw [ite_eq_left hon]
    obtain ⟨_, _, _, hs⟩ := hsplit
    have hbn : bs.map registry.theory.normTerm = bs :=
      (List.map_congr_left fun b hb => (hbs b hb).1).trans (List.map_id _)
    refine Extends.construction (kuApply_mem_of_split hs hh) hi hlen
      (fun b hb => by rw [(hbs b hb).1]; exact (hbs b hb).2) fun _ => ?_
    rw [hbn, hD.normalApp h hhT]
    simpa [deduction, extractingNormalApp, hhd] using hon
  · rw [ite_eq_right hon]
    have hm := L.offLayer h hhT hhd _ (fun b hb => (hbs b hb).1) (by simpa using hon)
    exact ⟨t, Extends.refl hi t, (hbs _ hm).2⟩

/-- `route_ok` read at a normal application of tests that agree with the theory's. -/
theorem route_of_laws (L : Laws registry.theory inT d) {D : TheoryDeduction Sig} :
    ∀ g gargs keys, inT g = true → g ≠ d → gargs.length = Sig.funArity g →
      (∀ a ∈ gargs, registry.theory.normTerm a = a) → D.normalApp g gargs = true →
      onLayer inT (registry.theory.normTerm (.func g gargs)) = true →
      (∀ k ∈ keys, registry.theory.normTerm k = k) → keys.length + 1 = Sig.funArity d →
      extractingFires registry.theory d (registry.theory.normTerm (.func g gargs) :: keys) = true →
      (L.route g gargs keys).Ok registry.theory inT d gargs keys
        (extract registry.theory d (registry.theory.normTerm (.func g gargs)) keys) :=
  fun g gargs keys hgT hgd hlen hn _ hon hk hl hf =>
    L.route_ok g hgT hgd gargs hlen hn hon keys hk hl hf

/-- **The closure of normal deduction, locally**: at `d` where the rule fires, the block that
makes what it extracts known (`extBlock`); otherwise, `coerce` the arguments where needed, then
the construction. -/
def block (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)
    (d : Sig.FunSym) (hd : Sig.isDestructor d = false)
    (route : Sig.FunSym → List Sig.GTerm → List Sig.GTerm → Route Sig)
    (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) : GDetailedTrace Sig :=
  if decide (g = d) && extractingFires registry.theory d args then
    match args with
    | c :: keys =>
        extBlock registry inT d hd route (coerceTo registry) (kuCons registry inT) false acc.length
          acc.reverse acc c keys
    | [] => []
  else if hg : Sig.isDestructor g = false then
    args.flatMap (coerceTo registry acc) ++ [kuStep registry g hg args]
  else []

/-- **The closure of normal deduction, locally.** -/
def localClosure (L : Laws registry.theory inT d) (hd : Sig.isDestructor d = false)
    (hok : NormalConstruction.okB registry inT = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys) :
    LocalClosure registry (deduction registry.theory inT d) where
  exists_block := ⟨block registry inT d hd L.route, by
    intro D hD hl acc t g args hacc hnd _ hg hlen hargs hnot
    have hco := (NormalConstruction.okB_parts hok).1
    have hgd := NormalConstruction.okB_not_destructor hok hg
    unfold block
    by_cases hx : (decide (g = d) && extractingFires registry.theory d args) = true
    · rw [ite_eq_left hx]
      rw [Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨rfl, hfire⟩ := hx
      obtain ⟨c, keys, rfl⟩ : ∃ c keys, args = c :: keys := by
        cases args with
        | nil => have := L.arity_d; simp at hlen; omega
        | cons c keys => exact ⟨c, keys, rfl⟩
      dsimp only
      have hA := AtD.of_agrees L.inT_d hD
      have M := extendsMoves L.inT_d hd hok hA
      obtain ⟨_, _, _, hs⟩ := id hsplit
      obtain ⟨t', h, hx⟩ := extBlock_spec L.fires M hA hl hs
        (NormalConstruction.okB_parts hok).2.1 (route_of_laws L)
        (fun _ hi hhT hhd hlen hbs => kuCons_extends L hok hsplit hD hi hhT hhd hlen hbs)
        acc.length acc.reverse (s₀ := t) (le_of_eq (by simp)) (by simpa using hacc)
        (by simpa using hnd) (fun _ h => h) hacc hnd (fun k hk => (hargs k (by simp [hk])).2)
        (by simpa using hlen) ((hargs c (by simp)).2) hfire
      exact ⟨t', h, .inl hx⟩
    · rw [ite_eq_right hx, dite_eq_left hgd]
      obtain ⟨t₁, h₁, hKU⟩ := Theories.NonCancelling.coerceAll_extends (D := D)
        hco hacc args (fun v hv => (hargs v hv).2) hnd (fun _ h => h)
      obtain ⟨_, _, _, hs⟩ := hsplit
      have hmap : args.map registry.theory.normTerm = args :=
        (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
      obtain ⟨t₂, h₂, hres⟩ := Extends.construction (D := D)
        (kuApply_mem_of_split hs hgd) h₁.criterion hlen (t := t₁)
        (fun a ha => by rw [(hargs a ha).1]; exact hKU a ha)
        (fun _ => by
          rw [hD.normalApp g hg, hmap]
          by_cases hgd' : g = d
          · subst hgd'
            simpa [deduction, extractingNormalApp] using hx
          · simp only [deduction, extractingNormalApp, hgd', ↓reduceIte]
            cases hon : onLayer inT (registry.theory.normTerm (.func g args)) with
            | true => rfl
            | false =>
                exact absurd (hargs _ (L.offLayer g hg hgd' args (fun a ha => (hargs a ha).1)
                  hon)).2 hnot)
      exact ⟨t₂, h₁.trans h₂, .inl hres⟩⟩

end Closure

/-! ## The closure of deconstruction before construction -/

section Order

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {inT : Sig.FunSym → Bool}
  {d : Sig.FunSym}

open Tamalean.Metatheory.DeductionOrder (Kept Grows GrowsBy kuFromKD kuFromKD_spec)

variable (registry) in
/-- **`KU` of a known term, after the run `cur`**: nothing where the run has it; its derivation
from `KD` otherwise (`kuFromKD`). -/
def kuOf (heads : List (TransparentHead registry)) (fresh : Bool) (cur : GDetailedTrace Sig)
    (u : Sig.GTerm) : GDetailedTrace Sig :=
  if kuConcludedIn cur u then [] else kuFromKD registry heads fresh cur u

/-- **The ways of deconstruction before construction's closure**: blocks that grow the run
without a deconstruction at a symbol of `single`, `kuOf` for `KU` of a known term, under tests that
say at `d` what the theory's say. -/
theorem growsMoves (hdT : inT d = true) (h0 : 0 < Sig.funArity d) (hd : Sig.isDestructor d = false)
    (hok : NormalConstruction.okB registry inT = true)
    {heads : List (TransparentHead registry)} {D : TheoryDeduction Sig}
    (hA : AtD registry.theory inT d D)
    (hs : ∀ g ∈ D.single, D.inT g = true ∧ 0 < Sig.funArity g)
    (hna : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) :
    Moves registry d hd (kuOf registry heads fresh) fresh (GrowsBy registry D heads false fresh)
      (Kept registry D heads fresh) where
  refl hk := (Grows.refl hk _).toBy false
  trans h₁ h₂ := h₁.trans h₂
  run h := h.run
  le h := h.le
  inv h := h.kept
  ku {cur t v} hcur hk hv := by
    unfold kuOf
    by_cases h : kuConcludedIn cur v = true
    · rw [ite_eq_left h]
      exact ⟨t, (Grows.refl hk t).toBy false, (ku_mem_iff hcur).mpr h⟩
    · rw [ite_eq_right h]
      have hKD : GFact.KD v ∈ t.persistent :=
        hv.resolve_left fun h' => h ((ku_mem_iff hcur).mp h')
      obtain ⟨t', g, hKU⟩ := kuFromKD_spec hs hna (NormalConstruction.okB_parts hok).1 hF v cur t
        hcur hk (Known.normal hcur hv) hKD
      exact ⟨t', g.toBy false, hKU⟩
  deconstruct {cur t c keys} hcur hk hKD hkeys hlen hfire hnk hfr := by
    obtain ⟨t', e, hx⟩ := deconstruction_extends hok hdT hd hA hk.deduction
      (Known.normal hcur (.inr hKD)) hKD
      (fun k hk' => ⟨Known.normal hcur (.inl (hkeys k hk')), hkeys k hk'⟩) hlen hfire
    have hrule : (deconstructionStep registry d 0 hd (c :: keys)).lawfulRule.rule =
        AttackerRules.kdTheoryRule Sig d 0 := rfl
    have hval : ∀ v, GFact.KD v ∈ (deconstructionStep registry d 0 hd (c :: keys)).conclusion →
        v = extract registry.theory d c keys := by
      intro v hv
      rw [deconstruction_mem_conclusion hrule, GFact.KD.injEq] at hv
      rw [hv]
      change registry.theory.normTerm (.func d (constructionArgs (argVal (c :: keys)) d)) = _
      rw [constructionArgs_argVal (by simpa using hlen)]
    refine ⟨t', (Grows.of_extends_single hk e (fun hco => ?_) (fun f _ hf => ?_) (fun v hv => ?_)
      (fun hf v hv => ?_) (fun ⟨g, hg, hg'⟩ => ?_)).toBy false, hx⟩
    · exact absurd ((congrArg (·.rule) hco).symm.trans hrule) coerce_ne_kdTheoryRule
    · exact absurd (kdTheoryRule_inj h0 (hrule.symm.trans hf)).2 (by omega)
    · rw [hval v hv]
      cases hku : kuConcludedIn cur (extract registry.theory d c keys) with
      | false => rfl
      | true => exact absurd (.inl ((ku_mem_iff hcur).mpr hku)) hnk
    · rw [hval v hv]
      exact hfr hf
    · obtain ⟨rfl, -⟩ := kdTheoryRule_inj h0 (hrule.symm.trans hg')
      exact hA.single hg
  constructFresh hf {cur t c keys} hcur hk hc hkeys hlen hff := by
    have hF' := hF hf
    have hcon : ∀ {u}, Known t u → u.Constructible := fun hu => by
      rcases hu with h | h
      · exact hF'.reachable hcur _ (GState.mem_def.mpr (.inr h)) _ (by simp [GFact.terms])
      · exact hF'.reachable hcur _ (GState.mem_def.mpr (.inr h)) _ (by simp [GFact.terms])
    have happ := GTerm.constructible_func (args := c :: keys) hd (by simpa using hlen)
      fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hcon hc
        · exact hcon (hkeys a ha)
    obtain ⟨t', g, hKU⟩ := Grows.ofConstruction hF' hk (registry.theory.normTerm_idempotent _) hff
      (hF'.laws.constructible _ happ.1 happ.2)
    exact ⟨t', g.toBy false, hKU⟩

/-- **An application at a theory symbol other than `d`**, made known as `KU` by `kuCons`, grows
the run. -/
theorem kuCons_grows (L : Laws registry.theory inT d)
    (hok : NormalConstruction.okB registry inT = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    {heads : List (TransparentHead registry)} {D : TheoryDeduction Sig}
    (hD : D.AgreesOn (deduction registry.theory inT d)) {fresh : Bool}
    {cur : GDetailedTrace Sig} {t : GState Sig} (hk : Kept registry D heads fresh cur)
    {h : Sig.FunSym} {bs : List Sig.GTerm} (hhT : inT h = true) (hhd : h ≠ d)
    (hlen : bs.length = Sig.funArity h)
    (hbs : ∀ b ∈ bs, registry.theory.normTerm b = b ∧ GFact.KU b ∈ t.persistent) :
    ∃ t', GrowsBy registry D heads false fresh cur t (kuCons registry inT cur h bs) t' ∧
      GFact.KU (registry.theory.normTerm (.func h bs)) ∈ t'.persistent := by
  obtain ⟨t', e, hKU⟩ := kuCons_extends L hok hsplit hD hk.deduction hhT hhd hlen hbs
  refine ⟨t', (Grows.of_extends hk e fun st hst => ?_).toBy false, hKU⟩
  unfold kuCons at hst
  split at hst
  · split at hst
    · rw [List.mem_singleton.mp hst]
      exact DeductionOrder.construction_plain (g := h) rfl
    · cases hst
  · cases hst

/-- **What a deconstruction at the first argument concludes** is what the rule extracts from its
argument with its keys, normalized. -/
theorem extract_valuation (T : GTheory Sig) (h0 : 0 < Sig.funArity d) (σ : Sig.TermValuation) :
    T.normTerm (.func d (constructionArgs σ d)) = extract T d (T.normTerm (σ ⟨0⟩))
      (((List.range (Sig.funArity d)).erase 0).map fun k => T.normTerm (σ ⟨k⟩)) := by
  apply T.normFunc_congr
  obtain ⟨n, hn⟩ : ∃ n, Sig.funArity d = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  simp [constructionArgs, hn, List.range_succ_eq_map, T.normTerm_idempotent, List.map_map,
    Function.comp_def]

/-- **The block for `d`'s deconstruction** of `c` with keys, whose `KD` premise the run `acc` has
only as `KU`: the block that makes what the rule extracts known (`extBlock`), with `kuOf`. -/
def orderBlock (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)
    (d : Sig.FunSym) (hd : Sig.isDestructor d = false)
    (route : Sig.FunSym → List Sig.GTerm → List Sig.GTerm → Route Sig)
    (heads : List (TransparentHead registry)) (fresh : Bool) (acc : GDetailedTrace Sig)
    (st : GStep Sig) : GDetailedTrace Sig :=
  extBlock registry inT d hd route (kuOf registry heads fresh) (kuCons registry inT) fresh
    acc.length acc.reverse acc
    (registry.theory.normTerm (st.valuation ⟨0⟩))
    (((List.range (Sig.funArity d)).erase 0).map fun k => registry.theory.normTerm (st.valuation ⟨k⟩))

/-- **The closure of deconstruction before construction, locally.** -/
def localOrderClosure (L : Laws registry.theory inT d) (hd : Sig.isDestructor d = false)
    (hok : NormalConstruction.okB registry inT = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (heads : List (TransparentHead registry)) :
    LocalOrderClosure registry (deduction registry.theory inT d) heads where
  singles := false
  single_singles _ h := absurd h List.not_mem_nil
  exists_block := ⟨orderBlock registry inT d hd L.route heads, by
    intro D hD hl hsg hna fresh acc t st g i hF hacc hk _ hth hg hi hrule hadm hkeys hcase _
    obtain ⟨hku, -⟩ | ⟨hs, -⟩ := hcase
    swap
    · cases hs
    have h := hadm g i (hD.inT g hg) hi hrule
    rw [hD.admits g hg, hth] at h
    simp only [deduction, extractingAdmits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.map_map, Function.comp_def, registry.theory.normTerm_idempotent] at h
    obtain ⟨⟨rfl, rfl⟩, hfire⟩ := h
    have h0 := L.arity_d
    rw [extract_valuation registry.theory h0 st.valuation]
    have hmem : ∀ {k}, k ∈ (List.range (Sig.funArity g)).erase 0 → k < Sig.funArity g ∧ k ≠ 0 :=
      fun hk' => by
        obtain ⟨hne, hr⟩ := List.nodup_range.mem_erase_iff.mp hk'
        exact ⟨List.mem_range.mp hr, hne⟩
    have hA := AtD.of_agrees L.inT_d hD
    have M := growsMoves L.inT_d h0 hd hok (heads := heads) hA hsg hna hF
    obtain ⟨_, _, _, hs⟩ := id hsplit
    exact extBlock_spec L.fires M hA hl hs (NormalConstruction.okB_parts hok).2.1
      (route_of_laws L) (fun _ hk' hhT hhd hlen hbs =>
        kuCons_grows L hok hsplit hD hk' hhT hhd hlen hbs) acc.length acc.reverse
      (le_of_eq (by simp)) (by simpa using hacc) (by simpa using hk.deduction) (fun _ h => h) hacc
      hk (fun v hv => by
        obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hv
        exact .inl (hkeys k (hmem hk').1 (hmem hk').2))
      (by simp [List.length_erase_of_mem (List.mem_range.mpr h0)]; omega) (.inl hku) hfire⟩

/-- **The theory's slice**, for a model over several theories: its symbols `inT` are
constructors, decided with normal construction's check of them (`okB`), its laws hold, and the
carrier keeps the roots of the constructors outside the model's theory symbols `inJ`, among them
the theory's, off their layer. -/
def slice (L : Laws registry.theory inT d) (hd : Sig.isDestructor d = false)
    (hok : NormalConstruction.okB registry inT = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys) {inJ : Sig.FunSym → Bool}
    (hJ : ∀ g, inT g = true → inJ g = true) (hroots : registry.theory.OffLayerRoots inJ)
    (heads : List (TransparentHead registry)) : Slice registry heads where
  tests := deduction registry.theory inT d
  onLayer g args hg _ _ h := by
    by_cases hgd : g = d
    · subst hgd
      have hn : registry.theory.normTerm (.func g args) = .func g args := by
        simpa [deduction, extractingNormalApp, extractingFires] using h
      rw [hn]
      exact hg
    · simpa [deduction, extractingNormalApp, hgd] using h
  single g hg := absurd hg List.not_mem_nil
  commutative _ _ _ _ _ := by simp [deduction, extractingAdmits]
  canonical g args hg h := by
    by_cases hgd : g = d
    · subst hgd
      simp [deduction, extractingNormalApp, extractingFires, h]
    · simp only [deduction, extractingNormalApp, hgd, ↓reduceIte]
      rw [h]
      exact hg
  closure := localClosure L hd hok hsplit
  patterns := patterns registry inT d L hJ hroots
  order := some (localOrderClosure L hd hok hsplit heads)

end Order

/-! ## The requirements -/

/-- **What the criteria need of a registry over a theory whose rule at `d` extracts**: normal
construction's requirements (`normal`), the theory's laws for the carrier (`laws`), and the checks
the kernel decides: every rule that reads `KD` is one the elimination covers (`readers`), the
commutative criterion's requirements (`commutative`), whose symbols are theory symbols
(`commutativeTheory`), and fresh names' check of the rules (`construction`). -/
structure Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Type where
  normal : NormalConstruction.Requirements registry
  d : Sig.FunSym
  laws : Laws registry.theory normal.inT d
  readers : registry.rules.all (NormalDeduction.readerOkB registry normal.inT) = true
  commutative : CommutativeDeconstruction.Requirements registry
  commutativeTheory : registry.theory.commutative.all normal.inT = true
  construction : FreshNames.constructOkB registry = true

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  (C : Requirements registry) (heads : List (TransparentHead registry))

theorem hd : Sig.isDestructor C.d = false :=
  NormalConstruction.okB_not_destructor C.normal.ok C.laws.inT_d

/-- **The theory's slice.** -/
def slice : Slice registry heads :=
  Extracting.slice C.laws C.hd C.normal.ok C.normal.split (fun _ h => h) C.normal.roots heads

theorem facts : Slice.Facts registry (C.slice heads).tests.inT :=
  ⟨C.normal.split, C.normal.ok, C.normal.layer, C.normal.roots, C.readers, C.commutative⟩

/-- The order closure. -/
def order : LocalOrderClosure registry (C.slice heads).tests heads :=
  localOrderClosure C.laws C.hd C.normal.ok C.normal.split heads

/-- **The built-in criteria over the theory.** -/
def criteria (laws : registry.theory.ConstructionLaws) : RedundancyCriteria registry :=
  (C.slice heads).criteria (C.facts heads) (C.order heads) C.commutativeTheory
    (.ofCheck C.construction laws)

/-- The checker's evidence for them. -/
@[instance_reducible]
def evidence (hm : MergeFacts registry) (laws : registry.theory.ConstructionLaws) :
    Refutation.Checker.ReductionEvidence (C.criteria heads laws) :=
  (C.slice heads).evidence (C.facts heads) (C.order heads) C.commutativeTheory
    (.ofCheck C.construction laws) hm

theorem evidence_sound (hm : MergeFacts registry) (laws : registry.theory.ConstructionLaws) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (C.criteria heads laws) (C.evidence heads hm laws) :=
  (C.slice heads).evidence_sound (C.facts heads) (C.order heads) C.commutativeTheory
    (.ofCheck C.construction laws) hm

/-- **The criteria are a sound optimization**: a bridgeable formula holds on every trace exactly
when it holds on the traces the criteria keep. -/
theorem holds_iff (laws : registry.theory.ConstructionLaws) {φ : TraceFormula Sig}
    (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry (C.criteria heads laws) :=
  RedundancyCriteria.holds_iff _ hb

end Requirements

end Tamalean.Metatheory.Theories.Extracting
