module

public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Proof.Checker.RedundancySlices
public import Tamalean.Engine.Theory.NormalFormShapes

/-!
# A subset of Tamarin's normal-form tests over any theory

A model over a theory gets the built-in criteria (`Builtin.criteria`) with normal deduction by a
subset of Tamarin's normal-form tests (`deduction`).  The criteria need checks of the registry
(`Requirements`), two closures of the known terms, which the theory proves (`TheoryClosure`,
`DeductionOrder.OrderClosure`), and, for fresh names, a check of the rules and the carrier's
construction laws.

**The tests** (`deduction`) read nothing of the theory but its carrier, its symbols and the
pairs `notFollows` at which a symbol does not follow another:

* **a normal application** (`normalApp`) is its own normal form up to the arrangement of the
  arguments of an associative-commutative symbol (`GTheory.acCanon`): Tamarin's normal-form
  condition N1 on constructions;
* **an admitted deconstruction** (`admits`) reads `KD` of a term on the layer, not at the second
  argument of a commutative symbol, and concludes an application that is not normal;
* **a deconstruction at the first argument of `h` reads what one at the first argument of `g`
  concluded only where `h` follows `g`**: for instance, two in a row at an associative symbol are
  one, with the product (or sum) of their keys (the pairs of deconstructions, Tamarin's
  `forbiddenEdge`).

The forbidden patterns run one test (`patterns`): no deconstruction at a theory symbol reads
`KD` of a term off the layer, such as a fresh name or `pk(~k)`.

**Tamarin's other conditions** come from the other built-in criteria, or are not there yet.
Pairing gives N2, the merges N5, and deconstruction before construction with fresh names N6 and
the forbidden-`KD` condition; its ordering also closes Tamarin's forbidden chains (N6′,
`hasForbiddenChain`).  Forbidden exponentiation (N7) keeps every trace here, and nothing bounds
chains of deconstructions at a user's equations (N12).

**The closures.** A theory proves a closure at each of its symbols with arguments, once for normal
deduction and for what the first pass keeps (`Mode`), from what it reads of the registry at its own
symbols (`Local`); `Closures.lean` makes them the theory's two closures in local form.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests -/

section Tests

variable (T : GTheory Sig) (inT : Sig.FunSym → Bool)

export Tamalean.Engine.Theories.NormalForm (normalApp argsAt admits)

/-- **Normal deduction over a theory**: of Tamarin's normal-form tests, N1 on constructions and
the pairs `notFollows` at which a symbol does not follow another. -/
def deduction (notFollows : List (Sig.FunSym × Sig.FunSym)) : TheoryDeduction Sig where
  inT := inT
  normalApp := normalApp T
  admits := admits T inT
  notFollows := notFollows

end Tests

section Laws

variable {T : GTheory Sig} {inT : Sig.FunSym → Bool}

/-- A normal application at a theory symbol concludes a term on the layer: the canonical
arrangement keeps the root (`ACCanonical.head`). -/
theorem onLayer_of_normalApp {g : Sig.FunSym} {args : List Sig.GTerm} (hg : inT g = true)
    (h : normalApp T g args = true) : onLayer inT (T.normTerm (.func g args)) = true := by
  simp only [normalApp, decide_eq_true_eq] at h
  obtain ⟨bs, hbs⟩ := T.acCanon_law.head g args
  rw [h, hbs]
  simpa [onLayer] using hg

/-- An application that is its own normal form is normal: a normal form is its own canonical
arrangement (`ACCanonical.normal`). -/
theorem normalApp_of_normal {g : Sig.FunSym} {args : List Sig.GTerm}
    (h : T.normTerm (.func g args) = .func g args) : normalApp T g args = true := by
  have hc := T.acCanon_law.normal (.func g args)
  rw [h] at hc
  simp only [normalApp, decide_eq_true_eq]
  rw [h, hc]

/-- No deconstruction is admitted at the second argument of a commutative symbol. -/
theorem admits_one_comm {g : Sig.FunSym} (hg : g ∈ T.commutative) (t : Sig.GTerm)
    (keys : List Sig.GTerm) : admits T inT g 1 t keys = false := by
  simp [admits, hg]

/-- No deconstruction is admitted of a term off the layer. -/
theorem admits_of_offLayer {g : Sig.FunSym} {i : Nat} {t : Sig.GTerm}
    (h : onLayer inT t = false) (keys : List Sig.GTerm) : admits T inT g i t keys = false := by
  simp [admits, h]

end Laws

/-- **The tests on the patterns of a context**: no deconstruction at a theory symbol reads `KD`
of a term off the layer (`offLayerPattern`, normal construction's test: a term the context sorts,
an application of a constructor outside the theory, such as `pk(~k)`). -/
def patterns (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hn : NormalConstruction.Requirements registry) (nf : List (Sig.FunSym × Sig.FunSym)) :
    NormalDeduction.PatternTests registry (deduction registry.theory hn.inT nf) where
  never := constFalse₂
  unadmitted := Tamalean.Engine.Theories.NormalForm.unadmitted registry.theory hn.inT
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound h := absurd h Bool.false_ne_true
  unadmitted_sound hs h keys := admits_of_offLayer (offLayerPattern_sound hn hs h) keys
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-! ## What the closures read of a registry -/

/-- **What a theory's closures read of a registry**: its symbols `inT`, the registry's shape, and
normal construction's check at `inT` (`okB`).  What the closures read of the model's other symbols
comes from the run's tests (`TheoryDeduction.LandsOff`). -/
structure Local (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (nf : List (Sig.FunSym × Sig.FunSym)) : Type where
  inT : Sig.FunSym → Bool
  split : ∃ axioms ps thys unions, KnowledgeInvariant.ProtocolSplit registry axioms ps thys unions
  ok : NormalConstruction.okB registry inT = true

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {nf : List (Sig.FunSym × Sig.FunSym)} (C : Local registry nf)

/-- The theory's tests. -/
abbrev tests : TheoryDeduction Sig := deduction registry.theory C.inT nf

include C in
theorem payload : registry.freshPayloadCheck = true := (NormalConstruction.okB_parts C.ok).2.1

/-- **The theory's tests admit the deconstruction at the first argument** of an application that
is not normal, where that argument is on the layer. -/
theorem admits_of_onLayer {g : Sig.FunSym} {c : Sig.GTerm} {r : List Sig.GTerm}
    (hon : onLayer C.inT c = true) (hN : C.tests.normalApp g (c :: r) = false) :
    C.tests.admits g 0 c r = true := by
  have hN' : normalApp registry.theory g (c :: r) = false := by simpa [deduction] using hN
  simp [deduction, admits, argsAt, hon, hN']

/-- A normal application at a symbol of the theory lands on its layer. -/
theorem normalOnLayer : C.tests.NormalOnLayer registry.theory :=
  fun _ _ hg _ _ h => onLayer_of_normalApp hg h

/-- **Tests with the theory's constructions**: they have its symbols, with its test of normal
applications; what they admit may differ. -/
structure SameConstructions (D : TheoryDeduction Sig) : Prop where
  inT : ∀ g, C.inT g = true → D.inT g = true
  normalApp : ∀ g, C.inT g = true → D.normalApp g = normalApp registry.theory g

/-- The theory's tests have its constructions. -/
theorem sameConstructions_tests : C.SameConstructions C.tests :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

/-- **Tests that admit the theory's deconstructions at the symbols of `G`**: they have its
constructions, no other normal application, and admit at a symbol of `G` the deconstruction that
reads a first argument on the layer, of an application that is not normal.  A closure asks this at
the symbols where it deconstructs, so it also holds over tests that refuse others. -/
structure AdmitsAt (G : Sig.FunSym → Prop) (D : TheoryDeduction Sig) : Prop
    extends C.SameConstructions D where
  normal : ∀ {g args}, D.inT g = true → D.normalApp g args = true →
    NormalForm.normalApp registry.theory g args = true
  admits : ∀ {g c r}, G g → onLayer C.inT c = true → D.normalApp g (c :: r) = false →
    D.admits g 0 c r = true

/-- The theory's tests admit its deconstructions. -/
theorem admitsAt_tests (G : Sig.FunSym → Prop) : C.AdmitsAt G C.tests :=
  ⟨C.sameConstructions_tests, fun _ h => h, fun _ hon hN => C.admits_of_onLayer hon hN⟩

variable {C} in
/-- Tests that admit them at a set of symbols admit them at a smaller one. -/
theorem AdmitsAt.mono {G G' : Sig.FunSym → Prop} {D : TheoryDeduction Sig} (hD : C.AdmitsAt G D)
    (h : ∀ g, G' g → G g) : C.AdmitsAt G' D :=
  { hD with admits := fun hg => hD.admits (h _ hg) }

variable {C} in
/-- An application that is its own normal form is normal for tests with the theory's
constructions. -/
theorem SameConstructions.normalApp_of_normal {D : TheoryDeduction Sig}
    (hD : C.SameConstructions D) {g : Sig.FunSym} {args : List Sig.GTerm}
    (hg : C.inT g = true)
    (h : registry.theory.normTerm (.func g args) = .func g args) : D.normalApp g args = true := by
  rw [hD.normalApp g hg]
  exact NormalForm.normalApp_of_normal h

end Local

/-! ## The requirements -/

/-- **What the criteria need of a registry besides the closures**: normal construction's
requirements (`normal`, which the frontend emits for every model over a theory with criteria), and
the checks the kernel decides: every rule that reads `KD` is one the elimination covers
(`readers`), the pairs that do not follow are of theory symbols with an argument (`notFollows`), the
commutative criterion's requirements (`commutative`), and its symbols are theory symbols
(`commutativeTheory`). -/
structure Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (nf : List (Sig.FunSym × Sig.FunSym)) : Type where
  normal : NormalConstruction.Requirements registry
  readers : registry.rules.all (NormalDeduction.readerOkB registry normal.inT) = true
  notFollows : nf.all (fun p => (normal.inT p.1 && decide (0 < Sig.funArity p.1)) &&
    (normal.inT p.2 && decide (0 < Sig.funArity p.2))) = true
  commutative : CommutativeDeconstruction.Requirements registry
  commutativeTheory : registry.theory.commutative.all normal.inT = true

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {nf : List (Sig.FunSym × Sig.FunSym)} (C : Requirements registry nf)
  (heads : List (TransparentHead registry))

/-- The tests over the registry's carrier. -/
abbrev tests : TheoryDeduction Sig := deduction registry.theory C.normal.inT nf

/-- What the closures read of the registry. -/
def toLocal : Local registry nf := ⟨C.normal.inT, C.normal.split, C.normal.ok⟩

/-- The theory's tests land off its layer outside its symbols. -/
theorem landsOff : C.tests.LandsOff registry.theory C.tests :=
  .self C.normal.roots.offLayer

/-- The pairs that do not follow are of theory symbols with an argument. -/
theorem notFollowsOk : NotFollowsOk C.tests := fun p hp => by
  have h := List.all_eq_true.mp C.notFollows p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **Normal deduction's requirements**, with the closure `tc`.  A normal application at an
associative-commutative theory symbol is its own normal form up to the arrangement of its
arguments, by the test (`irreducibleACAt`). -/
def requirements (tc : TheoryClosure registry C.tests) : NormalDeduction.Requirements registry where
  deduction := C.tests
  split := C.normal.split
  ok := C.normal.ok
  layer := C.normal.layer
  roots := C.normal.roots
  readers := C.readers
  notFollows := C.notFollows
  onLayer := C.toLocal.normalOnLayer
  closure := tc
  commutative _ hg _ t keys := admits_one_comm hg t keys
  patterns := patterns registry C.normal nf
  rewrites := constTrue
  rewrites_sound _ _ _ _ _ _ _ ha heq := by
    simp only [tests, deduction, admits, argsAt, Bool.and_eq_true, Bool.not_eq_true'] at ha
    rw [normalApp_of_normal heq] at ha
    cases ha.2
  irreducibleACAt := registry.theory.commutative.filter C.normal.inT
  irreducibleACAt_sound _ hg := ⟨(List.mem_filter.mp hg).2, fun _ _ _ hn => by
    simpa [tests, deduction, normalApp] using hn⟩

/-- **Deconstruction before construction's requirements**, with the closures `tc` and `oc`. -/
def order (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads) :
    DeductionOrder.Requirements registry heads where
  deduction := C.requirements tc
  commutative := C.commutative
  commutativeTheory := C.commutativeTheory
  closure := oc

/-- **Fresh names' requirements**, with their evidence `laws`. -/
def fresh (laws : FreshNames.Construction registry) :
    DeductionOrder.FreshRequirements registry C.tests where
  construction := laws
  canonical _ _ _ h := normalApp_of_normal h

end Requirements

end Tamalean.Metatheory.Theories.NormalForm
