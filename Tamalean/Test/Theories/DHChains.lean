module

public import Tamalean.Metatheory.Theories.DHGroup.Chains
public import Tamalean.Examples.DH.Model
meta import Tamalean.Metatheory.Theories.DHGroup.Chains
meta import Tamalean.Examples.DH.Model
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The heads of normal forms, and where a Diffie–Hellman chain may end

What is checked here, by the kernel:

* **the table of heads** of the DH group on patterns and concrete terms (`mayHead`): an
  exponentiation over a name is no product, a product of names is no exponentiation, a
  free constructor keeps its head, and a metavariable the context does not pin may be anything.
  `mayBeHeaded`, which has no table of heads, reads the table of variants of `exp`, and rules out
  the product as well;
* **the free carrier's table** (`HeadTable.all`), which is argument-wise everywhere;
* **`chainMayReach`**, Tamarin's `possibleRootSyms`: a chain from `'g'^(~x*~y)` reaches an
  exponentiation, never a product, and a chain from a pair reaches what the pair holds;
* **the check on a registry** (`chainReadersB`): the destructions of a model with a deep
  equation pass, and so do the signed Diffie–Hellman example's; a rule that concludes an
  exponent of the term it reads fails, though `NormalDeduction.readerOkB` accepts it;
* **the hypotheses of the closedness law** on the repository's model: its carrier has the
  table's law, and the law and the soundness of `chainMayReach` apply to its traces;
* the open positions of the table are the accessible ones, and the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHChains

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Theories.DHGroup

/-- A registry with one more rule, of the attacker's role: a rule the frontend does not write. -/
private def withRule {S : GProtocolSignature} [Destructors S.toGTermSignature]
    (registry : GRuleRegistry S)
    [RegistryCarrier registry]
    (r : GLawfulProtocolRule S) : GRuleRegistry S where
  rules := registry.rules ++ [r]
  constructorOnly := false
  constructorOnly_sound := fun h => absurd h Bool.false_ne_true

/-- Its normalizer is the registry's. -/
private instance {S : GProtocolSignature} [Destructors S.toGTermSignature]
    (registry : GRuleRegistry S) [RegistryCarrier registry]
    (r : GLawfulProtocolRule S) : RegistryCarrier (withRule registry r) :=
  ⟨registry.theory⟩

tamarin_theory DhChains
builtins: diffie-hellman
functions: h/1, enc/2, dec/2, w/1
equations: dec(enc(w(x), k), k) = x
rule Send: [Fr(~x), Fr(~y), Fr(~k)] --> [Out(<'g'^(~x*~y), h(~k)>), Out(enc(w(~x), ~k))]
end

namespace Chains

open DhChains

/-- Normal deduction's requirements, as the theory gives them to the model. -/
abbrev requirements := Tamalean.Metatheory.Theories.DHGroup.requirements registryTheoryCriteriaOk

abbrev S := protocolSig
abbrev P := S.GTermPattern
abbrev T := registry.theory
abbrev H := heads theorySymbols

def mv (n : Nat) : P := .metaVar ⟨n⟩
def g : P := .const "g"
def expP (b e : P) : P := .func Fun.exp [b, e]
def multP (a b : P) : P := .func Fun.mult [a, b]
private def invP (a : P) : P := .func Fun.inv [a]
private def pairP (a b : P) : P := .func Fun.pair [a, b]
private def hP (a : P) : P := .func Fun.h [a]

/-- **The carrier has the law of the DH table**: a model's carrier is the DH group with the
model's destructor equations on top. -/
theorem headsLaw : H.Law T := headsLaw_withDestructors _ _ _ _

/-! ### `mayHead` -/

/-- **An exponentiation over a name is no product and no inverse**: its normal form is the name
(at the exponent `one`) or an `exp` node.  Over an unsorted base it may be anything, the base's
value at the exponent `one`. -/
example : mayHead T H [⟨0⟩] Fun.exp (expP (mv 0) (mv 1)) = true ∧
    mayHead T H [⟨0⟩] Fun.mult (expP (mv 0) (mv 1)) = false ∧
    mayHead T H [⟨0⟩] Fun.inv (expP (mv 0) (mv 1)) = false ∧
    mayHead T H [⟨0⟩] Fun.h (expP (mv 0) (mv 1)) = false ∧
    mayHead T H [] Fun.mult (expP (mv 0) (mv 1)) = true ∧
    mayHead T H [] Fun.h (expP (mv 0) (mv 1)) = true := by decide +kernel

/-- `mayBeHeaded`, which reads no table of heads, rules out a product there by the table of
variants of `exp` (`tableMayHead`): the base `?0` is a name, so of the five cases only the unit
exponent's, whose result is the name, and the irreducible one's, an exponentiation, remain. -/
example : mayBeHeaded T [⟨0⟩] Fun.mult (expP (mv 0) (mv 1)) = false := by decide +kernel

/-- **A product or an inverse of names is a Lankford normal form**: a product, an inverse, or
`one`, never an exponentiation or a free constructor. -/
example : mayHead T H [⟨0⟩, ⟨1⟩] Fun.mult (multP (mv 0) (mv 1)) = true ∧
    mayHead T H [⟨0⟩, ⟨1⟩] Fun.one (multP (mv 0) (invP (mv 1))) = true ∧
    mayHead T H [⟨0⟩, ⟨1⟩] Fun.exp (multP (mv 0) (mv 1)) = false ∧
    mayHead T H [⟨0⟩] Fun.pair (invP (mv 0)) = false := by decide +kernel

/-- …but a product of an exponentiation with an unpinned term may be the exponentiation. -/
example : mayHead T H [⟨0⟩] Fun.exp (multP (expP g (mv 0)) (mv 1)) = true := by decide +kernel

/-- **A free constructor keeps its head**, whatever its arguments: the carrier is argument-wise
there. -/
example : mayHead T H [] Fun.pair (pairP (mv 0) (mv 1)) = true ∧
    mayHead T H [] Fun.h (pairP (mv 0) (mv 1)) = false ∧
    mayHead T H [] Fun.exp (hP (expP (mv 0) (mv 1))) = false := by decide +kernel

/-- **A closed pattern is walked, not normalized**: `'g'^(~1*~2)` may be an exponentiation, and
is no product. -/
example : mayHead T H [] Fun.exp (expP g (multP (.fresh 1) (.fresh 2))) = true ∧
    mayHead T H [] Fun.mult (expP g (multP (.fresh 1) (.fresh 2))) = false ∧
    mayHead T H [] Fun.h (.fresh 1) = false := by decide +kernel

/-- **The soundness of `mayHead`**, at the pattern `?0^?1` with `?0` a name: its normal form is
no product. -/
example (tv : S.TermValuation) (h0 : IsAtomNorm T (tv ⟨0⟩)) (bs : List S.GTerm) :
    T.normTerm ((expP (mv 0) (mv 1)).eval tv) ≠ .func Fun.mult bs :=
  mayHead_sound (atoms := [⟨0⟩]) (fun m hm => by simp at hm; subst hm; exact h0) headsLaw Fun.mult
    _ (by decide +kernel) bs

/-! ### `chainMayReach` -/

/-- **A chain from `'g'^(?0*?1)` reaches an exponentiation, never a product**, where `?0` and
`?1` are names: nothing reads an exponent.  From the pair the model sends, it reaches the pair,
`h`, and an exponentiation, and nothing else; from an unpinned term, anything. -/
example : chainMayReach T H [⟨0⟩, ⟨1⟩] (expP g (multP (mv 0) (mv 1))) Fun.exp = true ∧
    chainMayReach T H [⟨0⟩, ⟨1⟩] (expP g (multP (mv 0) (mv 1))) Fun.mult = false ∧
    chainMayReach T H [⟨0⟩, ⟨1⟩] (pairP (expP g (multP (mv 0) (mv 1))) (hP (mv 2))) Fun.h = true ∧
    chainMayReach T H [⟨0⟩, ⟨1⟩, ⟨2⟩] (pairP (expP g (multP (mv 0) (mv 1))) (hP (mv 2))) Fun.enc
      = false ∧
    chainMayReach T H [⟨0⟩, ⟨1⟩] (pairP (expP g (multP (mv 0) (mv 1))) (hP (mv 2))) Fun.enc
      = true := by decide +kernel

/-- …and from an exponentiation whose base is an inverse, the inverse's argument is open: a
chain may end at `h`. -/
example : chainMayReach T H [⟨0⟩] (expP (invP (hP (mv 1))) (mv 0)) Fun.h = true ∧
    chainMayReach T H [⟨0⟩, ⟨1⟩] (expP (invP (hP (mv 1))) (mv 0)) Fun.pair = false := by
  decide +kernel

/-! ### The check on the registry -/

/-- **The model's destructions pass**: `kd_dec` reads `enc(w(?0), ?1)` and concludes `?0`, two
argument-wise levels down; the rule one level down reads `w(?0)`. -/
example : chainReadersB theorySymbols registry requirements.normal.inT = true := by
  decide +kernel

/-- A destruction that concludes the exponent of what it reads. -/
private def exponentRule : GLawfulProtocolRule S where
  rule := { name := "kd_exponent"
            params := [⟨0⟩, ⟨1⟩]
            premises := [.KD (hP (expP (mv 0) (mv 1))), .KU (mv 1)]
            actions := []
            conclusions := [.KD (mv 1)]
            sideConditions := [] }
  role := .attacker
  valid := by decide +kernel

/-- **It fails the check**: an instance concludes `~y` from `KD(h('g'^~y))`.  The check of the
criterion's elimination accepts it, as the conclusion is among its `KU` premises. -/
example : chainReaderOkB theorySymbols (withRule registry exponentRule)
      requirements.normal.inT exponentRule = false ∧
    NormalDeduction.readerOkB (withRule registry exponentRule)
      requirements.normal.inT exponentRule = true := by
  decide +kernel

/-! ### The law on the model's traces -/

/-- **The closedness law on the model's traces** that meet normal deduction. -/
theorem chainEnd {dt : GDetailedTrace S} (htr : registry.DetailedTraces dt)
    (hn : normalDeduction requirements.tests dt)
    {π : Nat → Nat → Option (Nat × Nat)} {i k j l : Nat} (hpath : DeconPath dt π i k j l)
    {o t : S.GTerm} (ho : dt.conclusion? i k = some (.KD o))
    (ht : dt.premise? j l = some (.KD t)) : ChainEnd theorySymbols o t :=
  chainEnd_of_deconPath requirements (by decide +kernel) htr hn hpath ho ht

/-- The valuation of `?0` and `?1` at the names `~x` and `~y`. -/
def names (x y : Nat) : S.TermValuation := fun m => .fresh (if m.val = 0 then x else y)

/-- **No chain from `'g'^(~x*~y)` on the model's traces ends at a product.** -/
theorem no_product {dt : GDetailedTrace S} (htr : registry.DetailedTraces dt)
    (hn : normalDeduction requirements.tests dt)
    {π : Nat → Nat → Option (Nat × Nat)} {i k j l : Nat} (hpath : DeconPath dt π i k j l)
    (x y : Nat) (bs : List S.GTerm)
    (ho : dt.conclusion? i k =
      some (.KD (T.normTerm ((expP g (multP (mv 0) (mv 1))).eval (names x y)))))
    (ht : dt.premise? j l = some (.KD (.func Fun.mult bs))) : False :=
  chainMayReach_sound requirements (by decide +kernel) headsLaw htr hn
    (atoms := [⟨0⟩, ⟨1⟩]) (fun _ _ => .inl (by rw [names, registry.theory.atomsFixed.1]; trivial))
    (by decide +kernel) hpath ho ht

end Chains

/-! ## The free carrier -/

tamarin_theory Free
functions: h/1
rule Send: [Fr(~k)] --> [Out(<h(~k), ~k>)]
end

namespace FreeHeads

open Free

abbrev P := protocolSig.GTermPattern

/-- **The free carrier is argument-wise at every symbol**, so the table that rules nothing out
decides every root by the pattern's head. -/
example : mayHead registry.theory (HeadTable.all _) [] Fun.h (.func Fun.h [.metaVar ⟨0⟩]) = true ∧
    mayHead registry.theory (HeadTable.all _) [] Fun.pair (.func Fun.h [.metaVar ⟨0⟩]) = false ∧
    chainMayReach registry.theory (HeadTable.all _) [⟨0⟩]
      (.func Fun.pair [.func Fun.h [.metaVar ⟨0⟩], .metaVar ⟨0⟩]) Fun.h = true := by
  decide +kernel

end FreeHeads

/-- The free carrier has the law of every table. -/
example : (HeadTable.all Free.protocolSig.toGTermSignature).Law (GTheory.free Free.protocolSig) :=
  HeadTable.law_free _

/-! ## The repository's model -/

open Tamalean.Examples.DH in
/-- **The signed Diffie–Hellman example**: its carrier, with the signature check as a ground
equation, has the table's law, and its destructions pass the check. -/
example : (heads Dh.theorySymbols).Law Dh.registry.theory ∧
    chainReadersB Dh.theorySymbols Dh.registry
      (Tamalean.Metatheory.Theories.DHGroup.requirements Dh.registryTheoryCriteriaOk).normal.inT =
      true :=
  ⟨headsLaw_withDestructors _ _ _ _, by decide +kernel⟩

/-! ## Open and accessible positions -/

section Positions

open DhChains

abbrev Tm := protocolSig.GTerm

/-- The base of an exponentiation is open, its exponent is not. -/
example : (heads theorySymbols).Open (.fresh 1 : Tm) (.func Fun.exp [.fresh 1, .fresh 2]) :=
  .arg (i := 0) rfl (by decide) (.refl _)

example : ¬ Accessible theorySymbols.exp (.fresh 2 : Tm) (.func Fun.exp [.fresh 1, .fresh 2]) := by
  intro h
  rcases HeadTable.open_func (open_of_accessible (S := theorySymbols) h) with h | ⟨i, a, hi, ho, ha⟩
  · cases h
  · match i, hi with
    | 0, hi =>
        injection hi with hi
        subst hi
        cases ha
    | 1, _ =>
        simp [heads] at ho
        exact ho rfl
    | _ + 2, hi => simp at hi

end Positions

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.Theories.DHGroup.chainEnd_of_deconPath,
      ``Tamalean.Metatheory.Theories.DHGroup.chainMayReach_sound,
      ``Tamalean.Metatheory.Theories.DHGroup.top_headsClosed,
      ``Tamalean.Metatheory.Theories.DHGroup.theory_headsLaw,
      ``Tamalean.Metatheory.Theories.DHGroup.headsLaw_withDestructors,
      ``Tamalean.Metatheory.Theories.DHGroup.open_iff_accessible,
      ``Tamalean.Metatheory.Refutation.Checker.openSubB_spec,
      ``Tamalean.Metatheory.Theories.DHGroup.DHCarrier.ginv_inv_normal,
      ``Tamalean.Metatheory.Refutation.Checker.mayHead_sound,
      ``Tamalean.Metatheory.Refutation.Checker.mayOpen_sound,
      ``Tamalean.Metatheory.Refutation.Checker.mayHeadT_sound,
      ``Tamalean.Metatheory.Refutation.Checker.mayOpenT_sound,
      ``Tamalean.Engine.HeadTable.law_free,
      ``Tamalean.Engine.HeadTable.Closed.law,
      ``Tamalean.Engine.HeadTable.Closed.withDestructors,
      ``Chains.headsLaw, ``Chains.chainEnd, ``Chains.no_product] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Metatheory.Theories.DHGroup.chainEnd_of_deconPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.DHGroup.chainEnd_of_deconPath

/--
info: 'Tamalean.Metatheory.Theories.DHGroup.chainMayReach_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.DHGroup.chainMayReach_sound

/--
info: 'Tamalean.Metatheory.Refutation.Checker.mayHead_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Checker.mayHead_sound

end Tamalean.Test.Theories.DHChains
