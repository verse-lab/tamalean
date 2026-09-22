import TamaleanDHExample.Trace
import TamaleanCore.QuotientTransfer
import TamaleanTheories.DHGroup

/-!
# `exec`, modulo Tamarin's Diffie–Hellman equations

`Trace.lean` proves the upstream `exec` lemma against the checker's semantics: a concrete
honest run in which both roles commit on one key.  That semantics normalizes every fact
with the registry's DH carrier, so, read literally, `Trace.exec` is a statement about a
*normalizer*.

This file turns it into a statement about the **equations**.  `exec` is written as a trace
formula (`execFormula`), proved satisfiable in the checker's semantics from the existing
witness (`exec_sat`), and transported to the quotient semantics of
`QuotientSemantics.lean` (`exec_modE`):

    TraceFormula.SatE registry.rules dhE execFormula

`dhE` is Tamarin's own `diffie-hellman` theory — AC multiplication of exponents together
with Lankford's thirteen rules (`TamaleanTheories.DHGroup.eqs`) — and `SatE` evaluates the
formula over `dhE`-classes, consulting no normalizer anywhere.  The model's destructor
equations (`extract`, `ex1`–`ex5`) are not part of `dhE`: the frontend turns them into
attacker deduction rules.

The transport is `TraceFormula.sat_iff_satE`, and the only DH-specific input it needs is
the faithfulness of the carrier (`registry_faithful`), i.e.
`TamaleanTheories.DHGroup.theory_termEq_iff`, which rests on the certificate
`DHGroup.top_cert`.  The atom hypotheses hold by `rfl`.

`free_not_faithful` shows the hypothesis has teeth: the free carrier is not faithful to
`dhE`, so no statement modulo `dhE` can be obtained from the free semantics.
-/
namespace TamaleanDHExample.Modulo

open TamaleanCore TamaleanDHExample.DH

/-! ## The equational theory the statement mentions -/

/-- The symbols of Tamarin's DH theory, as this model names them. -/
def dhSyms : TamaleanTheories.DHGroup.Symbols protocolSig.toGTermSignature :=
  ⟨Fun.exp, Fun.mult, Fun.inv, Fun.one, Fun.DH_neutral, by decide⟩

/-- **The equational theory the statements below mention**: Tamarin's `diffie-hellman`
(AC multiplication of exponents together with Lankford's thirteen rules) **together with this
model's own `equations:`** — `extract(sign(m,k)) = m` and the five `format` projections.  The
two layers are combined by `RTheory.withDestructors`, which certifies the union with a single
certificate. -/
abbrev dhE : Normalization.Equations protocolSig.toGTermSignature :=
  rtheory.equations

/-- The builtin half of it is Tamarin's own DH theory… -/
example : (TamaleanTheories.DHGroup.rtheory theorySymbols).equations
    = TamaleanTheories.DHGroup.eqs dhSyms := rfl

/-- …and `dhE` is that together with the model's six destructor equations. -/
example : dhE = TamaleanTheories.DHGroup.eqs dhSyms ++ destructors.equations := rfl

/-- It is exactly the registry's theory. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl

/-- A sample of what that contains: rule 1 of the thirteen, `exp(x, one) = x` — an
equation the exponent-commutation fragment does not have. -/
example : ((.func Fun.exp [.metaVar ⟨0⟩, .func Fun.one []], .metaVar ⟨0⟩) :
    protocolSig.GTermPattern × protocolSig.GTermPattern) ∈ dhE := by decide

/-- **Faithfulness of the registry's carrier to Tamarin's DH equations**: two terms have
the same normal form exactly when they are equal modulo those equations.  This is
`DHGroup.theory_termEq_iff`, which rests on the certificate `DHGroup.top_cert`. -/
theorem registry_faithful :
    Normalization.IsNormalizingFor dhE registry.theory.normTerm :=
  fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm

/-! ## `exec` as a trace formula -/

/-- The agreement data `<A, B, k>`, as the frontend builds it (right-nested pairs), over
the metavariables `A ?0`, `B ?1`, `k ?2`. -/
def agreed : protocolSig.GTermPattern :=
  .func .pair [.metaVar ⟨0⟩, .func .pair [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]

/-- `lemma exec: exists-trace "Ex A B k #i #j. Commit('R','I',<A,B,k>) @ #i &
Commit('I','R',<A,B,k>) @ #j"`. -/
def execFormula : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ <| .exM .msg ⟨1⟩ <| .exM .msg ⟨2⟩ <| .exT ⟨0⟩ <| .exT ⟨1⟩ <|
    .and
      (.action (.ProtoAction .Commit
        [.concrete (.const "R"), .concrete (.const "I"), agreed]) ⟨0⟩)
      (.action (.ProtoAction .Commit
        [.concrete (.const "I"), .concrete (.const "R"), agreed]) ⟨1⟩)

/-! ## In the checker's semantics -/

/-- The valuation the three message binders of `execFormula` build — each witness
normalized, as `evalT` stores it — is the normalization of the raw one. -/
private theorem binders_normalized (a b k : protocolSig.GTerm) :
    (((TraceFormula.dummyTV protocolSig).set ⟨0⟩ (registry.theory.normTerm a)).set ⟨1⟩
        (registry.theory.normTerm b)).set ⟨2⟩ (registry.theory.normTerm k) =
      fun y => registry.theory.normTerm
        ((((TraceFormula.dummyTV protocolSig).set ⟨0⟩ a).set ⟨1⟩ b).set ⟨2⟩ k y) := by
  funext y
  simp only [TermValuation.set]
  split_ifs <;> rfl

/-- `exec` holds in the checker's (normalized) semantics — read off the existing
kernel-checked witness `Trace.exec`. -/
theorem exec_sat : TraceFormula.Sat registry execFormula := by
  obtain ⟨dt, htr, hfu, i, j, a, b, k, hi, hj⟩ := Trace.exec
  refine ⟨dt, htr, hfu, a, trivial, b, trivial, k, trivial, i, j, ?_, ?_⟩
  · simp only [TraceFormula.evalT]
    rw [binders_normalized, GActionPattern.evalT_normTerm_valuation]
    exact hi
  · simp only [TraceFormula.evalT]
    rw [binders_normalized, GActionPattern.evalT_normTerm_valuation]
    exact hj

/-! ## Modulo the equations -/

/-- **`exec`, modulo the DH equations.**  Some trace of the protocol — in the semantics
over `dhE`-classes, which consults no normalizer — has both roles commit on one key.
Derived from `exec_sat` by the transfer theorem; the DH-specific input is exactly the
faithfulness proof `registry_faithful`. -/
theorem exec_modE :
    TraceFormula.SatE registry.rules dhE execFormula :=
  (TraceFormula.sat_iff_satE registry.rules registry.theory registry_faithful
    (fun _ => rfl) (fun _ => rfl) execFormula).mp exec_sat

/-- `exec_modE`, unfolded: a valid trace modulo `dhE` in which the class of
`Commit("R", "I", <a, <b, k>>)` occurs at `i` and that of `Commit("I", "R", <a, <b, k>>)`
at `j`. -/
theorem exec_modE_unfolded :
    existsTraceE registry.rules dhE fun dt =>
      ∃ (a b k : protocolSig.GTerm) (i j : Nat),
        dt.actionAtIdx dhE
          (Quotient.mk (actionSetoid (Sig := protocolSig) dhE)
            (.ProtoAction .Commit
              [.const "R", .const "I", .func .pair [a, .func .pair [b, k]]])) i ∧
        dt.actionAtIdx dhE
          (Quotient.mk (actionSetoid (Sig := protocolSig) dhE)
            (.ProtoAction .Commit
              [.const "I", .const "R", .func .pair [a, .func .pair [b, k]]])) j := by
  obtain ⟨dt, htr, hfu, a, -, b, -, k, -, i, j, hi, hj⟩ := exec_modE
  exact ⟨dt, htr, hfu, a, b, k, i, j, hi, hj⟩

/-! ## The faithfulness hypothesis is not vacuous -/

/-- `~0` at the equation's single metavariable. -/
private def unitValuation : protocolSig.TermValuation := fun _ => .fresh 0

/-- The free carrier — the identity, i.e. no normalizer at all — is **not** faithful to
Tamarin's DH equations: rule 1 relates `exp(~0, one)` and `~0`, which the identity keeps
apart.  So a proof against the free semantics transfers to the empty theory, never to
`dhE`: a statement modulo `dhE` needs a carrier faithful to `dhE`, which is what
`registry_faithful` supplies. -/
theorem free_not_faithful :
    ¬ Normalization.IsNormalizingFor dhE (GTheory.free protocolSig).normTerm := by
  intro h
  have hmem : ((.func Fun.exp [.metaVar ⟨0⟩, .func Fun.one []], .metaVar ⟨0⟩) :
      protocolSig.GTermPattern × protocolSig.GTermPattern) ∈ dhE := by decide
  have heq := (h _ _).mp (Normalization.EquationalEq.equation hmem unitValuation)
  exact absurd heq (by decide)

end TamaleanDHExample.Modulo
