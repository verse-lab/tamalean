import Tamalean.Examples.Minimal.MinimalPSK
import Tamalean.Core.Proof.Checker.LemmaReuseSound
import Tamalean.Core.Proof.Checker.RefutationCheckerSound
import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Core

/-!
# The reuse steps, evaluated by the kernel

`Reduction.instantiate φ σ ρ` instantiates the leading universals of a context formula at
plan-supplied bindings and drops every disjunct the context refutes.  These `decide` tests pin
what it accepts on MinimalPSK's signature: a guard of two actions joined through a definition
of the context, an exclusion lemma whose every disjunct is refuted (the branch closes), an
ordering in the antecedent refuted by the context's order, a universal left over from an
earlier instantiation, whose free metavariables stay fixed, a lemma with a single guard,
equations refuted by the context, and equalities in a lemma's antecedent, Tamarin's equality
guards.  They also pin the steps around it (`kuLog`, `kuFact`, `inLog`, `openExistsFormula`,
`openExistsMsg`), what each rejects, which formulas are guarded as Tamarin requires, and which
instance the search takes (`saturationMove?`).
-/

namespace Tamalean.Test.Reuse.Checker

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Examples.Minimal.MinimalPSK

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def cst (s : String) : S.GTermPattern := .concrete (.const s)
private def pr (a b : S.GTermPattern) : S.GTermPattern := .func .pair [a, b]

/-- A lemma as it is seeded: its binders moved above the test contexts' variables. -/
private def seed (f : TraceFormula S) : NNFFormula S :=
  (f.toNNF true).mapVars (shiftM 50) (shiftT 50)

/-! ## A guard of two actions, joined through a definition -/

private def f2 : TraceFormula S := tamarinFormula
  All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r

private def secretObs : GActionPattern S := .ProtoAction .Secret [mv 1, mv 2, mv 3]
private def σ2 : Bindings S := [(⟨50⟩, mv 1), (⟨51⟩, mv 2), (⟨52⟩, mv 3)]
private def ρ2 : List (TimeMetaId × TimeMetaId) := [(⟨50⟩, ⟨1⟩), (⟨51⟩, ⟨2⟩)]
private def reveal : NNFFormula S :=
  .exM .msg ⟨53⟩ (.exT ⟨52⟩ (.atom true (.action (.ProtoAction .Reveal [mv 53]) ⟨52⟩)))

/-- `K(?4)@#2` joins `Secret(…, ?3)@#1` only through the definition `?4 = ?3`. -/
private def ctx2 : Ctx S :=
  [.formula (seed f2), .observed secretObs ⟨1⟩, .observed (.K (mv 4)) ⟨2⟩,
   .eqTerm (mv 4) (mv 3)]

example : checkReduction registry [] ctx2 (.instantiate (seed f2) σ2 ρ2) =
    some [.formula reveal :: ctx2] := by decide

/-- Without the definition the `K` guard survives: sound, and of no use to the search. -/
private def ctx2' : Ctx S :=
  [.formula (seed f2), .observed secretObs ⟨1⟩, .observed (.K (mv 4)) ⟨2⟩]

example : checkReduction registry [] ctx2' (.instantiate (seed f2) σ2 ρ2) =
    some [.formula (.or (.atom false (.action (.K (mv 3)) ⟨2⟩)) reveal) :: ctx2'] := by
  decide

/-! ## An exclusion lemma, binders interleaved: every disjunct refuted -/

/-- `not (Ex #i A B s #j. Secret(A, B, s)@#i & K(s)@#j)`, a time binder first. -/
private def f3 : TraceFormula S :=
  .neg (.exT ⟨0⟩ (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨1⟩
    (.and (.action (.ProtoAction .Secret [mv 0, mv 1, mv 2]) ⟨0⟩)
      (.action (.K (mv 2)) ⟨1⟩)))))))

private def ctx3 : Ctx S :=
  [.formula (seed f3), .observed secretObs ⟨1⟩, .observed (.K (mv 4)) ⟨2⟩,
   .eqTerm (mv 4) (mv 3)]

example : checkReduction registry [] ctx3 (.instantiate (seed f3) σ2 ρ2) = some [] := by decide

/-! ## An ordering in the antecedent, refuted by the context's order -/

/-- `K(s)@#i & Reveal(s)@#j & #i < #j ==> Ex #r. Honest(s)@#r`. -/
private def f4 : TraceFormula S :=
  .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allT ⟨1⟩ (.imp
    (.and (.and (.action (.K (mv 0)) ⟨0⟩) (.action (.ProtoAction .Reveal [mv 0]) ⟨1⟩))
      (.tLt ⟨0⟩ ⟨1⟩))
    (.exT ⟨2⟩ (.action (.ProtoAction .Honest [mv 0]) ⟨2⟩)))))

private def ctx4 : Ctx S :=
  [.formula (seed f4), .observed (.K (mv 7)) ⟨3⟩, .observed (.ProtoAction .Reveal [mv 7]) ⟨5⟩,
   .ltIdx ⟨3⟩ ⟨5⟩]

private def honest : NNFFormula S :=
  .exT ⟨52⟩ (.atom true (.action (.ProtoAction .Honest [mv 7]) ⟨52⟩))

example : checkReduction registry [] ctx4 (.instantiate (seed f4) [(⟨50⟩, mv 7)]
    [(⟨50⟩, ⟨3⟩), (⟨51⟩, ⟨5⟩)]) = some [.formula honest :: ctx4] := by decide

/-! ## A universal left over from an earlier instantiation -/

/-- `∀#60. ¬Commit('I','R',<?1,<?2,?3>>)@#60 ∨ #7 = #60`: its free `?1 ?2 ?3` stay fixed. -/
private def commitObs : GActionPattern S :=
  .ProtoAction .Commit [cst "I", cst "R", pr (mv 1) (pr (mv 2) (mv 3))]

private def inner : NNFFormula S :=
  .allT ⟨60⟩ (.or (.atom false (.action commitObs ⟨60⟩)) (.atom true (.tEq ⟨7⟩ ⟨60⟩)))

/-- A second `Commit` whose data equals the first only through the definition `?9 = ?2`. -/
private def ctx5 : Ctx S :=
  [.formula inner,
   .observed (.ProtoAction .Commit [cst "I", cst "R", pr (mv 1) (pr (mv 9) (mv 3))]) ⟨8⟩,
   .eqTerm (mv 9) (mv 2)]

example : checkReduction registry [] ctx5 (.instantiate inner [] [(⟨60⟩, ⟨8⟩)]) =
    some [.formula (.atom true (.tEq ⟨7⟩ ⟨8⟩)) :: ctx5] := by decide

/-- With the goal's `#7 ≠ #8` in the context the residual is refuted as well. -/
example : checkReduction registry [] (.neIdx ⟨7⟩ ⟨8⟩ :: ctx5)
    (.instantiate inner [] [(⟨60⟩, ⟨8⟩)]) =
    some [] := by decide

/-! ## A single guard: MinimalPSK's `Running … ⇒ Ex #j. Fresh(n)@#j` -/

private def f10 : TraceFormula S := tamarinFormula
  All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j

private def runObs : GActionPattern S :=
  .ProtoAction .Running [cst "R", cst "I", pr (pr (mv 1) (mv 2)) (mv 3)]

private def ctx10 : Ctx S := [.formula (seed f10), .observed runObs ⟨4⟩]

example : checkReduction registry [] ctx10 (.instantiate (seed f10)
    [(⟨50⟩, mv 1), (⟨51⟩, mv 2), (⟨52⟩, mv 3)] [(⟨50⟩, ⟨4⟩)]) =
    some [.formula (.exT ⟨51⟩ (.atom true (.action (.ProtoAction .Fresh [mv 3]) ⟨51⟩)))
      :: ctx10] := by
  decide

/-! ## A reachable `KU` logged as an action, and a time existential opened whole -/

/-- Every rule of the model that concludes `KU p` logs the action `KU p`. -/
example : registry.kuLoggedB = true := by decide

private def ctxK : Ctx S := [.factInState (.KU (mv 3)) ⟨2⟩, .observed secretObs ⟨1⟩]

example : checkReduction registry [] ctxK (.kuLog (mv 3) ⟨2⟩) =
    some [[.observed (.KU (mv 3)) ⟨3⟩, .ltIdx ⟨3⟩ ⟨2⟩] ++ ctxK] := by decide

/-- `∃#5. Reveal(?1)@#5 ∧ ∀#6. ¬K(?1)@#6`: a body that is not a conjunction of atoms. -/
private def exBody : NNFFormula S :=
  .and (.atom true (.action (.ProtoAction .Reveal [mv 1]) ⟨5⟩))
    (.allT ⟨6⟩ (.atom false (.action (.K (mv 1)) ⟨6⟩)))

private def ctxE : Ctx S := [.formula (.exT ⟨5⟩ exBody), .observed secretObs ⟨1⟩]

/-- The witness slot is above every time variable of the context, bound ones included. -/
example : checkReduction registry [] ctxE (.openExistsFormula (.exT ⟨5⟩ exBody)) =
    some [.formula (.and (.atom true (.action (.ProtoAction .Reveal [mv 1]) ⟨7⟩))
      (.allT ⟨6⟩ (.atom false (.action (.K (mv 1)) ⟨6⟩)))) :: ctxE] := by decide

/-! ## A logged `KU` is reachable after its step; a received message was sent -/

example : registry.kuConcludedB = true := by decide
example : registry.inOnlyFromSendB = true := by decide

private def ctxL : Ctx S := [.observed (.KU (mv 3)) ⟨2⟩]

/-- The reachable `KU(?3)` sits at `#3`, right after `#2`: no step lies between them (the bound
`#4` is above every slot of the context). -/
example : checkReduction registry [] ctxL (.kuFact (mv 3) ⟨2⟩) =
    some [[.factInState (.KU (mv 3)) ⟨3⟩, .ltIdx ⟨2⟩ ⟨3⟩, Constraint.adjacent ⟨2⟩ ⟨3⟩ ⟨4⟩]
      ++ ctxL] := by decide

/-! ## What the adjacency `kuFact` records gives the ordering

A step `#9` before the reachable `KU` at `#3` is at or before the logged `KU` at `#2`, so a
step `#14` before `#9`, and `#9` itself before a step `#7` after `#2`, are strictly before `#2`
and `#7`; a step `#7` after `#2` is at or after `#3`, so `#3` is before a step `#11` after `#7`.
Without the adjacency none of these orderings holds (`ctxA.tail`), and it gives no strict one
where only `≤` follows. -/

private def ctxA : Ctx S :=
  [Constraint.adjacent ⟨2⟩ ⟨3⟩ ⟨4⟩, .ltIdx ⟨2⟩ ⟨3⟩, .ltIdx ⟨9⟩ ⟨3⟩, .ltIdx ⟨14⟩ ⟨9⟩,
   .ltIdx ⟨2⟩ ⟨7⟩, .ltIdx ⟨7⟩ ⟨11⟩]

example : before ctxA ⟨14⟩ ⟨2⟩ = true := by decide
example : before ctxA.tail ⟨14⟩ ⟨2⟩ = false := by decide
example : before ctxA ⟨9⟩ ⟨7⟩ = true := by decide
example : before ctxA.tail ⟨9⟩ ⟨7⟩ = false := by decide
example : before ctxA ⟨3⟩ ⟨11⟩ = true := by decide
example : before ctxA.tail ⟨3⟩ ⟨11⟩ = false := by decide
example : before ctxA ⟨9⟩ ⟨2⟩ = false := by decide
example : before ctxA ⟨7⟩ ⟨3⟩ = false := by decide

/-- A reveal ordered before the reachable `KU` meets a time guard on the logged one. -/
private def ctxT : Ctx S :=
  [.observed (.ProtoAction .Reveal [mv 1]) ⟨14⟩,
   .formula (.allT ⟨5⟩ (.or (.atom false (.action (.ProtoAction .Reveal [mv 1]) ⟨5⟩))
     (.atom false (.tLt ⟨5⟩ ⟨2⟩))))] ++ ctxA

example : timeGuardClash registry ctxT = true := by decide
example : timeGuardClash registry (ctxT.erase (Constraint.adjacent ⟨2⟩ ⟨3⟩ ⟨4⟩)) = false := by
  decide

private def ctxI : Ctx S := [.factInState (.In (mv 3)) ⟨2⟩]

example : checkReduction registry [] ctxI (.inLog (mv 3) ⟨2⟩) =
    some [[.observed (.K (mv 3)) ⟨3⟩, .factInState (.KU (mv 3)) ⟨3⟩, .ltIdx ⟨3⟩ ⟨2⟩] ++ ctxI] := by
  decide

/-! ## Equations: refuted by the swapped complement, and by a clash of constants -/

/-- `∀#60. ¬Commit(…)@#60 ∨ ?1 = ?2`. -/
private def eqClause (p q : S.GTermPattern) : NNFFormula S :=
  .allT ⟨60⟩ (.or (.atom false (.action commitObs ⟨60⟩)) (.atom true (.mEq p q)))

private def ctxQ : Ctx S :=
  [.observed commitObs ⟨8⟩, .formula (.atom false (.mEq (mv 2) (mv 1)))]

example : checkReduction registry [] (.formula (eqClause (mv 1) (mv 2)) :: ctxQ)
    (.instantiate (eqClause (mv 1) (mv 2)) [] [(⟨60⟩, ⟨8⟩)]) = some [] := by decide

example : checkReduction registry [] (.formula (eqClause (cst "R") (cst "I")) :: ctxQ)
    (.instantiate (eqClause (cst "R") (cst "I")) [] [(⟨60⟩, ⟨8⟩)]) = some [] := by decide

/-! ## A fresh-sorted message existential -/

private def exF : NNFFormula S := .exM .fresh ⟨0⟩ (.atom true (.action (.Fresh (mv 0)) ⟨1⟩))

/-- The witness is a new metavariable, with its sort's condition. -/
example : checkReduction registry [] [.formula exF] (.openExistsMsg exF) =
    some [[.formula (.atom true (.action (.Fresh (mv 1)) ⟨1⟩)),
      .termCondition (.isFresh (mv 1))] ++ [.formula exF]] := by decide

/-! ## Equalities in the antecedent: Tamarin's equality guards

An equality among the conjuncts of a lemma's antecedent is a guard (Tamarin's
`formulaToGuarded`); seeded, its negation is a disjunct of the lemma, which `instantiate` drops
when the context refutes it: an equality one side of which the actions fix binds the variables
of its other side, one both sides of which are fixed is a filter the context must prove (here
through a definition), and a timepoint equality binds a slot. -/

/-- `t = ⟨⟨I, R⟩, n⟩` binds `I`, `R` and `n`, which occur in no action. -/
private def fD : TraceFormula S := tamarinFormula
  All t I R n #i. Running("R", "I", t) @ #i & t = ⟨⟨I, R⟩, n⟩ ==> Ex #j. Fresh(n) @ #j

private def ctxD : Ctx S := [.formula (seed fD), .observed runObs ⟨4⟩]

private def σD : Bindings S :=
  [(⟨53⟩, mv 3), (⟨52⟩, mv 2), (⟨51⟩, mv 1), (⟨50⟩, pr (pr (mv 1) (mv 2)) (mv 3))]

example : checkReduction registry [] ctxD (.instantiate (seed fD) σD [(⟨50⟩, ⟨4⟩)]) =
    some [.formula (.exT ⟨51⟩ (.atom true (.action (.ProtoAction .Fresh [mv 3]) ⟨51⟩)))
      :: ctxD] := by
  decide

/-- Bindings that do not solve the equality leave its negation in the residual. -/
example : checkReduction registry [] ctxD (.instantiate (seed fD)
    [(⟨53⟩, mv 9), (⟨52⟩, mv 2), (⟨51⟩, mv 1), (⟨50⟩, pr (pr (mv 1) (mv 2)) (mv 3))]
    [(⟨50⟩, ⟨4⟩)]) =
    some [.formula (.or (.atom false (.mEq (pr (pr (mv 1) (mv 2)) (mv 3))
        (pr (pr (mv 1) (mv 2)) (mv 9))))
      (.exT ⟨51⟩ (.atom true (.action (.ProtoAction .Fresh [mv 9]) ⟨51⟩)))) :: ctxD] := by
  decide

/-- `s = t` is a filter: both sides are fixed by the actions. -/
private def fF : TraceFormula S := tamarinFormula
  All A B s t #i #j. Secret(A, B, s) @ #i & KU(t) @ #j & s = t ==> Ex X #r. Reveal(X) @ #r

/-- The logged `KU(?4)` is the secret `?3` only through the definition `?4 = ?3`. -/
private def ctxF : Ctx S :=
  [.formula (seed fF), .observed secretObs ⟨1⟩, .observed (.KU (mv 4)) ⟨2⟩,
   .eqTerm (mv 4) (mv 3)]

private def σF : Bindings S := [(⟨53⟩, mv 4), (⟨52⟩, mv 3), (⟨51⟩, mv 2), (⟨50⟩, mv 1)]

example : checkReduction registry [] ctxF (.instantiate (seed fF) σF [(⟨51⟩, ⟨2⟩), (⟨50⟩, ⟨1⟩)]) =
    some [.formula (.exM .msg ⟨54⟩ (.exT ⟨52⟩
      (.atom true (.action (.ProtoAction .Reveal [mv 54]) ⟨52⟩)))) :: ctxF] := by
  decide

/-- `#j = #i` binds `#j` to the slot of `Secret`. -/
private def fTE : TraceFormula S := tamarinFormula
  All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j

private def ctxTE : Ctx S := [.formula (seed fTE), .observed secretObs ⟨1⟩]

example : checkReduction registry [] ctxTE (.instantiate (seed fTE)
    [(⟨52⟩, mv 3), (⟨51⟩, mv 2), (⟨50⟩, mv 1)] [(⟨51⟩, ⟨1⟩), (⟨50⟩, ⟨1⟩)]) =
    some [.formula (.atom true (.action (.ProtoAction .Honest [mv 1]) ⟨1⟩)) :: ctxTE] := by
  decide

/-! ## Rejected steps -/

/-- `∀?50 #50. ¬Reveal(?50)@#50 ∨ ∃?51 #51. Secret(?50, ?51, ?51)@#51`. -/
private def capF : NNFFormula S :=
  .allM .msg ⟨50⟩ (.allT ⟨50⟩ (.or (.atom false (.action (.ProtoAction .Reveal [mv 50]) ⟨50⟩))
    (.exM .msg ⟨51⟩ (.exT ⟨51⟩
      (.atom true (.action (.ProtoAction .Secret [mv 50, mv 51, mv 51]) ⟨51⟩))))))

/-- A binding the inner `∃?51` would capture is rejected; a capture-free one is accepted. -/
example : checkReduction registry []
    [.formula capF, .observed (.ProtoAction .Reveal [mv 51]) ⟨1⟩] (.instantiate capF
    [(⟨50⟩, mv 51)] [(⟨50⟩, ⟨1⟩)]) = none := by decide
example : (checkReduction registry []
    [.formula capF, .observed (.ProtoAction .Reveal [mv 9]) ⟨1⟩] (.instantiate capF
    [(⟨50⟩, mv 9)] [(⟨50⟩, ⟨1⟩)])).isSome = true := by decide

/-- A formula the context does not hold is not instantiated. -/
example : checkReduction registry [] [.observed (.ProtoAction .Reveal [mv 9]) ⟨1⟩]
    (.instantiate capF [(⟨50⟩, mv 9)] [(⟨50⟩, ⟨1⟩)]) = none := by decide

/-- `kuLog` needs a reachable `KU`, `kuFact` a logged one, `inLog` a reachable `In`. -/
example : checkReduction registry [] [.observed (.KU (mv 3)) ⟨2⟩] (.kuLog (mv 3) ⟨2⟩) = none := by
  decide
example : checkReduction registry [] [.factInState (.KU (mv 3)) ⟨2⟩] (.kuFact (mv 3) ⟨2⟩) =
    none := by decide
example : checkReduction registry [] [.factInState (.KU (mv 3)) ⟨2⟩] (.inLog (mv 3) ⟨2⟩) =
    none := by decide

/-! ## The instance the search takes

The search instantiates every guarded universal of the context, the universal left over from an
earlier instance included, as Tamarin's `S_∀` does, whether or not a lemma is seeded (here `f10`
is, and its guard matches nothing).  It matches `inner` against the second `Commit`, whose data
equals the first only through the definition `?9 = ?2`; the first `Commit` would only give
`#7 = #7`.  A path that has already taken `reuseChainBound` instances fed by earlier instances
takes a further one at such a slot only where it has no other move (`deferredMoves`, which asks
with `chainBound := false`), as a step that costs fuel. -/

open Tamalean.Core.Refutation.Search in
section

private def ctxS : Ctx S :=
  [.formula (seed f10), .formula inner, .neIdx ⟨7⟩ ⟨8⟩,
   .observed (.ProtoAction .Commit [cst "I", cst "R", pr (mv 1) (pr (mv 9) (mv 3))]) ⟨8⟩,
   .eqTerm (mv 9) (mv 2), .observed commitObs ⟨7⟩]

/-- The move is the instance of `φ` at `σ`/`ρ`. -/
private def isInstance (φ : NNFFormula S) (σ : Bindings S) (ρ : List (TimeMetaId × TimeMetaId)) :
    Option (Refutation.Reduction S) → Bool
  | some (.instantiate φ' σ' ρ') => decide (φ' = φ ∧ σ' = σ ∧ ρ' = ρ)
  | _ => false

example : isInstance inner [] [(⟨60⟩, ⟨8⟩)] (saturationMove? registry ctxS {}) = true := by
  decide

/-- Without the seeded lemma the search takes the same instance: there is one search, and every
guarded universal of the context is a candidate. -/
example : isInstance inner [] [(⟨60⟩, ⟨8⟩)] (saturationMove? registry ctxS.tail {}) = true := by
  decide

example : (saturationMove? registry ctxS { chainCount := 1, derivedSlots := [⟨8⟩] }).isSome =
    true := by decide
example : (saturationMove? registry ctxS { chainCount := 2, derivedSlots := [⟨8⟩] }).isNone =
    true := by decide
example : isInstance inner [] [(⟨60⟩, ⟨8⟩)] (saturationMove? registry ctxS
    { chainCount := 2, derivedSlots := [⟨8⟩] } (chainBound := false)) = true := by decide
example : Memo.freeStep registry ctxS { chainCount := 2, derivedSlots := [⟨8⟩] }
    (.instantiate inner [] [(⟨60⟩, ⟨8⟩)]) = false := by decide

/-- Origins on `KU` are ranked as Tamarin ranks its `KU` goals (`kuDiscipline`): none on a
message variable that nothing constrains (`?5`); one on a fresh value (`?3`, fresh by the term
condition) among the action goals, before the premises; the others after the premises. -/
example :
    let (others, fresh, rest) := kuDiscipline registry [.termCondition (.isFresh (mv 3))]
      [.kuFact (.func .h [mv 3]) ⟨1⟩, .kuFact (mv 5) ⟨2⟩, .kuFact (mv 3) ⟨3⟩,
        .actionOrigin commitObs]
    others.length = 1 ∧ fresh.map kuOriginOf = [some (mv 3)] ∧
      rest.map kuOriginOf = [some (.func .h [mv 3])] := by
  decide

/-! A lemma's equalities are matched after its actions, in order, as Tamarin's `impliedFormulas`
does: an equality binds the variables of its unfixed side by matching it against the other
side's value, and one whose sides are fixed must hold.  Guardedness is Tamarin's: every variable
occurs in an action or is fixed by an equality whose other side the earlier guards fix, reading
the equalities once, in order. -/

example : isInstance (seed fD) σD [(⟨50⟩, ⟨4⟩)] (saturationMove? registry ctxD {}) = true := by
  decide

example : isInstance (seed fF) σF [(⟨51⟩, ⟨2⟩), (⟨50⟩, ⟨1⟩)] (saturationMove? registry ctxF {}) =
    true := by decide

/-- Without the definition the filter does not hold, and no instance is taken. -/
example : (saturationMove? registry (ctxF.take 3) {}).isNone = true := by decide

example : isInstance (seed fTE) [(⟨52⟩, mv 3), (⟨51⟩, mv 2), (⟨50⟩, mv 1)]
    [(⟨51⟩, ⟨1⟩), (⟨50⟩, ⟨1⟩)] (saturationMove? registry ctxTE {}) = true := by decide

/-- A negated equality of the consequent is no guard, as in Tamarin: the instance adds it. -/
private def fN : TraceFormula S := tamarinFormula
  All A B s #i. Secret(A, B, s) @ #i ==> not (A = s)

private def ctxN : Ctx S := [.formula (seed fN), .observed secretObs ⟨1⟩]

example : isInstance (seed fN) [(⟨52⟩, mv 3), (⟨51⟩, mv 2), (⟨50⟩, mv 1)] [(⟨50⟩, ⟨1⟩)]
    (saturationMove? registry ctxN {}) = true := by decide

example : checkReduction registry [] ctxN (.instantiate (seed fN)
    [(⟨52⟩, mv 3), (⟨51⟩, mv 2), (⟨50⟩, mv 1)] [(⟨50⟩, ⟨1⟩)]) =
    some [.formula (.atom false (.mEq (mv 1) (mv 3))) :: ctxN] := by decide

/-- A negated existential, as a negated goal or a lemma's consequence has one:
`∀x z #j. ¬Reveal(x) @ #j ∨ ¬(z = h(x))`.  As Tamarin guards it by every action and equality of
the existential's body, the equality binds `z`, although it is not the first conjunct. -/
private def fXBody : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exT ⟨0⟩
    (.and (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩) (.mEq (mv 1) (.func .h [mv 0])))))

private def fX : NNFFormula S := (fXBody.toNNF false).mapVars (shiftM 50) (shiftT 50)

private def ctxX : Ctx S := [.formula fX, .observed (.ProtoAction .Reveal [mv 1]) ⟨2⟩]

example : (guardedOf fX).map (·.eqs) = some [.mEq (mv 51) (.func .h [mv 50])] := by decide
example : isInstance fX [(⟨51⟩, .func .h [mv 1]), (⟨50⟩, mv 1)] [(⟨50⟩, ⟨2⟩)]
    (saturationMove? registry ctxX {}) = true := by decide
example : checkReduction registry [] ctxX (.instantiate fX [(⟨51⟩, .func .h [mv 1]), (⟨50⟩, mv 1)]
    [(⟨50⟩, ⟨2⟩)]) = some [] := by decide

/-- `All x y #i. Reveal(x) @ #i ==> Ex #j. Reveal(y) @ #j`: `y` is guarded by no action and no
equality.  (The DSL rejects it, as Tamarin does, so it is written out.) -/
private def fU1 : TraceFormula S :=
  .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩)
    (.exT ⟨1⟩ (.action (.ProtoAction .Reveal [mv 1]) ⟨1⟩)))))

/-- `All x y z #i. Reveal(x) @ #i & y = h(z) & z = h(x) ==> Ex #j. Reveal(y) @ #j`:
`y = h(z)` is read before `z = h(x)` fixes `z`, so it guards nothing. -/
private def fU2 : TraceFormula S :=
  .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allM .msg ⟨2⟩ (.allT ⟨0⟩ (.imp
    (.and (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩)
      (.and (.mEq (mv 1) (.func .h [mv 2])) (.mEq (mv 2) (.func .h [mv 0]))))
    (.exT ⟨1⟩ (.action (.ProtoAction .Reveal [mv 1]) ⟨1⟩))))))

/-- In the other order each equality guards the next. -/
private def fU3 : TraceFormula S := tamarinFormula
  All x y z #i. Reveal(x) @ #i & z = h(x) & y = h(z) ==> Ex #j. Reveal(y) @ #j

example : ((guardedOf (seed fD)).isSome, (guardedOf (seed fU1)).isSome,
    (guardedOf (seed fU2)).isSome, (guardedOf (seed fU3)).isSome) = (true, false, false, true) := by
  decide

end

/-! ## A lemma the context already holds

`ReusableLemma.seededIn` recognizes a lemma in a context at whatever offsets it was seeded, so
the tactics that seed lemmas do not seed one twice. -/

/-- `∀#0. ¬Reveal('A') @ #0 ∨ ⊤`, trivially true. -/
private def trivialLemma : ReusableLemma registry where
  formula := .allT ⟨0⟩ (.or (.atom false (.action (.ProtoAction .Reveal [cst "A"]) ⟨0⟩)) .tt)
  closed := by decide

private theorem trivialLemma_holds : trivialLemma.Holds := by
  intro _ _ _ _ _
  simp [trivialLemma, NNFFormula.evalT]

example : trivialLemma.seededIn [.formula (trivialLemma.seeded 5 7), .observed secretObs ⟨1⟩] =
    true := by decide
example : trivialLemma.seededIn [.formula (trivialLemma.seeded 0 0)] = true := by decide
example : trivialLemma.seededIn [.observed secretObs ⟨1⟩] = false := by decide
/-- The same shape about another agent is another lemma. -/
example : trivialLemma.seededIn
    [.formula (.allT ⟨5⟩ (.or (.atom false (.action (.ProtoAction .Reveal [cst "B"]) ⟨5⟩)) .tt))]
    = false := by decide

end Tamalean.Test.Reuse.Checker
