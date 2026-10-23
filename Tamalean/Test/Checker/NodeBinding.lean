import Tamalean.Test.Sources.DerivedFamilies
import Tamalean.Core
import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Examples.Minimal.Pattern
import Tamalean.Examples.DH.Model

/-!
# Unifying a new node with its goal

A reduction that adds a node for a goal unifies a pattern of the node's rule with the goal
(`unifyTerm`, `unifyFact`, `unifyAction`, `Tamalean/Engine/Proof/Checker/NodeBinding.lean`), as
Tamarin does when it inserts a node (`solvePremise`, `solveAction`, `solveChain`).  A parameter
of the rule is bound to the pattern of the goal it faces, two applications of one symbol are
decomposed where the carrier normalizes argument-wise, and every other pair is kept as an
equation.  The reductions that use it are tested where they are (`RefutationChecker.lean`,
`Chains.lean`); here the unification itself is, on MinimalPSK's signature under three theories
and on the Diffie-Hellman model.  What is checked, by the kernel but for the search's moves,
which are evaluated:

* **where an equation of two applications is the equations of their arguments**
  (`GTheory.splitsAt`): everywhere under the free theory, at the constructors under MinimalPSK's
  theory, at no symbol of the Diffie-Hellman group;
* **binding**: a parameter is bound to a metavariable, a name or an application, under every
  theory, one that is argument-wise nowhere too;
* **a parameter with a sort**: bound to a metavariable and to a name, and kept as an equation
  when it faces an application; the parameters with a sort are those the rule's side conditions
  mention (`sortedParams`);
* **decomposition**: under the free theory, and none under a theory that is argument-wise
  nowhere; at a constructor and not at a destructor under MinimalPSK's theory; at a pair and not
  at an exponentiation modulo Diffie-Hellman;
* **a parameter that occurs twice**: bound once when it faces one pattern twice; no case when it
  faces two patterns the theory tells apart; an equation when it faces two it does not;
* **different numbers of arguments**: no case where the carrier normalizes argument-wise, an
  equation kept where it does not; for facts and actions, no case under every theory;
* **the equations a unification leaves** (`Unified.equations`): a bound parameter replaced by
  its pattern, an unbound one renamed above the offset, an equation of a pattern with itself
  dropped, in the order of the rule's pattern;
* **a reduction's node**: the producer of a public key in the Diffie-Hellman model binds the
  agent and keeps the equation of the key, whose secret is renamed;
* **the search's rule for restating a fact along an equation** (`Search.rewriteFactMoves`): a
  fact that the path chased, or that an edge of the context supplies (`Search.Memo.explained`),
  is not restated, since its copy would be chased again;
* the axioms of the soundness theorems.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Pattern

namespace Tamalean.Test.Checker.NodeBinding

private abbrev S := protocolSig

/-- The free theory: its normalizer is the identity, and it is argument-wise at every symbol. -/
private def free : GTheory S := GTheory.free S

/-- A theory with neither carrier-wide law that is argument-wise nowhere: all the unification
may do under it is bind. -/
private def nowhere : GTheory S :=
  { GTheory.free S with
    constructorStructural := false
    constructorStructural_sound := by simp
    argwise := fun _ => false
    argwise_sound := by simp }

/-- MinimalPSK's theory: `fst(<x, y>) = x`, `snd(<x, y>) = y` and `sdec(senc(m, k), k) = m`. -/
private def psk : GTheory S := registry.theory

private def sdecP (c k : TermPattern) : TermPattern := .func .sdec [c, k]

/-- Nothing found yet. -/
private def nothing : Unified S := ([], [])

/-! ## Where an equation of two applications splits -/

example : S.funSymbols.filter free.splitsAt = S.funSymbols := by decide +kernel
example : S.funSymbols.filter nowhere.splitsAt = [] := by decide +kernel
/-- Under a theory with destructor equations: at the constructors. -/
example : S.funSymbols.filter psk.splitsAt = [.h, .senc, .pair] := by decide +kernel

section DiffieHellman
open Tamalean.Examples.DH

/-- Modulo Diffie-Hellman, with the model's other equations: at `sign`, `pk`, `format` and
`pair` only, and at no symbol of the group, `exp` among them. -/
example : (DH.protocolSig.funSymbols.filter DH.registry.theory.splitsAt).map
    DH.protocolSig.funName = ["sign", "pk", "format", "pair"] := by decide +kernel

end DiffieHellman

/-! ## Binding

A parameter of the rule that faces a pattern of the goal is bound to it, whatever the pattern and
whatever the theory: no equation is kept. -/

example : ∀ T ∈ [free, nowhere, psk], ∀ q ∈ [mv 5, constP "k", sencP (mv 5) (constP "k")],
    unifyTerm T [] (mv 0) q nothing = some ([(⟨0⟩, q)], []) := by decide +kernel

/-- What was found before is kept. -/
example : unifyTerm nowhere [] (mv 1) (mv 6) ([(⟨0⟩, mv 5)], [(constP "a", mv 7)]) =
    some ([(⟨1⟩, mv 6), (⟨0⟩, mv 5)], [(constP "a", mv 7)]) := by decide +kernel

/-- Only a parameter of the rule is bound: a metavariable of the goal that faces a name or an
application of the rule stays in an equation, which the context's definitions read. -/
example : ∀ T ∈ [free, nowhere, psk], ∀ p ∈ [constP "k", hashP (mv 0)],
    unifyTerm T [] p (mv 5) nothing = some ([], [(p, mv 5)]) := by decide +kernel

/-- Two names: nothing to record for one name; for two, their equation, which a closer of the
theory decides. -/
example : unifyTerm free [] (constP "a") (constP "a") nothing = some nothing := by decide +kernel
example : unifyTerm free [] (constP "a") (constP "b") nothing =
    some ([], [(constP "a", constP "b")]) := by decide +kernel

/-! ## A parameter with a sort

`~x` and `$A`: a parameter that a side condition of the rule mentions.  It is bound as any
other, except to an application of a function symbol: there its equation is kept, for the
closers that compare a name with a term. -/

example : isApplication (hashP (mv 5)) = true ∧ isApplication (mv 5) = false ∧
    isApplication (constP "A") = false := by decide +kernel

/-- Facing a metavariable, or a name: bound. -/
example : ∀ T ∈ [free, nowhere, psk], ∀ q ∈ [mv 5, constP "A", .fresh 3],
    unifyTerm T [⟨0⟩] (mv 0) q nothing = some ([(⟨0⟩, q)], []) := by decide +kernel

/-- Facing an application: not bound, and the equation is kept. -/
example : ∀ T ∈ [free, nowhere, psk],
    unifyTerm T [⟨0⟩] (mv 0) (hashP (mv 5)) nothing = some ([], [(mv 0, hashP (mv 5))]) := by
  decide +kernel

/-- A parameter without a sort that faces the same application is bound to it. -/
example : unifyTerm free [⟨1⟩] (mv 0) (hashP (mv 5)) nothing =
    some ([(⟨0⟩, hashP (mv 5))], []) := by decide +kernel

/-- **The parameters with a sort**: those the rule's side conditions mention.  `registerPsk`,
`[Fr(~psk)] --[Register($A, $B, ~psk)]-> [!Psk($A, $B, ~psk)]`, has three; `i1Send` has its
nonce; `revealPsk`, whose variables have no sort, has none. -/
example : toString registerPsk.rule =
    "registerPsk: [Fr(?0)] --[Register(?1, ?2, ?0)]-> [Psk(?1, ?2, ?0)]" := by decide +kernel
example : sortedParams registerPsk = [⟨0⟩, ⟨1⟩, ⟨2⟩] ∧ sortedParams i1Send = [⟨4⟩] ∧
    sortedParams revealPsk = [] := by decide +kernel

/-! ## Decomposition

Two applications of one symbol are unified argument by argument only where the carrier
normalizes argument-wise at it (`GTheory.splitsAt`).  Elsewhere their equation is kept whole, and
binds nothing. -/

/-- Under the free theory: the arguments are unified, and each parameter is bound. -/
example : unifyTerm free [] (sencP (mv 0) (mv 1)) (sencP (constP "m") (mv 5)) nothing =
    some ([(⟨1⟩, mv 5), (⟨0⟩, constP "m")], []) := by decide +kernel

/-- Under a theory that is argument-wise nowhere: one equation, and no parameter bound. -/
example : unifyTerm nowhere [] (sencP (mv 0) (mv 1)) (sencP (constP "m") (mv 5)) nothing =
    some ([], [(sencP (mv 0) (mv 1), sencP (constP "m") (mv 5))]) := by decide +kernel

/-- Under a theory with destructor equations: at a constructor as under the free theory… -/
example : unifyTerm psk [] (sencP (mv 0) (mv 1)) (sencP (constP "m") (mv 5)) nothing =
    unifyTerm free [] (sencP (mv 0) (mv 1)) (sencP (constP "m") (mv 5)) nothing := by
  decide +kernel

/-- …and not at a destructor: `sdec(?0, ?1) = sdec('m', ?5)` does not give `?0 = 'm'` (with
`?0 = senc(sdec('m', ?5), ?1)` the two sides are one term).  The free theory, which has no
equation, decomposes there too. -/
example : unifyTerm psk [] (sdecP (mv 0) (mv 1)) (sdecP (constP "m") (mv 5)) nothing =
    some ([], [(sdecP (mv 0) (mv 1), sdecP (constP "m") (mv 5))]) := by decide +kernel
example : unifyTerm free [] (sdecP (mv 0) (mv 1)) (sdecP (constP "m") (mv 5)) nothing =
    some ([(⟨1⟩, mv 5), (⟨0⟩, constP "m")], []) := by decide +kernel

/-- Below a symbol that is decomposed, a pair that is not is kept, and the other arguments are
bound. -/
example : unifyTerm psk [] (pairP (mv 0) (sdecP (mv 1) (mv 2)))
    (pairP (mv 5) (sdecP (mv 6) (mv 7))) nothing =
    some ([(⟨0⟩, mv 5)], [(sdecP (mv 1) (mv 2), sdecP (mv 6) (mv 7))]) := by decide +kernel

/-- Two applications of two symbols: their equation is kept, under every theory.  Whether the
theory tells the two apart is the test of the reduction that unifies (`GTheory.clashFact`, before
it does) and of the closers. -/
example : ∀ T ∈ [free, nowhere, psk],
    unifyTerm T [] (sencP (mv 0) (mv 1)) (pairP (mv 5) (mv 6)) nothing =
      some ([], [(sencP (mv 0) (mv 1), pairP (mv 5) (mv 6))]) := by decide +kernel

section DiffieHellman
open Tamalean.Examples.DH

private abbrev G := DH.protocolSig
private def gv (n : Nat) : G.GTermPattern := .metaVar ⟨n⟩
private def expP (b e : G.GTermPattern) : G.GTermPattern := .func .exp [b, e]
private def g : G.GTermPattern := .const "g"

/-- **Modulo Diffie-Hellman, `exp(?0, ?1) = exp('g', ?5)` does not give `?0 = 'g'`**: with
`?0 = exp('g', ?6)` and `?1 = ?5 * inv(?6)` the two are one term.  The equation is kept whole,
and binds nothing. -/
example : unifyTerm DH.registry.theory [] (expP (gv 0) (gv 1)) (expP g (gv 5)) ([], []) =
    some ([], [(expP (gv 0) (gv 1), expP g (gv 5))]) := by decide +kernel

/-- A pair is decomposed there, down to the exponentiation in it. -/
example : unifyTerm DH.registry.theory [] (.func .pair [gv 0, expP (gv 1) (gv 2)])
    (.func .pair [gv 5, expP g (gv 6)]) ([], []) =
    some ([(⟨0⟩, gv 5)], [(expP (gv 1) (gv 2), expP g (gv 6))]) := by decide +kernel

end DiffieHellman

/-! ## A parameter that occurs twice

The second occurrence finds the parameter bound.  Facing the same pattern, nothing is added.
Facing another, the two patterns of the goal have one value: the case is closed when the theory
tells them apart (`GTheory.clashTerm`), and the equation is kept otherwise. -/

/-- The same pattern twice: bound once, no equation. -/
example : ∀ T ∈ [free, psk],
    unifyTerm T [] (pairP (mv 0) (mv 0)) (pairP (mv 5) (mv 5)) nothing =
      some ([(⟨0⟩, mv 5)], []) := by decide +kernel

/-- Two patterns the theory tells apart, two names or a hash and a name: no case. -/
example : ∀ T ∈ [free, psk], ∀ q ∈ [constP "a", hashP (mv 5)],
    unifyTerm T [] (pairP (mv 0) (mv 0)) (pairP q (constP "b")) nothing = none := by
  decide +kernel

/-- Two patterns it does not tell apart, two metavariables or a hash and a metavariable: bound
to the first, and the equation with the second is kept. -/
example : ∀ T ∈ [free, psk], ∀ q ∈ [mv 5, hashP (mv 5)],
    unifyTerm T [] (pairP (mv 0) (mv 0)) (pairP q (mv 6)) nothing =
      some ([(⟨0⟩, q)], [(mv 0, mv 6)]) := by decide +kernel

/-! ## Different numbers of arguments

Two applications of one symbol with different numbers of arguments are not equal where the
carrier normalizes argument-wise at the symbol: no case.  Where it does not, their equation is
kept, as any other. -/

example : unifyTerm free [] (.func .senc [mv 0]) (.func .senc [constP "m", mv 5]) nothing =
    none := by decide +kernel
example : unifyTerm free [] (.func .senc [mv 0, mv 1, mv 2]) (.func .senc [constP "m", mv 5])
    nothing = none := by decide +kernel
example : unifyTerm nowhere [] (.func .senc [mv 0]) (.func .senc [constP "m", mv 5]) nothing =
    some ([], [(.func .senc [mv 0], .func .senc [constP "m", mv 5])]) := by decide +kernel

/-! ## Facts and actions

Two facts of one kind are equal exactly when their arguments are, for every carrier, so their
arguments are unified, even under a theory that is argument-wise nowhere.  Two facts of two
kinds, or of two symbols, or with different numbers of arguments, are no case. -/

example : ∀ T ∈ [free, nowhere, psk],
    unifyFact T [] (.Out (mv 0)) (.Out (sencP (mv 5) (constP "k"))) =
      some ([(⟨0⟩, sencP (mv 5) (constP "k"))], []) := by decide +kernel
example : ∀ T ∈ [free, nowhere, psk],
    unifyFact T [] (.ProtoFact .Psk [mv 1, mv 2, mv 0]) (.ProtoFact .Psk [mv 5, mv 6, mv 7]) =
      some ([(⟨0⟩, mv 7), (⟨2⟩, mv 6), (⟨1⟩, mv 5)], []) := by decide +kernel
example : ∀ T ∈ [free, nowhere, psk],
    unifyFact T [] (.KU (mv 0)) (.KD (mv 5)) = none ∧
    unifyFact T [] (.ProtoFact .Psk [mv 1, mv 2, mv 0])
      (.ProtoFact .Setup_I [mv 5, mv 6, mv 7, mv 8]) = none ∧
    unifyFact T [] (.ProtoFact .Psk [mv 1, mv 2, mv 0]) (.ProtoFact .Psk [mv 5, mv 6]) = none := by
  decide +kernel

example : ∀ T ∈ [free, nowhere, psk],
    unifyAction T [] (.K (mv 0)) (.K (hashP (mv 5))) = some ([(⟨0⟩, hashP (mv 5))], []) ∧
    unifyAction T [] (.ProtoAction .Register [mv 1, mv 2, mv 0])
      (.ProtoAction .Register [mv 5, mv 6, mv 7]) =
      some ([(⟨0⟩, mv 7), (⟨2⟩, mv 6), (⟨1⟩, mv 5)], []) ∧
    unifyAction T [] (.K (mv 0)) (.KU (mv 5)) = none ∧
    unifyAction T [] (.ProtoAction .Register [mv 1, mv 2, mv 0])
      (.ProtoAction .Reveal [mv 5]) = none ∧
    unifyAction T [] (.ProtoAction .Register [mv 1, mv 2, mv 0])
      (.ProtoAction .Register [mv 5, mv 6]) = none := by
  decide +kernel

/-- **A rule's conclusion against a goal**, with the rule's sorts: `registerPsk`'s
`!Psk($A, $B, ~psk)` and `!Psk('A', ?7, h(?8))`.  `$A` is bound to the name, `$B` to the
metavariable, and `~psk`, which faces an application, keeps its equation. -/
example : unifyFact psk (sortedParams registerPsk) (.ProtoFact .Psk [mv 1, mv 2, mv 0])
    (.ProtoFact .Psk [constP "A", mv 7, hashP (mv 8)]) =
    some ([(⟨2⟩, mv 7), (⟨1⟩, constP "A")], [(mv 0, hashP (mv 8))]) := by decide +kernel

/-! ## The equations a unification leaves

`Unified.equations u off`: each equation kept, with the rule's parameters replaced by what they
are bound to, or renamed above `off`, in the order of the rule's pattern. -/

/-- The bound parameter `?0` is replaced by its pattern, and the unbound `?1` is renamed to
`?11`, above the offset 10. -/
example : Unified.equations (([(⟨0⟩, mv 5)], [(sencP (mv 0) (mv 1), mv 6)]) : Unified S) 10 =
    [Constraint.eqTerm (sencP (mv 5) (mv 11)) (mv 6)] := by decide +kernel

/-- An equation of a pattern with itself is dropped: `?0 = ?5`, with `?0` bound to `?5`. -/
example : Unified.equations (([(⟨0⟩, mv 5)], [(mv 0, mv 5)]) : Unified S) 10 = [] := by
  decide +kernel

/-- The equations are kept newest first, and given in the order of the rule's pattern. -/
example : Unified.equations (([], [(mv 1, hashP (mv 6)), (mv 0, hashP (mv 5))]) : Unified S) 10 =
    [Constraint.eqTerm (mv 10) (hashP (mv 5)), Constraint.eqTerm (mv 11) (hashP (mv 6))] := by
  decide +kernel

/-- What the unification of `registerPsk`'s conclusion with `!Psk('A', ?7, h(?8))` leaves, in a
context whose metavariables are below 10: the node `registerPsk[?10, 'A', ?7]`, and the equation
of the renamed key with the hash. -/
example : (unifyFact psk (sortedParams registerPsk) (.ProtoFact .Psk [mv 1, mv 2, mv 0])
    (.ProtoFact .Psk [constP "A", mv 7, hashP (mv 8)])).map (fun u =>
      (Node.ofSubst registerPsk (u.1.toSubstOffset 10), u.equations 10)) =
    some (⟨registerPsk, [mv 10, constP "A", mv 7]⟩,
      [Constraint.eqTerm (mv 10) (hashP (mv 8))]) := by decide +kernel

/-- **An equation the binding makes trivial is dropped.**  Under MinimalPSK's theory,
`<?0, sdec(?0, 'k')>` against `<?5, sdec(?5, 'k')>`: the pair is decomposed, `?0` is bound to
`?5`, and the two decryptions, which are not decomposed, are kept as an equation.  With `?0`
replaced it is an equation of `sdec(?5, 'k')` with itself, and no equation is left. -/
example : unifyTerm psk [] (pairP (mv 0) (sdecP (mv 0) (constP "k")))
    (pairP (mv 5) (sdecP (mv 5) (constP "k"))) nothing =
    some ([(⟨0⟩, mv 5)], [(sdecP (mv 0) (constP "k"), sdecP (mv 5) (constP "k"))]) := by
  decide +kernel
example : (unifyTerm psk [] (pairP (mv 0) (sdecP (mv 0) (constP "k")))
    (pairP (mv 5) (sdecP (mv 5) (constP "k"))) nothing).map (·.equations 10) = some [] := by
  decide +kernel

/-! ## A reduction's node, modulo Diffie-Hellman

`Register_key`, `[Fr(~skA)] --> [!Sk($A, ~skA), !Pubk($A, pk(~skA)), Out(pk(~skA))]`, as the
producer of `!Pubk(?0, ?1)`.  The agent `$A` faces `?0` and is bound to it: the node is
`Register_key[?2, ?0]`, and its side condition is about `?0`.  The key `pk(~skA)` faces the
context's `?1`, which is no parameter of the rule: the secret is renamed to `?2` and the equation
`pk(?2) = ?1` is kept, as the definition of `?1`.  The carrier is not structural at its
constructors, and the binding does not ask it to be. -/

section DiffieHellman
open Tamalean.Examples.DH

example : toString DH.Register_key.rule =
    "Register_key: [Fr(?0)] --[]-> [Sk(?1, ?0), Pubk(?1, pk(?0)), Out(pk(?0))]" := by
  decide +kernel

example : checkReduction DH.registry [] [.factInState (.ProtoFact .Pubk [gv 0, gv 1]) ⟨0⟩]
    (.producer (.ProtoFact .Pubk [gv 0, gv 1])) =
    some [[Constraint.ltIdx ⟨1⟩ ⟨0⟩, .node ⟨1⟩ ⟨DH.Register_key, [gv 2, gv 0]⟩,
      .termCondition (.isFresh (gv 2)), .termCondition (.isConst (gv 0)),
      Constraint.eqTerm (.func .pk [gv 2]) (gv 1),
      .node ⟨2⟩ ⟨AttackerRules.fr G, [gv 2]⟩, .termCondition (.isFresh (gv 2)),
      Constraint.observed (.Fresh (gv 2)) ⟨2⟩, .edge ⟨2⟩ 0 ⟨1⟩ 0,
      .factInState (.ProtoFact .Pubk [gv 0, gv 1]) ⟨0⟩]] := by decide +kernel

end DiffieHellman

/-! ## A fact the path has explained is not restated

The checker keeps equations and does not substitute them, so the search restates a fact along
an equation of the context (`rewriteFact`): the copy, a fact in the state at the same step, is
the query the chase works on.  The copy of a fact the path has explained, by a chase or by an
edge that ends at the premise it is, would be the premise the fact already is, and it would be
chased again.  The search does not restate such a fact (`Search.Memo.explained`,
`Search.rewriteFactMoves`).  (Tamarin substitutes the equation, and the premise keeps the edge
that solved it.)  With the unification this matters more: a node's facts mention the goal's
metavariables, and an equation the unification keeps is often the definition of one. -/

section Restating

private abbrev D : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData
private abbrev refs : List (SourceRefinement registry) := DefaultSources.sources

/-- `!Psk(?1, ?2, k)`. -/
private def pskFact (k : TermPattern) : GFactPattern S := .ProtoFact .Psk [mv 1, mv 2, k]

/-- `initA` at `#1` with the key `?9`, which `registerPsk` at `#0` supplies through an edge, and
the equation `?9 = ?3`. -/
private def supplied : Ctx S :=
  [.node ⟨1⟩ ⟨initA, [mv 0, mv 1, mv 2, mv 9]⟩, .node ⟨0⟩ ⟨registerPsk, [mv 9, mv 1, mv 2]⟩,
   .edge ⟨0⟩ 0 ⟨1⟩ 1, Constraint.eqTerm (mv 9) (mv 3)]

/-- The same steps without the edge: nothing supplies `initA`'s premise. -/
private def unsupplied : Ctx S := supplied.filter fun c => !(c matches .edge ..)

/-- A loose fact in the state at `#4`, and the equation. -/
private def loose : Ctx S :=
  [.factInState (pskFact (mv 9)) ⟨4⟩, Constraint.eqTerm (mv 9) (mv 3)]

/-- The facts the moves restate, in order. -/
private def restated (moves : List (Reduction S)) : List (GFactPattern S) :=
  moves.filterMap fun r => match r with
    | .rewriteFact F _ _ => some F
    | _ => none

/-- The facts the moves chase by `producer`, in order. -/
private def chased (moves : List (Reduction S)) : List (GFactPattern S) :=
  moves.filterMap fun r => match r with
    | .producer F => some F
    | _ => none

/-- **What the path has explained**: the facts it chased, and the premises an edge ends at.
`initA`'s premise `!Psk(?1, ?2, ?9)` is one in `supplied`; its `Fr(?0)`, and `registerPsk`'s
`Fr(?9)`, which no edge ends at, are not. -/
example : ({} : Search.Memo S).explained supplied = [pskFact (mv 9)] ∧
    ({} : Search.Memo S).explained unsupplied = [] ∧
    ({ chased := [.Fr (mv 0)] } : Search.Memo S).explained supplied =
      [.Fr (mv 0), pskFact (mv 9)] := by decide +kernel

-- Every fact that mentions `?9` can be restated toward `?3`: the premise and `Fr(?9)`…
#guard restated (Search.rewriteFactMoves supplied) == [pskFact (mv 9), .Fr (mv 9)]
-- …and the search restates `Fr(?9)` only: the premise is supplied.
#guard restated (Search.chaseMoves registry refs D supplied {}) == [.Fr (mv 9)]
-- Without the edge it restates both…
#guard restated (Search.chaseMoves registry refs D unsupplied {}) == [pskFact (mv 9), .Fr (mv 9)]
-- …and none that the path chased.
#guard restated (Search.chaseMoves registry refs D unsupplied
  { chased := [pskFact (mv 9), .Fr (mv 9)] }) == []
#guard restated (Search.chaseMoves registry refs D loose {}) == [pskFact (mv 9)]
#guard restated (Search.chaseMoves registry refs D loose { chased := [pskFact (mv 9)] }) == []

/-- **What the copy would be**: the checker accepts the restating of the supplied premise, and
the copy `!Psk(?1, ?2, ?3)` is a fact in the state at `#1` that no edge ends at. -/
example : checkReduction registry refs supplied (.rewriteFact (pskFact (mv 9)) (mv 9) (mv 3)) =
    some [Constraint.factInState (pskFact (mv 3)) ⟨1⟩ :: supplied] := by decide +kernel

-- The search tracks no open premise for the supplied one, and would track the copy and chase it
-- first, before the two `Fr`.
#guard Search.openPremises registry supplied == [(.Fr (mv 0), ⟨1⟩), (.Fr (mv 9), ⟨0⟩)]
#guard chased (Search.producerMoves registry refs D
  (Constraint.factInState (pskFact (mv 3)) ⟨1⟩ :: supplied) {}) ==
    [pskFact (mv 3), .Fr (mv 0), .Fr (mv 9)]

end Restating

/-! ## Axioms -/

-- Lean's axioms only (today `propext` and `Quot.sound`, for the four theorems about terms, facts,
-- actions and the binding lemma).
run_meta do
  for thm in [``unifyTerm_sound, ``unifyTermList_sound, ``unifyFact_sound, ``unifyAction_sound,
      ``Unified.subst_term, ``Unified.equations_holds, ``GTheory.splitsAt_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

end Tamalean.Test.Checker.NodeBinding
