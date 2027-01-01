module

import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Syntax.Formula
public import Tamalean.Engine.Theory.Theory

/-!
# Evaluating a formula on a concrete trace

`evalG T L φ tv iv` evaluates a formula in negation normal form on the labels `L` of a concrete
trace, one list of normalized actions per step, as `NNFFormula.evalT` reads it.  It returns
`some b` when it decides the formula, and `none` outside the fragment it decides.  The kernel runs
it to check a witness trace (`Witness.check`), so it is trusted only through its soundness
theorem, `evalG_sound` in `TraceEvalSound.lean`: `some b` means the formula's value is `b`.

Connectives and atoms are evaluated directly.  A quantifier ranges over infinitely many values, so
`evalG` decides it only from a guard, in the guarded fragment of Tamarin's trace formulas.
`∃ v. φ` is decided over the *candidates* for `v`: the values its guards admit, atoms one of which
holds whenever `φ` holds (`posGuards`, `posTimeGuards`).  `∀ v. φ` is the dual, with the guards
one of which holds whenever `φ` fails (`negGuards`, `negTimeGuards`).

* **A message variable** `x` is guarded by an action `A @ i` in which it occurs, which admits the
  subterms, at the position of `x`, of the actions of the labels, and by an equality `p = s` whose
  side `p` contains `x`, which admits the subterm, at that position, of the normal form of `s`.
  This is complete only when normalization does not disturb the position of `x`: every symbol on
  the path from the root to `x` must be one at which the theory normalizes argument-wise
  (`GTheory.argwise`).  A variable that occurs in its guards only below a theory symbol (under
  `⊕` or `^`, say) has no candidates, and the quantifier is not decided.
* **A time point** `i` is guarded by an action `A @ i`, which admits the positions whose label has
  an action with `A`'s head (its kind, its symbol and its number of arguments: `sameHead`), and by
  an equality `#i = #j`, which admits the position of `j`.

The other side of an equality guard must be fixed (Tamarin's `remainingUnguarded`): each of its
variables is bound outside the quantifier, or bound inside it and guarded in turn without the
guarded variable, and then the equality admits its values at each value that variable's own guards
admit (`guardsUnder`).  So a chain of equalities that ends at an action, or at a variable bound
further out, guards a variable, in either orientation and in any order of the quantifiers.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.TraceEval

/-- The labels of a concrete trace: for each step, its actions, normalized. -/
abbrev Labels (Sig : GProtocolSignature) := List (List (GAction Sig))

/-! ## Positions in terms -/

section Positions

variable {TSig : GTermSignature} [Destructors TSig]

/-- The subterm of `t` at a path of argument positions. -/
def termAt? : GTerm TSig → List Nat → Option (GTerm TSig)
  | t, [] => some t
  | .func _ args, i :: p =>
      match args[i]? with
      | some a => termAt? a p
      | none => none
  | _, _ :: _ => none

mutual

/-- A path to an occurrence of `x` in `p` through symbols at which `argwise` holds. -/
def argwisePath? (argwise : TSig.FunSym → Bool) (x : TermMetaId) :
    GTermPattern TSig → Option (List Nat)
  | .metaVar y => if y = x then some [] else none
  | .fresh _ | .const _ => none
  | .func f args => if argwise f then argwisePathList argwise x 0 args else none

/-- `argwisePath?` in the first argument of `ps` that has one, the argument numbered from `n`. -/
def argwisePathList (argwise : TSig.FunSym → Bool) (x : TermMetaId) :
    Nat → List (GTermPattern TSig) → Option (List Nat)
  | _, [] => none
  | n, p :: ps =>
      match argwisePath? argwise x p with
      | some path => some (n :: path)
      | none => argwisePathList argwise x (n + 1) ps

end

end Positions

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The term at a path of an action: an argument position, then a path in that argument. -/
def actionTermAt? : GAction Sig → List Nat → Option Sig.GTerm
  | .Fresh t, 0 :: p | .K t, 0 :: p | .KU t, 0 :: p => termAt? t p
  | .ProtoAction _ args, i :: p =>
      match args[i]? with
      | some a => termAt? a p
      | none => none
  | _, _ => none

/-- A path to `x` in an action pattern through argument-wise symbols (`argwisePath?`). -/
def actionPath? (argwise : Sig.FunSym → Bool) (x : TermMetaId) :
    GActionPattern Sig → Option (List Nat)
  | .Fresh t | .K t | .KU t => (argwisePath? argwise x t).map (0 :: ·)
  | .ProtoAction _ args => argwisePathList argwise x 0 args

/-- The action `a` has the head of the pattern `A`: the same kind, and the same symbol with as
many arguments. -/
def sameHead : GActionPattern Sig → GAction Sig → Bool
  | .Fresh _, .Fresh _ | .K _, .K _ | .KU _, .KU _ => true
  | .ProtoAction a as, .ProtoAction b bs => decide (a = b) && as.length == bs.length
  | _, _ => false

/-! ## Guards, of message variables and of time points alike -/

/-- Of two guard sets, either of which is complete, the cheaper one by `cost`. -/
def preferGuards {G : Type} (cost : G → Nat) :
    Option (List G) → Option (List G) → Option (List G)
  | some gs, some hs => if (hs.map cost).sum < (gs.map cost).sum then some hs else some gs
  | some gs, none => some gs
  | none, hs => hs

/-- **The guards of `x` under a quantifier that binds `y`**, from `guards v bound`, the guards of
a variable `v` in the quantifier's body that read no variable of `bound`: the guards of `x` that do
not read `y`, if there are, and else those that read it, with `y` at each value one of its own
guards admits (`subst`), which do not read `x`. -/
def guardsUnder {V G : Type} [DecidableEq V] (subst : V → List G → List G → List G)
    (guards : V → List V → Option (List G)) (x y : V) (bound : List V) : Option (List G) :=
  if y = x then none else
    match guards x (y :: bound) with
    | some gs => some gs
    | none => do
        let gs ← guards x bound
        let hs ← guards y (x :: bound)
        pure (subst y hs gs)

/-! ## Message variables -/

/-- An atom that determines a message variable, with the position of the variable in it. -/
inductive Guard (Sig : GProtocolSignature) where
  /-- The action `A @ i`, with the variable at `path` of `A`. -/
  | action (A : GActionPattern Sig) (path : List Nat)
  /-- An equality `p = s`, with the variable at `path` of `p`, and `s` fixed outside the
  variable's quantifier, but for the variables a `through` around it sets. -/
  | eq (path : List Nat) (s : Sig.GTermPattern)
  /-- The guard `g`, which reads a variable `y` bound inside the guarded one's quantifier, at each
  value the guard `h` of `y` admits for it. -/
  | through (y : TermMetaId) (h g : Guard Sig)

/-- How many candidates a guard yields, roughly: one for an equality, many for an action. -/
def Guard.cost : Guard Sig → Nat
  | .action .. => 16
  | .eq .. => 1
  | .through _ h g => h.cost * g.cost

/-- The guard reads the value of the variable `y`. -/
def Guard.reads (y : TermMetaId) : Guard Sig → Bool
  | .action .. => false
  | .eq _ s => s.metas.contains y
  | .through z h g => h.reads y || (z != y && g.reads y)

/-- The guard `g` with `y` at each value one of `y`'s guards `hs` admits: `g` itself if it does
not read `y`. -/
def Guard.substOne (y : TermMetaId) (hs : List (Guard Sig)) (g : Guard Sig) : List (Guard Sig) :=
  if g.reads y then hs.map fun h => .through y h g else [g]

/-- The guards `gs` with `y` at each value one of `y`'s guards `hs` admits. -/
def Guard.subst (y : TermMetaId) (hs gs : List (Guard Sig)) : List (Guard Sig) :=
  gs.flatMap (Guard.substOne y hs)

/-- The pattern `s` is fixed outside `x`'s quantifier: it mentions neither `x` nor a variable of
`bound`. -/
def fixedB (x : TermMetaId) (bound : List TermMetaId) (s : Sig.GTermPattern) : Bool :=
  s.metas.all fun z => z != x && !bound.contains z

/-- The equality `a = b` as a guard of `x`: `x` at an argument-wise position of one side, and the
other side free of `x` and of the variables bound between `x` and the equality (`bound`). -/
def eqGuard (T : GTheory Sig) (x : TermMetaId) (bound : List TermMetaId)
    (a b : Sig.GTermPattern) : Option (List (Guard Sig)) :=
  match argwisePath? T.argwise x a, argwisePath? T.argwise x b with
  | some p, _ => if fixedB x bound b then some [.eq p b] else
      match argwisePath? T.argwise x b with
      | some q => if fixedB x bound a then some [.eq q a] else none
      | none => none
  | none, some q => if fixedB x bound a then some [.eq q a] else none
  | none, none => none

/-- **The guards of `x` in `φ`**: some guard in the list holds whenever `φ` holds (at a value of
`x`, for some values of the variables `φ` binds).  `bound` are the variables bound between `x`'s
quantifier and `φ`, which a guard must not read; one that reads a variable an `∃` of `φ` binds
admits values at each value that variable's own guards admit (`guardsUnder`). -/
def posGuards (T : GTheory Sig) (x : TermMetaId) :
    List TermMetaId → NNFFormula Sig → Option (List (Guard Sig))
  | _, .ff => some []
  | _, .atom true (.action A _) => (actionPath? T.argwise x A).map fun p => [.action A p]
  | bound, .atom true (.mEq a b) => eqGuard T x bound a b
  | bound, .and a b => preferGuards Guard.cost (posGuards T x bound a) (posGuards T x bound b)
  | bound, .or a b => do
      let gs ← posGuards T x bound a
      let hs ← posGuards T x bound b
      pure (gs ++ hs)
  | bound, .exM _ y body => guardsUnder Guard.subst (fun v vs => posGuards T v vs body) x y bound
  | bound, .exT _ body => posGuards T x bound body
  | _, _ => none

/-- **The guards of `x` against `φ`**: some guard in the list holds whenever `φ` fails.  The dual
of `posGuards`, through a variable bound by a `∀` of `φ`. -/
def negGuards (T : GTheory Sig) (x : TermMetaId) :
    List TermMetaId → NNFFormula Sig → Option (List (Guard Sig))
  | _, .tt => some []
  | _, .atom false (.action A _) => (actionPath? T.argwise x A).map fun p => [.action A p]
  | bound, .atom false (.mEq a b) => eqGuard T x bound a b
  | bound, .or a b => preferGuards Guard.cost (negGuards T x bound a) (negGuards T x bound b)
  | bound, .and a b => do
      let gs ← negGuards T x bound a
      let hs ← negGuards T x bound b
      pure (gs ++ hs)
  | bound, .allM _ y body => guardsUnder Guard.subst (fun v vs => negGuards T v vs body) x y bound
  | bound, .allT _ body => negGuards T x bound body
  | _, _ => none

/-- The values a guard admits for its variable, on the labels `L`, with the variables outside the
quantifier at `tv`. -/
def Guard.cands (T : GTheory Sig) (L : Labels Sig) (tv : Sig.TermValuation) :
    Guard Sig → List Sig.GTerm
  | .action A p => L.flatMap fun l => l.filterMap fun a =>
      if sameHead A a then actionTermAt? a p else none
  | .eq p s => (termAt? (T.normTerm (s.eval tv)) p).toList
  | .through y h g => (h.cands T L tv).flatMap fun c => g.cands T L (tv.set y c)

/-- **The candidates** of a variable with guards `gs`: every value one of them admits. -/
def cands (T : GTheory Sig) (L : Labels Sig) (tv : Sig.TermValuation) (gs : List (Guard Sig)) :
    List Sig.GTerm :=
  (gs.flatMap (Guard.cands T L tv)).eraseDups

/-! ## Time points -/

/-- An atom that bounds a time point to finitely many positions. -/
inductive TimeGuard (Sig : GProtocolSignature) where
  /-- The action `A` at the time point: a position whose label has an action with `A`'s head. -/
  | action (A : GActionPattern Sig)
  /-- An equality with the time point `j`: `j`'s position. -/
  | eq (j : TimeMetaId)

/-- How many positions a guard admits, roughly: one for an equality, more for an action. -/
def TimeGuard.cost : TimeGuard Sig → Nat
  | .action _ => 16
  | .eq _ => 1

/-- The guard with `j`'s equality replaced by the guards `hs` of `j`: an equality admits the other
time point's position itself, so through `j` it admits what `j`'s guards admit. -/
def TimeGuard.substOne (j : TimeMetaId) (hs : List (TimeGuard Sig)) :
    TimeGuard Sig → List (TimeGuard Sig)
  | .action A => [.action A]
  | .eq k => if k = j then hs else [.eq k]

/-- The guards `gs` with `j`'s equality replaced by the guards `hs` of `j`. -/
def TimeGuard.subst (j : TimeMetaId) (hs gs : List (TimeGuard Sig)) : List (TimeGuard Sig) :=
  gs.flatMap (TimeGuard.substOne j hs)

/-- The equality `#a = #b` as a guard of `i`: `i` on one side, and on the other a time point
other than `i` and outside `bound`. -/
def tEqGuard (i : TimeMetaId) (bound : List TimeMetaId) (a b : TimeMetaId) :
    Option (List (TimeGuard Sig)) :=
  if a = i ∧ b ≠ i ∧ b ∉ bound then some [.eq b]
  else if b = i ∧ a ≠ i ∧ a ∉ bound then some [.eq a]
  else none

/-- **The guards of the time point `i` in `φ`**: whenever `φ` holds, `i` is at a position one of
them admits.  `bound` are the time points bound between `i`'s quantifier and `φ`, which a guard
must not mention; an equality with a time point an `∃` of `φ` binds is replaced by that point's
own guards (`guardsUnder`). -/
def posTimeGuards (i : TimeMetaId) :
    List TimeMetaId → NNFFormula Sig → Option (List (TimeGuard Sig))
  | _, .ff => some []
  | _, .atom true (.action A j) => if j = i then some [.action A] else none
  | bound, .atom true (.tEq a b) => tEqGuard i bound a b
  | bound, .and a b =>
      preferGuards TimeGuard.cost (posTimeGuards i bound a) (posTimeGuards i bound b)
  | bound, .or a b => do
      let gs ← posTimeGuards i bound a
      let hs ← posTimeGuards i bound b
      pure (gs ++ hs)
  | bound, .exM _ _ body | bound, .allM .msg _ body => posTimeGuards i bound body
  | bound, .exT j body =>
      guardsUnder TimeGuard.subst (fun v vs => posTimeGuards v vs body) i j bound
  | bound, .allT j body => if j = i then none else posTimeGuards i (j :: bound) body
  | _, _ => none

/-- **The guards of the time point `i` against `φ`**: whenever `φ` fails, `i` is at a position
one of them admits.  The dual of `posTimeGuards`, through a time point bound by a `∀` of `φ`. -/
def negTimeGuards (i : TimeMetaId) :
    List TimeMetaId → NNFFormula Sig → Option (List (TimeGuard Sig))
  | _, .tt => some []
  | _, .atom false (.action A j) => if j = i then some [.action A] else none
  | bound, .atom false (.tEq a b) => tEqGuard i bound a b
  | bound, .or a b =>
      preferGuards TimeGuard.cost (negTimeGuards i bound a) (negTimeGuards i bound b)
  | bound, .and a b => do
      let gs ← negTimeGuards i bound a
      let hs ← negTimeGuards i bound b
      pure (gs ++ hs)
  | bound, .allM _ _ body => negTimeGuards i bound body
  | bound, .allT j body =>
      guardsUnder TimeGuard.subst (fun v vs => negTimeGuards v vs body) i j bound
  | bound, .exT j body => if j = i then none else negTimeGuards i (j :: bound) body
  | _, _ => none

/-- The positions, numbered from `k`, of the labels `L` that have an action with the head of `A`. -/
def headPositions (A : GActionPattern Sig) : Nat → Labels Sig → List Nat
  | _, [] => []
  | k, l :: L =>
      if l.any (sameHead A) then k :: headPositions A (k + 1) L else headPositions A (k + 1) L

/-- The positions a guard admits, on the labels `L`, with the time points outside the quantifier at
`iv`. -/
def TimeGuard.cands (L : Labels Sig) (iv : TimeValuation) : TimeGuard Sig → List Nat
  | .action A => headPositions A 0 L
  | .eq j => [iv j]

/-- **The candidates** of a time point with guards `gs`: every position one of them admits. -/
def timeCands (L : Labels Sig) (iv : TimeValuation) (gs : List (TimeGuard Sig)) : List Nat :=
  (gs.flatMap (TimeGuard.cands L iv)).eraseDups

/-! ## The evaluator -/

/-- A sort constraint, decided. -/
def _root_.Tamalean.Spec.VarSort.okB {TSig : GTermSignature} :
    VarSort → GTerm TSig → Bool
  | .msg, _ => true
  | .fresh, .fresh _ => true
  | .pub, .const _ => true
  | _, _ => false

/-- An atom, decided on the labels: an action at a position of the trace occurs in its label. -/
def atomB (T : GTheory Sig) (L : Labels Sig) (tv : Sig.TermValuation) (iv : TimeValuation) :
    FormulaAtom Sig → Bool
  | .action A i =>
      match L[iv i]? with
      | some l => l.contains (A.evalT T tv)
      | none => false
  | .tLt i j => decide (iv i < iv j)
  | .tEq i j => decide (iv i = iv j)
  | .mEq a b => decide (T.normTerm (a.eval tv) = T.normTerm (b.eval tv))

/-- Conjunction, decided as soon as one side is false. -/
def andOpt : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | some true, r => r
  | none, some false => some false
  | none, _ => none

/-- Disjunction, decided as soon as one side is true. -/
def orOpt : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | some false, r => r
  | none, some true => some true
  | none, _ => none

/-- Some value is true: `some true` at the first true one, `some false` if every one is false. -/
def anyOpt : List (Option Bool) → Option Bool
  | [] => some false
  | r :: rs => orOpt r (anyOpt rs)

/-- Every value is true: `some false` at the first false one, `some true` if every one is true. -/
def allOpt : List (Option Bool) → Option Bool
  | [] => some true
  | r :: rs => andOpt r (allOpt rs)

/-- **The evaluator**: the value of `φ` on the labels `L` under the valuations `tv` and `iv`, as
`NNFFormula.evalT` reads it, or `none` where a quantifier is outside the decided fragment. -/
def evalG (T : GTheory Sig) (L : Labels Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → Option Bool
  | .tt, _, _ => some true
  | .ff, _, _ => some false
  | .atom pos a, tv, iv => some (if pos then atomB T L tv iv a else !atomB T L tv iv a)
  | .and a b, tv, iv => andOpt (evalG T L a tv iv) (evalG T L b tv iv)
  | .or a b, tv, iv => orOpt (evalG T L a tv iv) (evalG T L b tv iv)
  | .exM s x body, tv, iv =>
      match posGuards T x [] body with
      | some gs => anyOpt ((cands T L tv gs).map fun c =>
          if s.okB (T.normTerm c) then evalG T L body (tv.set x (T.normTerm c)) iv
          else some false)
      | none => none
  | .allM s x body, tv, iv =>
      match negGuards T x [] body with
      | some gs => allOpt ((cands T L tv gs).map fun c =>
          if s.okB (T.normTerm c) then evalG T L body (tv.set x (T.normTerm c)) iv
          else some true)
      | none => none
  | .exT i body, tv, iv =>
      match posTimeGuards i [] body with
      | some gs => anyOpt ((timeCands L iv gs).map fun k => evalG T L body tv (iv.set i k))
      | none => none
  | .allT i body, tv, iv =>
      match negTimeGuards i [] body with
      | some gs => allOpt ((timeCands L iv gs).map fun k => evalG T L body tv (iv.set i k))
      | none => none

/-- **Every quantifier of the formula has the guards the evaluator reads its candidates from**:
positive ones for an existential, negative ones for a universal.  The evaluator decides such a
formula under any valuations (`evalG_isSome`, in `Metatheory/Normalized/TraceEvalDecided.lean`). -/
def decidesB (T : GTheory Sig) : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => decidesB T a && decidesB T b
  | .exM _ x b => (posGuards T x [] b).isSome && decidesB T b
  | .allM _ x b => (negGuards T x [] b).isSome && decidesB T b
  | .exT i b => (posTimeGuards i [] b).isSome && decidesB T b
  | .allT i b => (negTimeGuards i [] b).isSome && decidesB T b

end Tamalean.Engine.TraceEval
