import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Syntax.Formula

/-!
# Evaluating a formula on a concrete trace

`evalG T L φ tv iv` evaluates a formula in negation normal form on the labels `L` of a concrete
trace, one list of normalized actions per step, as `NNFFormula.evalT` reads it.  It returns
`some b` when it decides the formula, and `none` outside the fragment it decides.  The kernel runs
it to check a witness trace (`Witness.check`), so it is trusted only through its soundness
theorem, `evalG_sound` in `TraceEvalSound.lean`: `some b` means the formula's value is `b`.

Connectives and atoms are evaluated directly.  A quantifier ranges over infinitely many values, so
`evalG` decides it only from a guard, in the guarded fragment of Tamarin's trace formulas:

* **A message quantifier** `∃ x. φ` is decided over the *candidates* for `x`: the values a guard of
  `φ` admits.  A guard is an atom that holds whenever `φ` holds (`posGuards`): an action `A @ i`
  in which `x` occurs, or an equality `p = s` whose side `p` contains `x` and whose side `s` is
  already fixed (by the quantifiers outside `x`; Tamarin's `remainingUnguarded`), or whose
  variables bound inside `x`'s quantifier are guarded in turn without `x`, so that a chain of
  equalities that ends at an action or at a term fixed outside guards `x`, in either orientation
  and in any order of the quantifiers (`Guard.through`).  The candidates of an action guard are
  the subterms, at the position of `x`, of the actions of the labels; those of an equality guard
  are the subterm, at that position, of the normal form of `s`, at each value its variables' own
  guards admit for them.  This is
  complete only when normalization does not disturb the position of `x`: every symbol on the path
  from the root to `x` must be one at which the theory normalizes argument-wise
  (`GTheory.argwise`).  A variable that occurs in its guards only below a theory symbol (under
  `⊕` or `^`, say) has no candidates, and the quantifier is not decided.  `∀ x. φ` is the dual,
  with the guards that hold whenever `φ` fails (`negGuards`).
* **A time quantifier** `∃ #i. φ` is decided over the positions a guard of `φ` admits
  (`posTimeGuards`): an action `A @ i` admits the positions of the trace, and an equality
  `#i = #j` the position of `j`, where `j` is bound outside `#i`'s quantifier, or bound inside
  and guarded in turn without `i`, so that a chain of equalities that ends at an action or at a
  time point bound outside guards `i`, in either orientation and in any order of the quantifiers.
  `∀ #i. φ` is the dual, with the guards that hold whenever `φ` fails (`negTimeGuards`).
-/

namespace Tamalean.Core.TraceEval

/-- The labels of a concrete trace: for each step, its actions, normalized. -/
abbrev Labels (Sig : GProtocolSignature) := List (List (GAction Sig))

/-! ## Positions in terms -/

section Positions

variable {TSig : GTermSignature}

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
  | .concrete _ => none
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

variable {Sig : GProtocolSignature}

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

/-- The action `a` has the head of the pattern `A`: the same kind, and the same symbol. -/
def sameHead : GActionPattern Sig → GAction Sig → Bool
  | .Fresh _, .Fresh _ | .K _, .K _ | .KU _, .KU _ => true
  | .ProtoAction a _, .ProtoAction b _ => decide (a = b)
  | _, _ => false

/-! ## Guards and candidates -/

/-- An atom that determines a message variable, with the position of the variable in it. -/
inductive Guard (Sig : GProtocolSignature) where
  /-- The action `A @ i`, with the variable at `path` of `A`. -/
  | action (A : GActionPattern Sig) (path : List Nat)
  /-- An equality `p = s`, with the variable at `path` of `p`, and `s` fixed outside the
  variable's quantifier, but for the variables a `through` around it sets. -/
  | eq (path : List Nat) (s : Sig.GTermPattern)
  /-- The guard `g`, which reads a variable `y` bound after the guarded one, at each value the
  guard `h` of `y` admits for it. -/
  | through (y : TermMetaId) (h g : Guard Sig)

/-- How many candidates a guard yields, roughly: one for an equality, many for an action. -/
def Guard.cost : Guard Sig → Nat
  | .action .. => 16
  | .eq .. => 1
  | .through _ h g => h.cost * g.cost

/-- The guard reads no variable bound after the guarded one. -/
def Guard.direct : Guard Sig → Bool
  | .through .. => false
  | _ => true

/-- Of two guard sets, either of which is complete, the one whose guards are all direct, if just
one is (as the evaluator read every message quantifier it decided before a variable bound after
it guarded), else the cheaper one. -/
def preferGuards : Option (List (Guard Sig)) → Option (List (Guard Sig)) →
    Option (List (Guard Sig))
  | some gs, some hs =>
      if gs.all Guard.direct && !hs.all Guard.direct then some gs
      else if hs.all Guard.direct && !gs.all Guard.direct then some hs
      else if (hs.map Guard.cost).sum < (gs.map Guard.cost).sum then some hs else some gs
  | some gs, none => some gs
  | none, hs => hs

/-- The guard reads the value of the variable `y`. -/
def Guard.reads (y : TermMetaId) : Guard Sig → Bool
  | .action .. => false
  | .eq _ s => s.metas.contains y
  | .through z h g => h.reads y || (z != y && g.reads y)

/-- The guard `g` with `y`, bound after the guarded variable, at each value one of `y`'s guards
`hs` admits: `g` itself if it does not read `y`. -/
def Guard.substOne (y : TermMetaId) (hs : List (Guard Sig)) (g : Guard Sig) : List (Guard Sig) :=
  if g.reads y then hs.map fun h => .through y h g else [g]

/-- The guards `gs` with `y`, bound after the guarded variable, at each value one of `y`'s guards
`hs` admits. -/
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
quantifier and `φ`, which a guard must not read.  A variable `y` bound in `φ` is not fixed
outside it: `x` is guarded without `y` if it can be, and else through `y`, by the guards of `y`
that do not read `x` (`Guard.subst`), so that a chain of equalities that ends at an action, or at
a term fixed further out, guards `x`. -/
def posGuards (T : GTheory Sig) (x : TermMetaId) :
    List TermMetaId → NNFFormula Sig → Option (List (Guard Sig))
  | _, .ff => some []
  | _, .atom true (.action A _) => (actionPath? T.argwise x A).map fun p => [.action A p]
  | bound, .atom true (.mEq a b) => eqGuard T x bound a b
  | bound, .and a b => preferGuards (posGuards T x bound a) (posGuards T x bound b)
  | bound, .or a b => do
      let gs ← posGuards T x bound a
      let hs ← posGuards T x bound b
      pure (gs ++ hs)
  | bound, .exM _ y body =>
      if y = x then none else
        match posGuards T x (y :: bound) body with
        | some gs => some gs
        | none => do
            let gs ← posGuards T x bound body
            let hs ← posGuards T y (x :: bound) body
            pure (Guard.subst y hs gs)
  | bound, .exT _ body => posGuards T x bound body
  | _, _ => none

/-- **The guards of `x` against `φ`**: some guard in the list holds whenever `φ` fails.  The dual
of `posGuards`, through a variable bound by a `∀` in `φ`. -/
def negGuards (T : GTheory Sig) (x : TermMetaId) :
    List TermMetaId → NNFFormula Sig → Option (List (Guard Sig))
  | _, .tt => some []
  | _, .atom false (.action A _) => (actionPath? T.argwise x A).map fun p => [.action A p]
  | bound, .atom false (.mEq a b) => eqGuard T x bound a b
  | bound, .or a b => preferGuards (negGuards T x bound a) (negGuards T x bound b)
  | bound, .and a b => do
      let gs ← negGuards T x bound a
      let hs ← negGuards T x bound b
      pure (gs ++ hs)
  | bound, .allM _ y body =>
      if y = x then none else
        match negGuards T x (y :: bound) body with
        | some gs => some gs
        | none => do
            let gs ← negGuards T x bound body
            let hs ← negGuards T y (x :: bound) body
            pure (Guard.subst y hs gs)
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

/-! ## Time quantifiers -/

/-- An atom that bounds a time point to finitely many positions. -/
inductive TimeGuard where
  /-- An action at the time point: a position of the trace. -/
  | trace
  /-- An equality with the time point `j`: `j`'s position. -/
  | eq (j : TimeMetaId)

/-- The guard is an action's. -/
def TimeGuard.isTrace : TimeGuard → Bool
  | .trace => true
  | .eq _ => false

/-- The time point an equality guard equates with. -/
def TimeGuard.point? : TimeGuard → Option TimeMetaId
  | .trace => none
  | .eq j => some j

/-- The guard with `j`'s equality replaced by the guards `hs` of `j`. -/
def TimeGuard.substOne (j : TimeMetaId) (hs : List TimeGuard) : TimeGuard → List TimeGuard
  | .trace => [.trace]
  | .eq k => if k = j then hs else [.eq k]

/-- The guards `gs` with `j`'s equality replaced by the guards `hs` of `j`. -/
def TimeGuard.subst (j : TimeMetaId) (hs : List TimeGuard) (gs : List TimeGuard) :
    List TimeGuard :=
  gs.flatMap (TimeGuard.substOne j hs)

/-- The positions the guards `gs` admit, on a trace of length `n`, with the time points outside
the quantifier at `iv`: the positions of the trace, if an action guards, and the position of each
time point an equality guards with. -/
def timeCands (n : Nat) (iv : TimeValuation) (gs : List TimeGuard) : List Nat :=
  (if gs.any TimeGuard.isTrace then List.range n else []) ++
    gs.filterMap fun g => g.point?.map iv

/-- Of two guard sets, either of which is complete, the one of actions alone, if either is (the
positions of the trace, as the evaluator read every time quantifier it decided before equalities
guarded), else the first. -/
def preferTimeGuards : Option (List TimeGuard) → Option (List TimeGuard) →
    Option (List TimeGuard)
  | some gs, some hs =>
      if gs.all TimeGuard.isTrace || !hs.all TimeGuard.isTrace then some gs else some hs
  | some gs, none => some gs
  | none, hs => hs

/-- The equality `#a = #b` as a guard of `i`: `i` on one side, and on the other a time point
other than `i` and outside `avoid`. -/
def tEqGuard (i : TimeMetaId) (avoid : List TimeMetaId) (a b : TimeMetaId) :
    Option (List TimeGuard) :=
  if a = i ∧ b ≠ i ∧ b ∉ avoid then some [.eq b]
  else if b = i ∧ a ≠ i ∧ a ∉ avoid then some [.eq a]
  else none

/-- **The guards of the time point `i` in `φ`**: whenever `φ` holds, `i` is at a position one of
them admits (`timeCands`), and none mentions `i` or a time point of `avoid`.  An action `A @ i`
puts `i` in the trace, an equality `#i = #j` at `j`'s position.  A time point `j` bound in `φ` is
not fixed outside it: `i` is guarded without `j` if it can be, and else through `j`, by the
guards of `j` that do not mention `i` (`TimeGuard.subst`), so that a chain of equalities that
ends at an action, or at a time point bound outside, guards `i`. -/
def posTimeGuards : TimeMetaId → List TimeMetaId → NNFFormula Sig → Option (List TimeGuard)
  | _, _, .ff => some []
  | i, _, .atom true (.action _ j) => if j = i then some [.trace] else none
  | i, avoid, .atom true (.tEq a b) => tEqGuard i avoid a b
  | i, avoid, .and a b => preferTimeGuards (posTimeGuards i avoid a) (posTimeGuards i avoid b)
  | i, avoid, .or a b => do
      let gs ← posTimeGuards i avoid a
      let hs ← posTimeGuards i avoid b
      pure (gs ++ hs)
  | i, avoid, .exM _ _ body | i, avoid, .allM .msg _ body => posTimeGuards i avoid body
  | i, avoid, .exT j body =>
      if j = i then none else
        match posTimeGuards i (j :: avoid) body with
        | some gs => some gs
        | none => do
            let gs ← posTimeGuards i avoid body
            let hs ← posTimeGuards j (i :: avoid) body
            pure (TimeGuard.subst j hs gs)
  | i, avoid, .allT j body => if j = i then none else posTimeGuards i (j :: avoid) body
  | _, _, _ => none

/-- **The guards of the time point `i` against `φ`**: whenever `φ` fails, `i` is at a position
one of them admits, and none mentions `i` or a time point of `avoid`.  The dual of
`posTimeGuards`: a negated action `¬ A @ i` puts `i` in the trace, a negated equality
`¬ (#i = #j)` at `j`'s position. -/
def negTimeGuards : TimeMetaId → List TimeMetaId → NNFFormula Sig → Option (List TimeGuard)
  | _, _, .tt => some []
  | i, _, .atom false (.action _ j) => if j = i then some [.trace] else none
  | i, avoid, .atom false (.tEq a b) => tEqGuard i avoid a b
  | i, avoid, .or a b => preferTimeGuards (negTimeGuards i avoid a) (negTimeGuards i avoid b)
  | i, avoid, .and a b => do
      let gs ← negTimeGuards i avoid a
      let hs ← negTimeGuards i avoid b
      pure (gs ++ hs)
  | i, avoid, .allM _ _ body => negTimeGuards i avoid body
  | i, avoid, .allT j body =>
      if j = i then none else
        match negTimeGuards i (j :: avoid) body with
        | some gs => some gs
        | none => do
            let gs ← negTimeGuards i avoid body
            let hs ← negTimeGuards j (i :: avoid) body
            pure (TimeGuard.subst j hs gs)
  | i, avoid, .exT j body => if j = i then none else negTimeGuards i (j :: avoid) body
  | _, _, _ => none

/-! ## The evaluator -/

/-- A sort constraint, decided. -/
def _root_.Tamalean.Core.VarSort.okB {TSig : GTermSignature} : VarSort → GTerm TSig → Bool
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
      | some gs => anyOpt ((timeCands L.length iv gs).map fun k => evalG T L body tv (iv.set i k))
      | none => none
  | .allT i body, tv, iv =>
      match negTimeGuards i [] body with
      | some gs => allOpt ((timeCands L.length iv gs).map fun k => evalG T L body tv (iv.set i k))
      | none => none

end Tamalean.Core.TraceEval
