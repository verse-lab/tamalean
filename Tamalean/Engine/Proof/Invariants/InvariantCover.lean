module

import Tamalean.Engine.Proof.Invariants.ExposureCover
import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant
public import Tamalean.Engine.Normalized.ConstraintLanguage
public import Tamalean.Engine.Syntax.Rewrite

/-!
# A forward invariant over every rule, checked once per model

The exposure analysis (`ExposureCover`) traces one honest name backwards through the sites of a
pattern.  Some secrecy facts are not about one name: `'g'^~x` is harmless while `~x` is secret,
and `('g'^~y)^~x` is secret while each exponent alone may be public.  Such facts are invariants
of what the attacker knows, proved (in `InvariantCoverSound.lean`) by a forward abstract
interpretation over **every** rule
of a registry, attacker rules included:

* a `CoverDomain` gives abstract classes of terms, how a pattern evaluates from its
  metavariables' classes (`eval`), and what a premise's class says about its metavariables
  (`dec`);
* a `PosTable` gives a class to each protocol-fact position, the counterpart of a lineage
  invariant;
* `coverCheck` decides, rule by rule, that every conclusion's class lies below its fact's class,
  given what the rule's premises and side conditions say about its metavariables.

`invariant` then shows, by strong induction on the trace like `exposure_origin`, that every fact
of every reachable state satisfies the table.  The meaning of the classes (`Sound`) is the
domain's.  The honest names (`EphUse`) are those consumed by the rules listed in `names`; fresh
names consumed by other rules are discharged there, once, by fresh-name uniqueness.  A rule name
only selects rules: soundness does not depend on names being unique.

The table is data, computed by the untrusted `leastTable` and re-checked by `coverCheck`.

The proofs about these definitions are in `InvariantCoverSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.InvariantCover

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {A : Type}

structure CoverDomain (Sig : GProtocolSignature) (A : Type) where
  top : A
  bot : A
  le : A → A → Bool
  meet : A → A → A
  join : A → A → A
  know : A
  pubC : A
  frIn : A
  frOut : A
  eval : (TermMetaId → A) → Sig.GTermPattern → A
  dec : Sig.GTermPattern → A → List (TermMetaId × A)

abbrev PosTable (Sig : GProtocolSignature) (A : Type) := List ((Sig.FactSym × Nat) × A)

def PosTable.get (dflt : A) (P : PosTable Sig A) (s : Sig.FactSym) (j : Nat) : A :=
  match P.find? (fun e => decide (e.1 = (s, j))) with
  | some e => e.2
  | none => dflt

section Check

variable (D : CoverDomain Sig A) (names : List String) (P : PosTable Sig A)

def contribs (dflt : A) (R : GLawfulProtocolRule Sig) (m : TermMetaId) : List A :=
  (if GTermCondition.isConst (.metaVar m) ∈ R.rule.sideConditions then [D.pubC] else []) ++
  R.rule.premises.flatMap fun F => match F with
    | .Fr (.metaVar m') =>
        if m' = m then [if names.contains R.rule.name then D.frIn else D.frOut] else []
    | .Fr _ | .K _ => []
    | .KU p | .KD p | .In p | .Out p =>
        ((D.dec p D.know).filter fun e => decide (e.1 = m)).map (·.2)
    | .ProtoFact s args =>
        ((args.zipIdx.flatMap fun (q, j) => D.dec q (P.get dflt s j)).filter
          fun e => decide (e.1 = m)).map (·.2)

def envOf (R : GLawfulProtocolRule Sig) (m : TermMetaId) : A :=
  (contribs D names P D.top R m).foldl D.meet D.top

/-- A conclusion lies below its fact's class.  A `K` conclusion fails: `K` is the textbook
attacker's knowledge, which no rule below it concludes (`GRuleRegistry.noKB`), and the invariant
admits no `K` fact (`FactInv`). -/
def concCheck (env : TermMetaId → A) : GFactPattern Sig → Bool
  | .KU q | .KD q | .In q | .Out q => D.le (D.eval env q) D.know
  | .K _ => false
  | .Fr _ => true
  | .ProtoFact s args => args.zipIdx.all fun (q, j) => D.le (D.eval env q) (P.get D.top s j)

def ruleCheck [DecidableEq A] (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.params.any (fun m => decide (envOf D names P R m = D.bot)) ||
  R.rule.conclusions.all (concCheck D P (envOf D names P R))

def coverCheck [DecidableEq A] (rules : List (GLawfulProtocolRule Sig)) : Bool :=
  rules.all (ruleCheck D names P)

end Check

/-! ## Computing a table (untrusted: `coverCheck` re-checks it) -/

section Fixpoint

variable [DecidableEq A] (D : CoverDomain Sig A) (names : List String)

/-- Join `a` into the class of the position `(s, j)`. -/
def bump (P : PosTable Sig A) (s : Sig.FactSym) (j : Nat) (a : A) : PosTable Sig A :=
  match P.find? (fun e => decide (e.1 = (s, j))) with
  | some _ => P.map fun e => if decide (e.1 = (s, j)) then (e.1, D.join e.2 a) else e
  | none => ((s, j), a) :: P

/-- One round over the rules: every protocol-fact conclusion evaluated under the current
table, whose unlisted positions read `bot`. -/
def lfpStep (rules : List (GLawfulProtocolRule Sig)) (P : PosTable Sig A) : PosTable Sig A :=
  rules.foldl (init := P) fun P' R =>
    let env := fun m => (contribs D names P D.bot R m).foldl D.meet D.top
    R.rule.conclusions.foldl (init := P') fun P'' F => match F with
      | .ProtoFact s args => args.zipIdx.foldl (init := P'') fun P3 (q, j) =>
          bump D P3 s j (D.eval env q)
      | _ => P''

/-- Iterate `lfpStep` until the classes stop changing. -/
def lfp (rules : List (GLawfulProtocolRule Sig)) : Nat → PosTable Sig A → PosTable Sig A
  | 0, P => P
  | n + 1, P =>
      let P' := lfpStep D names rules P
      if decide (P'.map (·.2) = P.map (·.2)) ∧ P'.length = P.length then P
      else lfp rules n P'

/-- The least table, without its `top` positions (an unlisted position reads `top`), in the
order the rules first reach them. -/
def leastTable (rules : List (GLawfulProtocolRule Sig)) (rounds : Nat := 20) :
    PosTable Sig A :=
  ((lfp D names rules rounds []).filter (fun e => !decide (e.2 = D.top))).reverse

end Fixpoint

/-! ## Honest names in a refutation context -/

section Context

open Tamalean.Engine.Refutation.Checker

/-- `?m`'s `Fr` is consumed by a node at a slot where the context has a node of a rule named in
`names`. -/
def ephSlotN (names : List String) (ctx : Ctx Sig) (m : TermMetaId) : Bool :=
  ctx.any fun c => match c with
    | .node s k => k.freshTaken.any fun t => match t with
        | .metaVar m' => decide (m' = m) && ctx.any (fun d => match d with
            | .node s' n => decide (s' = s) && names.contains n.rule.rule.name
            | _ => false)
        | _ => false
    | _ => false

end Context

/-! ## The open positions, read off the destructor rules -/

section DestructorOpen

variable {TSig : GTermSignature} [Destructors TSig]

mutual
/-- The positions on the way from the root of `p` to the metavariable `x`. -/
def pathTo (x : TermMetaId) : GTermPattern TSig → List (TSig.FunSym × Nat × Nat)
  | .metaVar _ | .fresh _ | .const _ => []
  | .func f ps => pathToL x f ps.length 0 ps
def pathToL (x : TermMetaId) (f : TSig.FunSym) (k : Nat) :
    Nat → List (GTermPattern TSig) → List (TSig.FunSym × Nat × Nat)
  | _, [] => []
  | i, p :: ps =>
      (if x ∈ p.metas then (f, i, k) :: pathTo x p else []) ++ pathToL x f k (i + 1) ps
end

/-- The positions on the way from the arguments of a destructor rule to its result variable
(nothing, for a rule whose result is not a variable). -/
def ruleOpenPositions (r : GRewriteRule TSig) : List (TSig.FunSym × Nat × Nat) :=
  match r.rhs with
  | .metaVar x => r.args.flatMap (pathTo x)
  | _ => []

/-- A position is open when a destructor rule reaches its result through it: the open-position
table a domain can use at argument-wise heads.  Untrusted for the domains here: a wrong table
makes the cover check fail, never unsound. -/
def destructorOpen (axs : List (GLawfulRewriteRule TSig)) : TSig.FunSym → Nat → Nat → Bool :=
  fun f i k => (axs.flatMap fun ax => ruleOpenPositions ax.rule).contains (f, i, k)

end DestructorOpen

end Tamalean.Engine.InvariantCover
