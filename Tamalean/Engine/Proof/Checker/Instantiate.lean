module

public import Tamalean.Engine.Normalized.FormulaInst
public import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Proof.Matching.MatchSound
public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Proof.Constraints.TimeGuard
public import Tamalean.Engine.Proof.Constraints.Last
public import Tamalean.Engine.Proof.Constraints.ClashCloser
public import Tamalean.Engine.Proof.Constraints.AtomDistinct

/-!
# One reuse step: instantiating a universal of the context

A formula of the context whose leading block of universals (message and time binders, in any
order) is `∀x̄ ∀#ī. d₁ ∨ … ∨ dₙ` holds at every value of its binders.  `instantiateE` takes the
values from the plan (`σb`, `ρb`), drops each disjunct the context refutes (`refutedIn`:
Tamarin's atom valuation, comparing atoms syntactically, after substituting the context's
definitions, or modulo the theory, and taking two slots of one class of the context's time
equalities for one), and returns the rest, instantiated.  A lemma
`∀x̄ ∀#ī. G₁@#i₁ ∧ … ∧ Gₖ@#iₖ ⇒ ψ` is applicable when the binders are chosen so that every
guard `¬Gⱼ@#iⱼ` is refuted by an observation, and every equality of the antecedent (Tamarin's
equality guard, the disjunct `¬(s = t)`) by the context: the residual is then `ψ` alone.  The
checker never matches: whatever bindings the plan supplies are sound, since a universal holds at
any values and a dropped disjunct is false.

A seeded lemma's binders are first moved above every variable of the context (`mapVars` by a
shift, `ReusableLemma.seeded`), so substituting the context's terms under the lemma's inner binders
normally captures nothing.  Where a binder of a kept disjunct would capture a variable of what is
put below it, the disjunct's binders are first renamed apart (`NNFFormula.substApart`): a binder
renamed to a name that is not free in its body is the same quantifier.  The new names depend only
on the disjunct and the bindings, so the same instance always gives the same residual.

The proofs about these definitions are in `InstantiateSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The shift above a context -/

/-- Move every term variable up by `off`. -/
def shiftM (off : Nat) : TermMetaId → TermMetaId := fun m => ⟨m.val + off⟩

/-- Move every time variable up by `off`. -/
def shiftT (off : Nat) : TimeMetaId → TimeMetaId := fun i => ⟨i.val + off⟩

/-! ## Renaming binders apart -/

/-- One above every slot of the list. -/
def slotCeil (is : List TimeMetaId) : Nat :=
  is.foldr (fun i acc => max (i.val + 1) acc) 0

/-- The substitution `σ` below a shift by `off`: a variable from `off` up is the one `off` below
it, and gets what `σ` gives that one; a variable below `off` stays. -/
def unshiftSubst (off : Nat) (σ : TermMetaId → Sig.GTermPattern) :
    TermMetaId → Sig.GTermPattern :=
  fun y => if off ≤ y.val then σ ⟨y.val - off⟩ else .metaVar y

/-- The slots `ρ` below a shift by `off`, as `unshiftSubst`. -/
def unshiftSlots (off : Nat) (ρ : TimeMetaId → TimeMetaId) : TimeMetaId → TimeMetaId :=
  fun j => if off ≤ j.val then ρ ⟨j.val - off⟩ else j

/-- **Substitution with the binders renamed apart where one would capture.**  Where no binder of
`φ` captures a variable of what `σ`, `ρ` put below it (`captureFree`), this is the substitution.
Otherwise every variable of `φ` first moves above every variable of `φ` and of what `σ`, `ρ` give
them (`mapVars` by a shift), and the substitution then gives each moved free variable what `σ`,
`ρ` give the one it was.  The binders keep their new names, which are above everything put below
them, so they capture nothing.  The new names depend on `φ`, `σ` and `ρ` alone. -/
def NNFFormula.substApart (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    (φ : NNFFormula Sig) : NNFFormula Sig :=
  if φ.captureFree σ ρ then φ.subst σ ρ
  else
    let offM := metaCeil (φ.termMetas ++ φ.termMetas.flatMap fun y => (σ y).metas)
    let offT := slotCeil (φ.timeMetas ++ φ.timeMetas.map ρ)
    (φ.mapVars (shiftM offM) (shiftT offT)).subst (unshiftSubst offM σ) (unshiftSlots offT ρ)

/-! ## The instantiation step -/

namespace Refutation.Checker

/-- Substitute the context's definitions into every argument of an action. -/
def resolveAct (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) :
    GActionPattern Sig → GActionPattern Sig
  | .Fresh a => .Fresh (resolveN defs n a)
  | .K a => .K (resolveN defs n a)
  | .KU a => .KU (resolveN defs n a)
  | .ProtoAction x as => .ProtoAction x (as.map (resolveN defs n))

/-- Two atoms denote the same proposition: syntactically; or syntactically after substituting
the context's definitions; or as the same slots and terms modulo the definitions and the
theory (the open comparison). -/
def atomEquiv (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) :
    FormulaAtom Sig → FormulaAtom Sig → Bool
  | .tEq i j, .tEq k l => decide (i = k ∧ j = l) || decide (i = l ∧ j = k)
  | .tLt i j, .tLt k l => decide (i = k ∧ j = l)
  | .action A i, .action B j =>
      decide (i = j) &&
        (decide (A = B) || decide (resolveAct defs n A = resolveAct defs n B) ||
          (sameHead A B && actOpenEq T defs n A B))
  | .mEq p q, .mEq p' q' =>
      decide (p = p' ∧ q = q') || decide (p = q' ∧ q = p') ||
        decide (resolveN defs n p = resolveN defs n p' ∧ resolveN defs n q = resolveN defs n q') ||
        decide (resolveN defs n p = resolveN defs n q' ∧ resolveN defs n q = resolveN defs n p') ||
        (openEq T (resolveN defs n p) (resolveN defs n p')
          && openEq T (resolveN defs n q) (resolveN defs n q')) ||
        (openEq T (resolveN defs n p) (resolveN defs n q')
          && openEq T (resolveN defs n q) (resolveN defs n p'))
  | _, _ => false

/-- The checker's closers that decide an equation false modulo the theory: a clash of heads
or sorts, a contradiction after substituting the definitions, distinct fresh names. -/
def theoryClash (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) : Bool :=
  clashEquation registry ctx || openContra registry ctx || sortedClash registry ctx
    || atomDistinctClash registry ctx

/-- A disjunct the context makes false (Tamarin's atom valuation): `ff`; a negated equation
between equal terms, or an equation the checker's closers refute modulo the theory
(`theoryClash`); `¬(#i = #j)` where `#i` and `#j` are one slot or two of one class of the
context's time equalities (`sameSlot`), which Tamarin substitutes into one; an ordering atom the
context's `before` relation decides, or, where the context has a last position
(`Constraint.last`), the ordering with it (`lastBefore`, `lastNotBefore`: Tamarin's evaluation
of `last` atoms); or an atom whose complement the context holds. -/
def refutedIn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (defs : List (TermMetaId × Sig.GTermPattern))
    (n : Nat) (ctx : Ctx Sig) : NNFFormula Sig → Bool
  | .ff => true
  | .atom b a =>
      (match b, a with
        | false, .mEq p q =>
            decide (p = q) || decide (resolveN defs n p = resolveN defs n q) ||
              openEq registry.theory (resolveN defs n p) (resolveN defs n q)
        | false, .tLt i j => before ctx i j || lastBefore ctx i j
        | true, .tLt i j => decide (i = j) || before ctx j i || lastNotBefore ctx i j
        | true, .tEq i j => before ctx i j || before ctx j i
        | false, .tEq i j => sameSlot ctx i j
        | true, .mEq p q => theoryClash registry (.formula (.atom true (.mEq p q)) :: ctx)
        | _, _ => false)
      || ctx.any fun c => match c with
        | .formula (.atom b' a') => (b' != b) && atomEquiv registry.theory defs n a a'
        | _ => false
  | _ => false

/-- The substitution of plan-supplied bindings, restricted to the peeled binders. -/
def instSubst (xs : List TermMetaId) (σb : Bindings Sig) : TermMetaId → Sig.GTermPattern :=
  fun y => if y ∈ xs then σb.toSubst y else .metaVar y

/-- The slot a time binder is bound to (itself when unbound). -/
def lookupSlot (ρb : List (TimeMetaId × TimeMetaId)) (i : TimeMetaId) : TimeMetaId :=
  match ρb.find? (fun p => p.1 == i) with
  | some p => p.2
  | none => i

def instSlots (is : List TimeMetaId) (ρb : List (TimeMetaId × TimeMetaId)) :
    TimeMetaId → TimeMetaId :=
  fun j => if j ∈ is then lookupSlot ρb j else j

/-- A timepoint equation with the smaller slot first, the form `Constraint.eqIdx` writes and
the syntactic closer compares against. -/
def canonTEq : NNFFormula Sig → NNFFormula Sig
  | .atom b (.tEq i j) => if j.val < i.val then .atom b (.tEq j i) else .atom b (.tEq i j)
  | φ => φ

/-- `canonTEq` at every atom, so a time equality opened later from a residual existential is
canonical too. -/
def canonTEqAll : NNFFormula Sig → NNFFormula Sig
  | .atom b a => canonTEq (.atom b a)
  | .and a b => .and (canonTEqAll a) (canonTEqAll b)
  | .or a b => .or (canonTEqAll a) (canonTEqAll b)
  | .allM s x b => .allM s x (canonTEqAll b)
  | .exM s x b => .exM s x (canonTEqAll b)
  | .allT i b => .allT i (canonTEqAll b)
  | .exT i b => .exT i (canonTEqAll b)
  | φ => φ

/-- **The residual** of instantiating the context formula `φ` at `σb`/`ρb`: the body's
disjuncts the context does not refute, instantiated, with their binders renamed apart where one
would capture a variable (`NNFFormula.substApart`). -/
def instantiateE (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (defs : List (TermMetaId × Sig.GTermPattern))
    (n : Nat) (ctx : Ctx Sig) (φ : NNFFormula Sig) (σb : Bindings Sig)
    (ρb : List (TimeMetaId × TimeMetaId)) : Option (NNFFormula Sig) :=
  let p := φ.peelAll
  let σ := instSubst p.1 σb
  let ρ := instSlots p.2.1 ρb
  let kept := p.2.2.disjuncts.filter fun d => !refutedIn registry defs n ctx (d.subst σ ρ)
  some (orList (kept.map (canonTEqAll ∘ (·.substApart σ ρ))))

/-! ## Opening a time existential -/

/-- Open the context's `∃#i. ψ` at the fresh slot `#p`, the next of the context's supply: add
`ψ` with `#i` renamed to `#p` (capture-checked).  Tamarin opens every existential of the
constraint system at once (its `S_∃`); the residual of a lemma often has one around a conjunction
with a universal. -/
def openExistsGeneral (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig) (bound : TimeMetaId)
    (body : NNFFormula Sig) : Option (List (Supply × Ctx Sig)) :=
  let p : TimeMetaId := ⟨next.slot⟩
  let ρ : TimeMetaId → TimeMetaId := fun j => if j = bound then p else j
  if body.captureFree (fun y => .metaVar y) ρ then
    some [next.case T [.formula (body.subst (fun y => .metaVar y) ρ), .solved (.exT bound body)]
      ctx]
  else none

end Refutation.Checker

end Tamalean.Engine
