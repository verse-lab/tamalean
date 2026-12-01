module

public import Tamalean.Engine.Proof.Constraints.SlotClasses
public import Tamalean.Engine.Normalized.Registry
public import Tamalean.Engine.Normalized.NodeNormal

/-!
# Closing a branch on an equality between *open* terms, modulo the theory

A branch can end in a contradiction that is visible only after two steps:

1. **substitute the branch's own equations**: producer and action-origin reductions retain
   equations such as `?9 = exp('g', ?16)` rather than applying them, and
2. **normalize modulo the theory**: `exp(exp('g', ?16), ?8)` and `exp(exp('g', ?8), ?16)`
   are different patterns but the same DH term.

The DH agreement lemmas need both: Alice's `Commit` key and Bob's `Running` key are
`Y^x` and `X^y`, with `Y = 'g'^y` and `X = 'g'^x` among the retained equations.  The search
substitutes such equations (`substitute`), and the checker writes what a substitution changes in
normal form (`Constraint.substituteNormal`), so on its contexts both keys read `'g'^(?16·?8)` and
the syntactic closer closes; a plan written by hand may keep the equations, and a term whose
normal form the checker's writes decline (`normNodeTerm`) stays as written.

`openContra` does both, then looks for three of the contradiction shapes that the syntactic
closer recognizes only up to syntactic equality: an observed action against a
time-universal negative action, an action and its negation at one time point, and a negated
equation between equal terms.  The time point of an action is its slot's class of the context's
time-point equalities (`sameSlot`), as the solved check reads it: Tamarin substitutes a
time-point equality away, so `A @ #i`, `#j = #i` and `¬A @ #j` are its `A @ #i` and `¬A @ #i`.  (The message-universal negative and the or-shaped escape
are not covered yet; no negated DH or xor lemma produces them.)

* **Equations.**  Each positive equation of the context is split along the heads at which
  the carrier normalizes argument-wise (`GTheory.argwise`), and every resulting equation
  with a metavariable on one side becomes a definition of that metavariable.  A realized
  context satisfies each definition modulo the theory, so substituting definitions (any
  number of times, in any order) preserves normalized evaluation.  Soundness needs no
  occurs check; one is done anyway, so that substitution stays small.
* **Open normalization.**  Two open patterns are compared by encoding every metavariable
  as a fresh atom above all fresh atoms the patterns mention, normalizing, and comparing.
  That is sound by the carrier's open-comparison law (`GTheory.freshSubstStable`,
  `Normalization.FreshSubstStable`), which every faithful carrier for fresh-free
  equations has, and every carrier proves.

The module sits below `RefutationChecker`, like `ClashCloser`; the checker wires it into
its leaf closer `checkCloserT`.

The proofs about these definitions are in `OpenEqualitySound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## 1. Equations, split along argument-wise heads -/

/-- Split `l = r` along heads at which the carrier normalizes argument-wise, to depth `n`.
The equation itself is always kept. -/
def alignArgwise (argwise : Sig.FunSym → Bool) :
    Nat → Sig.GTermPattern → Sig.GTermPattern → List (Sig.GTermPattern × Sig.GTermPattern)
  | 0, l, r => [(l, r)]
  | n + 1, l, r => (l, r) :: match l, r with
      | .func f as, .func g bs =>
          if f = g ∧ argwise f = true ∧ as.length = bs.length then
            (as.zip bs).flatMap fun p => alignArgwise argwise n p.1 p.2
          else []
      | _, _ => []

/-- How deep equations are split.  Protocol messages nest a handful of constructors
(`sign(format(…))`, nested pairs); deeper equations are kept whole, which only makes
the closer decline more often. -/
def alignDepth : Nat := 8

/-- The positive equations of a context, split along argument-wise heads. -/
def ctxEqPairs (T : GTheory Sig) (ctx : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.flatMap fun c => match c with
    | .formula (.atom true (.mEq a b)) => alignArgwise T.argwise alignDepth a b
    | _ => []

/-! ## 2. Definitions, and substituting them

Each metavariable gets at most one definition.  Equations are read oldest first, so an
equation added later never displaces a definition already in use: adding a constraint to a
context can only add definitions.  An equation between two metavariables points the
undefined one at the defined one, and a definition whose right-hand side, resolved with the
definitions accepted so far, mentions the metavariable itself is skipped, so the accepted
definitions never form a cycle and substituting them cannot blow up.  Skipping a
definition is always sound: each accepted one still holds on its own.  (An equation skipped
for that reason has no solution when the metavariable sits below argument-wise symbols only;
the occurs check then closes the branch, `occursClash` in `OccursCheck.lean`.) -/

/-- Whether a metavariable already has a definition. -/
def hasDef (defs : List (TermMetaId × Sig.GTermPattern)) (m : TermMetaId) : Bool :=
  defs.any fun d => d.1 == m

/-- The substitution a list of definitions denotes; undefined metavariables stay. -/
def defsSubst (defs : List (TermMetaId × Sig.GTermPattern)) (id : TermMetaId) :
    Sig.GTermPattern :=
  match defs.find? (fun d => d.1 == id) with
  | some d => d.2
  | none => .metaVar id

/-- Substitute the definitions up to `n` times, stopping early at a fixed point. -/
def resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    Nat → Sig.GTermPattern → Sig.GTermPattern
  | 0, p => p
  | n + 1, p =>
      let p' := p.subst (defsSubst defs)
      if p' = p then p else resolveN defs n p'

/-- **`resolveN`, stopping as soon as the definitions leave every metavariable of the term
alone**: exactly where the substitution leaves the term as it is, which `resolveN` decides by
building the substituted term and comparing it with the term.  The same function
(`resolveFix_eq`); the occurs test of a candidate definition (`addDef`) asks it once per equation
of a context, and the kernel spends there a good part of reading a context's definitions. -/
def resolveFix (defs : List (TermMetaId × Sig.GTermPattern)) :
    Nat → Sig.GTermPattern → Sig.GTermPattern
  | 0, p => p
  | n + 1, p =>
      if p.metas.all (fun m => decide (defsSubst defs m = .metaVar m)) then p
      else resolveFix defs n (p.subst (defsSubst defs))

private theorem map_eq_self_iff {α : Type} {g : α → α} :
    ∀ {l : List α}, l.map g = l ↔ ∀ a ∈ l, g a = a
  | [] => by simp
  | a :: l => by simp [map_eq_self_iff (l := l)]

/-- **A substitution leaves a pattern as it is exactly where it leaves each of its metavariables
alone.** -/
theorem subst_eq_self_iff (σ : TermMetaId → Sig.GTermPattern) :
    ∀ p : Sig.GTermPattern, p.subst σ = p ↔ ∀ m ∈ p.metas, σ m = .metaVar m := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => simp
  | fresh _ => simp
  | const _ => simp
  | func f args ih =>
      rw [GTermPattern.subst_func, GTermPattern.metas_func, GTermPattern.func.injEq]
      simp only [true_and, List.mem_flatMap, forall_exists_index, and_imp]
      rw [map_eq_self_iff]
      constructor
      · intro h m a ha hm
        exact (ih a ha).mp (h a ha) m hm
      · intro h a ha
        exact (ih a ha).mpr fun m hm => h m a ha hm

/-- **`resolveFix` is `resolveN`.** -/
theorem resolveFix_eq (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ n (p : Sig.GTermPattern), resolveFix defs n p = resolveN defs n p
  | 0, _ => rfl
  | n + 1, p => by
      have h : (p.metas.all fun m => decide (defsSubst defs m = .metaVar m)) = true ↔
          p.subst (defsSubst defs) = p := by
        rw [subst_eq_self_iff, List.all_eq_true]
        simp only [decide_eq_true_eq]
      simp only [resolveFix, resolveN]
      by_cases hp : p.subst (defsSubst defs) = p
      · simp only [h.mpr hp, hp, ↓reduceIte]
      · have hn : ¬ (p.metas.all fun m => decide (defsSubst defs m = .metaVar m)) = true :=
          fun h' => hp (h.mp h')
        simp only [hn, hp, ↓reduceIte]
        exact resolveFix_eq defs n _

/-- **A term after the definitions `defs`, in normal form**: the term with the definitions
substituted (`resolveN`), read as a node's (`normNodeTerm`). -/
def resolveNorm (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (p : Sig.GTermPattern) : Sig.GTermPattern :=
  normNodeTerm T (resolveN defs (defs.length + 1) p)

/-- Read one equation as a candidate definition, given the definitions accepted so far.
Between two metavariables, the undefined one is defined as the defined one; if neither is
defined, the higher as the lower. -/
def orientWith (defs : List (TermMetaId × Sig.GTermPattern)) :
    Sig.GTermPattern × Sig.GTermPattern → Option (TermMetaId × Sig.GTermPattern)
  | (.metaVar a, .metaVar b) =>
      if a = b then none
      else if hasDef defs a then (if hasDef defs b then none else some (b, .metaVar a))
      else if hasDef defs b then some (a, .metaVar b)
      else if b.val < a.val then some (a, .metaVar b) else some (b, .metaVar a)
  | (.metaVar a, t) => some (a, t)
  | (t, .metaVar b) => some (b, t)
  | _ => none

/-- Accept one equation as a definition, unless its metavariable is already defined or the
definition would be cyclic. -/
def addDef (defs : List (TermMetaId × Sig.GTermPattern))
    (p : Sig.GTermPattern × Sig.GTermPattern) : List (TermMetaId × Sig.GTermPattern) :=
  match orientWith defs p with
  | none => defs
  | some d =>
      if hasDef defs d.1 || (resolveFix defs (defs.length + 1) d.2).metas.contains d.1 then defs
      else d :: defs

/-- The definitions a context supplies, read from its equations oldest first. -/
def ctxDefs (T : GTheory Sig) (ctx : Ctx Sig) : List (TermMetaId × Sig.GTermPattern) :=
  (ctxEqPairs T ctx).reverse.foldl addDef []

/-- A list of metavariables together with what the definitions resolve each to, when that is
a metavariable.  A property of normalized values that the list's metavariables have (a
sort condition), the added ones have too: a definition only renames. -/
def closeUnderDefs (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (ms : List TermMetaId) : List TermMetaId :=
  ms ++ ms.filterMap fun m => match resolveN defs n (.metaVar m) with
    | .metaVar m' => some m'
    | _ => none

/-! ## 3. Comparing open terms modulo the theory -/

/-- **Equality of two open patterns modulo the theory**, by normalizing encodings in which
every metavariable is a fresh atom above all atoms the patterns mention. -/
def openEq (T : GTheory Sig) (p q : Sig.GTermPattern) : Bool :=
  let off := max p.freshCeil q.freshCeil
  decide (T.normTerm (p.encodeMetas off) = T.normTerm (q.encodeMetas off))

/-! ## 4. Comparing actions -/

/-- Two action patterns denote the same normalized action: same constructor, and every
argument pair equal modulo the theory after substituting the definitions. -/
def actOpenEq (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (A B : GActionPattern Sig) : Bool :=
  match A, B with
  | .Fresh a, .Fresh b => openEq T (resolveN defs n a) (resolveN defs n b)
  | .K a, .K b => openEq T (resolveN defs n a) (resolveN defs n b)
  | .KU a, .KU b => openEq T (resolveN defs n a) (resolveN defs n b)
  | .ProtoAction x as, .ProtoAction y bs =>
      decide (x = y) && as.length == bs.length &&
        (as.zip bs).all fun ab => openEq T (resolveN defs n ab.1) (resolveN defs n ab.2)
  | _, _ => false

/-! ## 5. The closer

The closer first collects the few constraints it can use: observed actions, time-universal
negative actions, negated actions, and negated equations.  Only when some observed action
meets a negative action with the same head, or a negated equation is present, does it
read the context's equations and compare modulo the theory.  Leaves that cannot close this
way (the common case during search) therefore cost four linear scans, not a pairwise one
over the whole context. -/

/-- Observed actions `A @ s`. -/
def obsActions (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A s)) => some (A, s)
    | _ => none

/-- Time-universal negative actions `∀#j. ¬A @ #j`. -/
def univNegActions (ctx : Ctx Sig) : List (GActionPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .formula (.allT bound (.atom false (.action Aneg slot))) =>
        if slot = bound then some Aneg else none
    | _ => none

/-- Negated actions `¬A @ s`. -/
def negActions (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom false (.action A s)) => some (A, s)
    | _ => none

/-- Negated equations `¬(a = b)`. -/
def negEqs (ctx : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom false (.mEq a b)) => some (a, b)
    | _ => none

/-- Same constructor, and for protocol actions the same symbol and arity: the only pairs
`actOpenEq` can accept. -/
def sameHead : GActionPattern Sig → GActionPattern Sig → Bool
  | .Fresh _, .Fresh _ | .K _, .K _ | .KU _, .KU _ => true
  | .ProtoAction x as, .ProtoAction y bs => decide (x = y) && as.length == bs.length
  | _, _ => false

/-- The three contradiction shapes, compared modulo the theory after substituting the
definitions `defs` (`n` rounds):

* an observed action against a time-universal negative action,
* an action and its negation at two slots `same` takes for one time point,
* a negated equation between equal terms. -/
def openContraWith (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (same : TimeMetaId → TimeMetaId → Bool)
    (obs : List (GActionPattern Sig × TimeMetaId)) (univ : List (GActionPattern Sig))
    (negs : List (GActionPattern Sig × TimeMetaId))
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) : Bool :=
  (obs.any fun o => univ.any fun Aneg => actOpenEq T defs n o.1 Aneg)
  || (obs.any fun o => negs.any fun ng => same o.2 ng.2 && actOpenEq T defs n o.1 ng.1)
  || (neqs.any fun ab => openEq T (resolveN defs n ab.1) (resolveN defs n ab.2))

/-- Whether any pair could close: a same-headed observed/negative action pair (at two slots
`same` takes for one time point, for a negated action), or a negated equation.  Cheap, and false
at most search nodes. -/
def openCandidates (same : TimeMetaId → TimeMetaId → Bool)
    (obs : List (GActionPattern Sig × TimeMetaId))
    (univ : List (GActionPattern Sig)) (negs : List (GActionPattern Sig × TimeMetaId))
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) : Bool :=
  (obs.any fun o => univ.any (sameHead o.1))
  || (obs.any fun o => negs.any fun ng => sameHead o.1 ng.1 && same o.2 ng.2)
  || !neqs.isEmpty

/-- **The open-equality leaf closer.**  The definitions are those the context's own equations
supply, substituted until nothing changes (at most one round more than there are definitions);
two slots are one time point where they are one class of the context's time-point equalities
(`sameSlot`). -/
def openContra (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let obs := obsActions ctx
  let univ := univNegActions ctx
  let negs := negActions ctx
  let neqs := negEqs ctx
  openCandidates (sameSlot ctx) obs univ negs neqs &&
    let defs := ctxDefs registry.theory ctx
    openContraWith registry.theory defs (defs.length + 1) (sameSlot ctx) obs univ negs neqs

end Tamalean.Core.Refutation.Checker
