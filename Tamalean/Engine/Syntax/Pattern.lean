module

public import Tamalean.Engine.Syntax.Signature
public import Tamalean.Spec.Model.Pattern
public import Tamalean.Spec.Model.Proofs.Pattern

/-!
# Patterns: terms, facts, and actions with meta variables

Backward search manipulates *patterns* — terms/facts/actions containing meta
variables (`?0`, `?1`, …) whose values are determined during the search.

* `TermMetaId` names an unknown.  The meaning of metas is given by a
  `TermValuation : TermMetaId → GTerm TSig`; a pattern plus a valuation
  evaluates to a ground term/fact/action.
* `GTermPattern` is `GTerm` with metavariables (`GTerm TSig TermMetaId`, the specification's
  one type of terms): its leaves are the metavariables (`metaVar`) and the names, fresh
  (`fresh n`) and public (`const s`), as Tamarin's terms have literals at the leaves, so that a
  closed term has one spelling (`GTerm.toPattern`).  There is
  deliberately **no skolem constructor**: universally quantified property
  variables are encoded as metas (refutation-style — the backward-search
  `contradicts` semantics quantifies over all valuations), keeping everything
  kernel-computable for `decide`/`rfl`-based validation.  Display names for
  metas, when needed, are a semantic-free side table.
* `GFactPattern`/`GActionPattern` are `GFact`/`GAction` with pattern arguments.  Evaluation and
  the metavariables of a pattern are the specification's (`Tamalean/Spec/Model/Pattern.lean`);
  this file has their lemmas, defines substitution (`GTerm.subst`, `eval` with its arguments
  swapped; `GFact.subst`, `GAction.subst`), and exports the constructors under the pattern names
  (`GTermPattern.func`, `GFactPattern.KD`, …).

Definitions recursing through `GTermPattern`'s nested `List` use the
mutual-with-list-helper shape so that they compile structurally and reduce by
`rfl`/`decide` (well-founded definitions would not).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Core

-- ============================================================================
-- Meta variable IDs and valuations
-- ============================================================================

instance : LT TermMetaId := ⟨fun a b => a.val < b.val⟩
instance : DecidableRel (α := TermMetaId) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val))

-- The specification derives only the equality of meta variable IDs.
deriving instance Repr, Hashable, Ord for TermMetaId

-- ============================================================================
-- Equality of patterns
-- ============================================================================

/-! The equality of terms, facts and actions is decided for every variable type `V` that has
decidable equality.  At `V := TermMetaId` these instances name that decision directly, without an
instance for the variables: a `decide` over many pattern equalities then takes as many instances
as when patterns had types of their own, and instance search bounds the number of instances in a
solution (`synthInstance.maxSize`). -/

instance instDecidableEqGTermPattern (TSig : GTermSignature) : DecidableEq (GTermPattern TSig) :=
  inferInstance
instance instDecidableEqGFactPattern (Sig : GProtocolSignature) : DecidableEq (GFactPattern Sig) :=
  inferInstance
instance instDecidableEqGActionPattern (Sig : GActionSignature) :
    DecidableEq (GActionPattern Sig) :=
  inferInstance

-- ============================================================================
-- Term patterns
-- ============================================================================

end Tamalean.Core

namespace Tamalean.Spec

open Tamalean.Core

namespace GTerm

/-- Substitute the variables by terms: `eval`, its arguments swapped. -/
def subst {TSig : GTermSignature} {V W : Type} (σ : V → GTerm TSig W) (t : GTerm TSig V) :
    GTerm TSig W :=
  t.eval σ

end GTerm

namespace GTermPattern

-- The constructors of a term, under the pattern's names (`GTermPattern.func`, …).
export Tamalean.Spec.GTerm (metaVar fresh const func)

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

variable {TSig : GTermSignature} {V W : Type}

-- Custom induction principle for the nested inductive: the `func` case gets
-- the inductive hypothesis for every argument.
mutual

/-- Custom induction principle for the nested inductive. -/
theorem inductionOn {motive : GTermPattern TSig → Prop}
    (metaVar : ∀ id, motive (.metaVar id))
    (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ q ∈ args, motive q) → motive (.func f args)) :
    (p : GTermPattern TSig) → motive p
  | .metaVar id => metaVar id
  | .fresh n => fresh n
  | .const s => const s
  | .func f args => func f args (inductionOnList metaVar fresh const func args)

theorem inductionOnList {motive : GTermPattern TSig → Prop}
    (metaVar : ∀ id, motive (.metaVar id))
    (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ q ∈ args, motive q) → motive (.func f args)) :
    (ps : List (GTermPattern TSig)) → ∀ q ∈ ps, motive q
  | [], _, hq => nomatch hq
  | p :: ps, q, hq =>
    match List.mem_cons.mp hq with
    | Or.inl heq => heq ▸ inductionOn metaVar fresh const func p
    | Or.inr hmem => inductionOnList metaVar fresh const func ps q hmem

end

-- ----------------------------------------------------------------------------
-- Evaluation
-- ----------------------------------------------------------------------------

@[simp] theorem eval_metaVar (id : V) (tv : V → GTerm TSig W) :
    (metaVar (TSig := TSig) id).eval tv = tv id := rfl

@[simp] theorem eval_fresh (n : Nat) (tv : V → GTerm TSig W) :
    (fresh (TSig := TSig) n).eval tv = .fresh n := rfl

@[simp] theorem eval_const (s : String) (tv : V → GTerm TSig W) :
    (const (TSig := TSig) s).eval tv = .const s := rfl

@[simp] theorem eval_func (f : TSig.FunSym) (args : List (GTerm TSig V))
    (tv : V → GTerm TSig W) :
    (func f args).eval tv = .func f (args.map (eval · tv)) := by
  rw [show (func f args).eval tv = .func f (evalList args tv) from rfl, evalList_eq]

-- ----------------------------------------------------------------------------
-- Meta variables of a pattern
-- ----------------------------------------------------------------------------

@[simp] theorem metas_fresh (n : Nat) : (fresh (TSig := TSig) (V := V) n).metas = [] := rfl

@[simp] theorem metas_const (s : String) : (const (TSig := TSig) (V := V) s).metas = [] := rfl

/-- Evaluation only depends on the valuation's values at the pattern's metas. -/
theorem eval_congr {tv₁ tv₂ : TermValuation TSig} :
    ∀ (p : GTermPattern TSig), (∀ id ∈ p.metas, tv₁ id = tv₂ id) →
      p.eval tv₁ = p.eval tv₂ := by
  intro p
  induction p using inductionOn with
  | metaVar id => intro h; exact h id (by simp)
  | fresh n => intro _; rfl
  | const s => intro _; rfl
  | func f args ih =>
    intro h
    simp only [eval_func]
    congr 1
    exact List.map_congr_left fun q hq =>
      ih q hq fun id hid => h id (by simp [List.mem_flatMap]; exact ⟨q, hq, hid⟩)

/-- Helper: pointwise `eval_congr` over an argument list. -/
theorem map_eval_congr {tv₁ tv₂ : TermValuation TSig} (args : List (GTermPattern TSig))
    (h : ∀ id ∈ args.flatMap metas, tv₁ id = tv₂ id) :
    args.map (eval · tv₁) = args.map (eval · tv₂) :=
  List.map_congr_left fun q hq =>
    eval_congr q fun id hid => h id (List.mem_flatMap.mpr ⟨q, hq, hid⟩)

-- ----------------------------------------------------------------------------
-- Meta bounds
-- ----------------------------------------------------------------------------

/-- All meta IDs in this pattern are below the (exclusive) bound. -/
def metaLt (p : GTermPattern TSig) (bound : TermMetaId) : Prop :=
  ∀ id ∈ p.metas, id < bound

instance (p : GTermPattern TSig) (bound : TermMetaId) : Decidable (p.metaLt bound) :=
  List.decidableBAll _ p.metas

-- ----------------------------------------------------------------------------
-- Substitution
-- ----------------------------------------------------------------------------

@[simp] theorem subst_metaVar (σ : TermMetaId → GTermPattern TSig) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).subst σ = σ id := rfl

@[simp] theorem subst_fresh (σ : TermMetaId → GTermPattern TSig) (n : Nat) :
    (fresh n).subst σ = .fresh n := rfl

@[simp] theorem subst_const (σ : TermMetaId → GTermPattern TSig) (s : String) :
    (const s).subst σ = .const s := rfl

@[simp] theorem subst_func (σ : TermMetaId → GTermPattern TSig) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).subst σ = .func f (args.map (subst σ)) := by
  rw [show (func f args).subst σ = (func f args).eval σ from rfl, eval_func]; rfl

/-- Evaluating twice is evaluating once, at the composed valuation: for any two
substitutions, as for a substitution and a valuation (`eval_subst`). -/
theorem eval_eval {X : Type} (σ : V → GTerm TSig W) (τ : W → GTerm TSig X) :
    ∀ (p : GTerm TSig V), (p.eval σ).eval τ = p.eval (fun x => (σ x).eval τ) := by
  intro p
  induction p using GTerm.rec
    (motive_2 := fun ps => ∀ q ∈ ps, (q.eval σ).eval τ = q.eval (fun x => (σ x).eval τ)) with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [eval_func, List.map_map]
    congr 1
    exact List.map_congr_left fun q hq => ih q hq
  | nil q hq => nomatch hq
  | cons a as iha ihas q hq =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact iha
    · exact ihas q hq

/-- The key substitution lemma: evaluating a substituted pattern is evaluating
the original under the composed valuation. -/
theorem eval_subst (σ : TermMetaId → GTermPattern TSig) :
    ∀ (p : GTermPattern TSig) (tv : TermValuation TSig),
      (p.subst σ).eval tv = p.eval (fun id => (σ id).eval tv) := by
  intro p
  induction p using inductionOn with
  | metaVar id => intro tv; rfl
  | fresh n => intro tv; rfl
  | const s => intro tv; rfl
  | func f args ih =>
    intro tv
    simp only [subst_func, eval_func, List.map_map]
    congr 1
    exact List.map_congr_left fun q hq => ih q hq tv

-- ----------------------------------------------------------------------------
-- Syntactic pattern replacement (equation-directed rewriting of observations)
-- ----------------------------------------------------------------------------

mutual

/-- Replace every syntactic occurrence of `src` by `dst`. -/
def replaceP : GTermPattern TSig → GTermPattern TSig → GTermPattern TSig → GTermPattern TSig
  | p@(.func f args), src, dst =>
    if p = src then dst else .func f (replacePList args src dst)
  | p, src, dst => if p = src then dst else p

def replacePList : List (GTermPattern TSig) → GTermPattern TSig → GTermPattern TSig →
    List (GTermPattern TSig)
  | [], _, _ => []
  | p :: ps, src, dst => replaceP p src dst :: replacePList ps src dst

end

@[simp] theorem replacePList_eq (ps : List (GTermPattern TSig)) (src dst : GTermPattern TSig) :
    replacePList ps src dst = ps.map (replaceP · src dst) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [replacePList, ih]

/-- Replacing along an equation that holds under `tv` preserves evaluation. -/
theorem replaceP_eval {tv : TermValuation TSig} {src dst : GTermPattern TSig}
    (h : src.eval tv = dst.eval tv) :
    ∀ p : GTermPattern TSig, (p.replaceP src dst).eval tv = p.eval tv := by
  intro p
  induction p using inductionOn with
  | metaVar id =>
    by_cases hp : (metaVar id : GTermPattern TSig) = src
    · rw [show replaceP (.metaVar id) src dst = dst from by simp [replaceP, hp], ← h, ← hp]
    · rw [show replaceP (.metaVar id) src dst = .metaVar id from by simp [replaceP, hp]]
  | fresh n =>
    by_cases hp : (fresh n : GTermPattern TSig) = src
    · rw [show replaceP (.fresh n) src dst = dst from by simp [replaceP, hp], ← h, ← hp]
    · rw [show replaceP (.fresh n) src dst = .fresh n from by simp [replaceP, hp]]
  | const s =>
    by_cases hp : (const s : GTermPattern TSig) = src
    · rw [show replaceP (.const s) src dst = dst from by simp [replaceP, hp], ← h, ← hp]
    · rw [show replaceP (.const s) src dst = .const s from by simp [replaceP, hp]]
  | func f args ih =>
    by_cases hp : (func f args : GTermPattern TSig) = src
    · rw [show replaceP (.func f args) src dst = dst from by simp [replaceP, hp], ← h, ← hp]
    · rw [show replaceP (.func f args) src dst = .func f (replacePList args src dst) from by
        simp [replaceP, hp]]
      simp only [eval_func, replacePList_eq, List.map_map]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq

-- ----------------------------------------------------------------------------
-- Meta ID renaming (for source-local fresh metas, used by the backward kernel)
-- ----------------------------------------------------------------------------

-- ----------------------------------------------------------------------------
-- Well-formedness and printing
-- ----------------------------------------------------------------------------

@[simp] theorem wellFormed_fresh (n : Nat) :
    (fresh (TSig := TSig) (V := V) n).wellFormed = true := rfl

@[simp] theorem wellFormed_const (s : String) :
    (const (TSig := TSig) (V := V) s).wellFormed = true := rfl

@[simp] theorem constructorOnly_metaVar (id : V) :
    (metaVar (TSig := TSig) id).constructorOnly = true := rfl

@[simp] theorem constructorOnly_fresh (n : Nat) :
    (fresh (TSig := TSig) (V := V) n).constructorOnly = true := rfl

@[simp] theorem constructorOnly_const (s : String) :
    (const (TSig := TSig) (V := V) s).constructorOnly = true := rfl

@[simp] theorem constructorOnly_func (f : TSig.FunSym) (args : List (GTerm TSig V)) :
    (func f args).constructorOnly = (!TSig.isDestructor f && args.all constructorOnly) := by
  rw [show (func f args).constructorOnly
        = (!TSig.isDestructor f && constructorOnlyList args) from rfl,
      constructorOnlyList_eq]

mutual

/-- `occursIn sub p`: the pattern `sub` occurs (syntactically) as a subterm of
`p`.  Used to check subterm convergence of rewrite rules. -/
def occursIn (sub : GTermPattern TSig) : GTermPattern TSig → Bool
  | .func f args => decide (sub = .func f args) || occursInList sub args
  | p => decide (sub = p)

def occursInList (sub : GTermPattern TSig) : List (GTermPattern TSig) → Bool
  | [] => false
  | p :: ps => occursIn sub p || occursInList sub ps

end

mutual

def toString : GTermPattern TSig → String
  | .metaVar id => s!"?{natNumeral id.val}"
  | .fresh n => s!"~{natNumeral n}"
  | .const s => s!"${s}"
  | .func f args => s!"{TSig.funName f}({joinSep ", " (toStringList args)})"

def toStringList : List (GTermPattern TSig) → List String
  | [] => []
  | p :: ps => toString p :: toStringList ps

end

instance : ToString (GTermPattern TSig) := ⟨toString⟩

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (metaLt replaceP replacePList occursIn occursInList)
end GTerm

-- ----------------------------------------------------------------------------
-- A ground term as a pattern
-- ----------------------------------------------------------------------------

namespace GTerm

variable {TSig : GTermSignature}

mutual

/-- **A ground term as a pattern**: its names are the pattern's leaves and its applications the
pattern's, so that it has no metavariable and is the one pattern of its value
(`eval_toPattern`). -/
def toPattern : GTerm TSig → GTermPattern TSig
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func f (toPatternList args)

/-- `toPattern` of every term of the list. -/
def toPatternList : List (GTerm TSig) → List (GTermPattern TSig)
  | [] => []
  | t :: ts => toPattern t :: toPatternList ts

end

@[simp] theorem toPatternList_eq (ts : List (GTerm TSig)) :
    toPatternList ts = ts.map toPattern := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [toPatternList, ih]

@[simp] theorem toPattern_fresh (n : Nat) : (fresh (TSig := TSig) n).toPattern = .fresh n := rfl

@[simp] theorem toPattern_const (s : String) : (const (TSig := TSig) s).toPattern = .const s := rfl

@[simp] theorem toPattern_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (func f args).toPattern = .func f (args.map toPattern) := by
  rw [show (func f args).toPattern = .func f (toPatternList args) from rfl, toPatternList_eq]

/-- **A ground term's pattern evaluates to the term**, under every valuation. -/
@[simp] theorem eval_toPattern (t : GTerm TSig) (tv : TermValuation TSig) :
    t.toPattern.eval tv = t := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [toPattern_func, GTermPattern.eval_func, List.map_map]
    congr 1
    exact (List.map_congr_left fun a ha => ih a ha).trans (List.map_id' args)

/-- A ground term's pattern has no metavariable. -/
@[simp] theorem metas_toPattern (t : GTerm TSig) : t.toPattern.metas = [] := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [toPattern_func, GTermPattern.metas_func, List.flatMap_map, List.flatMap_eq_nil_iff]
    exact ih

/-- A substitution leaves a ground term's pattern as it is. -/
@[simp] theorem subst_toPattern (σ : TermMetaId → GTermPattern TSig) (t : GTerm TSig) :
    t.toPattern.subst σ = t.toPattern := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [toPattern_func, GTermPattern.subst_func, List.map_map]
    congr 1
    exact List.map_congr_left fun a ha => ih a ha

@[simp] theorem wellFormed_toPattern (t : GTerm TSig) :
    t.toPattern.wellFormed = t.wellFormed := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    rw [toPattern_func, GTermPattern.wellFormed_func,
      show (func f args).wellFormed = (args.length == TSig.funArity f && wellFormedList args)
        from rfl, List.length_map]
    congr 1
    induction args with
    | nil => rfl
    | cons a as iha =>
      simp only [List.map_cons, List.all_cons, wellFormedList,
        ih a List.mem_cons_self, iha fun b hb => ih b (List.mem_cons_of_mem _ hb)]

@[simp] theorem constructorOnly_toPattern (t : GTerm TSig) :
    t.toPattern.constructorOnly = t.constructorOnly := by
  induction t using inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    rw [toPattern_func, GTermPattern.constructorOnly_func,
      show (func f args).constructorOnly = (!TSig.isDestructor f && constructorOnlyList args)
        from rfl]
    congr 1
    induction args with
    | nil => rfl
    | cons a as iha =>
      simp only [List.map_cons, List.all_cons, constructorOnlyList,
        ih a List.mem_cons_self, iha fun b hb => ih b (List.mem_cons_of_mem _ hb)]

end GTerm

-- ============================================================================
-- Fact patterns
-- ============================================================================

namespace GFact

/-- Substitute the variables of the arguments by terms (`GTerm.subst`). -/
def subst {Sig : GProtocolSignature} {V W : Type} (σ : V → GTerm Sig.toGTermSignature W) :
    GFact Sig V → GFact Sig W
  | .In t => .In (t.subst σ)
  | .Out t => .Out (t.subst σ)
  | .Fr t => .Fr (t.subst σ)
  | .KD t => .KD (t.subst σ)
  | .KU t => .KU (t.subst σ)
  | .K t => .K (t.subst σ)
  | .ProtoFact s args => .ProtoFact s (args.map (·.subst σ))

end GFact

namespace GFactPattern

-- The constructors of a fact, under the pattern's names (`GFactPattern.In`, …).
export Tamalean.Spec.GFact (In Out Fr KD KU K ProtoFact)

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

/-- Embed a ground fact as a pattern (`GTerm.toPattern`). -/
@[no_expose] def ofFact : GFact Sig → GFactPattern Sig
  | .In t => .In t.toPattern
  | .Out t => .Out t.toPattern
  | .Fr t => .Fr t.toPattern
  | .KD t => .KD t.toPattern
  | .KU t => .KU t.toPattern
  | .K t => .K t.toPattern
  | .ProtoFact s args => .ProtoFact s (args.map GTerm.toPattern)

@[simp] theorem eval_ofFact (f : GFact Sig) (tv : Sig.TermValuation) :
    (ofFact f).eval tv = f := by
  cases f <;> simp [ofFact, eval, List.map_map, Function.comp_def]

/-- Whether a fact pattern is the textbook attacker's knowledge `K` (`GFact.isK`). -/
def isK : GFactPattern Sig → Bool
  | .K _ => true
  | _ => false

/-- An instance of a fact pattern is `K` exactly when the pattern is. -/
@[simp] theorem isK_eval (fp : GFactPattern Sig) (tv : Sig.TermValuation) :
    (fp.eval tv).isK = fp.isK := by
  cases fp <;> rfl

@[simp] theorem metas_In (t : Sig.GTermPattern) : (In t).metas = t.metas := rfl
@[simp] theorem metas_Out (t : Sig.GTermPattern) : (Out t).metas = t.metas := rfl
@[simp] theorem metas_Fr (t : Sig.GTermPattern) : (Fr t).metas = t.metas := rfl
@[simp] theorem metas_KD (t : Sig.GTermPattern) : (KD t).metas = t.metas := rfl
@[simp] theorem metas_KU (t : Sig.GTermPattern) : (KU t).metas = t.metas := rfl
@[simp] theorem metas_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).metas = args.flatMap GTerm.metas := rfl

/-- Evaluation only depends on the valuation's values at the pattern's metas. -/
theorem eval_congr {tv₁ tv₂ : Sig.TermValuation} (fp : GFactPattern Sig)
    (h : ∀ id ∈ fp.metas, tv₁ id = tv₂ id) : fp.eval tv₁ = fp.eval tv₂ := by
  cases fp with
  | In t => exact congrArg GFact.In (GTermPattern.eval_congr t h)
  | Out t => exact congrArg GFact.Out (GTermPattern.eval_congr t h)
  | Fr t => exact congrArg GFact.Fr (GTermPattern.eval_congr t h)
  | KD t => exact congrArg GFact.KD (GTermPattern.eval_congr t h)
  | KU t => exact congrArg GFact.KU (GTermPattern.eval_congr t h)
  | K t => exact congrArg GFact.K (GTermPattern.eval_congr t h)
  | ProtoFact s args =>
    exact congrArg (GFact.ProtoFact s) (GTermPattern.map_eval_congr args h)

/-- Replace every occurrence of one term subpattern in a fact pattern. -/
def replaceP (fp : GFactPattern Sig) (src dst : Sig.GTermPattern) : GFactPattern Sig :=
  match fp with
  | .In t => .In (GTermPattern.replaceP t src dst)
  | .Out t => .Out (GTermPattern.replaceP t src dst)
  | .Fr t => .Fr (GTermPattern.replaceP t src dst)
  | .KD t => .KD (GTermPattern.replaceP t src dst)
  | .KU t => .KU (GTermPattern.replaceP t src dst)
  | .K t => .K (GTermPattern.replaceP t src dst)
  | .ProtoFact s args => .ProtoFact s (args.map (GTermPattern.replaceP · src dst))

theorem eval_subst (σ : TermMetaId → Sig.GTermPattern) (fp : GFactPattern Sig)
    (tv : Sig.TermValuation) :
    (fp.subst σ).eval tv = fp.eval (fun id => (σ id).eval tv) := by
  cases fp <;> simp [subst, eval, List.map_map, GTermPattern.eval_subst]

@[simp] theorem wellFormed_In (t : Sig.GTermPattern) : (In t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_Out (t : Sig.GTermPattern) : (Out t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_Fr (t : Sig.GTermPattern) : (Fr t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_KD (t : Sig.GTermPattern) : (KD t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_KU (t : Sig.GTermPattern) : (KU t).wellFormed = t.wellFormed := rfl
@[simp] theorem wellFormed_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).wellFormed
      = (args.length == Sig.factArity s && args.all GTerm.wellFormed) := rfl

@[simp] theorem constructorOnly_In (t : Sig.GTermPattern) :
    (In t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_Out (t : Sig.GTermPattern) :
    (Out t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_Fr (t : Sig.GTermPattern) :
    (Fr t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_KD (t : Sig.GTermPattern) :
    (KD t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_KU (t : Sig.GTermPattern) :
    (KU t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_K (t : Sig.GTermPattern) :
    (K t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).constructorOnly = args.all GTerm.constructorOnly := rfl

def toString : GFactPattern Sig → String
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .K t => s!"K({t})"
  | .ProtoFact s args =>
    s!"{Sig.factName s}({joinSep ", " (args.map GTermPattern.toString)})"

instance : ToString (GFactPattern Sig) := ⟨toString⟩

end GFactPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GFact
export Tamalean.Spec.GFactPattern (ofFact replaceP)
end GFact

-- ============================================================================
-- Action patterns
-- ============================================================================

namespace GAction

/-- Substitute the variables of the arguments by terms (`GTerm.subst`). -/
def subst {Sig : GActionSignature} {V W : Type} (σ : V → GTerm Sig.toGTermSignature W) :
    GAction Sig V → GAction Sig W
  | .Fresh t => .Fresh (t.subst σ)
  | .K t => .K (t.subst σ)
  | .KU t => .KU (t.subst σ)
  | .ProtoAction a args => .ProtoAction a (args.map (·.subst σ))

end GAction

namespace GActionPattern

-- The constructors of an action, under the pattern's names (`GActionPattern.Fresh`, …).
export Tamalean.Spec.GAction (Fresh K KU ProtoAction)

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

variable {Sig : GActionSignature}

/-- Embed a ground action as a pattern (`GTerm.toPattern`). -/
@[no_expose] def ofAction : GAction Sig → GActionPattern Sig
  | .Fresh t => .Fresh t.toPattern
  | .K t => .K t.toPattern
  | .KU t => .KU t.toPattern
  | .ProtoAction a args => .ProtoAction a (args.map GTerm.toPattern)

@[simp] theorem eval_ofAction (a : GAction Sig) (tv : Sig.TermValuation) :
    (ofAction a).eval tv = a := by
  cases a <;> simp [ofAction, eval, List.map_map, Function.comp_def]

@[simp] theorem metas_Fresh (t : Sig.GTermPattern) : (Fresh t).metas = t.metas := rfl
@[simp] theorem metas_K (t : Sig.GTermPattern) : (K t).metas = t.metas := rfl
@[simp] theorem metas_KU (t : Sig.GTermPattern) : (KU t).metas = t.metas := rfl
@[simp] theorem metas_ProtoAction (a : Sig.ActionSym) (args : List Sig.GTermPattern) :
    (ProtoAction a args).metas = args.flatMap GTerm.metas := rfl

/-- Evaluation only depends on the valuation's values at the pattern's metas. -/
theorem eval_congr {tv₁ tv₂ : Sig.TermValuation} (ap : GActionPattern Sig)
    (h : ∀ id ∈ ap.metas, tv₁ id = tv₂ id) : ap.eval tv₁ = ap.eval tv₂ := by
  cases ap with
  | Fresh t => exact congrArg GAction.Fresh (GTermPattern.eval_congr t h)
  | K t => exact congrArg GAction.K (GTermPattern.eval_congr t h)
  | KU t => exact congrArg GAction.KU (GTermPattern.eval_congr t h)
  | ProtoAction a args =>
    exact congrArg (GAction.ProtoAction a) (GTermPattern.map_eval_congr args h)

theorem eval_subst (σ : TermMetaId → Sig.GTermPattern) (ap : GActionPattern Sig)
    (tv : Sig.TermValuation) :
    (ap.subst σ).eval tv = ap.eval (fun id => (σ id).eval tv) := by
  cases ap <;> simp [subst, eval, List.map_map, GTermPattern.eval_subst]

/-- Replace every syntactic occurrence of `src` by `dst` in the argument terms. -/
def replaceP (ap : GActionPattern Sig) (src dst : Sig.GTermPattern) : GActionPattern Sig :=
  match ap with
  | .Fresh t => .Fresh (GTermPattern.replaceP t src dst)
  | .K t => .K (GTermPattern.replaceP t src dst)
  | .KU t => .KU (GTermPattern.replaceP t src dst)
  | .ProtoAction a args => .ProtoAction a (args.map (GTermPattern.replaceP · src dst))

/-- Replacing along an equation that holds under `tv` preserves evaluation. -/
theorem replaceP_eval {tv : Sig.TermValuation} {src dst : Sig.GTermPattern}
    (h : src.eval tv = dst.eval tv) (ap : GActionPattern Sig) :
    (ap.replaceP src dst).eval tv = ap.eval tv := by
  cases ap <;> simp [replaceP, eval, List.map_map, Function.comp_def,
    GTermPattern.replaceP_eval h]

@[simp] theorem constructorOnly_Fresh (t : Sig.GTermPattern) :
    (Fresh t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_K (t : Sig.GTermPattern) :
    (K t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_KU (t : Sig.GTermPattern) :
    (KU t).constructorOnly = t.constructorOnly := rfl
@[simp] theorem constructorOnly_ProtoAction (a : Sig.ActionSym) (args : List Sig.GTermPattern) :
    (ProtoAction a args).constructorOnly = args.all GTerm.constructorOnly := rfl

/-- Printed as `GAction.toString` prints actions: the built-in `Fresh` as `FreshBuiltin(t)`. -/
def toString : GActionPattern Sig → String
  | .Fresh t => s!"FreshBuiltin({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .ProtoAction a args =>
    s!"{Sig.actionName a}({joinSep ", " (args.map GTermPattern.toString)})"

instance : ToString (GActionPattern Sig) := ⟨toString⟩

end GActionPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GAction
export Tamalean.Spec.GActionPattern (ofAction replaceP)
end GAction

end Tamalean.Spec
