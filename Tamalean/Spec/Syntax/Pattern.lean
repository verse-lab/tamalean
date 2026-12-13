module

public import Tamalean.Spec.Syntax.Signature

/-!
# Patterns and their instantiation

Term, fact and action patterns over metavariables (`GTermPattern`, `GFactPattern`,
`GActionPattern`), their value at a valuation (`eval`), their substitution (`subst`), their
metavariables (`metas`), and the two checks rule validity reads (`wellFormed`,
`constructorOnly`).  Moved from `Engine/Syntax/Pattern.lean`, which keeps the rest.
-/

@[expose] public section

namespace Tamalean.Core

/-- Opaque ID for term meta variables.  A distinct type (not `Nat`) to prevent
mix-ups with trace-step indices and their meta variables. -/
structure TermMetaId where
  val : Nat
  deriving DecidableEq, Repr, Hashable, Ord

-- `==` on TermMetaId goes through `DecidableEq`, which is lawful.
instance : LawfulBEq TermMetaId where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp

/-- Assignment of term meta variables to ground terms. -/
abbrev TermValuation (TSig : GTermSignature) := TermMetaId → GTerm TSig

/-- A term with meta variables at the leaves: mirrors `GTerm` plus `metaVar`.  Its other leaves
are the names: a fresh name (`fresh n`, `~n`) and a public name (`const s`, `'s'`). -/
inductive GTermPattern (TSig : GTermSignature) where
  | metaVar : TermMetaId → GTermPattern TSig
  | fresh : Nat → GTermPattern TSig
  | const : String → GTermPattern TSig
  | func : (f : TSig.FunSym) → (args : List (GTermPattern TSig)) → GTermPattern TSig

namespace GTermPattern

variable {TSig : GTermSignature}

-- `deriving DecidableEq` does not support nested inductives; write it manually
-- as mutual recursion with list equality (kernel-reduces, so `decide` works).
mutual

def decEq : (a b : GTermPattern TSig) → Decidable (a = b)
  | .metaVar i, .metaVar j =>
    if h : i = j then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .fresh n, .fresh m =>
    if h : n = m then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .const s, .const s' =>
    if h : s = s' then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .func f args, .func g bs =>
    if hf : f = g then
      match decEqList args bs with
      | isTrue hl => isTrue (by rw [hf, hl])
      | isFalse hl => isFalse (fun heq => by injection heq; contradiction)
    else isFalse (fun heq => by injection heq; contradiction)
  | .metaVar _, .fresh _ => isFalse (fun h => nomatch h)
  | .metaVar _, .const _ => isFalse (fun h => nomatch h)
  | .metaVar _, .func _ _ => isFalse (fun h => nomatch h)
  | .fresh _, .metaVar _ => isFalse (fun h => nomatch h)
  | .fresh _, .const _ => isFalse (fun h => nomatch h)
  | .fresh _, .func _ _ => isFalse (fun h => nomatch h)
  | .const _, .metaVar _ => isFalse (fun h => nomatch h)
  | .const _, .fresh _ => isFalse (fun h => nomatch h)
  | .const _, .func _ _ => isFalse (fun h => nomatch h)
  | .func _ _, .metaVar _ => isFalse (fun h => nomatch h)
  | .func _ _, .fresh _ => isFalse (fun h => nomatch h)
  | .func _ _, .const _ => isFalse (fun h => nomatch h)

def decEqList : (as bs : List (GTermPattern TSig)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match decEq a b, decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (fun heq => by injection heq; contradiction)
    | _, isFalse h2 => isFalse (fun heq => by injection heq; contradiction)
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)

end

instance : DecidableEq (GTermPattern TSig) := decEq

mutual

def eval : GTermPattern TSig → TermValuation TSig → GTerm TSig
  | .metaVar id, tv => tv id
  | .fresh n, _ => .fresh n
  | .const s, _ => .const s
  | .func f args, tv => .func f (evalList args tv)

def evalList : List (GTermPattern TSig) → TermValuation TSig → List (GTerm TSig)
  | [], _ => []
  | p :: ps, tv => eval p tv :: evalList ps tv

end

mutual

def metas : GTermPattern TSig → List TermMetaId
  | .metaVar id => [id]
  | .fresh _ | .const _ => []
  | .func _ args => metasList args

def metasList : List (GTermPattern TSig) → List TermMetaId
  | [] => []
  | p :: ps => metas p ++ metasList ps

end

@[simp] theorem metasList_eq (ps : List (GTermPattern TSig)) :
    metasList ps = ps.flatMap metas := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [metasList, ih]

@[simp] theorem metas_metaVar (id : TermMetaId) :
    (metaVar (TSig := TSig) id).metas = [id] := rfl

@[simp] theorem metas_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).metas = args.flatMap metas := by
  rw [show (func f args).metas = metasList args from rfl, metasList_eq]

mutual

/-- Substitute meta variables by patterns. -/
def subst (σ : TermMetaId → GTermPattern TSig) : GTermPattern TSig → GTermPattern TSig
  | .metaVar id => σ id
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func f (substList σ args)

def substList (σ : TermMetaId → GTermPattern TSig) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => subst σ p :: substList σ ps

end

mutual

/-- Every function symbol is applied to the declared number of arguments. -/
def wellFormed : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => args.length == TSig.funArity f && wellFormedList args

def wellFormedList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => wellFormed p && wellFormedList ps

end

@[simp] theorem wellFormedList_eq (ps : List (GTermPattern TSig)) :
    wellFormedList ps = ps.all wellFormed := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [wellFormedList, ih]

@[simp] theorem wellFormed_metaVar (id : TermMetaId) :
    (metaVar (TSig := TSig) id).wellFormed = true := rfl

@[simp] theorem wellFormed_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).wellFormed = (args.length == TSig.funArity f && args.all wellFormed) := by
  rw [show (func f args).wellFormed
        = (args.length == TSig.funArity f && wellFormedList args) from rfl,
      wellFormedList_eq]

mutual

/-- No destructor symbol occurs anywhere in the pattern (it cannot match or
produce a "stuck" destructor application).  See `GTermSignature.isDestructor`
for the stage-1 no-stuck-terms limitation this enforces. -/
def constructorOnly : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => !TSig.isDestructor f && constructorOnlyList args

def constructorOnlyList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => constructorOnly p && constructorOnlyList ps

end

end GTermPattern

/-- The action signature's term-pattern type. -/
abbrev GActionSignature.GTermPattern (Sig : GActionSignature) : Type :=
  Tamalean.Core.GTermPattern Sig.toGTermSignature

/-- The action signature's term-valuation type. -/
abbrev GActionSignature.TermValuation (Sig : GActionSignature) : Type :=
  Tamalean.Core.TermValuation Sig.toGTermSignature

/-- The protocol's term-pattern type. -/
abbrev GProtocolSignature.GTermPattern (Sig : GProtocolSignature) : Type :=
  Sig.toGActionSignature.GTermPattern

/-- The protocol's term-valuation type. -/
abbrev GProtocolSignature.TermValuation (Sig : GProtocolSignature) : Type :=
  Sig.toGActionSignature.TermValuation

/-- A fact with pattern arguments: mirrors `GFact`. -/
inductive GFactPattern (Sig : GProtocolSignature) where
  | In : Sig.GTermPattern → GFactPattern Sig
  | Out : Sig.GTermPattern → GFactPattern Sig
  | Fr : Sig.GTermPattern → GFactPattern Sig
  | KD : Sig.GTermPattern → GFactPattern Sig
  | KU : Sig.GTermPattern → GFactPattern Sig
  /-- The textbook attacker's knowledge (`GFact.K`). -/
  | K : Sig.GTermPattern → GFactPattern Sig
  | ProtoFact : (s : Sig.FactSym) → (args : List Sig.GTermPattern) → GFactPattern Sig
  deriving DecidableEq

namespace GFactPattern

variable {Sig : GProtocolSignature}

def eval (fp : GFactPattern Sig) (tv : Sig.TermValuation) : GFact Sig :=
  match fp with
  | .In t => .In (t.eval tv)
  | .Out t => .Out (t.eval tv)
  | .Fr t => .Fr (t.eval tv)
  | .KD t => .KD (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .K t => .K (t.eval tv)
  | .ProtoFact s args => .ProtoFact s (args.map (·.eval tv))

def metas : GFactPattern Sig → List TermMetaId
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.metas
  | .ProtoFact _ args => args.flatMap GTermPattern.metas

@[simp] theorem metas_K (t : Sig.GTermPattern) : (K t).metas = t.metas := rfl

def subst (σ : TermMetaId → Sig.GTermPattern) : GFactPattern Sig → GFactPattern Sig
  | .In t => .In (t.subst σ)
  | .Out t => .Out (t.subst σ)
  | .Fr t => .Fr (t.subst σ)
  | .KD t => .KD (t.subst σ)
  | .KU t => .KU (t.subst σ)
  | .K t => .K (t.subst σ)
  | .ProtoFact s args => .ProtoFact s (args.map (·.subst σ))

/-- Fact symbols applied to the declared number of arguments, with all argument
patterns themselves well-formed. -/
def wellFormed : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.wellFormed
  | .ProtoFact s args =>
    args.length == Sig.factArity s && args.all GTermPattern.wellFormed

@[simp] theorem wellFormed_K (t : Sig.GTermPattern) : (K t).wellFormed = t.wellFormed := rfl

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.constructorOnly
  | .ProtoFact _ args => args.all GTermPattern.constructorOnly

end GFactPattern

/-- An action fact with pattern arguments: mirrors `GAction`. -/
inductive GActionPattern (Sig : GActionSignature) where
  /-- The built-in freshness action (`GAction.Fresh`), logged by the attacker's `fr` rule. -/
  | Fresh : Sig.GTermPattern → GActionPattern Sig
  | K : Sig.GTermPattern → GActionPattern Sig
  | KU : Sig.GTermPattern → GActionPattern Sig
  | ProtoAction : (a : Sig.ActionSym) → (args : List Sig.GTermPattern) → GActionPattern Sig
  deriving DecidableEq

namespace GActionPattern

variable {Sig : GActionSignature}

def eval (ap : GActionPattern Sig) (tv : Sig.TermValuation) : GAction Sig :=
  match ap with
  | .Fresh t => .Fresh (t.eval tv)
  | .K t => .K (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .ProtoAction a args => .ProtoAction a (args.map (·.eval tv))

def metas : GActionPattern Sig → List TermMetaId
  | .Fresh t | .K t | .KU t => t.metas
  | .ProtoAction _ args => args.flatMap GTermPattern.metas

def subst (σ : TermMetaId → Sig.GTermPattern) : GActionPattern Sig → GActionPattern Sig
  | .Fresh t => .Fresh (t.subst σ)
  | .K t => .K (t.subst σ)
  | .KU t => .KU (t.subst σ)
  | .ProtoAction a args => .ProtoAction a (args.map (·.subst σ))

/-- Action symbols applied to the declared number of arguments, with all
argument patterns themselves well-formed. -/
def wellFormed : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.wellFormed
  | .ProtoAction a args =>
    args.length == Sig.actionArity a && args.all GTermPattern.wellFormed

/-- No destructor symbol occurs in any argument (no "stuck" terms). -/
def constructorOnly : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.constructorOnly
  | .ProtoAction _ args => args.all GTermPattern.constructorOnly

end GActionPattern

end Tamalean.Core
