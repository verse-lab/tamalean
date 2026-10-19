import Tamalean.Engine.Proof.Invariants.InvariantCover
import Tamalean.Engine.Proof.Invariants.KuLog
import Tamalean.Engine.Theory.DestructorLayer

/-!
# Where a keyed term comes from, derived from the rules

A signed protocol message `sign(m, k)` is attacker knowledge only if an honest role sent it, or
the attacker built it, knowing `m` and the key `k`.  Tamarin's precomputed sources leave such a
message partially deconstructed when a role echoes a part it received (Alice's `Y` in
`dh.spthy`), and the model resolves that with a protocol-specific sources lemma, `types`, which
Tamarin proves by induction over the trace.  This file derives a source that plays the same
role from the rules, for any binary keyed symbol `sym` (key in the second position) and any
model whose rules pass a decidable check:

  if `sym(m, k)` is attacker knowledge after `q` steps, then before `q` the attacker received an
  honest output `Out(sym(m, k))`, or he built `sym(m, k)` by a step of Tamarin's construction
  rule for `sym`, `[KU(m), KU(k)] → KU(sym(m, k))` (`source`).

**The cases record how the attacker gets the keyed term**, so that a trace can be built from a
leaf they solved.  The honest case records the derivation that receives the output and, for
`KU`, lifts it (`extractLift []`, `extract []` for `KD`), and the receipt's conclusion
`KD(sym(m, k))`.  The construction case of `KU` records the derivation `construct` and the step
of the construction rule at `m` and `k`.  The construction case of `KD` records no derivation:
the attacker built the term, so its `KD` comes from an output that echoes it, and the case does
not name that output.  The certificate proves every recorded conclusion and step.

## The invariant

`origin` proves, by `KnowledgeInvariant.knowledge_induction_steps`, that whatever the attacker
knows that contains `sym(m, k)` makes the source hold.  The attacker's cases are generic:

* **construction** at an argument-wise head: the constructed term is `sym(m, k)` itself, built
  by that step, or the term sits in an argument; at a head of the equational builtin it sits in
  an argument by the carrier's alien law (`Carrier.alien`);
* **deconstruction**: a destructor rule projects a variable reached from its carrier through
  argument-wise heads (`axiomOK`), so the result is a subterm of the carrier;
* **theory deconstruction**, as construction at a theory head;
* **atoms** contain no application.

The protocol's case is the network receipt of an `Out(t)`: a check on the rules (`ruleOK`)
walks every output pattern, through argument-wise and theory heads, and asks that each
metavariable under which `sym(m, k)` could sit be **safe** (`safe`): received inside an `In`
premise (so known before the step: induction), or free of `sym` altogether.  The output may be
`sym(…)` itself at the root, which is the honest case: the step of `irecv` received it, and
concluded its `KD`; `sym` below the root is rejected.

Which metavariables are free of `sym` is itself an invariant of every reachable state, one class
per protocol-fact position: an instance of `InvariantCover` with the classes `free` and `top`
(`domain`), checked by `coverCheck` against a table the untrusted `leastTable` computes.  Fresh
names, public names, and applications of other symbols to free terms (at argument-wise heads or
the builtin's) are free.

Everything the model supplies is decided (`Checked`); nothing here is a proof about a protocol.

The proofs about these definitions are in `KeyedOriginSound.lean`, and that the cases record
their steps in `KeyedOriginExact.lean`.
-/

namespace Tamalean.Core.KeyedOrigin

open Tamalean.Core Tamalean.Core.KnowledgeInvariant Tamalean.Core.InvariantCover

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The view and the carrier -/

/-- What the analysis reads off a model: the keyed symbol, the heads at which the carrier is
argument-wise, and the heads of the equational builtin. -/
structure View (Sig : GProtocolSignature) where
  sym : Sig.FunSym
  argw : Sig.FunSym → Bool
  thy : Sig.FunSym → Bool

/-- What the analysis needs of a carrier. -/
structure Carrier (T : GTheory Sig) (V : View Sig) : Prop where
  argw : ∀ f, V.argw f = true → ∀ as : List Sig.GTerm,
    T.normTerm (.func f as) = .func f (as.map T.normTerm)
  alien : ∀ f, V.thy f = true → ∀ (as bs : List Sig.GTerm),
    (GTerm.func V.sym bs).IsSubterm (T.normTerm (.func f as)) →
      ∃ a ∈ as, (GTerm.func V.sym bs).IsSubterm (T.normTerm a)
  sym_argw : V.argw V.sym = true
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c

variable {T : GTheory Sig} {V : View Sig}

/-! ## The classes of the position table -/

/-- The classes: nothing, free of `sym`, anything. -/
inductive SF | bot | free | top deriving DecidableEq, Repr, Inhabited

def SF.le : SF → SF → Bool
  | .bot, _ => true
  | .free, .free | .free, .top => true
  | .top, .top => true
  | _, _ => false

def SF.meet : SF → SF → SF
  | .bot, _ | _, .bot => .bot
  | .free, _ | _, .free => .free
  | .top, .top => .top

def SF.join : SF → SF → SF
  | .bot, a | a, .bot => a
  | .top, _ | _, .top => .top
  | .free, .free => .free

/-- Free when every class is, `bot` when one is. -/
def allFree (vs : List SF) : SF :=
  if vs.any (· = .bot) then .bot else if vs.all (· = .free) then .free else .top

variable (V)

mutual
/-- The class of a pattern, from its metavariables' classes. -/
def sv (env : TermMetaId → SF) : Sig.GTermPattern → SF
  | .metaVar m => env m
  | .concrete (.const _) => .free
  | .concrete (.fresh _) => .free
  | .concrete (.func _ _) => .top
  | .func f ps =>
      if f = V.sym then .top
      else if V.argw f || V.thy f then allFree (svL env ps) else .top
def svL (env : TermMetaId → SF) : List Sig.GTermPattern → List SF
  | [] => []
  | p :: ps => sv env p :: svL env ps
end

mutual
/-- What a premise's class says about its metavariables: a free term is free all the way down
its argument-wise heads. -/
def sdec (a : SF) : Sig.GTermPattern → List (TermMetaId × SF)
  | .metaVar m => [(m, a)]
  | .concrete _ => []
  | .func f ps => if a = .free && V.argw f then sdecL ps else []
def sdecL : List Sig.GTermPattern → List (TermMetaId × SF)
  | [] => []
  | p :: ps => sdec .free p ++ sdecL ps
end

/-- The domain: attacker knowledge is `top`, fresh and public names are `free`. -/
def domain : CoverDomain Sig SF where
  top := .top
  bot := .bot
  le := SF.le
  meet := SF.meet
  join := SF.join
  know := .top
  pubC := .free
  frIn := .free
  frOut := .free
  eval := fun env p => sv V env p
  dec := fun p a => sdec V a p

variable {V}

/-! ## The check on the rules -/

variable (V)

mutual
/-- `x` is reached in the pattern through argument-wise heads only. -/
def reach (x : TermMetaId) : Sig.GTermPattern → Bool
  | .metaVar y => decide (y = x)
  | .concrete _ => false
  | .func f ps => V.argw f && reachL x ps
def reachL (x : TermMetaId) : List Sig.GTermPattern → Bool
  | [] => false
  | p :: ps => reach x p || reachL x ps
end

/-- A metavariable of rule `R` is **safe**: its value was received inside an `In` premise,
through argument-wise heads, or it is free of `sym` by the table `P`. -/
def safe (P : PosTable Sig SF) (R : GLawfulProtocolRule Sig) (x : TermMetaId) : Bool :=
  R.rule.premises.any (fun F => match F with
    | .In p => reach V x p
    | _ => false) ||
  decide (envOf (domain V) [] P R x = .free)

mutual
/-- Every place where `sym(…)` can sit in the normal form of the pattern is under a safe
metavariable: `sym` itself does not occur, heads are argument-wise or of the builtin, and
concrete subterms are atoms. -/
def inner (sf : TermMetaId → Bool) : Sig.GTermPattern → Bool
  | .metaVar x => sf x
  | .concrete (.const _) => true
  | .concrete (.fresh _) => true
  | .concrete (.func _ _) => false
  | .func f ps => !decide (f = V.sym) && (V.argw f || V.thy f) && innerL sf ps
def innerL (sf : TermMetaId → Bool) : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => inner sf p && innerL sf ps
end

/-- An output pattern passes: it is `sym(…)` at its root (the honest case), whose arguments
pass `inner`, or it passes `inner` itself. -/
def outOK (sf : TermMetaId → Bool) : Sig.GTermPattern → Bool
  | .func f ps => if f = V.sym then innerL V sf ps else inner V sf (.func f ps)
  | p => inner V sf p

/-- Every output of a protocol rule passes. -/
def ruleOK (P : PosTable Sig SF) (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F => match F with
    | .Out p => outOK V (safe V P R) p
    | _ => true

/-- A destructor rule projects a variable reached from a carrier argument through
argument-wise heads, and from the carrier of each of its destruction rules below the root
(`AttackerRules.pathDestructions`, none for every builtin's equation). -/
def axiomOK (ax : GLawfulRewriteRule Sig.toGTermSignature) : Bool :=
  match ax.rule.rhs with
  | .metaVar x => (ax.rule.args.any fun c => ax.rule.rhs.occursIn c && reach V x c) &&
      (AttackerRules.pathDestructions Sig ax.rule).all fun d => reach V x d.carrier
  | _ => false

variable {V}

/-! ## The invariant -/

/-- Everything the analysis needs of a model, each part decided. -/
structure Checked (V : View Sig) (registry : GRuleRegistry Sig) (thys : List Sig.FunSym)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (P : PosTable Sig SF) : Prop where
  std : registry.StandardWith thys
  split : ProtocolSplit registry axioms ps thys
  carrier : Carrier registry.theory V
  funs : ∀ f, Sig.isDestructor f = false → V.argw f = true ∨ V.thy f = true
  thys_ok : thys.all (fun f => V.thy f || (V.argw f && !decide (f = V.sym))) = true
  axioms_ok : axioms.all (axiomOK V) = true
  frFromFresh : registry.frFromFresh
  table : coverCheck (domain V) [] P registry.rules = true
  outs : ps.all (ruleOK V P) = true

section Origin

variable {registry : GRuleRegistry Sig} {thys : List Sig.FunSym}
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {P : PosTable Sig SF}

/-! ## Packaged as source refinements -/

/-- The case of an honest output of the keyed term, with the derivation `d`: the attacker
received the output `Out(sym(m, k))`.  The receipt (`irecv`) concludes `KD(sym(m, k))`, which
the case records (`pathSteps` of the empty path). -/
def sentCase (sym : Sig.FunSym) (m k : Sig.GTermPattern) (d : DerivationShape) :
    FactSourceCase Sig :=
  { description := "sent by an honest role"
    ingredientFacts := [.Out (.func sym [m, k])]
    derivation := some d
    concluded := pathSteps (.func sym [m, k]) [] }

/-- The case of a keyed term the attacker built from its message and its key, for `KD`: the
ingredients `KU(m)` and `KU(k)`.  It records no derivation.  The attacker built the term, so a
`KD` of it comes from an output that echoes it, and the case does not name that output. -/
def builtCaseKD (m k : Sig.GTermPattern) : FactSourceCase Sig :=
  { description := "built from its message and key", ingredientFacts := [.KU m, .KU k] }

/-- The case of a keyed term the attacker built from its message and its key, for `KU`: the
ingredients `KU(m)` and `KU(k)`, and the step of Tamarin's construction rule for `sym`
(`AttackerRules.kuApplyLawful`) at `m` and `k`, which the case records (`built`). -/
def builtCaseKU (sym : Sig.FunSym) (m k : Sig.GTermPattern) : FactSourceCase Sig :=
  { builtCaseKD m k with
    derivation := some .construct
    built := some ⟨AttackerRules.kuApplyLawful Sig sym, [m, k]⟩ }

/-- The cases of `KU(sym(m, k))`: an honest output of the keyed term, received and lifted to
`KU` (`extractLift []`), or built by the attacker from its message and its key. -/
def casesKU (sym : Sig.FunSym) (m k : Sig.GTermPattern) : List (FactSourceCase Sig) :=
  [sentCase sym m k (.extractLift []), builtCaseKU sym m k]

/-- The cases of `KD(sym(m, k))`: an honest output of the keyed term, received (`extract []`),
or built by the attacker from its message and its key (`builtCaseKD`, without a derivation). -/
def casesKD (sym : Sig.FunSym) (m k : Sig.GTermPattern) : List (FactSourceCase Sig) :=
  [sentCase sym m k (.extract []), builtCaseKD m k]

/-- The refined sources of `KU(sym(m, k))`. -/
def refinedKU (_hk : Checked V registry thys axioms ps P) (m k : Sig.GTermPattern) :
    RefinedSources registry (.KU (.func V.sym [m, k])) where
  alternatives := fun _ _ => some (casesKU V.sym m k)

/-- The refined sources of `KD(sym(m, k))`. -/
def refinedKD (_hk : Checked V registry thys axioms ps P) (m k : Sig.GTermPattern) :
    RefinedSources registry (.KD (.func V.sym [m, k])) where
  alternatives := fun _ _ => some (casesKD V.sym m k)

abbrev mv (i : Nat) : Sig.GTermPattern := .metaVar ⟨i⟩

/-- The refinement schema for `KU(sym(?0, ?1))`.  The query it gives the refinement is the
pattern under the matcher's substitution, unfolded (`GTermPattern.substList`), so that a proof
about the refinement needs no cast. -/
def originKU (hk : Checked V registry thys axioms ps P) : SourceRefinement registry where
  pattern := .KU (.func V.sym [mv 0, mv 1])
  sourcesFor := fun σ =>
    { registry.rawSources (.KU (.func V.sym (GTermPattern.substList σ.toSubst [mv 0, mv 1])))
      with refined := some (refinedKU hk (σ.toSubst ⟨0⟩) (σ.toSubst ⟨1⟩)) }

/-- The refinement schema for `KD(sym(?0, ?1))`, as `originKU`. -/
def originKD (hk : Checked V registry thys axioms ps P) : SourceRefinement registry where
  pattern := .KD (.func V.sym [mv 0, mv 1])
  sourcesFor := fun σ =>
    { registry.rawSources (.KD (.func V.sym (GTermPattern.substList σ.toSubst [mv 0, mv 1])))
      with refined := some (refinedKD hk (σ.toSubst ⟨0⟩) (σ.toSubst ⟨1⟩)) }

/-- **The keyed-origin sources** of a checked model: `KU` and `KD` of `sym(?0, ?1)`. -/
def sources (hk : Checked V registry thys axioms ps P) : List (SourceRefinement registry) :=
  [originKU hk, originKD hk]

end Origin

end Tamalean.Core.KeyedOrigin
