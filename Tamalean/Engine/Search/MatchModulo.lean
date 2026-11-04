module

public import Tamalean.Engine.Proof.Checker.Instantiate

/-!
# Matching a guard modulo the theory, for the search

Tamarin instantiates a guarded formula with every matcher of its guard against the constraint
system's actions: `impliedFormulas` (`Theory/Constraint/System.hs`), called by the simplifier's
`S_∀` step `insertImpliedFormulas` (`Theory/Constraint/Solver/Simplify.hs`).  The guard's
actions are matched one after another, each with the substitution found so far applied
(`candidateSubsts`), by `matchAction` (`Theory/Constraint/System/Guarded.hs`), which matches
**modulo AC**: `solveMatchLTerm` (`Term/Unification.hs`) first runs a free matcher
(`matchRaw`), and as soon as that meets an AC or C symbol (`ACProblem`) it sends the whole
matching problem to Maude (`matchViaMaude`), which returns every matcher modulo AC.  The rest
of the theory needs no matching of its own, because Tamarin keeps the constraint system in
normal form for the theory's rewrite rules: `('g'^x)^y` is only ever present as `'g'^(x*y)`.

The search does the same over its own representation, whose contexts keep definitions as
equations and terms unnormalized.  When an observation does not match a guard syntactically
(`matchActionPat`), or matches it only in a way the rest of the guard rejects,
`matchActModE` substitutes the context's definitions into both (`resolveAct`, where Tamarin
applies its substitutions eagerly), applies the bindings found so far to the guard, normalizes
both with the theory's normalizer (Tamarin's normal forms), and matches modulo AC
(`matchModAC`, Tamarin's Maude matching): congruently at every symbol but the AC ones.  At an
AC symbol the pattern's elements that are not unbound variables are matched against distinct
elements of the subject, a variable bound meanwhile takes its value's elements, and the
unbound variables share the rest, each taking at least one.  A second occurrence of a variable
is compared with its value modulo the theory (`openEq`), where Tamarin compares AC-normal
forms.

Open terms are normalized as the checker compares them (`openEq`): each metavariable becomes a
fresh atom above every atom the terms compared mention, and is read back afterwards
(`normPatAt`).  The two terms matched are normalized at one offset, so two terms equal modulo
the theory (`openEq`) have one normal form whatever the normalizer (its law `freshSubstStable`);
at two offsets they would have one only where the normalizer commutes with shifting its atoms.
The saturation normalizes each observation once, at an offset above every fresh atom of the
context's formulas (`formulaFreshCeil`), and each guard instance at the same offset; an equation
guard's two sides are normalized at the offset above both.  The AC
symbols are the theory's own, found by probing its normalizer on three distinct atoms
(`acSymbols`): the binary symbols whose applications to atoms it identifies up to argument
order and grouping, `mult` for the DH group and `⊕` for xor.  The probe assumes that a symbol
that behaves so on atoms is associative and commutative (every AC symbol of Tamarin's builtin
theories is), and it finds only AC symbols: a symbol that is commutative but not associative,
such as the bilinear pairing's `em` (a C symbol, which Tamarin also hands to Maude), is matched
positionally, so a matcher that needs its arguments swapped is missed.

The search uses this only under a carrier that is not constructor-structural.  A
constructor-structural carrier (the free theory, or destructors over it) normalizes every
destructor-free term to itself, and every term the checker sees is destructor-free, so there
syntactic matching already is matching modulo the theory.

Nothing here is trusted.  An instance the search proposes is checked by `instantiateE`, whose
atom valuation compares the instantiated guard with the observation modulo the theory
(`atomEquiv`, `actOpenEq`): a wrong matcher is a rejected instance, a missed one an instance
the search does not take.  Like Tamarin's matching modulo AC on normal forms, it is not
complete modulo the whole theory: a variable is never bound to a unit (`x ⊕ y` does not match a
single atom with `y = zero`), and a cancellation is never undone (`x ⊕ a` does not match `b`
with `x = a ⊕ b`).  Unlike Maude, it also gives up, returning no matchers, in two cases:
* an AC pattern that repeats an unbound variable (`x * x`);
* an AC pattern whose `k` unbound variables would share the subject's remaining `r` elements in
  more than `dealCap` ways (`k ^ r`), where the matcher is `capped`.  It is capped everywhere but
  in the search's last tier (`backstopMoves`).  Spines and depths are bounded by the size of the terms (`patSize`), so no term is
too long or too deep to be matched.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Normal forms of open terms -/

mutual

/-- Read a normalized encoding back as a pattern: a fresh atom at or above `off` is the
metavariable it encodes (`GTermPattern.encodeMetas`). -/
def decodeMetas (off : Nat) : Sig.GTerm → Sig.GTermPattern
  | .fresh k => if off ≤ k then .metaVar ⟨k - off⟩ else .fresh k
  | .const c => .const c
  | .func f args => .func f (decodeMetasList off args)

def decodeMetasList (off : Nat) : List Sig.GTerm → List Sig.GTermPattern
  | [] => []
  | t :: ts => decodeMetas off t :: decodeMetasList off ts

end

/-- **The normal form of an open pattern at the offset `off`**: its metavariables encoded as fresh
atoms from `off` up, normalized, and read back.  The offset is above every atom the pattern
mentions. -/
def normPatAt (T : GTheory Sig) (off : Nat) (p : Sig.GTermPattern) : Sig.GTermPattern :=
  decodeMetas off (T.normTerm (p.encodeMetas off))

/-- The normal form of an open pattern at its own offset, just above every atom it mentions. -/
def normPat (T : GTheory Sig) (p : Sig.GTermPattern) : Sig.GTermPattern :=
  normPatAt T p.freshCeil p

/-- `normPatAt` at every argument of an action. -/
def normActPat (T : GTheory Sig) (off : Nat) : GActionPattern Sig → GActionPattern Sig
  | .Fresh t => .Fresh (normPatAt T off t)
  | .K t => .K (normPatAt T off t)
  | .KU t => .KU (normPatAt T off t)
  | .ProtoAction a args => .ProtoAction a (args.map (normPatAt T off))

/-- The offset above every fresh atom of an action pattern. -/
def actFreshCeil : GActionPattern Sig → Nat
  | .Fresh t | .K t | .KU t => t.freshCeil
  | .ProtoAction _ args => GTermPattern.freshCeilList args

/-- The offset above every fresh atom of a formula: of its actions and of its equations. -/
def formulaFreshCeil : NNFFormula Sig → Nat
  | .tt | .ff => 0
  | .atom _ (.action A _) => actFreshCeil A
  | .atom _ (.mEq a b) => max a.freshCeil b.freshCeil
  | .atom _ _ => 0
  | .and a b | .or a b => max (formulaFreshCeil a) (formulaFreshCeil b)
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => formulaFreshCeil a

/-- The binary symbols the theory treats as associative and commutative, probed on three
distinct atoms: `mult` of the DH group, `⊕` of xor, none for a free or destructor theory. -/
def acSymbols (T : GTheory Sig) : List Sig.FunSym :=
  let a : Sig.GTerm := .fresh 0
  let b : Sig.GTerm := .fresh 1
  let c : Sig.GTerm := .fresh 2
  Sig.funSymbols.filter fun f =>
    Sig.funArity f == 2
      && decide (T.normTerm (.func f [a, b]) = T.normTerm (.func f [b, a]))
      && decide (T.normTerm (.func f [.func f [a, b], c])
        = T.normTerm (.func f [a, .func f [b, c]]))

/-! ## Matching modulo AC -/

mutual

/-- The number of symbols and leaves of a pattern: it bounds the depth of every recursion into
the pattern below. -/
def patSize : Sig.GTermPattern → Nat
  | .func _ args => patSizeList args + 1
  | _ => 1

def patSizeList : List Sig.GTermPattern → Nat
  | [] => 0
  | p :: ps => patSize p + patSizeList ps

end

/-- The elements of the `f`-spine of a pattern, down to depth `fuel`. -/
def acElemsN (f : Sig.FunSym) : Nat → Sig.GTermPattern → List Sig.GTermPattern
  | fuel + 1, .func g [a, b] =>
      if g = f then acElemsN f fuel a ++ acElemsN f fuel b else [.func g [a, b]]
  | _, p => [p]

/-- The elements of the `f`-spine of a pattern, however long the spine. -/
def acElems (f : Sig.FunSym) (p : Sig.GTermPattern) : List Sig.GTermPattern :=
  acElemsN f (patSize p) p

/-- An `f`-spine with the given elements; a single element is itself. -/
def acSpine (f : Sig.FunSym) : List Sig.GTermPattern → Sig.GTermPattern
  | [] => .func f []
  | [p] => p
  | p :: ps => .func f [p, acSpine f ps]

/-- Remove one occurrence of each of `es` from `l`, as `eq` compares, or fail. -/
def removeEach {α : Type} (eq : α → α → Bool) : List α → List α → Option (List α)
  | [], l => some l
  | e :: es, l =>
      match l.findIdx? (eq e) with
      | some k => removeEach eq es (l.eraseIdx k)
      | none => none

/-- Every way to deal `l` into `k` hands, each nonempty. -/
def deals {α : Type} (k : Nat) (l : List α) : List (List (List α)) :=
  (l.foldr (fun a hands => hands.flatMap fun h => (List.range k).map fun j => h.modify j (a :: ·))
    [List.replicate k []]).filter (·.all (!·.isEmpty))

/-- The largest number of ways to deal an AC subject's remaining elements that a capped matcher
tries.  The search's last tier (`backstopMoves`) matches without the cap. -/
def dealCap : Nat := 64

/-- Match the pattern elements `rs` against distinct elements of `ss`, with `m`; each result
carries the elements of `ss` left over. -/
def matchDistinct (m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)) :
    List Sig.GTermPattern → List Sig.GTermPattern → Bindings Sig →
      List (Bindings Sig × List Sig.GTermPattern)
  | [], ss, σ => [(σ, ss)]
  | r :: rs, ss, σ =>
      ss.zipIdx.flatMap fun (s, k) =>
        (m r s σ).flatMap fun σ' => matchDistinct m rs (ss.eraseIdx k) σ'

/-- Match the elements `ps` of an AC pattern with head `f` against the elements `ss` of the
subject: each element that is not an unbound variable of `vars` against a distinct subject
element (`m`); then each variable bound meanwhile takes its value's elements, and the unbound
ones share the rest, each taking at least one.  Where `capped` is true, the function tries at most
`dealCap` ways to share them. -/
def matchElems (vars : List TermMetaId) (eq : Sig.GTermPattern → Sig.GTermPattern → Bool)
    (f : Sig.FunSym)
    (m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig))
    (ps ss : List Sig.GTermPattern) (σ : Bindings Sig) (capped : Bool := true) :
    List (Bindings Sig) :=
  let isVar : Sig.GTermPattern → Option TermMetaId := fun p => match p with
    | .metaVar v => if vars.contains v then some v else none
    | _ => none
  let bare := ps.filterMap isVar
  (matchDistinct m (ps.filter fun p => (isVar p).isNone) ss σ).flatMap fun (σ', rest) =>
    let open_ := bare.filter fun v => (σ'.lookup v).isNone
    let taken := (bare.filter fun v => (σ'.lookup v).isSome).flatMap fun v =>
      acElems f ((σ'.lookup v).getD (.metaVar v))
    match removeEach eq taken rest with
    | none => []
    | some rest =>
        if open_.eraseDups.length != open_.length then []
        else if open_.isEmpty then (if rest.isEmpty then [σ'] else [])
        else if capped && decide (dealCap < open_.length ^ rest.length) then []
        else (deals open_.length rest).map fun hands =>
          (open_.zip hands).foldl (fun σ (v, h) => (v, acSpine f h) :: σ) σ'

/-- **Matching modulo AC** of a normal-form pattern against a normal-form subject: bind the
variables `vars` of the pattern, congruently at every symbol but those of `acs`, where the
elements are matched as a multiset (`matchElems`).  Every other metavariable of the pattern
is a constant, and so is every metavariable of the subject; `eq` compares a variable's value
with a second occurrence.  `fuel` bounds the depth; the size of the pattern suffices.  The flag
`capped` is passed to `matchElems`. -/
def matchModAC (acs : List Sig.FunSym) (vars : List TermMetaId)
    (eq : Sig.GTermPattern → Sig.GTermPattern → Bool) (capped : Bool := true) :
    Nat → Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)
  | 0, _, _, _ => []
  | _ + 1, .metaVar v, s, σ =>
      if vars.contains v then
        match σ.lookup v with
        | some t => if eq t s then [σ] else []
        | none => [(v, s) :: σ]
      else if decide (s = .metaVar v) then [σ] else []
  | _ + 1, .fresh n, s, σ => if decide (s = .fresh n) then [σ] else []
  | _ + 1, .const c, s, σ => if decide (s = .const c) then [σ] else []
  | fuel + 1, .func f ps, .func g ss, σ =>
      if f ≠ g then []
      else if acs.contains f then
        matchElems vars eq f (matchModAC acs vars eq capped fuel) (acElems f (.func f ps))
          (acElems f (.func g ss)) σ capped
      else if ps.length ≠ ss.length then []
      else (ps.zip ss).foldl
        (fun σs (p, s) => σs.flatMap (matchModAC acs vars eq capped fuel p s)) [σ]
  | _ + 1, _, _, _ => []

/-- **A guard matched modulo the theory.**  The matchers extending `σ` of the guard `G`, whose
variables are `xs`, against an observation in normal form `An` (definitions substituted,
normalized at the offset `off`): the bindings so far are applied to the guard, the definitions
`defs` substituted (`n` rounds), the result normalized at the same offset, and its unbound
variables matched modulo AC.  Two occurrences of a variable are compared modulo the theory
(`openEq`).  The flag `capped` is passed to `matchElems`. -/
def matchActModE (T : GTheory Sig) (acs : List Sig.FunSym)
    (defs : List (TermMetaId × Sig.GTermPattern)) (n off : Nat) (xs : List TermMetaId)
    (G An : GActionPattern Sig) (σ : Bindings Sig) (capped : Bool := true) :
    List (Bindings Sig) :=
  let vars := xs.filter fun x => (σ.lookup x).isNone
  let m := fun p =>
    matchModAC acs vars (fun p q => decide (p = q) || openEq T p q) capped (patSize p) p
  match normActPat T off (resolveAct defs n (G.subst σ.toSubst)), An with
  | .Fresh p, .Fresh s | .K p, .K s | .KU p, .KU s => m p s σ
  | .ProtoAction a ps, .ProtoAction b ss =>
      if a ≠ b || ps.length != ss.length then []
      else (ps.zip ss).foldl (fun σs (p, s) => σs.flatMap (m p s)) [σ]
  | _, _ => []

/-- Two bindings of the same variables to terms equal modulo the definitions and the theory:
instances at them are one instance, which the search takes once, whichever matcher found it. -/
def sameBindingsModE (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (σ σ' : Bindings Sig) : Bool :=
  σ.length == σ'.length && σ.all fun (x, p) => match σ'.lookup x with
    | some q => decide (p = q) || openEq T (resolveN defs n p) (resolveN defs n q)
    | none => false

end Tamalean.Core.Refutation.Search
