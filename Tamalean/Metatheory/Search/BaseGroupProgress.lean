module

public import Tamalean.Metatheory.Search.SortProgress
public import Tamalean.Metatheory.Search.GroundProgress
import Tamalean.Metatheory.Search.EquationMoves
import Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import Tamalean.Metatheory.Search.VariableCarry
import Tamalean.Metatheory.Search.MatchModuloComplete

/-!
# Progress at the heads of a base: equations in a group

The progress cases at the ground heads hand an equation at one of a base's heads to the base's
own progress cases (the hooks of `groundEquation_of_noMove`), such as Diffie–Hellman's `exp`,
`mult`, `inv`, `one` and `DH-neutral` under WireGuard's ground equation; what they do not answer
is the residual case `base` of the gap `CarrierGaps.equation` (`BaseEquation`, in
`Completeness.lean`).  This file answers the equations a side of which is headed by a symbol of a
group the carrier records (Diffie–Hellman's exponents: `mult`, `inv`, `one`), with the search's
moves in the group, as the sort conditions on a group term do (`groupUnsolved_of_noMove`):

* **the solution for a metavariable of coefficient `1` or `-1`** (`solveFor`): `?0·~1 = ~2`,
  solved by `?0 = ~2·~1⁻¹`, and `?0 = ?0·?0`, solved by `?0 = one`
  (`acceptedMoves_ne_nil_of_groupSolution`);
* **in a torsion-free group, a change of variables or a root** (`linearMove`): `?0·?0·?1·?1·?1 =
  ~2`, where `?0 = ?3·?1⁻¹` leaves `?3·?3·?1 = ~2`, `?0·?0 = ~1·~1`, whose root is
  `?0 = ~1`, and `?0 = inv(?0)`, whose root is `?0 = one`: the open normal form of `?0·?0⁻¹`
  mentions no `?0`, over a carrier whose normal forms invent no name
  (`acceptedMoves_ne_nil_of_linearMove`, `not_mem_metas_of_linearMove_root`);
* **the counting closers** (`groupConflict`, `atomConflict`): `?0·?0 = ~1`, where `2` does not
  divide `1` (`leafCloses_of_countedApart`);
* **the split of two atoms into equal or apart** (`splitGroupAtoms`), for a sorted metavariable
  and a name or another sorted metavariable of its sort: `?0·?0·?2 = ~1` with `?2` sorted fresh,
  split on `?2` and `~1` (`atomsSettled_of_noMove`); and for two applications of one symbol with
  as many arguments, at an argument-wise symbol or both marked irreducible (`appPair`):
  `pk(?0)·?2·?2 = pk(?1)`, split on `pk(?0)` and `pk(?1)`, whose equal case adds `?0 = ?1`
  (`appsSettled_of_noMove`).  The split of two applications is a move unless the leaf has every
  equation of its equal case already; then one of them fails and is smaller than the equation
  (`SmallerFails`, `smallerFails_of_equalCaseHeld`), and the proof answers that one first.

What is left (`GroupLeft`) is an equation that these leave: the counts do not refute it, every
sorted metavariable and atom of its sort are apart in the leaf or split on the path already, so
are its pairs of applications unless the leaf fails a smaller equation, no unsorted metavariable
has coefficient `±1`, and the search has no linear move.  Among these: an equation with two atoms
the path split already (`?0·?0·?2 = ~1` with `?2` sorted fresh and the pair `?2`, `~1` in
`Memo.atomSplit`), whose case the leaf would still have unless a substitution dropped a
metavariable that a later move brought back, which a path invariant would have to exclude, as the
one for the splits at ground heads does (`SearchReachable.splitsHeld_of_fresh`); and one in a
group whose operation is not binary or whose inverse is not unary (no carrier the frontend
builds).  Tamarin unifies such equations
modulo AC after its variants (`unifyLTerm`, `lib/term/src/Term/Unification.hs:142`, through Maude,
`unifyViaMaude`, `lib/term/src/Term/Maude/Process.hs:205`), and finds their unifiers there.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The degree test of the counting closers on one equation `l = r`**, in the group `G`, as
`groupConflict` reads each equation of the context after its definitions: of all atoms, or of
those with the head of an atom of the two, the sides have degrees that differ modulo the group's
modulus, where every leaf below the group's symbols is an atom (`countAtom`, of the sorted
metavariables `sorted` and the irreducible applications `rirrs`).  `?0·?0 = DH-neutral` with
`?0` sorted fresh. -/
@[expose] def degreesDiffer (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature)
    (sorted : List TermMetaId) (rirrs : List Sig.GTermPattern) (l r : Sig.GTermPattern) : Bool :=
  let atom := countAtom T G sorted rirrs
  let differ := fun (a b : Int) => (a - b) % G.modulus != 0
  let kinds := fun (ps : List Sig.GTermPattern) => none :: (ps.flatMap G.atomsP).filterMap
    fun a => match a with
      | .func f _ => if countApp T G rirrs a then some (some f) else none
      | _ => none
  (kinds [l, r]).eraseDups.any fun k =>
    match patDegree G atom k l, patDegree G atom k r with
    | some a, some b => differ a b
    | _, _ => false

/-- **The count test of the counting closers on one equation `l = r`**, in the group `G`, as
`atomConflict` reads each equation of the context after its definitions: an atom `u` of the sides
that `countAtom` takes for one has a difference of counts on the two sides that the greatest
common divisor of the group's modulus and the differences of the atoms that may count it does not
divide.  `?0·?0 = ~1`, where `2` does not divide `1`, and `?0·?1 = <?0, ?1>`. -/
@[expose] def countsDiffer (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature)
    (sorted : List TermMetaId) (rirrs : List Sig.GTermPattern)
    (irrs : List (Sig.FunSym × Sig.GTermPattern)) (sortedPats : List Sig.GTermPattern)
    (sorts : List (GTermCondition Sig.toGTermSignature))
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (l r : Sig.GTermPattern) : Bool :=
  let us := (G.atomsP l ++ G.atomsP r).eraseDups
  let d := fun v => patCoeff G v l - patCoeff G v r
  us.any fun u => countAtom T G sorted rirrs u &&
    let free := us.filter fun q => !(decide (q = u) || (countAtom T G sorted rirrs q
      && atomsApart T neqs irrs sortedPats sorts q u) || insideAtom G T.argwise rirrs (nameAtom T G sorted rirrs) u q)
    d u % (Int.gcd G.modulus (gcdList (free.map d)) : Int) != 0

/-- **The counting closers refute the equation `l = r` of the context `ctx`** (`groupConflict`,
`atomConflict`), read with the context's sorted metavariables, irreducible applications, sort
conditions and negated equations after its definitions, in a group the carrier records: the
degrees of the sides differ (`degreesDiffer`), or the counts of an atom do (`countsDiffer`). -/
@[expose] def CountedApart (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (l r : Sig.GTermPattern) : Prop :=
  let T := registry.theory
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  let res := resolveN defs n
  let sorted := closeUnderDefs defs n (atomMetas ctx)
  let rirrs := (irreducibleApps ctx).map res
  ∃ G ∈ T.groups, degreesDiffer T G sorted rirrs l r = true ∨
    countsDiffer T G sorted rirrs (irreducibleHeads res ctx)
      ((sortConds ctx).map fun c => res (condPattern c)) ((sortConds ctx).map (resCond res))
      ((negEqs ctx).map fun (a, b) => (res a, res b)) l r = true

/-- **The sort of an atom, as the split of two atoms reads it** (`groupAtomMoves`): fresh
(`some true`) for a fresh name and for a metavariable the leaf sorts fresh, public (`some false`)
for a public name and for one it sorts public, after the leaf's definitions; none for any other
atom. -/
@[expose] def atomSort (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    Sig.GTermPattern → Option Bool
  | .fresh _ => some true
  | .const _ => some false
  | .metaVar m =>
      if (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          (atomMetas ctx)).contains m then
        some ((freshMetasR (ctxDefs registry.theory ctx)
          ((ctxDefs registry.theory ctx).length + 1) ctx).contains m)
      else none
  | .func _ _ => none

/-- **Two atoms the leaf has apart**, as the split of two atoms reads it (`groupAtomMoves`): a
negated equation of the leaf between them, in either orientation, after its definitions. -/
@[expose] def atomsApartIn (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (u v : Sig.GTermPattern) : Bool :=
  ((negEqs ctx).map fun (a, b) =>
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a,
       resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b)).any
    fun p => p == (u, v) || p == (v, u)

/-- **The pairs of atoms of an equation `l = r` in a group that the split of two atoms leaves**
(`splitGroupAtoms`): in every group the carrier records with a symbol at the head of a side, two
different atoms of the sides (`SymbolGroup.atomsP`), one a metavariable and both of one sort
(`atomSort`: a sorted metavariable and a name or a sorted metavariable of its sort), are equal
open terms, apart in the leaf (`atomsApartIn`), or split on the path already (`Memo.atomSplit`).
Not `?0·?0·?2 = ~1` with `?2` sorted fresh and nothing said of `?2` and `~1`. -/
@[expose] def AtomsSettled (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig)
    (l r : Sig.GTermPattern) : Prop :=
  ∀ G ∈ registry.theory.groups, (G.headed l || G.headed r) = true →
    ∀ u ∈ G.atomsP l ++ G.atomsP r, ∀ v ∈ G.atomsP l ++ G.atomsP r, u ≠ v →
      (∃ m, u = .metaVar m) → (atomSort registry ctx u).isSome = true →
      atomSort registry ctx u = atomSort registry ctx v →
      openEq registry.theory u v = true ∨ atomsApartIn registry ctx u v = true ∨
        (u, v) ∈ memo.atomSplit ∨ (v, u) ∈ memo.atomSplit

/-- **Two atoms that are applications the split of two atoms reads as a pair**
(`groupAtomMoves`): applications of one symbol with as many arguments, at a symbol the carrier
normalizes argument-wise (`pk(?0)` and `pk(?1)`), or both marked irreducible in the leaf after
its definitions (`exp(?2, ?1·?3)` and `exp(?2, ?3)`, with both marked). -/
@[expose] def appPair (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    Sig.GTermPattern → Sig.GTermPattern → Bool
  | .func f as, .func g bs =>
      f == g && as.length == bs.length && (registry.theory.argwise f ||
        ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
            ((ctxDefs registry.theory ctx).length + 1))).contains (.func f as) &&
          ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
            ((ctxDefs registry.theory ctx).length + 1))).contains (.func g bs))
  | _, _ => false

/-- **The leaf fails an equation smaller than `l = r`**: an equation of the leaf that fails whose
sides, after the definitions, are smaller than `l` and `r` together.  The proof answers the
smallest equation that fails first (`equation_of_noMove`, by induction on the size). -/
@[expose] def SmallerFails (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (l r : Sig.GTermPattern) : Prop :=
  ∃ p q, Constraint.eqTerm p q ∈ readCtx ctx ∧
    equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false ∧
    sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) < sizeOf l + sizeOf r

/-- **The pairs of atoms of an equation `l = r` in a group that are applications, which the split
of two atoms leaves** (`splitGroupAtoms`): in every group the carrier records with a symbol at the
head of a side, whose operation is binary, whose inverse is unary and whose unit is a constant,
two different atoms of the sides that are applications the split reads as a pair (`appPair`) are
equal open terms, apart in the leaf (`atomsApartIn`), or split on the path already
(`Memo.atomSplit`).  Not `pk(?0)·?2·?2 = pk(?1)` with nothing said of `pk(?0)` and `pk(?1)`. -/
@[expose] def AppsSettled (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig)
    (l r : Sig.GTermPattern) : Prop :=
  ∀ G ∈ registry.theory.groups, (G.headed l || G.headed r) = true →
    Sig.funArity G.op = 2 → (∀ i, G.inv = some i → Sig.funArity i = 1) →
    Sig.funArity G.unit = 0 →
    ∀ u ∈ G.atomsP l ++ G.atomsP r, ∀ v ∈ G.atomsP l ++ G.atomsP r, u ≠ v →
      appPair registry ctx u v = true →
      openEq registry.theory u v = true ∨ atomsApartIn registry ctx u v = true ∨
        (u, v) ∈ memo.atomSplit ∨ (v, u) ∈ memo.atomSplit

/-- **An equation `l = r` of the leaf that the search's moves and closers in a group leave**: the
counting closers do not refute it (`CountedApart`, read on the leaf's expansion, as the closers
read it), the split of two atoms leaves its pairs of a sorted metavariable and an atom of its sort
(`AtomsSettled`, on the path's record `memo`) and its pairs of applications, unless the leaf
fails a smaller equation (`AppsSettled`, `SmallerFails`), and in every group the carrier records
with a symbol at the head of a side, whose operation is binary and whose inverse is unary, every
unsorted metavariable of the equation stays in both normal forms the search reads its solutions
off (`groupSolutions`: its coefficient is not `1` or `-1`, or it occurs inside another atom too),
and, where the group is torsion-free, the search has no linear move on the equation
(`linearMove`).  `pk(?0)·?2·?2 = pk(?1)` with `pk(?0) ≠ pk(?1)` in the leaf, but no longer
`?0·~1 = ~2`, which the search solves for `?0`, `?0·?0 = ~1·~1`, whose root `?0 = ~1` is a move,
`?0 = inv(?0)`, whose root `?0 = one` is one, `?0·?0 = ~1`, which the count of `~1` refutes,
`?0·?0·?2 = ~1` with
`?2` sorted fresh, where the search splits `?2` and `~1`, nor `pk(?0)·?2·?2 = pk(?1)` with
nothing said of `pk(?0)` and `pk(?1)`, where the search splits them. -/
@[expose] def GroupLeft (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig)
    (l r : Sig.GTermPattern) : Prop :=
  ¬ CountedApart registry (readCtx ctx) l r ∧
  AtomsSettled registry ctx memo l r ∧
  (AppsSettled registry ctx memo l r ∨ SmallerFails registry ctx l r) ∧
  ∀ G ∈ registry.theory.groups, (G.headed l || G.headed r) = true →
    Sig.funArity G.op = 2 → (∀ i, G.inv = some i → Sig.funArity i = 1) →
    (∀ y ∈ l.metas ++ r.metas, groupSorted registry ctx y = false →
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, r]) l)).metas ∧
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, l]) r)).metas) ∧
    (registry.theory.torsionFree G = true →
      linearMove registry.theory (groupSorted registry ctx)
        (hasDef (ctxDefs registry.theory ctx)) G l r = none)

/-- **The counting closers close a leaf with an equation they refute** (`CountedApart`), between
sides the definitions leave alone: the closers read the equations of the leaf's expansion after
its definitions, among them this one as it stands. -/
theorem leafCloses_of_countedApart {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ readCtx ctx)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (h : CountedApart registry (readCtx ctx) l r) : leafCloses registry ctx = true := by
  obtain ⟨G, hG, h⟩ := h
  have hne : registry.theory.groups.isEmpty = false := by
    cases hgs : registry.theory.groups with
    | nil => rw [hgs] at hG; cases hG
    | cons _ _ => rfl
  have hl' : resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) l = l := hl
  have hr' : resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) r = r := hr
  have hmem : (l, r) ∈ (ctxEqPairs registry.theory (readCtx ctx)).map fun e =>
      (resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) e.1,
       resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) e.2) :=
    List.mem_map.mpr ⟨(l, r), mem_ctxEqPairs_of_mem _ hlr, by rw [hl', hr']⟩
  rcases h with h | h
  · have hc : groupConflict registry (readCtx ctx) = true := by
      unfold groupConflict
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact List.any_eq_true.mpr ⟨G, hG, Bool.or_eq_true_iff.mpr
        (.inl (List.any_eq_true.mpr ⟨(l, r), hmem, h⟩))⟩
    rw [leafCloses_eq]
    simp [hc]
  · have hc : atomConflict registry (readCtx ctx) = true := by
      unfold atomConflict
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact List.any_eq_true.mpr ⟨G, hG, Bool.or_eq_true_iff.mpr
        (.inl (List.any_eq_true.mpr ⟨(l, r), hmem, h⟩))⟩
    rw [leafCloses_eq]
    simp [hc]

/-- **Two different members of a list, the first one's index and a later member**: one of the two
is at an index `i`, and the other among the members after `i`. -/
theorem exists_zipIdx_drop {α : Type} {as : List α} {u v : α} (hu : u ∈ as) (hv : v ∈ as)
    (huv : u ≠ v) :
    (∃ i, (u, i) ∈ as.zipIdx ∧ v ∈ as.drop (i + 1)) ∨
      ∃ j, (v, j) ∈ as.zipIdx ∧ u ∈ as.drop (j + 1) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hij : i ≠ j := fun h => huv (by subst h; rfl)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine .inl ⟨i, List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), ?_⟩
    rw [List.mem_drop_iff_getElem]
    exact ⟨j - (i + 1), by omega, by congr 1; omega⟩
  · refine .inr ⟨j, List.mem_zipIdx_iff_getElem?.mpr (by simp [hj]), ?_⟩
    rw [List.mem_drop_iff_getElem]
    exact ⟨i - (j + 1), by omega, by congr 1; omega⟩

/-- **An atom of a pattern in a group has the pattern's metavariables only**
(`SymbolGroup.atomsP`). -/
theorem metas_of_mem_atomsP (G : SymbolGroup Sig.toGTermSignature) :
    ∀ (p u : Sig.GTermPattern), u ∈ G.atomsP p → ∀ m ∈ u.metas, m ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro u hu m hm
      simp only [SymbolGroup.atomsP, List.mem_singleton] at hu
      subst hu; exact hm
  | func f args ih =>
      intro u hu m hm
      match args, ih with
      | [a, b], ih =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · rcases List.mem_append.mp hu with h | h
            · have := ih a (by simp) u h m hm
              simp [GTermPattern.metas_func, this]
            · have := ih b (by simp) u h m hm
              simp [GTermPattern.metas_func, this]
          · simp only [List.mem_singleton] at hu; subst hu; exact hm
      | [a], ih =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · have := ih a (by simp) u hu m hm
            simp [GTermPattern.metas_func, this]
          · simp only [List.mem_singleton] at hu; subst hu; exact hm
      | [], _ =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · cases hu
          · simp only [List.mem_singleton] at hu; subst hu; exact hm
      | a :: b :: c :: rest, _ =>
          simp only [SymbolGroup.atomsP, List.mem_singleton] at hu
          subst hu; exact hm

/-- **The open comparison is symmetric.** -/
theorem openEq_comm (T : GTheory Sig) (p q : Sig.GTermPattern) : openEq T p q = openEq T q p := by
  simp only [openEq]
  rw [Nat.max_comm]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact eq_comm)

/-- **An atom that is no application and mentions `?m` is `?m`.** -/
theorem eq_metaVar_of_mem_metas {a : Sig.GTermPattern} (hf : ∀ f as, a ≠ .func f as)
    {m : TermMetaId} (h : m ∈ a.metas) : a = .metaVar m := by
  cases a with
  | metaVar x => simp [GTerm.metas] at h; rw [h]
  | fresh _ | const _ => simp [GTerm.metas] at h
  | func f as => exact absurd rfl (hf f as)

/-- **A metavariable or a name is in normal form under every carrier** (`evalNormal`). -/
theorem evalNormal_of_not_func (T : GTheory Sig) {a : Sig.GTermPattern}
    (hf : ∀ f as, a ≠ .func f as) : evalNormal T a = true := by
  cases a with
  | metaVar _ | fresh _ | const _ => rfl
  | func f as => exact absurd rfl (hf f as)

/-- **The definitions leave alone a name and a metavariable without a definition.** -/
theorem resolveN_of_not_func {defs : List (TermMetaId × Sig.GTermPattern)} {a : Sig.GTermPattern}
    (hf : ∀ f as, a ≠ .func f as) (ha : ∀ y ∈ a.metas, hasDef defs y = false) :
    resolveN defs (defs.length + 1) a = a := by
  cases a with
  | metaVar m =>
      simp [resolveN, GTerm.subst,
        defsSubst_of_hasDef_eq_false (ha m (by simp [GTerm.metas]))]
  | fresh k => exact resolveN_fresh defs k _
  | const c => exact resolveN_const defs c _
  | func f as => exact absurd rfl (hf f as)

/-- **An atom with a sort is no application** (`atomSort`). -/
theorem atomSort_func (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) {a : Sig.GTermPattern}
    (hs : (atomSort registry ctx a).isSome = true) : ∀ f as, a ≠ .func f as := by
  rintro f as rfl
  simp [atomSort] at hs

/-- **The search proposes the split of two atoms of an equation in a group**
(`groupAtomMoves`): the equation `l = r` of the leaf between sides the definitions leave alone,
whose sides are not equal open terms, has a side headed by a symbol of the group `G`; `a` comes
before `b` among the atoms of its sides; the two are a pair the split reads (`hkind`, the
search's test of the pair's kind); and they are not equal open terms, not apart in the leaf
(`atomsApartIn`), and not split on the path (`Memo.atomSplit`). -/
theorem mem_groupAtomMoves_of_kind {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ registry.theory.groups)
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (hopen : openEq registry.theory l r = false) (hhd : (G.headed l || G.headed r) = true)
    {a b : Sig.GTermPattern} {i : Nat}
    (ha : (a, i) ∈ (G.atomsP l ++ G.atomsP r).eraseDups.zipIdx)
    (hb : b ∈ (G.atomsP l ++ G.atomsP r).eraseDups.drop (i + 1))
    (hkind : (match (generalizing := false) a, b with
      | .func f as, .func g bs =>
          f == g && as.length == bs.length
            && (registry.theory.argwise f ||
              ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
                ((ctxDefs registry.theory ctx).length + 1))).contains a &&
              ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
                ((ctxDefs registry.theory ctx).length + 1))).contains b)
      | .metaVar _, _ | _, .metaVar _ => match atomSort registry ctx a, atomSort registry ctx b with
        | some x, some y => x == y
        | _, _ => false
      | _, _ => false) = true)
    (hab : openEq registry.theory a b = false) (hap : atomsApartIn registry ctx a b = false)
    (hmemo : (a, b) ∉ memo.atomSplit) :
    Reduction.splitGroupAtoms l r a b ∈ groupAtomMoves registry ctx memo := by
  have hres := resolveN_ctxDefs_eq_resolvedIn registry ctx
  have hne : registry.theory.groups.isEmpty = false := by
    cases hgs : registry.theory.groups with
    | nil => rw [hgs] at hG; cases hG
    | cons _ _ => rfl
  have hl' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l
      = l := by rw [hres, hl]
  have hr' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r
      = r := by rw [hres, hr]
  have heqs : (l, r) ∈ eqTermList ctx := List.mem_filterMap.mpr ⟨_, hlr, rfl⟩
  unfold groupAtomMoves
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_flatMap.mpr ⟨G, hG, List.mem_flatMap.mpr ⟨(l, r),
    List.mem_filter.mpr ⟨heqs, by simp [hl', hr', hopen]⟩, ?_⟩⟩
  simp only [hl', hr', hhd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_flatMap.mpr ⟨(a, i), ha, List.mem_filterMap.mpr ⟨b, hb, ?_⟩⟩
  have hap' := hap
  unfold atomsApartIn at hap'
  simp only [hab, hap', Bool.not_false, Bool.and_true]
  refine ite_eq_left_iff.mpr fun hP => absurd ?_ hP
  simp only [Bool.and_eq_true]
  exact ⟨hkind, by simpa using hmemo⟩

/-- **The search proposes the split of a sorted metavariable and an atom of its sort**
(`mem_groupAtomMoves_of_kind`): one of the two is a metavariable and both have one sort
(`atomSort`). -/
theorem mem_groupAtomMoves_of {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {memo : Memo Sig}
    {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ registry.theory.groups)
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (hopen : openEq registry.theory l r = false) (hhd : (G.headed l || G.headed r) = true)
    {a b : Sig.GTermPattern} {i : Nat}
    (ha : (a, i) ∈ (G.atomsP l ++ G.atomsP r).eraseDups.zipIdx)
    (hb : b ∈ (G.atomsP l ++ G.atomsP r).eraseDups.drop (i + 1))
    (hmv : (∃ m, a = .metaVar m) ∨ ∃ m, b = .metaVar m)
    (hs : (atomSort registry ctx a).isSome = true)
    (hsab : atomSort registry ctx a = atomSort registry ctx b)
    (hab : openEq registry.theory a b = false) (hap : atomsApartIn registry ctx a b = false)
    (hmemo : (a, b) ∉ memo.atomSplit) :
    Reduction.splitGroupAtoms l r a b ∈ groupAtomMoves registry ctx memo := by
  refine mem_groupAtomMoves_of_kind hG hlr hl hr hopen hhd ha hb ?_ hab hap hmemo
  obtain ⟨s, hsa⟩ := Option.isSome_iff_exists.mp hs
  rw [hsab] at hsa
  have hsa' : atomSort registry ctx a = some s := hsab ▸ hsa
  rcases hmv with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [hsa', hsa, beq_self_eq_true]
  · cases a <;> simp only [hsa', hsa, beq_self_eq_true]

/-- **The search proposes the split of two applications of an equation in a group**
(`mem_groupAtomMoves_of_kind`), a pair the split reads (`appPair`). -/
theorem mem_groupAtomMoves_of_app {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ registry.theory.groups)
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (hopen : openEq registry.theory l r = false) (hhd : (G.headed l || G.headed r) = true)
    {a b : Sig.GTermPattern} {i : Nat}
    (ha : (a, i) ∈ (G.atomsP l ++ G.atomsP r).eraseDups.zipIdx)
    (hb : b ∈ (G.atomsP l ++ G.atomsP r).eraseDups.drop (i + 1))
    (hpair : appPair registry ctx a b = true)
    (hab : openEq registry.theory a b = false) (hap : atomsApartIn registry ctx a b = false)
    (hmemo : (a, b) ∉ memo.atomSplit) :
    Reduction.splitGroupAtoms l r a b ∈ groupAtomMoves registry ctx memo := by
  refine mem_groupAtomMoves_of_kind hG hlr hl hr hopen hhd ha hb ?_ hab hap hmemo
  cases a with
  | func f as =>
      cases b with
      | func g bs => exact hpair
      | metaVar _ | fresh _ | const _ => cases hpair
  | metaVar _ | fresh _ | const _ => cases hpair

/-- **The split of two atoms the search proposes is a move** (`mem_groupAtomMoves_of`): the
checker gives its two cases (`checkSplitGroupAtomsReduction`), and each adds a constraint the leaf
lacks.  The equal case adds the equation of the two atoms, which the leaf does not have: one of
them is a metavariable without a definition, and the definitions would read the equation as one
(`mem_metas_of_ctxEqPairs`).  The apart case adds their negated equation, which the leaf does not
have, as the two are not apart in it. -/
theorem splitAtoms_noMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hm : acceptedMoves registry D ctx memo next = [])
    {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ registry.theory.groups)
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (hopen : openEq registry.theory l r = false) (hhd : (G.headed l || G.headed r) = true)
    {a b : Sig.GTermPattern} {i : Nat}
    (ha : (a, i) ∈ (G.atomsP l ++ G.atomsP r).eraseDups.zipIdx)
    (hb : b ∈ (G.atomsP l ++ G.atomsP r).eraseDups.drop (i + 1))
    (ha' : a ∈ G.atomsP l ++ G.atomsP r) (hb' : b ∈ G.atomsP l ++ G.atomsP r)
    (hne : a ≠ b)
    (hmv : (∃ m, a = .metaVar m) ∨ ∃ m, b = .metaVar m)
    (hs : (atomSort registry ctx a).isSome = true)
    (hsab : atomSort registry ctx a = atomSort registry ctx b)
    (hab : openEq registry.theory a b = false) (hap : atomsApartIn registry ctx a b = false)
    (hmemo : (a, b) ∉ memo.atomSplit) : False := by
  have hmove := mem_groupAtomMoves_of hG hlr hl hr hopen hhd ha hb hmv hs hsab hab hap hmemo
  have hres := resolveN_ctxDefs_eq_resolvedIn registry ctx
  have hl' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l
      = l := by rw [hres, hl]
  have hr' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r
      = r := by rw [hres, hr]
  -- the atoms are no applications, and the definitions leave them alone
  have hfa := atomSort_func registry ctx hs
  have hfb := atomSort_func registry ctx (hsab ▸ hs)
  have hdef : ∀ c ∈ G.atomsP l ++ G.atomsP r, ∀ y ∈ c.metas,
      hasDef (ctxDefs registry.theory ctx) y = false := by
    intro c hc y hy
    rcases List.mem_append.mp hc with hc | hc
    · exact hasDef_eq_false_of_mem_resolveN (ctxDefs_acyclic _ _) l
        (by rw [hl']; exact metas_of_mem_atomsP G l c hc y hy)
    · exact hasDef_eq_false_of_mem_resolveN (ctxDefs_acyclic _ _) r
        (by rw [hr']; exact metas_of_mem_atomsP G r c hc y hy)
  -- the checker's cases
  have hc : checkSplitGroupAtomsReduction registry next ctx l r a b =
      some [next.case registry.theory [Constraint.eqTerm a b] ctx,
        next.case registry.theory [.formula (.atom false (.mEq a b))] ctx] := by
    have heqs : atomEquations registry.theory a b = [Constraint.eqTerm a b] := by
      unfold atomEquations
      split
      · exact absurd rfl (hfa _ _)
      · rfl
    unfold checkSplitGroupAtomsReduction
    dsimp only
    rw [heqs]
    refine ite_eq_left_iff.mpr fun hP => absurd ?_ hP
    simp only [hl', hr', Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨hne, List.any_eq_true.mpr ⟨_, hlr, by simp [isEquationOf]⟩⟩,
      List.any_eq_true.mpr ⟨G, hG, by simp [ha', hb']⟩⟩
  -- each case adds a constraint the leaf lacks
  have hn₁ : (Constraint.eqTerm a b).toNormal registry.theory = Constraint.eqTerm a b := by
    simp [Constraint.toNormal, Constraint.argwiseOnly, NNFFormula.argwiseOnly, Constraint.eqTerm,
      evalNormal_of_not_func _ hfa, evalNormal_of_not_func _ hfb]
  have hn₂ : (Constraint.formula (.atom false (.mEq a b))).toNormal registry.theory =
      .formula (.atom false (.mEq a b)) := by
    simp [Constraint.toNormal, Constraint.argwiseOnly, NNFFormula.argwiseOnly,
      evalNormal_of_not_func _ hfa, evalNormal_of_not_func _ hfb]
  have hp₁ : progresses ctx [next.case registry.theory [Constraint.eqTerm a b] ctx]
      (readCtx ctx) = true := by
    refine FormulaMoves.progresses_case (List.mem_singleton_self _) rfl ?_
    rw [hn₁]
    intro hk
    have hk := mem_ctxEqPairs_of_mem registry.theory (eqTerm_mem_of_mem_readCtx hk)
    rcases hmv with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have := mem_metas_of_ctxEqPairs (.inl hk) (hdef _ ha' m (by simp [GTerm.metas]))
        (hdef _ hb')
      exact hne (eq_metaVar_of_mem_metas hfb this).symm
    · have := mem_metas_of_ctxEqPairs (.inr hk) (hdef _ hb' m (by simp [GTerm.metas]))
        (hdef _ ha')
      exact hne (eq_metaVar_of_mem_metas hfa this)
  have hp₂ : progresses ctx [next.case registry.theory [.formula (.atom false (.mEq a b))] ctx]
      (readCtx ctx) = true := by
    refine FormulaMoves.progresses_case (List.mem_singleton_self _) rfl ?_
    rw [hn₂]
    intro hk
    rcases formula_mem_of_mem_readCtx hk with hk | ⟨_, _, hk⟩
    · have hneg : (a, b) ∈ negEqs ctx := List.mem_filterMap.mpr ⟨_, hk, rfl⟩
      have hra := resolveN_of_not_func hfa (hdef _ ha')
      have hrb := resolveN_of_not_func hfb (hdef _ hb')
      revert hap
      unfold atomsApartIn
      rw [Bool.eq_false_iff, ne_eq]
      intro hap
      apply hap
      exact List.any_eq_true.mpr ⟨(a, b),
        List.mem_map.mpr ⟨(a, b), hneg, by dsimp only; rw [hra, hrb]⟩, by simp⟩
    · cases hk
  obtain ⟨_, hacc⟩ := AttackerMoves.accept_of_progress (registry := registry) (D := D)
    (r := .splitGroupAtoms l r a b) hc (by
      intro c hc'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact hp₁
      · exact hp₂)
  exact AttackerMoves.acceptedMoves_ne_nil_of_completion (by unfold completionMoves; simp [hmove])
    hacc hm

/-- **Two atoms are apart in either order.** -/
theorem atomsApartIn_comm (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (u v : Sig.GTermPattern) :
    atomsApartIn registry ctx u v = atomsApartIn registry ctx v u := by
  unfold atomsApartIn
  congr 1
  funext p
  rw [Bool.or_comm]

/-- **An equation of the leaf between sides the definitions leave alone, whose sides are not equal
open terms, has its pairs of a sorted metavariable and an atom sort settled, or the leaf
a move** (`AtomsSettled`): the split of the pair, taken in the order the search lists the atoms
(`splitAtoms_noMove`). -/
theorem atomsSettled_of_noMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hm : acceptedMoves registry D ctx memo next = [])
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (hopen : openEq registry.theory l r = false) :
    AtomsSettled registry ctx memo l r := by
  intro G hG hhd u hu v hv huv hum hus hsort
  by_contra hno
  simp only [not_or, Bool.not_eq_true] at hno
  obtain ⟨ho, hap, hs₁, hs₂⟩ := hno
  rcases exists_zipIdx_drop (List.mem_eraseDups.mpr hu) (List.mem_eraseDups.mpr hv) huv with
    ⟨i, hi, hvi⟩ | ⟨j, hj, huj⟩
  · exact splitAtoms_noMove hm hG hlr hl hr hopen hhd hi hvi hu hv huv (.inl hum) hus hsort ho
      hap hs₁
  · exact splitAtoms_noMove hm hG hlr hl hr hopen hhd hj huj hv hu (Ne.symm huv) (.inr hum)
      (hsort ▸ hus) hsort.symm (by rw [openEq_comm]; exact ho)
      (by rw [atomsApartIn_comm]; exact hap) hs₂

/-! ## Two atoms that are applications

The split of two atoms that are applications (`appPair`) is a move where its equal case adds an
equation the leaf lacks: its cases are the equations of the two identified (`atomEquations`:
those of their arguments at an argument-wise symbol, their own equation at two marked
applications) and their negated equation, which the leaf lacks where they are not apart in it.
Where the leaf has every equation of the equal case, one of them fails, since the two are not
equal open terms, and it is smaller than the equation the two are atoms of: the leaf fails a
smaller equation (`SmallerFails`), which the proof answers first. -/

/-- **The leaf has the equal case of the split of `u` and `v`**: every equation of the two
identified (`atomEquations`), as the checker writes it. -/
@[expose] def EqualCaseHeld (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig)
    (u v : Sig.GTermPattern) : Prop :=
  ∀ e ∈ atomEquations registry.theory u v, e.toNormal registry.theory ∈ readCtx ctx

/-- The split reads a pair of applications in either order. -/
theorem appPair_comm (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (u v : Sig.GTermPattern) :
    appPair registry ctx u v = appPair registry ctx v u := by
  cases u with
  | func f as =>
      cases v with
      | func g bs =>
          simp only [appPair]
          by_cases hfg : f = g
          · subst hfg
            generalize (irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
              ((ctxDefs registry.theory ctx).length + 1)) = L
            have h1 : (as.length == bs.length) = (bs.length == as.length) := by
              rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
            rw [h1]
            cases L.contains (.func f as) <;> cases L.contains (.func f bs) <;> rfl
          · rw [beq_eq_false_iff_ne.mpr hfg, beq_eq_false_iff_ne.mpr (Ne.symm hfg)]
            rfl
      | metaVar _ | fresh _ | const _ => rfl
  | metaVar _ | fresh _ | const _ => cases v <;> rfl

/-- **A property that every argument of an application that has it has, an atom of a pattern
that has it has** (`SymbolGroup.atomsP`). -/
theorem prop_of_mem_atomsP (G : SymbolGroup Sig.toGTermSignature) (P : Sig.GTermPattern → Prop)
    (hP : ∀ f as a, a ∈ as → P (.func f as) → P a) :
    ∀ (p u : Sig.GTermPattern), u ∈ G.atomsP p → P p → P u := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro u hu hp
      simp only [SymbolGroup.atomsP, List.mem_singleton] at hu
      subst hu; exact hp
  | func f args ih =>
      intro u hu hp
      match args, ih with
      | [a, b], ih =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · rcases List.mem_append.mp hu with h | h
            · exact ih a (by simp) u h (hP _ _ a (by simp) hp)
            · exact ih b (by simp) u h (hP _ _ b (by simp) hp)
          · simp only [List.mem_singleton] at hu; subst hu; exact hp
      | [a], ih =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · exact ih a (by simp) u hu (hP _ _ a (by simp) hp)
          · simp only [List.mem_singleton] at hu; subst hu; exact hp
      | [], _ =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · cases hu
          · simp only [List.mem_singleton] at hu; subst hu; exact hp
      | a :: b :: c :: rest, _ =>
          simp only [SymbolGroup.atomsP, List.mem_singleton] at hu
          subst hu; exact hp

/-- **The atoms of a pattern are no larger than it together** (`SymbolGroup.atomsP`). -/
theorem sum_sizeOf_atomsP_le (G : SymbolGroup Sig.toGTermSignature) :
    ∀ p : Sig.GTermPattern, ((G.atomsP p).map sizeOf).sum ≤ sizeOf p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => simp [SymbolGroup.atomsP]
  | func f args ih =>
      match args, ih with
      | [a, b], ih =>
          simp only [SymbolGroup.atomsP]
          split
          · have ha := ih a (by simp)
            have hb := ih b (by simp)
            simp only [List.map_append, List.sum_append, GTerm.func.sizeOf_spec,
              List.cons.sizeOf_spec, List.nil.sizeOf_spec]
            omega
          · simp
      | [a], ih =>
          simp only [SymbolGroup.atomsP]
          split
          · have ha := ih a (by simp)
            simp only [GTerm.func.sizeOf_spec, List.cons.sizeOf_spec,
              List.nil.sizeOf_spec]
            omega
          · simp
      | [], _ =>
          simp only [SymbolGroup.atomsP]
          split <;> simp
      | a :: b :: c :: rest, _ => simp [SymbolGroup.atomsP]

/-- **A pattern headed by a symbol of the group has atoms smaller than it together**, where it is
well formed and the group's operation is binary, its inverse unary and its unit a constant. -/
theorem sum_sizeOf_atomsP_lt (G : SymbolGroup Sig.toGTermSignature)
    (hop : Sig.funArity G.op = 2) (hinv : ∀ i, G.inv = some i → Sig.funArity i = 1)
    (hunit : Sig.funArity G.unit = 0) {p : Sig.GTermPattern} (hwf : p.wellFormed = true)
    (hhd : G.headed p = true) : ((G.atomsP p).map sizeOf).sum < sizeOf p := by
  cases p with
  | metaVar _ | fresh _ | const _ => simp [SymbolGroup.headed] at hhd
  | func f args =>
      simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at hwf
      simp only [SymbolGroup.headed, Bool.or_eq_true, beq_iff_eq] at hhd
      have hlen := hwf.1
      rcases hhd with (rfl | hi) | rfl
      · rw [hop] at hlen
        match args, hlen with
        | [a, b], _ =>
            have ha := sum_sizeOf_atomsP_le G a
            have hb := sum_sizeOf_atomsP_le G b
            simp only [SymbolGroup.atomsP, ↓reduceIte, List.map_append, List.sum_append,
              GTerm.func.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
            omega
      · rw [hinv f hi] at hlen
        match args, hlen with
        | [a], _ =>
            have ha := sum_sizeOf_atomsP_le G a
            simp only [SymbolGroup.atomsP, hi, ↓reduceIte, GTerm.func.sizeOf_spec,
              List.cons.sizeOf_spec, List.nil.sizeOf_spec]
            omega
      · rw [hunit] at hlen
        match args, hlen with
        | [], _ =>
            simp only [SymbolGroup.atomsP, ↓reduceIte, List.map_nil, List.sum_nil,
              GTerm.func.sizeOf_spec]
            omega

/-- Two different members of a list are no larger than the list's sum. -/
theorem add_le_sum_of_ne {α : Type} (g : α → Nat) :
    ∀ {L : List α} {u v : α}, u ∈ L → v ∈ L → u ≠ v → g u + g v ≤ (L.map g).sum
  | [], _, _, hu, _, _ => absurd hu List.not_mem_nil
  | x :: xs, u, v, hu, hv, huv => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl huv
        · have := le_sum_of_mem_nat (List.mem_map_of_mem (f := g) hv')
          omega
      · rcases List.mem_cons.mp hv with rfl | hv'
        · have := le_sum_of_mem_nat (List.mem_map_of_mem (f := g) hu')
          omega
        · have := add_le_sum_of_ne g hu' hv' huv
          omega

/-- **Two different atoms of an equation in a group are smaller than its sides together**, where
a side is headed by a symbol of the group, the sides are well formed, and the group's operation is
binary, its inverse unary and its unit a constant. -/
theorem sizeOf_atoms_lt (G : SymbolGroup Sig.toGTermSignature)
    (hop : Sig.funArity G.op = 2) (hinv : ∀ i, G.inv = some i → Sig.funArity i = 1)
    (hunit : Sig.funArity G.unit = 0) {l r : Sig.GTermPattern} (hlw : l.wellFormed = true)
    (hrw : r.wellFormed = true) (hhd : (G.headed l || G.headed r) = true)
    {u v : Sig.GTermPattern} (hu : u ∈ G.atomsP l ++ G.atomsP r)
    (hv : v ∈ G.atomsP l ++ G.atomsP r) (huv : u ≠ v) :
    sizeOf u + sizeOf v < sizeOf l + sizeOf r := by
  have hsum := add_le_sum_of_ne sizeOf hu hv huv
  rw [List.map_append, List.sum_append] at hsum
  have hl := sum_sizeOf_atomsP_le G l
  have hr := sum_sizeOf_atomsP_le G r
  rcases Bool.or_eq_true_iff.mp hhd with h | h
  · have := sum_sizeOf_atomsP_lt G hop hinv hunit hlw h
    omega
  · have := sum_sizeOf_atomsP_lt G hop hinv hunit hrw h
    omega

/-- **An argument of an open normal form is one** (`GTheory.subtermNormal`). -/
theorem normPat_of_mem_args {T : GTheory Sig} {f : Sig.FunSym} {as : List Sig.GTermPattern}
    {a : Sig.GTermPattern} (h : normPat T (.func f as) = .func f as) (ha : a ∈ as) :
    normPat T a = a := by
  have he : T.normTerm (GTermPattern.func f as).encode = (GTermPattern.func f as).encode := by
    have := congrArg GTermPattern.encode h
    rwa [normPat, GTermPattern.encode_decode] at this
  rw [GTermPattern.encode_func] at he
  have hs := T.subtermNormal _ _ he (.func (List.mem_map_of_mem ha) (.refl _))
  rw [normPat, hs, GTermPattern.decode_encode]

/-- **An argument of a pattern the definitions leave alone is one they leave alone.** -/
theorem resolvedIn_of_mem_args {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {f : Sig.FunSym}
    {as : List Sig.GTermPattern} {a : Sig.GTermPattern}
    (h : resolvedIn registry ctx (.func f as) = .func f as) (ha : a ∈ as) :
    resolvedIn registry ctx a = a := by
  simp only [resolvedIn] at h ⊢
  rw [resolveN_func_map _] at h
  simp only [GTerm.func.injEq, true_and] at h
  exact List.eq_of_map_eq_self h a ha

/-- **What an atom of the sides of an equation of the leaf has**, the sides passing the shape
tests, being open normal forms, and the definitions leaving them alone: it passes the tests, is
an open normal form that the engine reads as it stands, and the definitions leave it alone. -/
theorem atom_facts {registry : GRuleRegistry Sig} [RegistryCarrier registry] {ctx : Ctx Sig}
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (G : SymbolGroup Sig.toGTermSignature) {p u : Sig.GTermPattern}
    (hu : u ∈ G.atomsP p) (hps : p.passes ShapeTest.scope = true)
    (hpN : normPat registry.theory p = p) (hpr : resolvedIn registry ctx p = p) :
    u.passes ShapeTest.scope = true ∧ normNodeTerm registry.theory u = u ∧
      resolvedIn registry ctx u = u := by
  have h := prop_of_mem_atomsP G (fun q => q.passes ShapeTest.scope = true ∧
      normPat registry.theory q = q ∧ resolvedIn registry ctx q = q)
    (fun _ _ _ ha hq => ⟨GTermPattern.args_passes hq.1 _ ha, normPat_of_mem_args hq.2.1 ha,
      resolvedIn_of_mem_args hq.2.2 ha⟩) p u hu ⟨hps, hpN, hpr⟩
  refine ⟨h.1, ?_, h.2.2⟩
  rw [normNodeTerm_eq_normPat hK hL (GTermPattern.constructorOnly_of_scope h.1)
    (GTermPattern.wellFormed_of_scope h.1), h.2.1]

/-- **A negated equation between patterns the engine reads as they stand is in normal form.** -/
theorem toNormal_negEq {T : GTheory Sig} {u v : Sig.GTermPattern} (hu : normNodeTerm T u = u)
    (hv : normNodeTerm T v = v) :
    (Constraint.formula (.atom false (.mEq u v))).toNormal T =
      .formula (.atom false (.mEq u v)) := by
  unfold Constraint.toNormal
  split
  · rfl
  · simp [NNFFormula.toNormal, FormulaAtom.toNormal, hu, hv]

/-- The equations of two atoms identified are no nodes. -/
theorem isNode_of_mem_atomEquations {T : GTheory Sig} {u v : Sig.GTermPattern}
    {e : Constraint Sig} (he : e ∈ atomEquations T u v) : e.isNode = false := by
  unfold atomEquations at he
  split at he
  · split at he
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp he; rfl
    · rw [List.mem_singleton.mp he]; rfl
  · rw [List.mem_singleton.mp he]; rfl

/-- **The split of two applications the search proposes is a move, or the leaf has its equal
case** (`mem_groupAtomMoves_of_app`): the checker gives its two cases
(`checkSplitGroupAtomsReduction`); the apart case adds the negated equation of the two, which the
leaf lacks, as they are not apart in it and the engine reads them as they stand; so where the
equal case adds an equation the leaf lacks, both cases progress and the search accepts the
move. -/
theorem equalCaseHeld_of_noMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hm : acceptedMoves registry D ctx memo next = [])
    {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ registry.theory.groups)
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (hopen : openEq registry.theory l r = false) (hhd : (G.headed l || G.headed r) = true)
    {a b : Sig.GTermPattern} {i : Nat}
    (ha : (a, i) ∈ (G.atomsP l ++ G.atomsP r).eraseDups.zipIdx)
    (hb : b ∈ (G.atomsP l ++ G.atomsP r).eraseDups.drop (i + 1))
    (ha' : a ∈ G.atomsP l ++ G.atomsP r) (hb' : b ∈ G.atomsP l ++ G.atomsP r)
    (hne : a ≠ b) (hpair : appPair registry ctx a b = true)
    (hna : normNodeTerm registry.theory a = a) (hnb : normNodeTerm registry.theory b = b)
    (hra : resolvedIn registry ctx a = a) (hrb : resolvedIn registry ctx b = b)
    (hab : openEq registry.theory a b = false) (hap : atomsApartIn registry ctx a b = false)
    (hmemo : (a, b) ∉ memo.atomSplit) : EqualCaseHeld registry ctx a b := by
  by_contra hheld
  simp only [EqualCaseHeld, not_forall] at hheld
  obtain ⟨e, he, hen⟩ := hheld
  have hmove := mem_groupAtomMoves_of_app hG hlr hl hr hopen hhd ha hb hpair hab hap hmemo
  have hres := resolveN_ctxDefs_eq_resolvedIn registry ctx
  have hl' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l
      = l := by rw [hres, hl]
  have hr' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r
      = r := by rw [hres, hr]
  -- the checker's cases
  have hc : checkSplitGroupAtomsReduction registry next ctx l r a b =
      some [next.case registry.theory (atomEquations registry.theory a b) ctx,
        next.case registry.theory [.formula (.atom false (.mEq a b))] ctx] := by
    unfold checkSplitGroupAtomsReduction
    dsimp only
    refine ite_eq_left_iff.mpr fun hP => absurd ?_ hP
    simp only [hl', hr', Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨hne, List.any_eq_true.mpr ⟨_, hlr, by simp [isEquationOf]⟩⟩,
      List.any_eq_true.mpr ⟨G, hG, by simp [ha', hb']⟩⟩
  -- the equal case adds `e`, which the leaf lacks
  have hp₁ : progresses ctx [next.case registry.theory (atomEquations registry.theory a b) ctx]
      (readCtx ctx) = true :=
    FormulaMoves.progresses_case he (isNode_of_mem_atomEquations he) hen
  -- the apart case adds the negated equation, which the leaf lacks
  have hp₂ : progresses ctx [next.case registry.theory [.formula (.atom false (.mEq a b))] ctx]
      (readCtx ctx) = true := by
    refine FormulaMoves.progresses_case (List.mem_singleton_self _) rfl ?_
    rw [toNormal_negEq hna hnb]
    intro hk
    rcases formula_mem_of_mem_readCtx hk with hk | ⟨_, _, hk⟩
    · have hneg : (a, b) ∈ negEqs ctx := List.mem_filterMap.mpr ⟨_, hk, rfl⟩
      have hra' : resolveN (ctxDefs registry.theory ctx)
          ((ctxDefs registry.theory ctx).length + 1) a = a := by rw [hres, hra]
      have hrb' : resolveN (ctxDefs registry.theory ctx)
          ((ctxDefs registry.theory ctx).length + 1) b = b := by rw [hres, hrb]
      revert hap
      unfold atomsApartIn
      rw [Bool.eq_false_iff, ne_eq]
      intro hap
      apply hap
      exact List.any_eq_true.mpr ⟨(a, b),
        List.mem_map.mpr ⟨(a, b), hneg, by dsimp only; rw [hra', hrb']⟩, by simp⟩
    · cases hk
  obtain ⟨_, hacc⟩ := AttackerMoves.accept_of_progress (registry := registry) (D := D)
    (r := .splitGroupAtoms l r a b) hc (by
      intro c hc'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact hp₁
      · exact hp₂)
  exact AttackerMoves.acceptedMoves_ne_nil_of_completion (by unfold completionMoves; simp [hmove])
    hacc hm

/-- **Where the leaf has the equal case of the split of two applications that are not equal open
terms, it fails an equation smaller than the equation they are atoms of** (`SmallerFails`): at an
argument-wise symbol, the equal case is the equations of their arguments, one of which fails, as
`equated` is a congruence there (`equated_func_congr`); at two marked applications, it is their
own equation, which fails.  The leaf has each as the checker writes it, which fails where the
equation does and is no larger after the definitions (`eqTerm_of_toNormal_mem`, under `hsize`). -/
theorem smallerFails_of_equalCaseHeld {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hsize : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern),
      t.constructorOnly = true →
        sizeOf ((normNodeTerm registry.theory t).subst θ) ≤ sizeOf (t.subst θ))
    {l r a b : Sig.GTermPattern} (hpair : appPair registry ctx a b = true) (hne : a ≠ b)
    (hab : openEq registry.theory a b = false)
    (hra : resolvedIn registry ctx a = a) (hrb : resolvedIn registry ctx b = b)
    (hca : a.constructorOnly = true) (hcb : b.constructorOnly = true)
    (hsz : sizeOf a + sizeOf b < sizeOf l + sizeOf r)
    (hheld : EqualCaseHeld registry ctx a b) : SmallerFails registry ctx l r := by
  -- the two do not hold equal
  have hnab : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) a b = false := by
    simp only [resolvedIn] at hra hrb
    simp only [equated, hra, hrb, hab, Bool.or_false, beq_eq_false_iff_ne, ne_eq]
    exact hne
  obtain ⟨f, as, rfl⟩ : ∃ f as, a = .func f as := by
    cases a with
    | func f as => exact ⟨f, as, rfl⟩
    | metaVar _ | fresh _ | const _ => cases hpair
  obtain ⟨g, bs, rfl⟩ : ∃ g bs, b = .func g bs := by
    cases b with
    | func g bs => exact ⟨g, bs, rfl⟩
    | metaVar _ | fresh _ | const _ => cases hpair
  simp only [appPair, Bool.and_eq_true, beq_iff_eq] at hpair
  obtain ⟨⟨rfl, hlen⟩, -⟩ := hpair
  have hargs : ∀ {cs : List Sig.GTermPattern}, (GTermPattern.func f cs).constructorOnly = true →
      ∀ c ∈ cs, c.constructorOnly = true := fun h c hc => by
    simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
    exact h.2 c hc
  by_cases hf : registry.theory.argwise f = true
  · -- the equations of the arguments: one fails
    have heqs : atomEquations registry.theory (.func f as) (.func f bs) =
        (as.zip bs).map fun e => Constraint.eqTerm e.1 e.2 := by
      simp [atomEquations, hf, hlen]
    obtain ⟨x, hx, hxf⟩ : ∃ x ∈ as.zip bs, equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) x.1 x.2 = false := by
      by_contra hno
      simp only [not_exists, not_and, Bool.not_eq_false] at hno
      rw [equated_func_congr f hlen hno] at hnab
      cases hnab
    have hx₁ := (List.of_mem_zip hx).1
    have hx₂ := (List.of_mem_zip hx).2
    obtain ⟨a', b', hin, heq, hsa, hsb⟩ := eqTerm_of_toNormal_mem hsize (hargs hca _ hx₁)
      (hargs hcb _ hx₂) (hheld _ (by rw [heqs]; exact List.mem_map.mpr ⟨x, hx, rfl⟩))
    refine ⟨a', b', hin, heq.trans hxf, ?_⟩
    rw [resolvedIn_of_mem_args hra hx₁] at hsa
    rw [resolvedIn_of_mem_args hrb hx₂] at hsb
    have h₁ := sizeOf_lt_func (f := f) hx₁
    have h₂ := sizeOf_lt_func (f := f) hx₂
    omega
  · -- the equation of the two marked applications
    have heqs : atomEquations registry.theory (.func f as) (.func f bs) =
        [Constraint.eqTerm (.func f as) (.func f bs)] := by
      simp [atomEquations, hf]
    obtain ⟨a', b', hin, heq, hsa, hsb⟩ := eqTerm_of_toNormal_mem hsize hca hcb
      (hheld _ (by rw [heqs]; exact List.mem_singleton_self _))
    refine ⟨a', b', hin, heq.trans hnab, ?_⟩
    rw [hra] at hsa
    rw [hrb] at hsb
    omega

/-- **An equation of the leaf between sides the definitions leave alone, whose sides are not equal
open terms, has its pairs of applications settled, or the leaf fails a smaller equation,
leaf has a move** (`AppsSettled`, `SmallerFails`): the split of a pair, taken in the order the
search lists the atoms, is a move unless the leaf has its equal case
(`equalCaseHeld_of_noMove`), which makes the leaf fail a smaller equation
(`smallerFails_of_equalCaseHeld`).  The sides are open normal forms that pass the shape tests,
over a carrier that invents no name and has the construction laws, under `hsize`. -/
theorem appsSettled_of_noMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsize : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern),
      t.constructorOnly = true →
        sizeOf ((normNodeTerm registry.theory t).subst θ) ≤ sizeOf (t.subst θ))
    (hm : acceptedMoves registry D ctx memo next = [])
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hls : l.passes ShapeTest.scope = true) (hrs : r.passes ShapeTest.scope = true)
    (hlN : normPat registry.theory l = l) (hrN : normPat registry.theory r = r)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (hopen : openEq registry.theory l r = false) :
    AppsSettled registry ctx memo l r ∨ SmallerFails registry ctx l r := by
  by_cases hS : SmallerFails registry ctx l r
  · exact .inr hS
  refine .inl fun G hG hhd hop hinv hunit u hu v hv huv hpair => ?_
  by_contra hno
  simp only [not_or, Bool.not_eq_true] at hno
  obtain ⟨ho, hap, hs₁, hs₂⟩ := hno
  -- what the atoms have
  have hfacts : ∀ c ∈ G.atomsP l ++ G.atomsP r, c.passes ShapeTest.scope = true ∧
      normNodeTerm registry.theory c = c ∧ resolvedIn registry ctx c = c := fun c hc =>
    (List.mem_append.mp hc).elim (fun h => atom_facts hK hL G h hls hlN hl)
      (fun h => atom_facts hK hL G h hrs hrN hr)
  have hsz := sizeOf_atoms_lt G hop hinv hunit (GTermPattern.wellFormed_of_scope hls)
    (GTermPattern.wellFormed_of_scope hrs) hhd hu hv huv
  have hfu := hfacts u hu
  have hfv := hfacts v hv
  rcases exists_zipIdx_drop (List.mem_eraseDups.mpr hu) (List.mem_eraseDups.mpr hv) huv with
    ⟨i, hi, hvi⟩ | ⟨j, hj, huj⟩
  · have hheld := equalCaseHeld_of_noMove hm hG hlr hl hr hopen hhd hi hvi hu hv huv hpair
      hfu.2.1 hfv.2.1 hfu.2.2 hfv.2.2 ho hap hs₁
    exact hS (smallerFails_of_equalCaseHeld hsize hpair huv ho hfu.2.2 hfv.2.2
      (GTermPattern.constructorOnly_of_scope hfu.1) (GTermPattern.constructorOnly_of_scope hfv.1)
      hsz hheld)
  · have hpair' : appPair registry ctx v u = true := by rw [appPair_comm]; exact hpair
    have ho' : openEq registry.theory v u = false := by rw [openEq_comm]; exact ho
    have hheld := equalCaseHeld_of_noMove hm hG hlr hl hr hopen hhd hj huj hv hu (Ne.symm huv)
      hpair' hfv.2.1 hfu.2.1 hfv.2.2 hfu.2.2 ho' (by rw [atomsApartIn_comm]; exact hap) hs₂
    exact hS (smallerFails_of_equalCaseHeld hsize hpair' (Ne.symm huv) ho' hfv.2.2 hfu.2.2
      (GTermPattern.constructorOnly_of_scope hfv.1) (GTermPattern.constructorOnly_of_scope hfu.1)
      (by omega) hheld)

/-- **An equation of the leaf between sides the definitions leave alone, that is no definition of
an unsorted metavariable and whose sides are not equal open terms, is one the search's moves and
closers in a group leave, or the leaf has a move or is closed**: the counting closers
(`leafCloses_of_countedApart`), the split of two atoms (`atomsSettled_of_noMove`; of two
applications, unless the leaf fails a smaller equation, `appsSettled_of_noMove`), the solution
for a metavariable of coefficient `±1` (`acceptedMoves_ne_nil_of_groupSolution`), or a linear
move in a torsion-free group (`acceptedMoves_ne_nil_of_linearMove`), either of which may be about
a side the other side mentions (`hsides`).  Over a carrier with the shape law and the construction
laws that invents no name, under `hsize`, in a well-formed context without destructors whose
equations have open normal forms for sides (`EqSidesNormal`), from a supply that bounds it. -/
theorem groupLeft_of_noMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hsize : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern),
      t.constructorOnly = true →
        sizeOf ((normNodeTerm registry.theory t).subst θ) ≤ sizeOf (t.subst θ))
    (hb : next.Bounds ctx) (hsh : Passes ShapeTest.scope ctx)
    (hnorm : EqSidesNormal registry ctx)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false)
    {l r : Sig.GTermPattern} (hlr' : Constraint.eqTerm l r ∈ readCtx ctx)
    (hl : resolvedIn registry ctx l = l) (hr : resolvedIn registry ctx r = r)
    (hdef : isDefinition (groupSorted registry ctx) (l, r) = false)
    (hopen : openEq registry.theory l r = false)
    (hsides : ∀ y, groupSorted registry ctx y = false →
      (l = .metaVar y → y ∈ r.metas) ∧ (r = .metaVar y → y ∈ l.metas)) :
    GroupLeft registry ctx memo l r := by
  have hlr := eqTerm_mem_of_mem_readCtx hlr'
  have hpass := passes_of_eqTerm hsh (.inl hlr')
  obtain ⟨hlN, hrN⟩ := hnorm l r hlr'
  refine ⟨fun h => absurd (leafCloses_of_countedApart hlr' hl hr h) (by rw [hlc]; simp),
    atomsSettled_of_noMove hm hlr hl hr hopen,
    appsSettled_of_noMove hK hL hsize hm hlr hpass.1 hpass.2 hlN hrN hl hr hopen, ?_⟩
  intro G hG hhd hop hinv
  refine ⟨fun y hy hys => ?_, fun htf => ?_⟩
  · -- the solution for `?y` is a move
    by_contra hsol
    rw [not_and_or] at hsol
    exact acceptedMoves_ne_nil_of_groupSolution hsearch hL hsh hG hop hinv hlr hdef hopen hhd hy
      hys (hsides y hys).1 (hsides y hys).2 hsol hm
  · -- the linear move is a move
    cases hlm : linearMove registry.theory (groupSorted registry ctx)
        (hasDef (ctxDefs registry.theory ctx)) G l r with
    | none => rfl
    | some mv =>
        exact (acceptedMoves_ne_nil_of_linearMove hsearch hL hK hb hsh hG htf hop hinv hlr hdef
          hopen hhd hsides hlm hm).elim

/-- **Sides the definitions leave alone of an equation that fails are not equal open terms.** -/
theorem openEq_eq_false_of_equated {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {p q : Sig.GTermPattern}
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false)
    (hpr : resolvedIn registry ctx p = p) (hqr : resolvedIn registry ctx q = q) :
    openEq registry.theory p q = false := by
  simp only [resolvedIn] at hpr hqr
  simp only [equated, hpr, hqr, Bool.or_eq_false_iff] at hne
  exact hne.2

/-- **An equation at a base's head that the checker does not decompose is one the search's moves
in a group leave, or the leaf has a move** (`GroupLeft`): its sides are no metavariables
(`not_metaVar_of_undecomposed`), so it is no definition, and they are not equal open terms, since
the equation fails. -/
theorem groupLeft_of_step {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hsize : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern),
      t.constructorOnly = true →
        sizeOf ((normNodeTerm registry.theory t).subst θ) ≤ sizeOf (t.subst θ))
    (hb : next.Bounds ctx) (hsh : Passes ShapeTest.scope ctx)
    (hnorm : EqSidesNormal registry ctx)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false)
    {p q : Sig.GTermPattern} (hp : Constraint.eqTerm p q ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false)
    (hpr : resolvedIn registry ctx p = p) (hqr : resolvedIn registry ctx q = q)
    (hcs : checkDecomposeTermEqReduction registry next ctx p q = none) :
    GroupLeft registry ctx memo p q := by
  obtain ⟨hnp, hnq⟩ := not_metaVar_of_undecomposed hp hpr hqr hcs
  have hdef : isDefinition (groupSorted registry ctx) (p, q) = false := by
    cases p with
    | metaVar y => exact absurd rfl (hnp y)
    | fresh _ | const _ | func _ _ =>
        cases q with
        | metaVar y => exact absurd rfl (hnq y)
        | fresh _ | const _ | func _ _ => rfl
  exact groupLeft_of_noMove hsearch hK hL hsize hb hsh hnorm hm hlc hp hpr hqr hdef
    (openEq_eq_false_of_equated hne hpr hqr)
    fun y _ => ⟨fun h => absurd h (hnp y), fun h => absurd h (hnq y)⟩

/-- **The equation of a metavariable `?m` with an application `R` that the definitions leave
alone, which fails, is one the search's moves in a group leave, or the leaf has a move**
(`GroupLeft`), in the orientation the leaf has it.  `R` mentions `?m`: the definitions would
read the equation as the definition of `?m` otherwise (`mem_metas_of_ctxEqPairs`).  So the
equation is no definition, the solution for `?m`, where its coefficient is `±1`, differs from
the equation (`?0 = ?0·?0`, solved by `?0 = one`), and the sides are not equal open terms, since
the equation fails. -/
theorem groupLeft_of_occurs {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hsize : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern),
      t.constructorOnly = true →
        sizeOf ((normNodeTerm registry.theory t).subst θ) ≤ sizeOf (t.subst θ))
    (hb : next.Bounds ctx) (hsh : Passes ShapeTest.scope ctx)
    (hnorm : EqSidesNormal registry ctx)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false)
    {m : TermMetaId} {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (hin : Constraint.eqTerm (.metaVar m) (.func f as) ∈ readCtx ctx ∨
      Constraint.eqTerm (.func f as) (.metaVar m) ∈ readCtx ctx)
    (heq : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar m) (.func f as) = false)
    (hmr : resolvedIn registry ctx (.metaVar m) = .metaVar m)
    (hRr : resolvedIn registry ctx (.func f as) = .func f as) :
    (Constraint.eqTerm (.metaVar m) (.func f as) ∈ readCtx ctx →
        GroupLeft registry ctx memo (.metaVar m) (.func f as)) ∧
      (Constraint.eqTerm (.func f as) (.metaVar m) ∈ readCtx ctx →
        GroupLeft registry ctx memo (.func f as) (.metaVar m)) := by
  -- `R` mentions `?m`
  have hres := resolveN_ctxDefs_eq_resolvedIn registry ctx
  have hmR : m ∈ (GTermPattern.func f as).metas := by
    refine mem_metas_of_ctxEqPairs (T := registry.theory) (ctx := ctx)
      (hin.imp (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))
        (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))) ?_ ?_
    · exact hasDef_eq_false_of_mem_resolveN (ctxDefs_acyclic _ _) (.metaVar m)
        (by rw [hres, hmr]; simp)
    · exact fun y hy => hasDef_eq_false_of_mem_resolveN (ctxDefs_acyclic _ _) (.func f as)
        (by rw [hres, hRr]; exact hy)
  have hc : (GTermPattern.func f as).metas.contains m = true := List.contains_iff_mem.mpr hmR
  have hopen := openEq_eq_false_of_equated heq hmr hRr
  have hopen' : openEq registry.theory (.func f as) (.metaVar m) = false :=
    openEq_eq_false_of_equated (by rw [equated_comm]; exact heq) hRr hmr
  have hfy : ∀ y, GTermPattern.func f as ≠ .metaVar y := fun _ h => by cases h
  have hd₁ : isDefinition (groupSorted registry ctx) (.metaVar m, .func f as) = false := by
    show (!groupSorted registry ctx m && !(GTermPattern.func f as).metas.contains m) = false
    rw [hc, Bool.not_true, Bool.and_false]
  have hd₂ : isDefinition (groupSorted registry ctx) (.func f as, .metaVar m) = false := by
    show (!groupSorted registry ctx m && !(GTermPattern.func f as).metas.contains m) = false
    rw [hc, Bool.not_true, Bool.and_false]
  refine ⟨fun h => groupLeft_of_noMove hsearch hK hL hsize hb hsh hnorm hm hlc h hmr hRr hd₁ hopen
      fun y _ => ⟨fun h => ?_, fun h => absurd h (hfy y)⟩,
    fun h => groupLeft_of_noMove hsearch hK hL hsize hb hsh hnorm hm hlc h hRr hmr hd₂ hopen'
      fun y _ => ⟨fun h => absurd h (hfy y), fun h => ?_⟩⟩
  · cases h; exact hmR
  · cases h; exact hmR

end Tamalean.Metatheory.Refutation.Search
