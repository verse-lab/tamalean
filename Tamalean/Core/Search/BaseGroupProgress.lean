module

public import Tamalean.Core.Search.SortProgress
public import Tamalean.Core.Search.GroundProgress
import Tamalean.Core.Search.EquationMoves
import Tamalean.Core.Proof.Checker.DefVariantsSound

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
  ~2`, where `?0 = ?3·?1⁻¹` leaves `?3·?3·?1 = ~2`, and `?0·?0 = ~1·~1`, whose root is
  `?0 = ~1` (`acceptedMoves_ne_nil_of_linearMove`);
* **the counting closers** (`groupConflict`, `atomConflict`): `?0·?0 = ~1`, where `2` does not
  divide `1` (`leafCloses_of_countedApart`);
* **the split of two atoms into equal or apart** (`splitGroupAtoms`), for a sorted metavariable
  and a name or another sorted metavariable of its sort: `?0·?0·?2 = ~1` with `?2` sorted fresh,
  split on `?2` and `~1` (`atomsSettled_of_noMove`).

What is left (`GroupLeft`) is an equation that these leave: the counts do not refute it, every
sorted metavariable and atom of its sort are apart in the leaf or split on the path already, no
unsorted metavariable has coefficient `±1`, and the search has no linear move.  Among these: an
equation with two atoms that are applications (`pk(?0)·?2·?2 = pk(?1)`, whose split of `pk(?0)`
and `pk(?1)` into equal or apart the search takes and this file does not read); one with a side
that is an unsorted metavariable (`?0 = inv(?0)`, which the root `?0 = one` answers only where
the normal form of `?0·?0⁻¹` mentions no `?0`); and one in a group whose operation is not binary
or whose inverse is not unary (no carrier the frontend builds).  Tamarin unifies such equations
modulo AC after its variants (`unifyLTerm`, `lib/term/src/Term/Unification.hs:142`, through Maude,
`unifyViaMaude`, `lib/term/src/Term/Maude/Process.hs:205`), and finds their unifiers there.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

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
      && atomsApart T neqs irrs sortedPats sorts q u) || insideAtom G T.argwise rirrs u q)
    d u % (Int.gcd G.modulus (gcdList (free.map d)) : Int) != 0

/-- **The counting closers refute the equation `l = r` of the context `ctx`** (`groupConflict`,
`atomConflict`), read with the context's sorted metavariables, irreducible applications, sort
conditions and negated equations after its definitions, in a group the carrier records: the
degrees of the sides differ (`degreesDiffer`), or the counts of an atom do (`countsDiffer`). -/
@[expose] def CountedApart (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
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
@[expose] def atomSort (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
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
@[expose] def atomsApartIn (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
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
@[expose] def AtomsSettled (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (l r : Sig.GTermPattern) : Prop :=
  ∀ G ∈ registry.theory.groups, (G.headed l || G.headed r) = true →
    ∀ u ∈ G.atomsP l ++ G.atomsP r, ∀ v ∈ G.atomsP l ++ G.atomsP r, u ≠ v →
      (∃ m, u = .metaVar m) → (atomSort registry ctx u).isSome = true →
      atomSort registry ctx u = atomSort registry ctx v →
      openEq registry.theory u v = true ∨ atomsApartIn registry ctx u v = true ∨
        (u, v) ∈ memo.atomSplit ∨ (v, u) ∈ memo.atomSplit

/-- **An equation `l = r` of the leaf that the search's moves and closers in a group leave**: the
counting closers do not refute it (`CountedApart`, read on the leaf's expansion, as the closers
read it), the split of two atoms leaves its pairs of a sorted metavariable and an atom of its sort
(`AtomsSettled`, on the path's record `memo`), and in every group the carrier records with a
symbol at the head of a side, whose operation is binary and whose inverse is unary, every unsorted
metavariable of the equation stays in both normal forms the search reads its solutions off
(`groupSolutions`: its coefficient is not `1` or `-1`, or it occurs inside another atom too), and,
where the group is torsion-free and neither side is an unsorted metavariable, the search has no
linear move on the equation (`linearMove`).  `pk(?0)·?2·?2 = pk(?1)`, but no longer `?0·~1 = ~2`,
which the search solves for `?0`, `?0·?0 = ~1·~1`, whose root `?0 = ~1` is a move,
`?0·?0 = ~1`, which the count of `~1` refutes, nor `?0·?0·?2 = ~1` with `?2` sorted fresh, where
the search splits `?2` and `~1`. -/
@[expose] def GroupLeft (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (l r : Sig.GTermPattern) : Prop :=
  ¬ CountedApart registry (readCtx ctx) l r ∧
  AtomsSettled registry ctx memo l r ∧
  ∀ G ∈ registry.theory.groups, (G.headed l || G.headed r) = true →
    Sig.funArity G.op = 2 → (∀ i, G.inv = some i → Sig.funArity i = 1) →
    (∀ y ∈ l.metas ++ r.metas, groupSorted registry ctx y = false →
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, r]) l)).metas ∧
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, l]) r)).metas) ∧
    (registry.theory.torsionFree G = true →
      (∀ y, groupSorted registry ctx y = false → l ≠ .metaVar y ∧ r ≠ .metaVar y) →
      linearMove registry.theory (groupSorted registry ctx)
        (hasDef (ctxDefs registry.theory ctx)) G l r = none)

/-- **The counting closers close a leaf with an equation they refute** (`CountedApart`), between
sides the definitions leave alone: the closers read the equations of the leaf's expansion after
its definitions, among them this one as it stands. -/
theorem leafCloses_of_countedApart {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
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
  | metaVar x => simp [GTermPattern.metas] at h; rw [h]
  | fresh _ | const _ => simp [GTermPattern.metas] at h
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
      simp [resolveN, GTermPattern.subst,
        defsSubst_of_hasDef_eq_false (ha m (by simp [GTermPattern.metas]))]
  | fresh k => exact resolveN_fresh defs k _
  | const c => exact resolveN_const defs c _
  | func f as => exact absurd rfl (hf f as)

/-- **An atom with a sort is no application** (`atomSort`). -/
theorem atomSort_func (registry : GRuleRegistry Sig) (ctx : Ctx Sig) {a : Sig.GTermPattern}
    (hs : (atomSort registry ctx a).isSome = true) : ∀ f as, a ≠ .func f as := by
  rintro f as rfl
  simp [atomSort] at hs

/-- **The search proposes the split of two atoms of an equation in a group**
(`groupAtomMoves`): the equation `l = r` of the leaf between sides the definitions leave alone,
whose sides are not equal open terms, has a side headed by a symbol of the group `G`; `a` comes
before `b` among the atoms of its sides; one of them is a metavariable and both have one sort
(`atomSort`); and the two are not equal open terms, not apart in the leaf (`atomsApartIn`), and
not split on the path (`Memo.atomSplit`). -/
theorem mem_groupAtomMoves_of {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {memo : Memo Sig}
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
  have hkind : (match (generalizing := false) a, b with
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
      | _, _ => false) = true := by
    obtain ⟨s, hsa⟩ := Option.isSome_iff_exists.mp hs
    rw [hsab] at hsa
    have hsa' : atomSort registry ctx a = some s := hsab ▸ hsa
    rcases hmv with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [hsa', hsa, beq_self_eq_true]
    · cases a <;> simp only [hsa', hsa, beq_self_eq_true]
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

/-- **The split of two atoms the search proposes is a move** (`mem_groupAtomMoves_of`): the
checker gives its two cases (`checkSplitGroupAtomsReduction`), and each adds a constraint the leaf
lacks.  The equal case adds the equation of the two atoms, which the leaf does not have: one of
them is a metavariable without a definition, and the definitions would read the equation as one
(`mem_metas_of_ctxEqPairs`).  The apart case adds their negated equation, which the leaf does not
have, as the two are not apart in it. -/
theorem splitAtoms_noMove {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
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
    · have := mem_metas_of_ctxEqPairs (.inl hk) (hdef _ ha' m (by simp [GTermPattern.metas]))
        (hdef _ hb')
      exact hne (eq_metaVar_of_mem_metas hfb this).symm
    · have := mem_metas_of_ctxEqPairs (.inr hk) (hdef _ hb' m (by simp [GTermPattern.metas]))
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
theorem atomsApartIn_comm (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (u v : Sig.GTermPattern) :
    atomsApartIn registry ctx u v = atomsApartIn registry ctx v u := by
  unfold atomsApartIn
  congr 1
  funext p
  rw [Bool.or_comm]

/-- **An equation of the leaf between sides the definitions leave alone, whose sides are not equal
open terms, has its pairs of a sorted metavariable and an atom of its sort settled, or the leaf has
a move** (`AtomsSettled`): the split of the pair, taken in the order the search lists the atoms
(`splitAtoms_noMove`). -/
theorem atomsSettled_of_noMove {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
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

/-- **An equation of the leaf between sides the definitions leave alone, that is no definition of
an unsorted metavariable and whose sides are not equal open terms, is one the search's moves and
closers in a group leave, or the leaf has a move or is closed**: the counting closers
(`leafCloses_of_countedApart`), the split of two atoms (`atomsSettled_of_noMove`), the solution
for a metavariable of coefficient `±1` (`acceptedMoves_ne_nil_of_groupSolution`), which may be a
side the other side mentions (`hsides`), or a linear move in a torsion-free group
(`acceptedMoves_ne_nil_of_linearMove`).  Over
a carrier with the shape law and the construction laws, in a well-formed context without
destructors, from a supply that bounds it. -/
theorem groupLeft_of_noMove {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hL : registry.theory.ConstructionLaws)
    (hb : next.Bounds ctx) (hsh : Passes ShapeTest.scope ctx)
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
  refine ⟨fun h => absurd (leafCloses_of_countedApart hlr' hl hr h) (by rw [hlc]; simp),
    atomsSettled_of_noMove hm hlr hl hr hopen, ?_⟩
  intro G hG hhd hop hinv
  refine ⟨fun y hy hys => ?_, fun htf hs => ?_⟩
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
        exact (acceptedMoves_ne_nil_of_linearMove hsearch hL hb hsh hG htf hop hinv hlr hdef hopen
          hhd hs hlm hm).elim

/-- **Sides the definitions leave alone of an equation that fails are not equal open terms.** -/
theorem openEq_eq_false_of_equated {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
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
theorem groupLeft_of_step {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hL : registry.theory.ConstructionLaws)
    (hb : next.Bounds ctx) (hsh : Passes ShapeTest.scope ctx)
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
  exact groupLeft_of_noMove hsearch hL hb hsh hm hlc hp hpr hqr hdef
    (openEq_eq_false_of_equated hne hpr hqr)
    fun y _ => ⟨fun h => absurd h (hnp y), fun h => absurd h (hnq y)⟩

/-- **The equation of a metavariable `?m` with an application `R` that the definitions leave
alone, which fails, is one the search's moves in a group leave, or the leaf has a move**
(`GroupLeft`), in the orientation the leaf has it.  `R` mentions `?m`: the definitions would
read the equation as the definition of `?m` otherwise (`mem_metas_of_ctxEqPairs`).  So the
equation is no definition, the solution for `?m`, where its coefficient is `±1`, differs from
the equation (`?0 = ?0·?0`, solved by `?0 = one`), and the sides are not equal open terms, since
the equation fails. -/
theorem groupLeft_of_occurs {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hL : registry.theory.ConstructionLaws)
    (hb : next.Bounds ctx) (hsh : Passes ShapeTest.scope ctx)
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
  refine ⟨fun h => groupLeft_of_noMove hsearch hL hb hsh hm hlc h hmr hRr hd₁ hopen
      fun y _ => ⟨fun h => ?_, fun h => absurd h (hfy y)⟩,
    fun h => groupLeft_of_noMove hsearch hL hb hsh hm hlc h hRr hmr hd₂ hopen'
      fun y _ => ⟨fun h => absurd h (hfy y), fun h => ?_⟩⟩
  · cases h; exact hmR
  · cases h; exact hmR

end Tamalean.Core.Refutation.Search
