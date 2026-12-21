module

public import Tamalean.Metatheory.Theories.PerSymbol.Parts
public import Tamalean.Metatheory.Theories.PerSymbol.ExtractingGroup

/-!
# A rule that extracts over a table's groups, decided per table

The checks the kernel decides for a table with a group whose atoms merge and a rule that extracts
over it, such as homomorphic encryption over groups:

* `mergedAtB`: a group entry at `op` with a linear merge into `C` over the group at `h`, `C`'s rule
  at the unit, and their symbols kept; the carrier of a model over the table has the merged group
  there (`PerSymbolTheory.mergedCarrier`);
* `overAtB`: the rule at `d` extracts the value of the merge from `C` and gives the lower unit at
  the unit, with the arities and symbols `overLaws_of_entries` asks for; then `d`'s laws over the
  slices below hold in the carrier (`PerSymbolTheory.overLaws`).

`overShape` proposes the symbols to the frontend, which the kernel's checks then decide;
`mergedShape` those of a merged group with no rule over it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.Group (mergedSymbols deductionM)

variable {TSig : GTermSignature} {P : PerSymbol TSig}

/-- **A group entry at `op` whose merge into `C` is linear over the group at `h`**, with `C`'s rule
at the unit, decided. -/
def mergedAtB (P : PerSymbol TSig) (op i u C : TSig.FunSym) (n j : Nat) (h hi e : TSig.FunSym) :
    Bool :=
  (match P.lookup op with
    | some (.group i' u' (some (.linear C' n' j' h' none))) =>
        decide (i' = i) && decide (u' = u) && decide (C' = C) && decide (n' = n) &&
          decide (j' = j) && decide (h' = h)
    | _ => false) &&
  (match P.lookup i with
    | some (.inverse m u') => decide (m = op) && decide (u' = u)
    | _ => false) &&
  keptAt P u &&
  (match P.lookup C with
    | some (.root (.rules [r])) => decide (r = unitRule C n j e u)
    | _ => false) &&
  groupAtB P h hi e && decide (j < n)

variable {op i u C h hi e : TSig.FunSym} {n j : Nat}

theorem mergedAt_of_check (hm : mergedAtB P op i u C n j h hi e = true) :
    P.lookup op = some (.group i u (some (.linear C n j h none))) ∧
      P.lookup i = some (.inverse op u) ∧ P.lookup u = some .kept ∧
      P.lookup C = some (.root (.rules [unitRule C n j e u])) ∧
      P.lookup h = some (.group hi e none) ∧ P.lookup hi = some (.inverse h e) ∧ j < n := by
  unfold mergedAtB at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hm
  obtain ⟨g1, g2, g3⟩ := groupAt_of_check h5
  refine ⟨?_, ?_, lookup_of_keptAt h3, ?_, g1, g2, h6⟩
  · split at h1
    · next i' u' C' n' j' h' hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h1
        exact hl
    · cases h1
  · split at h2
    · next m u' hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [hl, h2.1, h2.2]
    · cases h2
  · split at h4
    · next r hl =>
        simp only [decide_eq_true_eq] at h4
        rw [hl, h4]
    · cases h4

/-- **What the rule at `d` needs of the table beyond its rules**, for `overLaws_of_entries`. -/
structure OverAt (P : PerSymbol TSig) (d C u e : TSig.FunSym) (ps qs qs' : List (GTermPattern TSig))
    (x : TermMetaId) (op i : TSig.FunSym) (n j : Nat) (h hi : TSig.FunSym) : Prop where
  clash : clash (GTermPattern.func d (.func C ps :: qs)) (.func d (.func u [] :: qs')) = true
  xj : ps[j]? = some (.metaVar x)
  lin : linearAt ps qs j = true
  psn : ps.length = n
  Co : C ≠ op
  Ci : C ≠ i
  Cu : C ≠ u
  io : i ≠ op
  uo : u ≠ op
  ui : u ≠ i
  op2 : TSig.funArity op = 2
  i1 : TSig.funArity i = 1
  u0 : TSig.funArity u = 0
  Cn : TSig.funArity C = n
  e_kept : P.lookup e = some .kept
  h2 : TSig.funArity h = 2
  hi1 : TSig.funArity hi = 1
  e0 : TSig.funArity e = 0
  qs_d : qs.length + 1 = TSig.funArity d
  d_off : mergedSymbols op i u C d = false

/-- `OverAt`, decided. -/
def overAtB (P : PerSymbol TSig) (d C u e : TSig.FunSym) (ps qs qs' : List (GTermPattern TSig))
    (x : TermMetaId) (op i : TSig.FunSym) (n j : Nat) (h hi : TSig.FunSym) : Bool :=
  clash (GTermPattern.func d (.func C ps :: qs)) (.func d (.func u [] :: qs')) &&
    decide (ps[j]? = some (.metaVar x)) && linearAt ps qs j && decide (ps.length = n) &&
    decide (C ≠ op) && decide (C ≠ i) && decide (C ≠ u) && decide (i ≠ op) && decide (u ≠ op) &&
    decide (u ≠ i) && decide (TSig.funArity op = 2) && decide (TSig.funArity i = 1) &&
    decide (TSig.funArity u = 0) && decide (TSig.funArity C = n) && keptAt P e &&
    decide (TSig.funArity h = 2) && decide (TSig.funArity hi = 1) && decide (TSig.funArity e = 0) &&
    decide (qs.length + 1 = TSig.funArity d) && !mergedSymbols op i u C d

theorem overAt_of_check {d : TSig.FunSym} {ps qs qs' : List (GTermPattern TSig)} {x : TermMetaId}
    (ho : overAtB P d C u e ps qs qs' x op i n j h hi = true) :
    OverAt P d C u e ps qs qs' x op i n j h hi := by
  unfold overAtB at ho
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ne_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩ := ho
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, lookup_of_keptAt h15, h16,
    h17, h18, h19, h20⟩

/-- **The slices below the rule at `d`**: their tests hold neither `d` nor a symbol of the merged
group, and hold the lower group's, decided. -/
def belowOkB {Sig : GProtocolSignature} (Bp : TheoryDeduction Sig)
    (op i u C d h hi e : Sig.FunSym) : Bool :=
  Sig.funSymbols.all (fun g => !(Bp.inT g && mergedSymbols op i u C g)) && !Bp.inT d &&
    Bp.inT h && Bp.inT hi && Bp.inT e

theorem below_of_check {Sig : GProtocolSignature} {Bp : TheoryDeduction Sig}
    {op i u C d h hi e : Sig.FunSym} (hb : belowOkB Bp op i u C d h hi e = true) :
    (∀ g, Bp.inT g = true → mergedSymbols op i u C g = false) ∧ Bp.inT d = false ∧
      Bp.inT h = true ∧ Bp.inT hi = true ∧ Bp.inT e = true := by
  unfold belowOkB at hb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨hall, hd⟩, hh⟩, hhi⟩, he⟩ := hb
  refine ⟨fun g hg => ?_, hd, hh, hhi, he⟩
  simpa [hg] using List.all_eq_true.mp hall g (Sig.funSymbols_complete g)

/-- **The symbols of a rule that extracts over a group whose atoms merge**, as the frontend proposes
them to the kernel's checks: `[d, op, i, u, C, h, hi, e]` with `n` and `j`. -/
def overShape (P : PerSymbol TSig) : Option (List TSig.FunSym × Nat × Nat) :=
  P.entries.findSome? fun
    | (op, .group i u (some (.linear C n j h none))) =>
        match P.lookup h with
        | some (.group hi e none) =>
            P.entries.findSome? fun
              | (d, .root (.rules [(.func d₁ (.func C₁ _ :: _), .metaVar _),
                  (.func d₂ (.func u₂ [] :: _), .func e₂ [])])) =>
                  if d₁ == d && C₁ == C && d₂ == d && u₂ == u && e₂ == e then
                    some ([d, op, i, u, C, h, hi, e], n, j)
                  else none
              | _ => none
        | _ => none
    | _ => none

/-- **The symbols of a group whose atoms merge**, as the frontend proposes them to `mergedAtB`:
`[op, i, u, C, h, hi, e]` with `n` and `j`. -/
def mergedShape (P : PerSymbol TSig) : Option (List TSig.FunSym × Nat × Nat) :=
  P.entries.findSome? fun
    | (op, .group i u (some (.linear C n j h none))) =>
        match P.lookup h with
        | some (.group hi e none) => some ([op, i, u, C, h, hi, e], n, j)
        | _ => none
    | _ => none

end Tamalean.Metatheory.Theories.PerSymbol

namespace Tamalean.Metatheory.Theories.PerSymbolTheory

open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine.Theories.Group (mergedSymbols deductionM)

variable {Symbols : GTermSignature → Type} [T : NormalizedEquationalTheory Symbols]
  [PerSymbolTheory Symbols] {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (T.rtheory S))

/-- `of_table` for data: a value at the carrier of a model over the table is one at the carrier of
a model over the theory. -/
def of_tableD {Φ : GTheory Sig → Sort _}
    (h : ∀ (hc : (PerSymbol.rtheory (table S) _ (rules S) (laws S)).Composable)
      (hd : D.DisjointFrom (PerSymbol.rtheory (table S) _ (rules S) (laws S))),
      Φ (GTheory.ofRTheory (RTheory.withDestructors _ D hc hd))) :
    Φ (carrier S D hd) :=
  key _ (rtheory_eq S) _ hd
where
  key (R : RTheory Sig.toGTermSignature) (hR : R = PerSymbol.rtheory (table S) _ (rules S) (laws S))
      (hc : R.Composable) (hd : D.DisjointFrom R) :
      Φ (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) := by
    subst hR
    exact h hc hd

variable {op i u C h hi e : Sig.FunSym} {n j : Nat}

/-- **The merged group at a group entry whose merge is linear**, for the carrier. -/
theorem mergedCarrier (hm : mergedAtB (table S) op i u C n j h hi e = true) :
    Group.MergedCarrier (carrier S D hd) op i u C n j h hi e :=
  have ⟨hop, hinv, hu, hC, hh, hhi, hj⟩ := mergedAt_of_check hm
  of_table (Φ := (Group.MergedCarrier · op i u C n j h hi e)) S D hd fun hc hd =>
    mergedCarrier_withDestructors (laws S) D hc hd hop hinv hu hC hh hhi hj

/-- **The laws of the rule at `d` over the slices below**, for the carrier: the merged group's and
tests `Bp` whose normal applications land on their own layer. -/
def overLaws {d : Sig.FunSym} {ps qs qs' : List (GTermPattern Sig.toGTermSignature)}
    {x : TermMetaId} (hm : mergedAtB (table S) op i u C n j h hi e = true)
    (hdL : (table S).lookup d = some (.root (.rules (extRules d C u e ps qs qs' x))))
    (ho : overAtB (table S) d C u e ps qs qs' x op i n j h hi = true) {Bp : TheoryDeduction Sig}
    (hBpOn : Bp.NormalOnLayer (carrier S D hd)) (hb : belowOkB Bp op i u C d h hi e = true) :
    Extracting.OverLaws (carrier S D hd) (Bp.union (deductionM op i u C n j h hi e)) d :=
  have hmc := mergedAt_of_check hm
  have O := overAt_of_check ho
  have hB := below_of_check hb
  of_tableD (Φ := fun T => Bp.NormalOnLayer T →
      Extracting.OverLaws T (Bp.union (deductionM op i u C n j h hi e)) d) S D hd
    (fun hc hd hOn => overLaws_of_entries (laws S) D hc hd
      (mergedCarrier_withDestructors (laws S) D hc hd hmc.1 hmc.2.1 hmc.2.2.1 hmc.2.2.2.1
        hmc.2.2.2.2.1 hmc.2.2.2.2.2.1 hmc.2.2.2.2.2.2)
      hdL O.clash O.xj O.lin O.psn hmc.2.2.2.2.2.2 O.Co O.Ci O.Cu O.io O.uo O.ui O.op2 O.i1 O.u0
      O.Cn hmc.2.2.2.2.1 hmc.2.2.2.2.2.1 O.e_kept O.h2 O.hi1 O.e0 O.qs_d hOn hB.1 hB.2.1 O.d_off
      hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2)
    hBpOn

end Tamalean.Metatheory.Theories.PerSymbolTheory
