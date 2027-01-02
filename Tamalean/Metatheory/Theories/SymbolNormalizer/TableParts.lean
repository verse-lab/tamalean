module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.OverParts

/-!
# A theory's table parts, decided once

The frontend gives each theory of a model's table the slice of the check it passes: the table's
parts, each with the kernel's check of its kind (`TablePart.okB`).  A theory exists before any
model, so it decides its parts once, at its own declarations (`TableParts`), and they are carried
to a model's symbols: the checks only compare symbols and read their arities, so a renaming that
keeps both keeps them (`okB_rename`, `keepsB_rename`).  For a theory that states none, the
frontend prints them as the kernel computes them (`SymbolNormalizer.parts`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine Tamalean.Metatheory

/-! ## A ring acting on a group merged over its powers -/

section RingAction

variable {TSig : GTermSignature}

/-- **The symbols of a ring acting at `e`**, as `kindOf` proposes them to `ringActionAtB`:
`[a, n, z, m, o, e, nt, g]`, read off `e`'s entry. -/
def ringActionSyms? (P : SymbolNormalizer TSig) (e : TSig.FunSym) : Option (List TSig.FunSym) :=
  match P.lookup e with
  | some (.root (.action (.ring a n z m o) nt (some g))) => some [a, n, z, m, o, e, nt, g]
  | _ => none

/-- **A part at `syms` that is a ring acting on a group merged over its powers**, decided of the
table alone: the ring's sum at `a` (a group without a merge, with `n` and `z`), its product at `m`
with the unit `o`, its action at `e` with the absorbing base `nt` distributing over `g`, and `g`
associative and commutative with the unit `nt` and the merge linear in `e`'s exponent over `a`,
with the unit `o`; the eight distinct, with additive Diffie–Hellman's arities, and exactly the
part's symbols. -/
def ringActionAtB (P : SymbolNormalizer TSig) (syms : List TSig.FunSym)
    (a n z m o e nt g : TSig.FunSym) : Bool :=
  let xs := [a, n, z, m, o, e, nt, g]
  (match P.lookup e with
    | some (.root (.action (.ring a' n' z' m' o') nt' (some g'))) =>
        decide (a' = a) && decide (n' = n) && decide (z' = z) && decide (m' = m) &&
          decide (o' = o) && decide (nt' = nt) && decide (g' = g)
    | _ => false) &&
  (match P.lookup g with
    | some (.ac nt' (some (.linear e' k i a' (some o')))) =>
        decide (nt' = nt) && decide (e' = e) && decide (k = 2) && decide (i = 1) &&
          decide (a' = a) && decide (o' = o)
    | _ => false) &&
  (match P.lookup m with
    | some (.ring a' n' z' o') =>
        decide (a' = a) && decide (n' = n) && decide (z' = z) && decide (o' = o)
    | _ => false) &&
  P.groupAtB a n z && keptAt P o && keptAt P nt && decide xs.Nodup &&
  decide (xs.map TSig.funArity = [2, 1, 0, 2, 0, 2, 0, 2]) &&
  xs.all syms.contains && syms.all xs.contains

variable {P : SymbolNormalizer TSig} {syms : List TSig.FunSym} {a n z m o e nt g : TSig.FunSym}

/-- What the check proves: the eight entries, the symbols distinct with their arities, and the
part's symbols the eight. -/
theorem ringActionAt_of_check (h : ringActionAtB P syms a n z m o e nt g = true) :
    P.lookup a = some (.group n z none) ∧ P.lookup n = some (.inverse a z) ∧
    P.lookup z = some .kept ∧ P.lookup m = some (.ring a n z o) ∧ P.lookup o = some .kept ∧
    P.lookup e = some (.root (.action (.ring a n z m o) nt (some g))) ∧
    P.lookup nt = some .kept ∧ P.lookup g = some (.ac nt (some (.linear e 2 1 a (some o)))) ∧
    [a, n, z, m, o, e, nt, g].Nodup ∧
    [a, n, z, m, o, e, nt, g].map TSig.funArity = [2, 1, 0, 2, 0, 2, 0, 2] ∧
    ∀ f, syms.contains f = true ↔ f ∈ [a, n, z, m, o, e, nt, g] := by
  unfold ringActionAtB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨he, hg⟩, hm⟩, hgr⟩, ho⟩, hnt⟩, hnd⟩, har⟩, hs₁⟩, hs₂⟩ := h
  obtain ⟨g₁, g₂, g₃⟩ := groupAt_of_check hgr
  refine ⟨g₁, g₂, g₃, ?_, lookup_of_keptAt ho, ?_, lookup_of_keptAt hnt, ?_, hnd, har,
    fun f => ⟨fun hf => by simpa using hs₂ f (by simpa using hf),
      fun hf => hs₁ f hf⟩⟩
  · split at hm
    · next hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hm
        exact hl
    · cases hm
  · split at he
    · next hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
        exact hl
    · cases he
  · split at hg
    · next hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hg
        exact hl
    · cases hg

end RingAction

/-! ## Renaming a table -/

section Rename

variable {T₁ T₂ : GTermSignature} (ρ : T₁.FunSym → T₂.FunSym)

/-- A merge with its symbols renamed; one by functions becomes another that every check rejects. -/
def renameMerge : MergeForm T₁ → MergeForm T₂
  | .linear g n i h one => .linear (ρ g) n i (ρ h) (one.map ρ)
  | .cancel => .cancel
  | .rule R => .rule ⟨GTerm.rename ρ R.left, GTerm.rename ρ R.right, GTerm.rename ρ R.result⟩
  | .fn _ => .fn .cancel

/-- Exponents with their symbols renamed. -/
def renameExps : Exponents T₁ → Exponents T₂
  | .group m i o => .group (ρ m) (ρ i) (ρ o)
  | .ring a n z m o => .ring (ρ a) (ρ n) (ρ z) (ρ m) (ρ o)

/-- An entry with its symbols renamed; a rule by a function becomes another that every check
rejects. -/
def renameNorm : SymbolNorm T₁ → SymbolNorm T₂
  | .kept => .kept
  | .ac u m => .ac (ρ u) (m.map (renameMerge ρ))
  | .acOnly => .acOnly
  | .group i u m => .group (ρ i) (ρ u) (m.map (renameMerge ρ))
  | .inverse m u => .inverse (ρ m) (ρ u)
  | .ring a n z o => .ring (ρ a) (ρ n) (ρ z) (ρ o)
  | .root (.rules rs) => .root (.rules (rs.map fun e => (GTerm.rename ρ e.1, GTerm.rename ρ e.2)))
  | .root (.fn _) => .root (.fn fun _ => none)
  | .root (.action X n over) => .root (.action (renameExps ρ X) (ρ n) (over.map ρ))

/-- **A table with its symbols renamed** by an injective map. -/
def rename (hρ : Function.Injective ρ) (P : SymbolNormalizer T₁) : SymbolNormalizer T₂ where
  entries := P.entries.map fun e => (ρ e.1, renameNorm ρ e.2)
  nodup := by
    have h : (P.entries.map fun e => (ρ e.1, renameNorm ρ e.2)).map (·.1) =
        (P.entries.map (·.1)).map ρ := by simp [Function.comp_def]
    exact h ▸ P.nodup.map hρ

end Rename

/-! ## The checks keep a renaming -/

section Invariance

variable {T₁ T₂ : GTermSignature} {ρ : T₁.FunSym → T₂.FunSym} (hρ : Function.Injective ρ)
  (hA : ∀ f, T₂.funArity (ρ f) = T₁.funArity f)

/-- Splits an entry, down to its merge's shape and its rule's. -/
local macro "entry_cases " k:ident : tactic => `(tactic|
  rcases $k:ident with _ | ⟨_, _ | ⟨_, _, _, _, _ | _⟩ | _ | _ | _⟩ | _ |
    ⟨_, _, _ | ⟨_, _, _, _, _ | _⟩ | _ | _ | _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ |
    (_ | _ | ⟨_ | _, _, _ | _⟩))

omit hρ in
theorem all_congr' {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]

omit hρ in
theorem rename_entries (hρ : Function.Injective ρ) (P : SymbolNormalizer T₁) :
    (rename ρ hρ P).entries = P.entries.map fun e => (ρ e.1, renameNorm ρ e.2) := rfl

theorem lookup_rename (P : SymbolNormalizer T₁) (f : T₁.FunSym) :
    (rename ρ hρ P).lookup (ρ f) = (P.lookup f).map (renameNorm ρ) := by
  have hp : ((fun e : T₂.FunSym × SymbolNorm T₂ => decide (e.1 = ρ f)) ∘
      fun e : T₁.FunSym × SymbolNorm T₁ => (ρ e.1, renameNorm ρ e.2)) =
        fun e => decide (e.1 = f) := by
    funext e
    simp [hρ.eq_iff]
  simp only [SymbolNormalizer.lookup, rename, List.find?_map, hp, Option.map_map]
  rfl

theorem keptAt_rename (P : SymbolNormalizer T₁) (g : T₁.FunSym) :
    keptAt (rename ρ hρ P) (ρ g) = keptAt P g := by
  simp only [keptAt, lookup_rename hρ]
  cases P.lookup g with
  | none => rfl
  | some k => entry_cases k <;> rfl

theorem isOpaque_rename (P : SymbolNormalizer T₁) (g : T₁.FunSym) :
    (rename ρ hρ P).isOpaque (ρ g) = P.isOpaque g := by
  rw [Bool.eq_iff_iff, isOpaque_iff, isOpaque_iff, lookup_rename hρ]
  simp

theorem restrict_rename (P : SymbolNormalizer T₁) {sel : T₁.FunSym → Bool}
    {sel' : T₂.FunSym → Bool} (hs : ∀ f, sel' (ρ f) = sel f) :
    restrict (rename ρ hρ P) sel' = rename ρ hρ (restrict P sel) := by
  have ext : ∀ Q R : SymbolNormalizer T₂, Q.entries = R.entries → Q = R := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h
    rfl
  exact ext _ _ (by simp [restrict, rename, List.filter_map, Function.comp_def, hs])

omit hρ in
theorem patInTheoryList_eq_all (q : T₁.FunSym → Bool) :
    ∀ ps : List (GTermPattern T₁), patInTheoryList q ps = ps.all (patInTheory q)
  | [] => rfl
  | p :: ps => by simp [patInTheoryList, patInTheoryList_eq_all q ps]

omit hρ in
theorem patInTheory_rename (q : T₂.FunSym → Bool) (p : GTermPattern T₁) :
    patInTheory q (GTerm.rename ρ p) = patInTheory (q ∘ ρ) p := by
  induction p using GTerm.induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      simp only [GTerm.rename_func, patInTheory, patInTheoryList_eq_all, List.all_map,
        Function.comp_apply]
      congr 1
      exact all_congr' fun a ha => ih a ha

omit hρ in
theorem patInTheoryList_rename (q : T₂.FunSym → Bool) (ps : List (GTermPattern T₁)) :
    patInTheoryList q (ps.map (GTerm.rename ρ)) = patInTheoryList (q ∘ ρ) ps := by
  simp only [patInTheoryList_eq_all, List.all_map]
  exact all_congr' fun p _ => patInTheory_rename q p

include hρ in
theorem clash_rename (p : GTermPattern T₁) :
    ∀ q, clash (GTerm.rename ρ p) (GTerm.rename ρ q) = clash p q := by
  induction p using GTerm.induction with
  | metaVar x => intro q; cases q <;> rfl
  | fresh n => intro q; cases q <;> rfl
  | const s => intro q; cases q <;> rfl
  | func f args ih =>
      intro q
      cases q with
      | metaVar _ => rfl
      | fresh _ => rfl
      | const _ => rfl
      | func g qs =>
          have hl : ∀ (as : List (GTermPattern T₁)), (∀ a ∈ as, ∀ q, clash (GTerm.rename ρ a)
              (GTerm.rename ρ q) = clash a q) → ∀ bs, clashList (as.map (GTerm.rename ρ))
                (bs.map (GTerm.rename ρ)) = clashList as bs := by
            intro as
            induction as with
            | nil => intro _ bs; cases bs <;> rfl
            | cons a as iha =>
                intro ih bs
                cases bs with
                | nil => rfl
                | cons b bs =>
                    simp only [List.map_cons, clashList]
                    rw [ih a (by simp) b, iha (fun c hc => ih c (by simp [hc])) bs]
          simp only [GTerm.rename_func, clash, hρ.eq_iff, hl args ih qs]

omit hρ in
theorem metaVar_mem_rename (x : TermMetaId) (ps : List (GTermPattern T₁)) :
    (GTerm.metaVar x ∈ ps.map (GTerm.rename ρ)) ↔ GTerm.metaVar x ∈ ps := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    cases p <;> simp_all [GTerm.rename]
  · exact fun h => List.mem_map.mpr ⟨_, h, rfl⟩

theorem simpleRuleB_rename (P : SymbolNormalizer T₁) (f : T₁.FunSym)
    (e : GTermPattern T₁ × GTermPattern T₁) :
    simpleRuleB (rename ρ hρ P) (ρ f) (GTerm.rename ρ e.1, GTerm.rename ρ e.2) =
      simpleRuleB P f e := by
  obtain ⟨l, r⟩ := e
  have hk : (fun g => !keptAt (rename ρ hρ P) g) ∘ ρ = fun g => !keptAt P g :=
    funext fun g => by simp [keptAt_rename hρ]
  cases l <;>
    simp [simpleRuleB, keptPatB, patInTheory_rename, patInTheoryList_rename, hk, hρ.eq_iff,
      GTerm.metas_rename]

/-- Closes `F₂ (o.map (renameNorm ρ)) = F₁ o` for a match on an entry `o`, case by case. -/
local macro "lookup_cases " o:term : tactic => `(tactic|
  (cases $o:term with
    | none => rfl
    | some k' => entry_cases k' <;> simp [renameNorm, renameMerge, renameExps, hρ.eq_iff]))

include hA in
theorem recognizedB_rename (P : SymbolNormalizer T₁) (f : T₁.FunSym) (k : SymbolNorm T₁) :
    recognizedB (rename ρ hρ P) (ρ f) (renameNorm ρ k) = recognizedB P f k := by
  have hk := keptAt_rename hρ P
  match k with
  | .kept | .acOnly | .ac _ (some (.rule _)) | .ac _ (some (.fn _)) | .group _ _ (some _)
  | .root (.fn _) => rfl
  | .ac u none | .ac u (some .cancel) => simp [recognizedB, renameNorm, renameMerge, hk]
  | .ac u (some (.linear g n i h one)) =>
      simp only [recognizedB, renameNorm, renameMerge, Option.map_some, hk, lookup_rename hρ,
        Option.isNone_map]
      congr 2
      · congr 1
        lookup_cases P.lookup h
      · lookup_cases P.lookup g
  | .group i u none =>
      simp only [recognizedB, renameNorm, Option.map_none, hk, lookup_rename hρ]
      congr 1
      lookup_cases P.lookup i
  | .inverse m u =>
      simp only [recognizedB, renameNorm, lookup_rename hρ]
      lookup_cases P.lookup m
  | .ring a n z o =>
      simp only [recognizedB, renameNorm, hk, lookup_rename hρ, List.map, hA]
      have hn : decide [ρ a, ρ n, ρ z, ρ f, ρ o].Nodup = decide [a, n, z, f, o].Nodup := by
        simp [List.nodup_cons, hρ.eq_iff]
      rw [hn]
      congr 3
      lookup_cases P.lookup a
  | .root (.rules rs) =>
      simp only [recognizedB, renameNorm, List.all_map, Function.comp_def,
        simpleRuleB_rename hρ, List.pairwise_map, clash_rename hρ]
  | .root (.action X n over) =>
      simp only [recognizedB, renameNorm, hk]
      congr 1
      · congr 1
        cases X with
        | group m i o =>
            simp only [renameExps, expsEntryB, lookup_rename hρ]
            lookup_cases P.lookup m
        | ring a ng z m o =>
            simp only [renameExps, expsEntryB, lookup_rename hρ]
            lookup_cases P.lookup m
      · cases over with
        | none => rfl
        | some g =>
            simp only [Option.map_some, lookup_rename hρ]
            cases X with
            | group => lookup_cases P.lookup g
            | ring =>
                cases P.lookup g with
                | none => rfl
                | some k' =>
                    rcases k' with _ | ⟨_, _ | ⟨_, ar, pos, _, _ | _⟩ | _ | _ | _⟩ | _ |
                      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | (_ | _ | ⟨_ | _, _, _ | _⟩)
                    all_goals simp [renameNorm, renameMerge, renameExps, hρ.eq_iff]
                    rcases ar with _ | _ | _ | ar <;> rcases pos with _ | _ | pos <;>
                      simp [hρ.eq_iff]

include hA in
theorem entryOkB_rename (P : SymbolNormalizer T₁) (f : T₁.FunSym) (k : SymbolNorm T₁) :
    entryOkB (rename ρ hρ P) (ρ f) (renameNorm ρ k) = entryOkB P f k := by
  match k with
  | .kept | .ac _ (some (.linear _ _ _ _ (some _))) | .ac _ (some .cancel)
  | .ac _ (some (.rule _)) | .ac _ (some (.fn _)) | .group _ _ _ | .inverse _ _
  | .ring _ _ _ _ | .root (.rules _) | .root (.fn _) | .root (.action _ _ _) => rfl
  | .ac u none | .acOnly => simp [entryOkB, renameNorm, hA]
  | .ac u (some (.linear g n i h none)) =>
      simp only [entryOkB, renameNorm, renameMerge, Option.map_some, Option.map_none, hA,
        keptAt_rename hρ, lookup_rename hρ]
      congr 1
      cases P.lookup h with
      | none => rfl
      | some k' => entry_cases k' <;> simp [renameNorm, renameMerge, hA]

include hA in
theorem nonCancellingB_rename (P : SymbolNormalizer T₁) :
    nonCancellingB (rename ρ hρ P) = nonCancellingB P := by
  simp only [nonCancellingB, rename_entries, List.all_map, Function.comp_def]
  exact all_congr' fun e _ => entryOkB_rename hρ hA P e.1 e.2

theorem cancelAtB_rename (P : SymbolNormalizer T₁) (op u : T₁.FunSym) :
    cancelAtB (rename ρ hρ P) (ρ op) (ρ u) = cancelAtB P op u := by
  simp only [cancelAtB, lookup_rename hρ, keptAt_rename hρ]
  congr 1
  lookup_cases P.lookup op

theorem groupAtB_rename (P : SymbolNormalizer T₁) (op i u : T₁.FunSym) :
    (rename ρ hρ P).groupAtB (ρ op) (ρ i) (ρ u) = P.groupAtB op i u := by
  simp only [SymbolNormalizer.groupAtB, lookup_rename hρ]
  congr 1
  · congr 1
    · lookup_cases P.lookup op
    · lookup_cases P.lookup i
  · lookup_cases P.lookup u

omit hρ in
theorem eraseIdx_map {α β : Type} (g : α → β) :
    ∀ (l : List α) (i : Nat), (l.map g).eraseIdx i = (l.eraseIdx i).map g
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by simp [eraseIdx_map g l i]

omit hρ in
theorem linearAt_rename (ps qs : List (GTermPattern T₁)) (i : Nat) :
    linearAt (ps.map (GTerm.rename ρ)) (qs.map (GTerm.rename ρ)) i = linearAt ps qs i := by
  simp only [linearAt, List.getElem?_map]
  cases h : ps[i]? with
  | none => rfl
  | some p =>
      cases p with
      | metaVar y =>
          simp only [Option.map_some, GTerm.rename_metaVar, eraseIdx_map, List.all_map,
            Function.comp_def, GTerm.metas_rename]
      | fresh _ | const _ => rfl
      | func _ _ => simp [GTerm.rename_func]

include hA in
theorem sideOkB_rename (P : SymbolNormalizer T₁) (C : T₁.FunSym)
    (ps qs : List (GTermPattern T₁)) (f : T₁.FunSym) (k : SymbolNorm T₁) :
    sideOkB (rename ρ hρ P) (ρ C) (ps.map (GTerm.rename ρ)) (qs.map (GTerm.rename ρ)) (ρ f)
      (renameNorm ρ k) = sideOkB P C ps qs f k := by
  have he := entryOkB_rename hρ hA P f
  match k with
  | .ac u m =>
      have := he (.ac u m)
      simp only [renameNorm] at this
      simp only [sideOkB, renameNorm, this, hρ.eq_iff]
      congr 1
      cases m with
      | none => rfl
      | some m =>
          cases m <;> simp [renameMerge, hρ.eq_iff, linearAt_rename]
  | .kept | .acOnly | .group _ _ _ | .inverse _ _ | .ring _ _ _ _ | .root (.rules _)
  | .root (.fn _) | .root (.action _ _ _) =>
      simp only [sideOkB, renameNorm]
      first
        | exact he .kept | exact he .acOnly | exact he (.group _ _ _) | exact he (.inverse _ _)
        | exact he (.ring _ _ _ _) | exact he (.root (.rules _)) | exact he (.root (.fn _))
        | exact he (.root (.action _ _ _))

theorem extractRule_rename (P : SymbolNormalizer T₁) (d : T₁.FunSym) :
    extractRule (rename ρ hρ P) (ρ d) = (extractRule P d).map fun (C, ps, qs, x) =>
      (ρ C, ps.map (GTerm.rename ρ), qs.map (GTerm.rename ρ), x) := by
  simp only [extractRule, lookup_rename hρ]
  cases P.lookup d with
  | none => rfl
  | some k =>
      match k with
      | .root (.rules [(l, r)]) =>
          simp only [Option.map_some, renameNorm, List.map_cons, List.map_nil]
          match l, r with
          | .func d' (.func C ps :: qs), .metaVar x =>
              simp only [GTerm.rename_func, List.map_cons, GTerm.rename_metaVar, extractParts,
                hρ.eq_iff]
              split <;> rfl
          | .func d' [], _ | .func d' (.metaVar _ :: _), _ | .func d' (.fresh _ :: _), _
          | .func d' (.const _ :: _), _ => simp [extractParts, GTerm.rename_func]
          | .func d' (.func C ps :: qs), .fresh _ | .func d' (.func C ps :: qs), .const _
          | .func d' (.func C ps :: qs), .func _ _ =>
              simp [extractParts, GTerm.rename_func]
          | .metaVar _, _ | .fresh _, _ | .const _, _ => simp [extractParts]
      | .root (.rules []) | .root (.rules (_ :: _ :: _)) => rfl
      | .kept | .acOnly | .ac _ _ | .group _ _ _ | .inverse _ _ | .ring _ _ _ _ | .root (.fn _)
      | .root (.action _ _ _) => rfl

include hA in
theorem extractingB_rename (P : SymbolNormalizer T₁) (d : T₁.FunSym) :
    extractingB (rename ρ hρ P) (ρ d) = extractingB P d := by
  unfold extractingB
  rw [extractRule_rename hρ]
  cases extractRule P d with
  | none => rfl
  | some r =>
      obtain ⟨C, ps, qs, x⟩ := r
      simp only [Option.map_some, hρ.eq_iff, keptAt_rename hρ, List.length_map, hA,
        metaVar_mem_rename, rename_entries, List.all_map, Function.comp_def]
      congr 1
      exact all_congr' fun e _ => by
        rw [sideOkB_rename hρ hA]

include hρ in
/-- Renaming by an injective map is injective on terms. -/
theorem rename_inj {V : Type} (s : GTerm T₁ V) :
    ∀ t, GTerm.rename ρ s = GTerm.rename ρ t → s = t := by
  induction s using GTerm.induction with
  | metaVar x => intro t h; cases t <;> simp_all
  | fresh n => intro t h; cases t <;> simp_all
  | const c => intro t h; cases t <;> simp_all
  | func f args ih =>
      intro t h
      cases t with
      | func g bs =>
          simp only [GTerm.rename_func, GTerm.func.injEq] at h
          obtain ⟨h1, h2⟩ := h
          rw [hρ h1]
          congr 1
          clear h1
          induction args generalizing bs with
          | nil => cases bs <;> simp_all
          | cons a as iha =>
              cases bs with
              | nil => simp at h2
              | cons b bs' =>
                  simp only [List.map_cons, List.cons.injEq] at h2
                  rw [ih a (by simp) b h2.1,
                    iha (fun x hx => ih x (by simp [hx])) bs' h2.2]
      | _ => simp at h

omit hρ in
theorem unitRule_rename (g : T₁.FunSym) (n i : Nat) (e u : T₁.FunSym) :
    (GTerm.rename ρ (unitRule g n i e u).1, GTerm.rename ρ (unitRule g n i e u).2) =
      unitRule (ρ g) n i (ρ e) (ρ u) := by
  simp [unitRule, linPats, argPut_map, List.map_map, Function.comp_def]

include hρ in
/-- The unit rule test, renamed. -/
theorem decide_unitRule_rename (r : GTermPattern T₁ × GTermPattern T₁) (g : T₁.FunSym)
    (n i : Nat) (e u : T₁.FunSym) :
    decide ((GTerm.rename ρ r.1, GTerm.rename ρ r.2) = unitRule (ρ g) n i (ρ e) (ρ u)) =
      decide (r = unitRule g n i e u) := by
  rw [← unitRule_rename (ρ := ρ)]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (rename_inj hρ _ _ h.1) (rename_inj hρ _ _ h.2)
  · intro h; rw [h]

include hA in
theorem mergeOkB_rename (P : SymbolNormalizer T₁) (u : T₁.FunSym) :
    ∀ m : Option (MergeForm T₁),
      mergeOkB (rename ρ hρ P) (ρ u) (m.map (renameMerge ρ)) = mergeOkB P u m
  | none => rfl
  | some (.linear g n j s none) => by
      simp only [Option.map_some, Option.map_none, renameMerge, mergeOkB, lookup_rename hρ]
      cases P.lookup s with
      | none => rfl
      | some ks =>
          cases hg : P.lookup g with
          | none => entry_cases ks <;> rfl
          | some kg =>
              entry_cases ks <;> entry_cases kg <;> first
                | rfl
                | (rename_i si e rs
                   rcases rs with _ | ⟨r, _ | ⟨r', rs⟩⟩
                   · rfl
                   · simp only [Option.map_some, Option.map_none, renameNorm, List.map_cons,
                       List.map_nil, lookup_rename hρ, keptAt_rename hρ, hA,
                       decide_unitRule_rename hρ]
                     cases P.lookup si with
                     | none => rfl
                     | some ki =>
                         entry_cases ki <;> simp [renameNorm, hρ.eq_iff]
                   · rfl)
  | some (.linear _ _ _ _ (some _)) => rfl
  | some .cancel => rfl
  | some (.rule _) => rfl
  | some (.fn _) => rfl

include hA in
theorem groupOkB_rename (P : SymbolNormalizer T₁) (f : T₁.FunSym) (k : SymbolNorm T₁) :
    groupOkB (rename ρ hρ P) (ρ f) (renameNorm ρ k) = groupOkB P f k := by
  match k with
  | .group i u m =>
      simp only [groupOkB, renameNorm, hA, isOpaque_rename hρ, mergeOkB_rename hρ hA]
  | .inverse m u =>
      simp only [groupOkB, renameNorm, hA, isOpaque_rename hρ, lookup_rename hρ]
      congr 1
      cases P.lookup m with
      | none => rfl
      | some km =>
          cases km with
          | group f' u' mg =>
              simp only [Option.map_some, renameNorm, hρ.eq_iff, mergeOkB_rename hρ hA]
          | root r => cases r <;> rfl
          | _ => rfl
  | .kept | .ac _ _ | .acOnly | .ring _ _ _ _ | .root (.rules _) | .root (.fn _)
  | .root (.action _ _ _) => rfl

include hA in
theorem rootConstOkB_rename (P : SymbolNormalizer T₁) (k : SymbolNorm T₁) :
    rootConstOkB (rename ρ hρ P) (renameNorm ρ k) = rootConstOkB P k := by
  match k with
  | .root (.rules rs) =>
      simp only [rootConstOkB, renameNorm, List.all_map, Function.comp_def]
      refine all_congr' fun r _ => ?_
      obtain ⟨l, r⟩ := r
      cases r with
      | func c args =>
          cases args with
          | nil => simp [isOpaque_rename hρ, hA]
          | cons _ _ => cases l <;> simp
      | metaVar y =>
          cases l <;> simp [List.any_map, Function.comp_def, GTerm.metas_rename]
      | fresh _ | const _ => cases l <;> simp
  | .kept | .ac _ _ | .acOnly | .group _ _ _ | .inverse _ _ | .ring _ _ _ _ | .root (.fn _)
  | .root (.action _ _ _) => rfl

theorem projectsB_rename (f : T₁.FunSym) (k : SymbolNorm T₁) :
    projectsB (ρ f) (renameNorm ρ k) = projectsB f k := by
  match k with
  | .root (.rules rs) =>
      simp only [projectsB, renameNorm, List.all_map, Function.comp_def]
      refine all_congr' fun r _ => ?_
      obtain ⟨l, r⟩ := r
      cases l <;> cases r <;> simp [GTerm.rename_func, List.any_map, Function.comp_def,
        GTerm.metas_rename]
  | .kept | .ac _ _ | .acOnly | .group _ _ _ | .inverse _ _ | .ring _ _ _ _ | .root (.fn _)
  | .root (.action _ _ _) => rfl

include hA in
theorem symsAtB_rename (P : SymbolNormalizer T₁) (l : List (T₁.FunSym × Nat)) :
    symsAtB (rename ρ hρ P) (l.map fun p => (ρ p.1, p.2)) = symsAtB P l := by
  simp [symsAtB, List.all_map, Function.comp_def, isOpaque_rename hρ, hA]

include hA in
theorem actionOkB_rename (P : SymbolNormalizer T₁) (f : T₁.FunSym) (k : SymbolNorm T₁) :
    actionOkB (rename ρ hρ P) (ρ f) (renameNorm ρ k) = actionOkB P f k := by
  match k with
  | .root (.action X n over) =>
      simp only [actionOkB, renameNorm]
      rw [← symsAtB_rename hρ hA]
      congr 1
      cases X <;> cases over <;> simp [expsSyms, renameExps]
  | .kept | .ac _ _ | .acOnly | .group _ _ _ | .inverse _ _ | .ring _ _ _ _ | .root (.rules _)
  | .root (.fn _) => rfl

include hA in
theorem rootKeepsB_rename (P : SymbolNormalizer T₁) (f : T₁.FunSym) (k : SymbolNorm T₁) :
    rootKeepsB (rename ρ hρ P) (ρ f) (renameNorm ρ k) = rootKeepsB P f k := by
  simp only [rootKeepsB, projectsB_rename, rootConstOkB_rename hρ hA, actionOkB_rename hρ hA]

include hA in
theorem linearOkB_rename (P : SymbolNormalizer T₁) (f : T₁.FunSym) (k : SymbolNorm T₁) :
    linearOkB (rename ρ hρ P) (ρ f) (renameNorm ρ k) = linearOkB P f k := by
  match k with
  | .ac u (some (.linear g n i h one)) =>
      have ho : (one.map ρ).toList.map (·, 0) = (one.toList.map (·, 0)).map
          fun p => (ρ p.1, p.2) := by cases one <;> rfl
      show linearOkB _ _ (.ac (ρ u) (some (.linear (ρ g) n i (ρ h) (one.map ρ)))) = _
      simp only [linearOkB, hA, keptAt_rename hρ, lookup_rename hρ, Option.any_map,
        rootKeepsB_rename hρ hA, ho, symsAtB_rename hρ hA]
      congr 3
      cases P.lookup h with
      | none => rfl
      | some k' => entry_cases k' <;> simp [renameNorm, renameMerge, hA]
  | .kept | .ac _ none | .ac _ (some .cancel) | .ac _ (some (.rule _)) | .ac _ (some (.fn _))
  | .acOnly | .group _ _ _ | .inverse _ _ | .ring _ _ _ _ | .root (.rules _) | .root (.fn _)
  | .root (.action _ _ _) => rfl

include hA in
theorem keepsB_rename (P : SymbolNormalizer T₁) : keepsB (rename ρ hρ P) = keepsB P := by
  simp only [keepsB, rename_entries, List.all_map, Function.comp_def]
  refine all_congr' fun ⟨f, k⟩ _ => ?_
  have hc : cancelOkB (ρ f) (renameNorm ρ k) = cancelOkB f k := by
    entry_cases k <;> simp [cancelOkB, renameNorm, renameMerge, hA]
  have hr : ringOkB (renameNorm ρ k) = ringOkB k := by entry_cases k <;> rfl
  simp only [entryOkB_rename hρ hA, hc, groupOkB_rename hρ hA, projectsB_rename,
    rootConstOkB_rename hρ hA, hr, actionOkB_rename hρ hA, linearOkB_rename hρ hA]

include hA in
theorem partOkB_rename (P : SymbolNormalizer T₁) {sel : T₁.FunSym → Bool}
    {sel' : T₂.FunSym → Bool} (hs : ∀ f, sel' (ρ f) = sel f) :
    partOkB (rename ρ hρ P) sel' = partOkB P sel := by
  simp only [partOkB, restrict_rename hρ P hs, rename_entries, List.all_map, Function.comp_def]
  exact all_congr' fun e _ => recognizedB_rename hρ hA _ e.1 e.2

omit hρ in
theorem rename_eq_func {V : Type} {p : GTerm T₁ V} {g : T₂.FunSym} {as : List (GTerm T₂ V)}
    (h : GTerm.rename ρ p = .func g as) :
    ∃ f bs, p = .func f bs ∧ ρ f = g ∧ bs.map (GTerm.rename ρ) = as := by
  cases p <;> simp_all [GTerm.rename_func]

theorem ruleAt_rename (P : SymbolNormalizer T₁) (d C u e : T₁.FunSym) :
    ruleAt (rename ρ hρ P) (ρ d) (ρ C) (ρ u) (ρ e) = (ruleAt P d C u e).map fun (ps, qs, qs', x) =>
      (ps.map (GTerm.rename ρ), qs.map (GTerm.rename ρ), qs'.map (GTerm.rename ρ), x) := by
  cases h : ruleAt P d C u e with
  | some r =>
      obtain ⟨ps, qs, qs', x⟩ := r
      refine ruleAt_iff.mpr ?_
      rw [lookup_rename hρ, ruleAt_iff.mp h]
      simp [renameNorm, extRules, GTerm.rename_func]
  | none =>
      cases h' : ruleAt (rename ρ hρ P) (ρ d) (ρ C) (ρ u) (ρ e) with
      | none => rfl
      | some r =>
          exfalso
          obtain ⟨ps, qs, qs', x⟩ := r
          have hl := ruleAt_iff.mp h'
          rw [lookup_rename hρ] at hl
          cases hk : P.lookup d with
          | none => simp [hk] at hl
          | some k =>
              rw [hk] at hl
              rcases k with _ | _ | _ | _ | _ | _ | (rs | _ | _) <;>
                simp only [Option.map_some, renameNorm, Option.some.injEq, SymbolNorm.root.injEq,
                  RootForm.rules.injEq, reduceCtorEq] at hl
              rcases rs with _ | ⟨⟨l₁, r₁⟩, _ | ⟨⟨l₂, r₂⟩, _ | _⟩⟩ <;>
                simp only [List.map_cons, List.map_nil, extRules, List.cons.injEq, Prod.mk.injEq,
                  reduceCtorEq, and_false] at hl
              obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, -⟩ := hl
              obtain ⟨d₁, bs, rfl, hd₁, hbs⟩ := rename_eq_func h₁
              rcases bs with _ | ⟨b, bs⟩ <;> simp only [List.map_cons, List.map_nil,
                List.cons.injEq, reduceCtorEq] at hbs
              obtain ⟨C₁, cs, rfl, hC₁, -⟩ := rename_eq_func hbs.1
              obtain ⟨d₂, bs', rfl, hd₂, hbs'⟩ := rename_eq_func h₃
              rcases bs' with _ | ⟨b', bs'⟩ <;> simp only [List.map_cons, List.map_nil,
                List.cons.injEq, reduceCtorEq] at hbs'
              obtain ⟨u₂, us, rfl, hu₂, hus⟩ := rename_eq_func hbs'.1
              obtain ⟨e₂, es, rfl, he₂, hes⟩ := rename_eq_func h₄
              rcases r₁ with _ | _ | _ | _ <;> simp [GTerm.rename_func] at h₂
              subst h₂
              obtain rfl := hρ hd₁
              obtain rfl := hρ hd₂
              obtain rfl := hρ hC₁
              obtain rfl := hρ hu₂
              obtain rfl := hρ he₂
              rw [List.map_eq_nil_iff] at hus hes
              subst hus hes
              have := (ruleAt_iff (C := C₁) (u := u₂) (e := e₂)).mpr hk
              rw [h] at this
              cases this

include hA in
theorem mergedAtB_rename (P : SymbolNormalizer T₁) (op i u C : T₁.FunSym) (n j : Nat)
    (h hi e : T₁.FunSym) :
    mergedAtB (rename ρ hρ P) (ρ op) (ρ i) (ρ u) (ρ C) n j (ρ h) (ρ hi) (ρ e) =
      mergedAtB P op i u C n j h hi e := by
  simp only [mergedAtB, lookup_rename hρ, keptAt_rename hρ, groupAtB_rename hρ]
  congr 1
  congr 1
  congr 1
  congr 1
  · congr 1
    · lookup_cases P.lookup op
    · lookup_cases P.lookup i
  · cases P.lookup C with
    | none => rfl
    | some k =>
        entry_cases k <;> try rfl
        rename_i rs
        rcases rs with _ | ⟨r, _ | ⟨r', rs⟩⟩
        · rfl
        · simp only [Option.map_some, renameNorm, List.map_cons, List.map_nil,
            decide_unitRule_rename hρ]
        · rfl

include hA in
theorem overAtB_rename (P : SymbolNormalizer T₁) (d C u e : T₁.FunSym)
    (ps qs qs' : List (GTermPattern T₁)) (x : TermMetaId) (op i : T₁.FunSym) (n j : Nat)
    (h hi : T₁.FunSym) :
    overAtB (rename ρ hρ P) (ρ d) (ρ C) (ρ u) (ρ e) (ps.map (GTerm.rename ρ))
        (qs.map (GTerm.rename ρ)) (qs'.map (GTerm.rename ρ)) x (ρ op) (ρ i) n j (ρ h) (ρ hi) =
      overAtB P d C u e ps qs qs' x op i n j h hi := by
  have hc := clash_rename hρ (.func d (.func C ps :: qs)) (.func d (.func u [] :: qs'))
  simp only [GTerm.rename_func, List.map_cons, List.map_nil] at hc
  have hx : decide ((ps.map (GTerm.rename ρ))[j]? = some (.metaVar x)) =
      decide (ps[j]? = some (.metaVar x)) := by
    rw [List.getElem?_map]
    cases ps[j]? with
    | none => rfl
    | some p => cases p <;> simp [GTerm.rename_func]
  simp only [overAtB, hc, hx, linearAt_rename, List.length_map, hρ.ne_iff, hA, keptAt_rename hρ,
    Engine.Theories.Group.mergedSymbols, Engine.Theories.Group.groupSymbols, hρ.eq_iff]

include hA in
/-- **The merged group's check keeps a renaming of the table.** -/
theorem mergedOkB_rename (P : SymbolNormalizer T₁) (syms : List T₁.FunSym)
    (op i u C h hi e : T₁.FunSym) (n j : Nat) (over : Option T₁.FunSym) :
    mergedOkB (rename ρ hρ P) (syms.map ρ) (ρ op) (ρ i) (ρ u) (ρ C) (ρ h) (ρ hi) (ρ e) n j
        (over.map ρ) = mergedOkB P syms op i u C h hi e n j over := by
  have hr : mergedRest (syms.map ρ) (ρ op) (ρ i) (ρ u) (ρ C) (ρ h) (ρ hi) (ρ e) (over.map ρ) =
      (mergedRest syms op i u C h hi e over).map ρ := by
    cases over <;> simp [mergedRest, List.filter_map, Function.comp_def, hρ.eq_iff]
  have hs : ∀ f, ((mergedRest syms op i u C h hi e over).map ρ).contains (ρ f) =
      (mergedRest syms op i u C h hi e over).contains f := fun f => by simp [hρ.eq_iff]
  simp only [mergedOkB, hr, mergedAtB_rename hρ hA, partOkB_rename hρ hA P hs,
    restrict_rename hρ P hs, nonCancellingB_rename hρ hA, hA, hρ.ne_iff]
  congr 1
  cases over with
  | none => rfl
  | some d =>
      simp only [Option.map_some, ruleAt_rename hρ]
      cases ruleAt P d C u e with
      | none => rfl
      | some r => obtain ⟨ps, qs, qs', x⟩ := r; exact overAtB_rename hρ hA P ..

include hA in
/-- **The ring action's check keeps a renaming of the table.** -/
theorem ringActionAtB_rename (P : SymbolNormalizer T₁) (syms : List T₁.FunSym)
    (a n z m o e nt g : T₁.FunSym) :
    ringActionAtB (rename ρ hρ P) (syms.map ρ) (ρ a) (ρ n) (ρ z) (ρ m) (ρ o) (ρ e) (ρ nt) (ρ g) =
      ringActionAtB P syms a n z m o e nt g := by
  have hl : [ρ a, ρ n, ρ z, ρ m, ρ o, ρ e, ρ nt, ρ g] = [a, n, z, m, o, e, nt, g].map ρ := rfl
  have hc : ∀ f, (syms.map ρ).contains (ρ f) = syms.contains f := fun f => by simp [hρ.eq_iff]
  have hc' : ∀ f, ([a, n, z, m, o, e, nt, g].map ρ).contains (ρ f) =
      [a, n, z, m, o, e, nt, g].contains f := fun f => by simp [hρ.eq_iff]
  simp only [ringActionAtB, lookup_rename hρ, keptAt_rename hρ, groupAtB_rename hρ, hl,
    List.nodup_map_iff hρ, List.map_map, Function.comp_def, hA, List.all_map, hc, hc']
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  · congr 1
    · lookup_cases P.lookup e
    · lookup_cases P.lookup g
  · lookup_cases P.lookup m

end Invariance

/-! ## A table's parts -/

/-- **What the kernel's checks prove of a theory of a table**: it cancels at most to an argument,
it is xor's cancelling entry at `op` with unit `u`, an abelian group at `op`, `i` and `u`, its rule
at `d` extracts, its entries are primitives of it and nothing more (`exempt`), or it is a group at
`op`, `i`, `u` whose atoms `C` (arity `n`, position `j`) merge over the group at `h`, `hi`, `e`,
with the rule that extracts over it at `over` where it has one (`mergedOkB`), or a ring at `a`,
`n`, `z`, `m`, `o` acting at `e` on a group at `g` merged over its powers (`ringActionAtB`). -/
inductive PartKind (F : Type) where
  | nonCancelling
  | cancelling (op u : F)
  | group (op i u : F)
  | extracting (d : F)
  | exempt
  | merged (op i u C h hi e : F) (n j : Nat) (over : Option F)
  | ringAction (a n z m o e nt g : F)

/-- **A theory of a table**: its symbols, and the check it passes, `none` where its entries are no
primitives of it and it is no group whose atoms merge. -/
structure TablePart (TSig : GTermSignature) where
  syms : List TSig.FunSym
  kind : Option (PartKind TSig.FunSym)

namespace TablePart

variable {TSig : GTermSignature}

/-- The part's symbols, as a selector. -/
def sel (p : TablePart TSig) : TSig.FunSym → Bool := fun f => p.syms.contains f

/-- **The kernel's check of a part's kind**; a group whose atoms merge has entries that are no
primitives of it. -/
def okB (P : SymbolNormalizer TSig) (p : TablePart TSig) : Bool :=
  match p.kind with
  | none => true
  | some (.merged op i u C h hi e n j over) => mergedOkB P p.syms op i u C h hi e n j over
  | some k => partOkB P p.sel && match k with
    | .nonCancelling => nonCancellingB (restrict P p.sel)
    | .cancelling op u => cancelAtB P op u
    | .group op i u => P.groupAtB op i u
    | .extracting d => extractingB (restrict P p.sel) d
    | .ringAction a n z m o e nt g => ringActionAtB P p.syms a n z m o e nt g
    | .exempt | .merged .. => true

variable {P : SymbolNormalizer TSig} {p : TablePart TSig} (h : p.okB P = true)
include h

theorem partOk {k} (hk : p.kind = some k) (hm : ∀ op i u C h hi e n j over,
    k ≠ .merged op i u C h hi e n j over) : partOkB P p.sel = true := by
  cases k <;> simp_all [okB]

theorem nonCancelling (hk : p.kind = some .nonCancelling) :
    nonCancellingB (restrict P p.sel) = true := by
  simp only [okB, hk, Bool.and_eq_true] at h
  exact h.2

theorem cancelAt {op u} (hk : p.kind = some (.cancelling op u)) : cancelAtB P op u = true := by
  simp only [okB, hk, Bool.and_eq_true] at h
  exact h.2

theorem groupAt {op i u} (hk : p.kind = some (.group op i u)) : P.groupAtB op i u = true := by
  simp only [okB, hk, Bool.and_eq_true] at h
  exact h.2

theorem extracting {d} (hk : p.kind = some (.extracting d)) :
    extractingB (restrict P p.sel) d = true := by
  simp only [okB, hk, Bool.and_eq_true] at h
  exact h.2

theorem ringActionAt {a n z m o e nt g} (hk : p.kind = some (.ringAction a n z m o e nt g)) :
    ringActionAtB P p.syms a n z m o e nt g = true := by
  simp only [okB, hk, Bool.and_eq_true] at h
  exact h.2

theorem merged {op i u C h' hi e n j over}
    (hk : p.kind = some (.merged op i u C h' hi e n j over)) :
    mergedOkB P p.syms op i u C h' hi e n j over = true := by
  simpa only [okB, hk] using h

end TablePart

variable {TSig : GTermSignature}

/-- **The table's theories**: its symbols grouped by the entries that name them together
(`entryNames`). -/
def groups (P : SymbolNormalizer TSig) : List (List TSig.FunSym) :=
  P.entries.foldl (init := []) fun gs e =>
    let names := e.1 :: entryNames e.2
    let (touched, rest) := gs.partition fun g => names.any g.contains
    rest ++ [(touched.flatten ++ names).eraseDups]

/-- **The group whose atoms merge of a theory of the table at the symbols `g`**, where it passes
its check: the shape `overShape` proposes, else `mergedShape`'s, at the theory's entries. -/
def mergedKind (P : SymbolNormalizer TSig) (g : List TSig.FunSym) : Option (PartKind TSig.FunSym) :=
  let Q := restrict P fun f => g.contains f
  let ok (op i u C h hi e : TSig.FunSym) (n j : Nat) (over : Option TSig.FunSym) :=
    if mergedOkB P g op i u C h hi e n j over then some (.merged op i u C h hi e n j over) else none
  let merged := match mergedShape Q with
    | some ([op, i, u, C, h, hi, e], n, j) => ok op i u C h hi e n j none
    | _ => none
  match overShape Q with
  | some ([d, op, i, u, C, h, hi, e], n, j) => (ok op i u C h hi e n j (some d)).or merged
  | _ => merged

/-- **The first check a theory of the table at the symbols `g` passes**, in the order
non-cancelling, cancelling, group, ring action, extracting; `exempt` where its entries are primitives of it but
it passes none; where they are not, a group whose atoms merge (`mergedKind`), else `none`. -/
def kindOf (P : SymbolNormalizer TSig) (g : List TSig.FunSym) : Option (PartKind TSig.FunSym) :=
  let sel := fun f => g.contains f
  if !partOkB P sel then mergedKind P g
  else if nonCancellingB (restrict P sel) then some .nonCancelling
  else
    let cancel := match g with
      | [a, b] => [(a, b), (b, a)].find? fun (op, u) => cancelAtB P op u
      | _ => none
    let group := match g with
      | [a, b, c] => [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)].find?
          fun (op, i, u) => P.groupAtB op i u
      | _ => none
    let ring := g.findSome? fun e => match ringActionSyms? P e with
      | some [a, n, z, m, o, e, nt, g'] =>
          if ringActionAtB P g a n z m o e nt g' then some (.ringAction a n z m o e nt g')
          else none
      | _ => none
    match cancel, group, ring, g.find? (extractingB (restrict P sel)) with
    | some (op, u), _, _, _ => some (.cancelling op u)
    | none, some (op, i, u), _, _ => some (.group op i u)
    | none, none, some k, _ => some k
    | none, none, none, some d => some (.extracting d)
    | none, none, none, none => some .exempt

/-- **The table's parts**, each with the check it passes: the non-cancelling theories as one
part, then the others in order, then those that pass none as one exempt part.  A part whose check
fails has none. -/
def parts (P : SymbolNormalizer TSig) : List (TablePart TSig) :=
  let ks := (groups P).map fun g => (g, kindOf P g)
  let nc := (ks.filter (·.2 matches some .nonCancelling)).flatMap (·.1)
  let ex := (ks.filter (·.2 matches some .exempt)).flatMap (·.1)
  let others := (ks.filter (!·.2 matches some .nonCancelling | some .exempt)).map
    fun (g, k) => (⟨g, k⟩ : TablePart TSig)
  let all := (if nc.isEmpty then [] else [⟨nc, some .nonCancelling⟩]) ++ others ++
    (if ex.isEmpty then [] else [⟨ex, some .exempt⟩])
  all.map fun p => if p.okB P then p else { p with kind := none }

/-! ## Renaming a part -/

section RenamePart

variable {T₁ T₂ : GTermSignature} (ρ : T₁.FunSym → T₂.FunSym)

/-- A kind with its symbols renamed. -/
def PartKind.rename : PartKind T₁.FunSym → PartKind T₂.FunSym
  | .nonCancelling => .nonCancelling
  | .cancelling op u => .cancelling (ρ op) (ρ u)
  | .group op i u => .group (ρ op) (ρ i) (ρ u)
  | .extracting d => .extracting (ρ d)
  | .exempt => .exempt
  | .merged op i u C h hi e n j over =>
      .merged (ρ op) (ρ i) (ρ u) (ρ C) (ρ h) (ρ hi) (ρ e) n j (over.map ρ)
  | .ringAction a n z m o e nt g =>
      .ringAction (ρ a) (ρ n) (ρ z) (ρ m) (ρ o) (ρ e) (ρ nt) (ρ g)

/-- A part with its symbols renamed. -/
def TablePart.rename (p : TablePart T₁) : TablePart T₂ :=
  ⟨p.syms.map ρ, p.kind.map (PartKind.rename ρ)⟩

variable {ρ} (hρ : Function.Injective ρ) (hA : ∀ f, T₂.funArity (ρ f) = T₁.funArity f)
include hρ hA

/-- **A part's check keeps a renaming of the table.** -/
theorem okB_rename (P : SymbolNormalizer T₁) (p : TablePart T₁) :
    (p.rename ρ).okB (rename ρ hρ P) = p.okB P := by
  obtain ⟨syms, _ | k⟩ := p
  · rfl
  · have hs : ∀ f, (syms.map ρ).contains (ρ f) = syms.contains f := fun f => by
      simp [hρ.eq_iff]
    have hp := partOkB_rename hρ hA P (sel := fun f => syms.contains f)
      (sel' := fun g => (syms.map ρ).contains g) hs
    have hr := restrict_rename hρ P (sel := fun f => syms.contains f)
      (sel' := fun g => (syms.map ρ).contains g) hs
    cases k with
    | merged op i u C h hi e n j over =>
        simp only [TablePart.okB, TablePart.rename, Option.map_some, PartKind.rename]
        exact mergedOkB_rename hρ hA P syms op i u C h hi e n j over
    | _ =>
      (simp only [TablePart.okB, TablePart.rename, Option.map_some, PartKind.rename]
       delta TablePart.sel
       simp only [hp, hr, nonCancellingB_rename hρ hA, cancelAtB_rename hρ, groupAtB_rename hρ,
         extractingB_rename hρ hA, ringActionAtB_rename hρ hA])

end RenamePart

end Tamalean.Metatheory.Theories.SymbolNormalizer

namespace Tamalean.Metatheory.Theories

open Tamalean.Engine SymbolNormalizer

/-- The identity of a theory's signature. -/
def TableParts.self (ds : List Decl) : SigMap (Decl.sig ds FASig.none) (Decl.sig ds FASig.none) where
  fn f := f
  fact s := s
  act a := a
  fn_arity _ := rfl
  fn_name _ := rfl
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

/-- A map of a signature of declarations is injective: it keeps names and arities. -/
theorem TableParts.fn_injective {ds : List Decl} {FA : FASig} {Sig : GProtocolSignature}
    (m : SigMap (Decl.sig ds FA) Sig) : Function.Injective m.fn := by
  rintro ⟨⟨n, a⟩, _⟩ ⟨⟨n', a'⟩, _⟩ h
  have hn := (m.fn_name _).symm.trans ((congrArg Sig.funName h).trans (m.fn_name _))
  have ha := (m.fn_arity _).symm.trans ((congrArg Sig.funArity h).trans (m.fn_arity _))
  cases hn
  cases ha
  rfl

/-- **A theory's table parts, decided once**, at the theory's own symbols: the parts with their
checks (`TablePart.okB`) and whether every entry keeps every closed property (`keepsB`), and the
table at any symbols of the theory, its table there renamed (by `rfl` for a table written over
the symbols).  A model's table parts are then the theory's renamed (`okOf`, `keepsOf`), with
nothing decided per model. -/
class TableParts (T : Theory) {Symbols : outParam (GTermSignature → Type)}
    [NormalizedEquationalTheory Symbols] [TheoryImpl T Symbols] where
  parts : List (TablePart (Decl.sig T.decls FASig.none).toGTermSignature)
  keeps : Bool
  ok : (parts.all (·.okB (NormalizedEquationalTheory.table
    (TheoryImpl.symbolsIn (T := T) (TableParts.self T.decls)))) &&
    (!keeps || keepsB (NormalizedEquationalTheory.table
      (TheoryImpl.symbolsIn (T := T) (TableParts.self T.decls))))) = true
  table_symbolsIn {Sig : GProtocolSignature} (ι : SigMap (Decl.sig T.decls FASig.none) Sig) :
    NormalizedEquationalTheory.table (TheoryImpl.symbolsIn (T := T) ι) =
      rename ι.fn (TableParts.fn_injective ι)
        (NormalizedEquationalTheory.table (TheoryImpl.symbolsIn (T := T) (TableParts.self T.decls)))

namespace TableParts

variable {T : Theory} {Symbols : GTermSignature → Type} [NormalizedEquationalTheory Symbols]
  [TheoryImpl T Symbols] [TableParts T] {Sig : GProtocolSignature}
  (ι : SigMap (Decl.sig T.decls FASig.none) Sig)

/-- **A model's table parts are the theory's, renamed**, with their checks. -/
theorem okOf {P : SymbolNormalizer Sig.toGTermSignature}
    (hP : NormalizedEquationalTheory.table (TheoryImpl.symbolsIn (T := T) ι) = P)
    {ps : List (TablePart Sig.toGTermSignature)}
    (hps : (parts (T := T)).map (TablePart.rename ι.fn) = ps) : ∀ p ∈ ps, p.okB P = true := by
  subst hP hps
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [table_symbolsIn, okB_rename (fn_injective ι) ι.fn_arity]
  have h := ok (T := T)
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 q hq

/-- **A model's table keeps every closed property where the theory's does.** -/
theorem keepsOf {P : SymbolNormalizer Sig.toGTermSignature}
    (hP : NormalizedEquationalTheory.table (TheoryImpl.symbolsIn (T := T) ι) = P)
    (hk : keeps (T := T) = true) : keepsB P = true := by
  subst hP
  rw [table_symbolsIn, keepsB_rename (fn_injective ι) ι.fn_arity]
  have h := ok (T := T)
  simp only [hk, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

end TableParts

end Tamalean.Metatheory.Theories
