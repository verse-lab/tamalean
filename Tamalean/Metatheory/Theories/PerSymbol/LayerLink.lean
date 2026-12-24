module

public import Tamalean.Metatheory.Theories.PerSymbol.Match
public import Tamalean.Metatheory.Theories.PerSymbol.Primitive
public import Tamalean.Metatheory.Theories.PerSymbol.RTheory
public import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theories.DHModule.PerSymbol

/-!
# A layer of destructor rules as table entries

A table that holds a base table's entries, one rule at the root per rule of a layer of destructor
rules (`layerEntry`) and kept symbols `K` normalizes like the layer over the base
(`withLayer_top`): at a rule's head both match the rule's arguments syntactically and return its
right side, and elsewhere both are the base's.  For a base that agrees with its table on normal
arguments only, the two normalize alike (`withLayer_norm`).  The table's laws come from its
primitives, the layer's rules as `rulesAt` ones (`withLayer_laws`), and certify the layer's
normalizer (`destrTop_cert_of_table`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.PerSymbol

open Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## The two matchers agree -/

theorem lookup_eq_lookup? (b : Binding TSig) (x : TermMetaId) :
    b.lookup x = DBind.lookup? b x := by
  induction b with
  | nil => rfl
  | cons p b ih =>
      obtain ⟨y, t⟩ := p
      by_cases h : x = y
      · subst h; simp [List.lookup, DBind.lookup?]
      · have h' : (x == y) = false := by simp [h]
        simp only [List.lookup, h', DBind.lookup?, List.find?_cons] at ih ⊢
        simp [Ne.symm h, ih]

theorem val_eq_toVal (b : Binding TSig) : b.val = DBind.toVal b := by
  funext x
  simp [Binding.val, DBind.toVal, lookup_eq_lookup?]

theorem matchPat_eq_dmatch (p : GTermPattern TSig) :
    ∀ (t : GTerm TSig) (b : Binding TSig), matchPat p t b = dmatch p t b := by
  induction p using GTerm.rec (motive_2 := fun ps =>
      ∀ (ts : List (GTerm TSig)) (b : Binding TSig), matchPats ps ts b = dmatchList ps ts b) with
  | metaVar x =>
      intro t b
      simp only [matchPat, dmatch, lookup_eq_lookup?]
      cases DBind.lookup? b x <;> rfl
  | fresh n =>
      intro t b
      simp only [matchPat, dmatch, eq_comm]
  | const c =>
      intro t b
      simp only [matchPat, dmatch, eq_comm]
  | func f ps ih =>
      intro t b
      cases t with
      | func g ts => simp only [matchPat, dmatch, ih]
      | _ => simp [matchPat, dmatch]
  | nil ts b =>
      cases ts <;> simp [matchPats, dmatchList]
  | cons p ps ihp ihps ts b =>
      cases ts with
      | nil => simp [matchPats, dmatchList]
      | cons t ts =>
          simp only [matchPats, dmatchList, ihp]
          cases dmatch p t b <;> simp [ihps]

theorem matchPats_eq_dmatchList :
    ∀ (ps : List (GTermPattern TSig)) (ts : List (GTerm TSig)) (b : Binding TSig),
      matchPats ps ts b = dmatchList ps ts b
  | [], ts, b => by cases ts <;> simp [matchPats, dmatchList]
  | p :: ps, [], b => by simp [matchPats, dmatchList]
  | p :: ps, t :: ts, b => by
      simp only [matchPats, dmatchList, matchPat_eq_dmatch]
      cases dmatch p t b <;> simp [matchPats_eq_dmatchList ps ts]

/-! ## The table -/

/-- The table entry of a layer rule: its rule at the root. -/
def layerEntry (r : GRewriteRule TSig) : TSig.FunSym × SymbolNorm TSig :=
  (r.head, .root (.rules [((.func r.head r.args : GTermPattern TSig), r.rhs)]))

/-- The entries of a base table, a layer's rules and kept symbols. -/
def layerEntries (Pb : PerSymbol TSig) (D : DestructorRules TSig) (K : List TSig.FunSym) :
    List (TSig.FunSym × SymbolNorm TSig) :=
  Pb.entries ++ D.rules.map layerEntry ++ K.map (·, SymbolNorm.kept)

/-- **The base table with a layer's rules and kept symbols `K`.** -/
def withLayer (Pb : PerSymbol TSig) (D : DestructorRules TSig) (K : List TSig.FunSym)
    (h : ((layerEntries Pb D K).map (·.1)).Nodup) : PerSymbol TSig :=
  ⟨layerEntries Pb D K, h⟩

/-- **At a rule's head, the rule at the root is the layer's match.** -/
theorem apply_layerEntry (r : GRewriteRule TSig) (look : TSig.FunSym → Option (SymbolNorm TSig))
    (base : NormConstructor TSig) (args : List (GTerm TSig)) :
    (layerEntry r).2.apply look base r.head args =
      match dmatchList r.args args [] with
      | some σ => r.rhs.eval (DBind.toVal σ)
      | none => .func r.head args := by
  simp only [layerEntry, SymbolNorm.apply, RootForm.rewrite, rewriteBy, matchPat, ite_true,
    matchPats_eq_dmatchList]
  cases dmatchList r.args args [] <;> simp [val_eq_toVal]


/-! ## Locality: a base entry reads no layer rule's head -/

/-- The symbols at which a merge normalizes avoid `S`. -/
def mergeAvoids (S : TSig.FunSym → Bool) : MergeForm TSig → Bool
  | .linear g _ _ h _ => !S g && !S h
  | .cancel => true
  | .rule R => patAvoids S R.result
  | .fn _ => true

/-- The symbols an entry's normalization reads avoid `S`. -/
def entryAvoids (S : TSig.FunSym → Bool) : SymbolNorm TSig → Bool
  | .ac _ (some m) => mergeAvoids S m
  | .group i _ (some m) => !S i && mergeAvoids S m
  | .group i _ none => !S i
  | .inverse m _ => !S m
  | _ => true

section Congr

variable {S : TSig.FunSym → Bool} {base₁ base₂ : NormConstructor TSig}

theorem evalWith_congr (hb : ∀ g, S g = false → base₁ g = base₂ g) (b : Binding TSig)
    (p : GTermPattern TSig) : patAvoids S p = true → evalWith base₁ b p = evalWith base₂ b p := by
  induction p using GTerm.rec (motive_2 := fun ps => patAvoidsList S ps = true →
      evalWithList base₁ b ps = evalWithList base₂ b ps) with
  | metaVar x => intro; rfl
  | fresh n => intro; rfl
  | const c => intro; rfl
  | func f ps ih =>
      intro h
      simp only [patAvoids, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp only [evalWith, ih h.2, hb f h.1]
  | nil h => rfl
  | cons p ps ihp ihps h =>
      simp only [patAvoidsList, Bool.and_eq_true] at h
      simp only [evalWithList, ihp h.1, ihps h.2]

theorem toMerge_congr (hb : ∀ g, S g = false → base₁ g = base₂ g) (u : TSig.FunSym)
    (m : MergeForm TSig) (hm : mergeAvoids S m = true) :
    m.toMerge base₁ u = m.toMerge base₂ u := by
  cases m with
  | linear g n i h one =>
      simp only [mergeAvoids, Bool.and_eq_true, Bool.not_eq_true'] at hm
      simp only [MergeForm.toMerge, Merge.linear, linBuild, hb g hm.1, hb h hm.2]
  | cancel => rfl
  | rule R =>
      have he := fun b => evalWith_congr hb b R.result hm
      simp only [MergeForm.toMerge, MergeRule.toMerge]
      congr 1
      funext g f
      simp only [MergeRule.combine, he]
  | fn M => rfl

variable {look₁ look₂ : TSig.FunSym → Option (SymbolNorm TSig)}

theorem neg_congr (hb : ∀ g, S g = false → base₁ g = base₂ g)
    (hl : ∀ g, S g = false → SymbolNorm.invOf look₁ g = SymbolNorm.invOf look₂ g)
    (hinvS : ∀ g hi, SymbolNorm.invOf look₂ g = some hi → S hi = false)
    (u : TSig.FunSym) (m : MergeForm TSig) (hm : mergeAvoids S m = true) :
    m.neg (SymbolNorm.invOf look₁) base₁ u = m.neg (SymbolNorm.invOf look₂) base₂ u := by
  funext t
  cases m with
  | linear g n i h one =>
      simp only [mergeAvoids, Bool.and_eq_true, Bool.not_eq_true'] at hm
      simp only [MergeForm.neg, hl h hm.2]
      cases hs : linSplit g n i one t with
      | none => simp
      | some kv =>
          obtain ⟨k, v⟩ := kv
          cases hi : SymbolNorm.invOf look₂ h with
          | none => simp
          | some hi' => simp only [linBuild, hb g hm.1, hb hi' (hinvS h hi' hi)]
  | cancel => rfl
  | rule _ => rfl
  | fn _ => rfl

/-- Two lookups agree off `S`, but for symbols the first keeps and the second does not have. -/
def LookAgree (S : TSig.FunSym → Bool) (look₁ look₂ : TSig.FunSym → Option (SymbolNorm TSig)) :
    Prop :=
  ∀ g, S g = false → look₁ g = look₂ g ∨ (look₁ g = some .kept ∧ look₂ g = none)

theorem invOf_congr (hl : LookAgree S look₁ look₂) (g : TSig.FunSym) (hg : S g = false) :
    SymbolNorm.invOf look₁ g = SymbolNorm.invOf look₂ g := by
  rcases hl g hg with h | ⟨h₁, h₂⟩
  · simp only [SymbolNorm.invOf, h]
  · simp only [SymbolNorm.invOf, h₁, h₂]

/-- **An entry that avoids `S` normalizes alike** under lookups and constructors that agree off
`S`. -/
theorem apply_congr (hb : ∀ g, S g = false → base₁ g = base₂ g) (hl : LookAgree S look₁ look₂)
    (hav : ∀ g k, look₂ g = some k → entryAvoids S k = true)
    (k : SymbolNorm TSig) (hk : entryAvoids S k = true) (f : TSig.FunSym)
    (args : List (GTerm TSig)) :
    k.apply look₁ base₁ f args = k.apply look₂ base₂ f args := by
  have hinvS : ∀ g hi, SymbolNorm.invOf look₂ g = some hi → S hi = false := by
    intro g hi h
    unfold SymbolNorm.invOf at h
    split at h
    · next i _ _ hg =>
        cases h
        have := hav g _ hg
        cases ‹Option (MergeForm TSig)› <;>
          simp_all [entryAvoids]
    · cases h
  have hinv := fun g hg => invOf_congr hl g hg
  cases k with
  | kept => rfl
  | ac u m =>
      cases m with
      | none =>
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp only [SymbolNorm.apply]
      | some m =>
          simp only [entryAvoids] at hk
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
            simp only [SymbolNorm.apply, toMerge_congr hb u m hk]
  | acOnly => rfl
  | group i u m =>
      cases m with
      | none =>
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp only [SymbolNorm.apply]
      | some m =>
          simp only [entryAvoids, Bool.and_eq_true, Bool.not_eq_true'] at hk
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
            simp only [SymbolNorm.apply, toMerge_congr hb u m hk.2,
              neg_congr hb hinv hinvS u m hk.2]
  | inverse m u =>
      simp only [entryAvoids, Bool.not_eq_true'] at hk
      rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · rfl
      · simp only [SymbolNorm.apply]
        rcases hl m hk with h | ⟨h₁, h₂⟩
        · rw [h]
          cases hm : look₂ m with
          | none => rfl
          | some km =>
              cases km with
              | group i' u' mg =>
                  cases mg with
                  | none => rfl
                  | some mf =>
                      have := hav m _ hm
                      simp only [entryAvoids, Bool.and_eq_true] at this
                      simp only [toMerge_congr hb u mf this.2, neg_congr hb hinv hinvS u mf this.2]
              | _ => rfl
        · rw [h₁, h₂]
      · rfl
  | ring a n z o =>
      rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨c, rest⟩⟩⟩ <;> simp only [SymbolNorm.apply]
  | root r => rfl


/-- Without merges, an entry reads no lookup: the inverse finds no group with a merge. -/
theorem apply_withoutMerge {L₁ L₂ : TSig.FunSym → Option (SymbolNorm TSig)}
    (h₁ : ∀ g i u mf, L₁ g ≠ some (.group i u (some mf)))
    (h₂ : ∀ g i u mf, L₂ g ≠ some (.group i u (some mf)))
    (base : NormConstructor TSig) (k : SymbolNorm TSig) (f : TSig.FunSym)
    (args : List (GTerm TSig)) :
    k.withoutMerge.apply L₁ base f args = k.withoutMerge.apply L₂ base f args := by
  cases k with
  | inverse m u =>
      rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · rfl
      · simp only [SymbolNorm.withoutMerge, SymbolNorm.apply]
        split
        · next mf hm => exact absurd hm (h₁ m _ _ mf)
        · split
          · next mf hm => exact absurd hm (h₂ m _ _ mf)
          · rfl
      · rfl
  | _ =>
      simp only [SymbolNorm.withoutMerge]
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp only [SymbolNorm.apply]

theorem map_withoutMerge_ne (P : PerSymbol TSig) (g : TSig.FunSym) (i u : TSig.FunSym)
    (mf : MergeForm TSig) : (P.lookup g).map SymbolNorm.withoutMerge ≠ some (.group i u (some mf)) := by
  cases P.lookup g with
  | none => simp
  | some k => cases k <;> simp [SymbolNorm.withoutMerge]

/-- **Two tables whose lookups agree off `S` have the same constructor without merges off `S`.** -/
theorem baseTop_agree {P₁ P₂ : PerSymbol TSig} (hl : LookAgree S P₁.lookup P₂.lookup)
    (g : TSig.FunSym) (hg : S g = false) : P₁.baseTop g = P₂.baseTop g := by
  funext args
  unfold PerSymbol.baseTop
  rcases hl g hg with h | ⟨h₁, h₂⟩
  · rw [h]
    cases P₂.lookup g with
    | none => rfl
    | some k =>
        exact apply_withoutMerge (map_withoutMerge_ne P₁) (map_withoutMerge_ne P₂) _ k g args
  · rw [h₁, h₂]; rfl

end Congr

/-- The heads of a layer's rules. -/
def layerHeads (D : DestructorRules TSig) (g : TSig.FunSym) : Bool := (D.ruleFor g).isSome

/-! ## The bases that are no tables -/

/-- The table of no symbol. -/
def emptyTable : PerSymbol TSig := ⟨[], .nil⟩

/-- **No builtin**: the empty AC theory's constructor is the empty table's. -/
theorem ofAC_empty_top [Destructors TSig] : (RTheory.ofAC (AC.ACSpec.empty TSig)).top = (emptyTable : PerSymbol TSig).top := by
  funext f args
  simp [RTheory.ofAC, AC.acTop, AC.ACSpec.declFor, AC.ACSpec.empty, PerSymbol.top,
    PerSymbol.lookup, emptyTable]

/-- The table of one AC symbol without unit, multiset's union. -/
def acOnlyTable (f : TSig.FunSym) : PerSymbol TSig := ⟨[(f, .acOnly)], by simp⟩

/-- **Multiset**: the AC theory of one symbol is the table of that symbol, AC only. -/
theorem ofAC_acSpec₁_top [Destructors TSig] (u : TSig.FunSym) :
    (RTheory.ofAC (AC.acSpec₁ u)).top = (acOnlyTable u).top := by
  funext f args
  by_cases h : u = f
  · subst h
    simp [RTheory.ofAC, PerSymbol.top, PerSymbol.lookup, acOnlyTable, SymbolNorm.apply]
  · have hn : (acOnlyTable u).lookup f = none := by
      simpa [PerSymbol.lookup, acOnlyTable] using h
    simp only [RTheory.ofAC, PerSymbol.top, hn, AC.acTop, AC.declFor_acSpec₁, h, ite_false]

section Link

variable {Pb : PerSymbol TSig} {D : DestructorRules TSig} {K : List TSig.FunSym}
  {h : ((layerEntries Pb D K).map (·.1)).Nodup}

/-- An entry of the table is the base's, a layer rule's or a kept symbol's. -/
theorem mem_layerEntries {e : TSig.FunSym × SymbolNorm TSig} :
    e ∈ layerEntries Pb D K ↔
      e ∈ Pb.entries ∨ (∃ r ∈ D.rules, e = layerEntry r) ∨ (∃ g ∈ K, e = (g, .kept)) := by
  simp only [layerEntries, List.mem_append, List.mem_map]
  constructor
  · rintro ((he | ⟨r, hr, rfl⟩) | ⟨g, hg, rfl⟩)
    · exact .inl he
    · exact .inr (.inl ⟨r, hr, rfl⟩)
    · exact .inr (.inr ⟨g, hg, rfl⟩)
  · rintro (he | ⟨r, hr, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact .inl (.inl he)
    · exact .inl (.inr ⟨r, hr, rfl⟩)
    · exact .inr ⟨g, hg, rfl⟩

/-- A base symbol heads no layer rule. -/
theorem base_ne_head (h : ((layerEntries Pb D K).map (·.1)).Nodup) {f : TSig.FunSym}
    {k : SymbolNorm TSig} (hf : (f, k) ∈ Pb.entries) {r : GRewriteRule TSig} (hr : r ∈ D.rules) :
    f ≠ r.head := by
  simp only [layerEntries, List.map_append, List.append_assoc] at h
  have := (List.nodup_append.mp h).2.2
  intro heq
  exact this f (List.mem_map_of_mem (f := (·.1)) hf) r.head
    (List.mem_append_left _ (List.mem_map.mpr ⟨layerEntry r, List.mem_map_of_mem hr, rfl⟩)) heq

/-- **At one application, the table's constructor is the layer's over the base**, where the
base's rewrite theory and table agree (`hR`) and the base's entries compute alike in the two
tables (`hloc`). -/
theorem withLayer_top_at (R : RTheory TSig) (f : TSig.FunSym) (args : List (GTerm TSig))
    (hR : R.top f args = Pb.top f args)
    (hloc : ∀ f k, (f, k) ∈ Pb.entries → ∀ args,
      k.apply (withLayer Pb D K h).lookup (withLayer Pb D K h).baseTop f args =
        k.apply Pb.lookup Pb.baseTop f args) :
    (withLayer Pb D K h).top f args = destrTop R D f args := by
  -- the base's constructor at a symbol outside it
  have hout : Pb.lookup f = none → R.top f args = .func f args := fun hn => by
    rw [hR]; unfold PerSymbol.top; rw [hn]
  unfold destrTop
  cases hrule : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hrule
      have hl : (withLayer Pb D K h).lookup r.head = some (layerEntry r).2 :=
        lookup_of_mem (P := withLayer Pb D K h)
          (mem_layerEntries.mpr (.inr (.inl ⟨r, hr, rfl⟩)))
      have hn : Pb.lookup r.head = none := by
        cases hb : Pb.lookup r.head with
        | none => rfl
        | some k => exact absurd rfl (base_ne_head h (mem_of_lookup hb) hr)
      rw [top_of_lookup hl, apply_layerEntry]
      dsimp only
      cases dmatchList r.args args [] with
      | some σ => rfl
      | none => exact (hout hn).symm
  | none =>
      cases hb : Pb.lookup f with
      | some k =>
          have hm := mem_of_lookup hb
          rw [top_of_lookup (lookup_of_mem (P := withLayer Pb D K h)
            (mem_layerEntries.mpr (.inl hm))), hloc f k hm, hR]
          unfold PerSymbol.top; rw [hb]
      | none =>
          rw [hout hb]
          cases hl : (withLayer Pb D K h).lookup f with
          | none => unfold PerSymbol.top; rw [hl]
          | some k =>
              rcases mem_layerEntries.mp (mem_of_lookup hl) with hm | ⟨r, hr, he⟩ | ⟨g, -, he⟩
              · rw [lookup_of_mem hm] at hb; cases hb
              · cases he
                rw [D.ruleFor_of_mem hr] at hrule; cases hrule
              · cases he
                rw [top_of_lookup hl]; rfl

/-- **The table's normalizing constructor is the layer's over the base**, given that the base's
entries compute alike in the two tables (`hloc`). -/
theorem withLayer_top (R : RTheory TSig) (hR : R.top = Pb.top)
    (hloc : ∀ f k, (f, k) ∈ Pb.entries → ∀ args,
      k.apply (withLayer Pb D K h).lookup (withLayer Pb D K h).baseTop f args =
        k.apply Pb.lookup Pb.baseTop f args) :
    (withLayer Pb D K h).top = destrTop R D := by
  funext f args
  exact withLayer_top_at R f args (congrFun (congrFun hR f) args) hloc

/-- **The table's lookup agrees with the base's** off the layer's heads, but for the kept symbols
`K` the base does not have. -/
theorem lookAgree_withLayer : LookAgree (layerHeads D) (withLayer Pb D K h).lookup Pb.lookup := by
  intro g hg
  cases hb : Pb.lookup g with
  | some k =>
      exact .inl (lookup_of_mem (P := withLayer Pb D K h)
        (mem_layerEntries.mpr (.inl (mem_of_lookup hb))))
  | none =>
      cases hl : (withLayer Pb D K h).lookup g with
      | none => exact .inl rfl
      | some k =>
          rcases mem_layerEntries.mp (mem_of_lookup hl) with hm | ⟨r, hr, he⟩ | ⟨g', -, he⟩
          · rw [lookup_of_mem hm] at hb; cases hb
          · cases he
            simp [layerHeads, D.ruleFor_of_mem hr] at hg
          · cases he
            exact .inr ⟨rfl, rfl⟩

/-- **The base's entries compute alike in the two tables** when none reads a layer rule's head. -/
theorem withLayer_hloc (hbase : ∀ e ∈ Pb.entries, entryAvoids (layerHeads D) e.2 = true) :
    ∀ f k, (f, k) ∈ Pb.entries → ∀ args,
      k.apply (withLayer Pb D K h).lookup (withLayer Pb D K h).baseTop f args =
        k.apply Pb.lookup Pb.baseTop f args :=
  fun f k hk args =>
    apply_congr (fun g hg => baseTop_agree lookAgree_withLayer g hg) lookAgree_withLayer
      (fun _ _ hg => hbase _ (mem_of_lookup hg)) k (hbase _ hk) f args

/-- **A table of a base and a layer's rules normalizes as the layer over the base**: the layer's
heads are no base symbols (`h`), and no base entry reads one (`hbase`, decided per model). -/
theorem withLayer_top_of_avoids (R : RTheory TSig) (hR : R.top = Pb.top)
    (hbase : ∀ e ∈ Pb.entries, entryAvoids (layerHeads D) e.2 = true) :
    (withLayer Pb D K h).top = destrTop R D :=
  withLayer_top R hR (withLayer_hloc hbase)

/-- **The same for a base whose rewrite theory agrees with its table on normal arguments only**
(additive Diffie–Hellman's, `DHModule.top_eq_of_canon`): the table and the layer normalize alike. -/
theorem withLayer_norm (R : RTheory TSig) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hR : ∀ f args, (∀ a ∈ args, Normalization.Canon R.top a) → R.top f args = Pb.top f args)
    (hbase : ∀ e ∈ Pb.entries, entryAvoids (layerHeads D) e.2 = true) (t : GTerm TSig) :
    norm (destrTop R D) t = norm (withLayer Pb D K h).top t :=
  DHModule.norm_eq_of_agree
    (fun f args hargs => (withLayer_top_at R f args
      (hR f args fun a ha => canon_c_to_r R D hd (hargs a ha)) (withLayer_hloc hbase)).symm)
    (destrTop_topCanon R D hc hd) t

end Link

/-! ## The table's laws, from primitives -/

section Laws

variable {Pb : PerSymbol TSig} {D : DestructorRules TSig} {K : List TSig.FunSym}

/-- Rules as `rulesAt` primitives over `K`, each passing its decision. -/
def layerPrims (K : List TSig.FunSym) : (rs : List (GRewriteRule TSig)) →
    (∀ r ∈ rs, Primitive.rulesAtB r.head [((.func r.head r.args : GTermPattern TSig), r.rhs)] K =
      true) → List (Primitive TSig)
  | [], _ => []
  | r :: rs, hk => Primitive.rulesAt r.head [((.func r.head r.args : GTermPattern TSig), r.rhs)] K
      (hk r (.head _)) :: layerPrims K rs fun r' hr => hk r' (.tail _ hr)

theorem layerPrims_entries : ∀ (rs : List (GRewriteRule TSig)) hk,
    (layerPrims K rs hk).flatMap (·.entries) = rs.map layerEntry
  | [], _ => rfl
  | r :: rs, hk => by
      simp only [layerPrims, List.flatMap_cons, List.map_cons, layerPrims_entries rs]; rfl

theorem layerPrims_rules : ∀ (rs : List (GRewriteRule TSig)) hk,
    (layerPrims K rs hk).flatMap (·.rules) =
      rs.map fun r => ((.func r.head r.args : GTermPattern TSig), r.rhs)
  | [], _ => rfl
  | r :: rs, hk => by
      simp only [layerPrims, List.flatMap_cons, List.map_cons, layerPrims_rules rs]; rfl

theorem layerPrims_deps : ∀ (rs : List (GRewriteRule TSig)) hk,
    ∀ p ∈ layerPrims K rs hk, p.deps = K.map (·, SymbolNorm.kept)
  | [], _, _, hp => nomatch hp
  | r :: rs, hk, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · exact layerPrims_deps rs _ p hp

theorem free_entries : ∀ K : List TSig.FunSym,
    (K.map Primitive.free).flatMap (·.entries) = K.map (·, SymbolNorm.kept)
  | [] => rfl
  | g :: K => by simp only [List.map_cons, List.flatMap_cons, free_entries K]; rfl

/-- **The table's laws**: the base's primitives (`hb`), with the layer's rules as `rulesAt`
primitives and `K` free, stand for the base's rules and the layer's. -/
theorem withLayer_laws (h : ((layerEntries Pb D K).map (·.1)).Nodup)
    (hk : ∀ r ∈ D.rules, Primitive.rulesAtB r.head
      [((.func r.head r.args : GTermPattern TSig), r.rhs)] K = true) (base : List (Primitive TSig))
    (hb : base.flatMap (·.entries) = Pb.entries) (hbd : ∀ p ∈ base, ∀ e ∈ p.deps, e ∈ Pb.entries)
    {E rules : Equations TSig}
    (hE : ∀ e, e ∈ E ↔ e ∈ (withLayer Pb D K h).acSpec.equations ++ (rules ++ D.equations))
    (hrules : ∀ r ∈ rules, r ∈ tableAgreeing Pb ∨ ∃ p ∈ base, r ∈ p.rules)
    (hown : ∀ p ∈ base, ∀ r ∈ p.rules, r ∈ rules) :
    Laws (withLayer Pb D K h) E (rules ++ D.equations) := by
  let ps := base ++ layerPrims K D.rules hk ++ K.map Primitive.free
  have hent : ps.flatMap (·.entries) = layerEntries Pb D K := by
    simp only [ps, List.flatMap_append, hb, layerPrims_entries, free_entries, layerEntries]
  have hps : ((ps.flatMap (·.entries)).map (·.1)).Nodup := hent ▸ h
  have ht : Primitive.table ps hps = withLayer Pb D K h := by
    unfold Primitive.table withLayer; simp only [hent]
  have hsub : ∀ e ∈ Pb.entries, e ∈ layerEntries Pb D K := fun e he =>
    mem_layerEntries.mpr (.inl he)
  have hkept : ∀ e ∈ K.map (·, SymbolNorm.kept), e ∈ layerEntries Pb D K := fun e he =>
    List.mem_append.mpr (.inr he)
  have hmem : ∀ {p}, p ∈ ps → p ∈ base ∨ p ∈ layerPrims K D.rules hk ∨ p ∈ K.map Primitive.free := by
    intro p hp; simpa [ps, or_assoc] using hp
  have := Primitive.laws (E := E) (rules := rules ++ D.equations) ps hps
    (fun p hp e he => by
      rw [hent]
      rcases hmem hp with hp | hp | hp
      · exact hsub e (hbd p hp e he)
      · rw [layerPrims_deps D.rules hk p hp] at he; exact hkept e he
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hp
        simp [Primitive.free, Primitive.ofEntries] at he)
    (by rw [ht]; exact hE)
    (fun r hr => by
      rw [ht]
      rcases List.mem_append.mp hr with hr | hr
      · rcases hrules r hr with hr | ⟨p, hp, hrp⟩
        · obtain ⟨f, k, hfk, hre⟩ := mem_tableAgreeing.mp hr
          exact .inl (mem_tableAgreeing.mpr ⟨f, k, hsub _ hfk, hre⟩)
        · exact .inr ⟨p, by simp [ps, hp], hrp⟩
      · rw [DestructorRules.equations, ← layerPrims_rules D.rules hk] at hr
        obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.mp hr
        exact .inr ⟨p, by simp [ps, hp], hrp⟩)
    (fun p hp r hr => by
      rcases hmem hp with hp | hp | hp
      · exact List.mem_append.mpr (.inl (hown p hp r hr))
      · refine List.mem_append.mpr (.inr ?_)
        rw [DestructorRules.equations, ← layerPrims_rules D.rules hk]
        exact List.mem_flatMap.mpr ⟨p, hp, hr⟩
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hp
        simp [Primitive.free, Primitive.ofEntries, SymbolNorm.equations] at hr)
  rwa [ht] at this

/-- **The layer's normalizer is certified by the table's laws**, through the link. -/
theorem destrTop_cert_of_table (h : ((layerEntries Pb D K).map (·.1)).Nodup)
    (hk : ∀ r ∈ D.rules, Primitive.rulesAtB r.head
      [((.func r.head r.args : GTermPattern TSig), r.rhs)] K = true) (R : RTheory TSig)
    (hR : R.top = Pb.top) (hbase : ∀ e ∈ Pb.entries, entryAvoids (layerHeads D) e.2 = true)
    (base : List (Primitive TSig)) (hb : base.flatMap (·.entries) = Pb.entries)
    (hbd : ∀ p ∈ base, ∀ e ∈ p.deps, e ∈ Pb.entries) {E rules : Equations TSig}
    (hE : ∀ e, e ∈ E ↔ e ∈ (withLayer Pb D K h).acSpec.equations ++ (rules ++ D.equations))
    (hrules : ∀ r ∈ rules, r ∈ tableAgreeing Pb ∨ ∃ p ∈ base, r ∈ p.rules)
    (hown : ∀ p ∈ base, ∀ r ∈ p.rules, r ∈ rules) :
    NormalizerCert E (destrTop R D) := by
  rw [← withLayer_top_of_avoids (h := h) R hR hbase]
  exact Tamalean.Metatheory.Theories.PerSymbol.cert
    (withLayer_laws h hk base hb hbd hE hrules hown)

end Laws

end Tamalean.Metatheory.Theories.PerSymbol
