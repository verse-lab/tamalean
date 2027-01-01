module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.SumVariants
public import Tamalean.Metatheory.Theory.SumsSound

/-!
# The law of a table's sums that never cancel

A chain of the table (`SymbolNormalizer.sumChain`) has its law (`SumLevel.Law`) at the table's
normalizer (`sumChains_sound`).  A sum's normal form inserts its parts' atoms one at a time, two
atoms of one key merged (`Merge.sum`), and a name has no key, so it stays.  Two atoms of the kept
symbol `g` with one key become `g` at the key with, at the value's position, the sum of the two
values without merges (`baseTop`), whose atoms are both values' atoms (`DHMonoid.xflat_mulN`): a
name the rest of the chain reads in either value it reads there.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (xflat)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open Tamalean.Engine.SymbolNormalizer (sumChain sumChains)
open Tamalean.Engine.SumLevel (kept inside isName Law Law.cons mem_kept)

variable {TSig : GTermSignature}

/-! ## Inserting atoms -/

section Ins

variable {M : Merge TSig} {Q : GTerm TSig → Prop}

/-- **Inserting an atom keeps a property of it or of an atom of the list**, where merging two
atoms keeps a property of either. -/
theorem exists_ins
    (hm : ∀ g f, Mergeable M g f → Q g ∨ Q f → ∃ h, M.combine g f = some h ∧ Q h)
    (f : GTerm TSig) (R : List (GTerm TSig)) (h : Q f ∨ ∃ v ∈ R, Q v) :
    ∃ v ∈ M.ins f R, Q v := by
  rcases ins_cases (M := M) f R with ⟨l₁, g, l₂, rfl, -, hgf, hi⟩ | ⟨-, hi⟩
  · rw [hi]
    have hc : Q g ∨ Q f → ∃ v ∈ l₁ ++ (M.combine g f).toList ++ l₂, Q v := fun hq => by
      obtain ⟨h', hc, hq'⟩ := hm g f hgf hq
      exact ⟨h', by simp [hc], hq'⟩
    rcases h with hf | ⟨v, hv, hq⟩
    · exact hc (.inr hf)
    · rcases List.mem_append.mp hv with hv | hv
      · exact ⟨v, by simp [hv], hq⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact hc (.inl hq)
        · exact ⟨v, by simp [hv], hq⟩
  · rw [hi]
    rcases h with hf | ⟨v, hv, hq⟩
    · exact ⟨f, by simp, hf⟩
    · exact ⟨v, List.mem_append_left _ hv, hq⟩

theorem exists_foldr_ins
    (hm : ∀ g f, Mergeable M g f → Q g ∨ Q f → ∃ h, M.combine g f = some h ∧ Q h)
    (R : List (GTerm TSig)) :
    ∀ L : List (GTerm TSig), (∃ v ∈ L, Q v) ∨ (∃ v ∈ R, Q v) → ∃ v ∈ L.foldr M.ins R, Q v
  | [], h => by simpa using h
  | b :: L, h => by
      rw [List.foldr_cons]
      refine exists_ins hm b _ ?_
      rcases h with ⟨v, hv, hq⟩ | hR
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact .inl hq
        · exact .inr (exists_foldr_ins hm R L (.inl ⟨v, hv, hq⟩))
      · exact .inr (exists_foldr_ins hm R L (.inr hR))

end Ins

/-! ## One level -/

variable {P : SymbolNormalizer TSig}

/-- **A level keeps the names of either part**, where its merges keep the names the chain reads in
either atom and yield atoms. -/
theorem mem_kept_sum {f u : TSig.FunSym} {m : Option (MergeForm TSig)}
    (hop : P.lookup f = some (.ac u m)) {inner : Option (TSig.FunSym × Nat)}
    {Ls : List (SumLevel TSig)} {a : GTerm TSig}
    (hm : ∀ g h, Mergeable (acMerge P u m) g h →
      a ∈ g :: (⟨f, u, inner⟩ : SumLevel TSig).inside (kept Ls) g ∨
        a ∈ h :: (⟨f, u, inner⟩ : SumLevel TSig).inside (kept Ls) h →
      ∃ r, (acMerge P u m).combine g h = some r ∧
        a ∈ r :: (⟨f, u, inner⟩ : SumLevel TSig).inside (kept Ls) r)
    (hat : ∀ g h r, Mergeable (acMerge P u m) g h → (acMerge P u m).combine g h = some r →
      ACU.IsAtom f u r)
    {x y : GTerm TSig} (hx : a ∈ kept (⟨f, u, inner⟩ :: Ls) x) :
    a ∈ kept (⟨f, u, inner⟩ :: Ls) (P.top f [x, y]) ∧
      a ∈ kept (⟨f, u, inner⟩ :: Ls) (P.top f [y, x]) := by
  have key : ∀ x y, (∃ s ∈ xflat f u x ++ xflat f u y,
      a ∈ s :: (⟨f, u, inner⟩ : SumLevel TSig).inside (kept Ls) s) →
      a ∈ kept (⟨f, u, inner⟩ :: Ls) (P.top f [x, y]) := by
    intro x y hs
    rw [top_ac hop, Merge.sum, mem_kept]
    dsimp only
    have hall : ∀ v ∈ insertAll ((xflat f u x ++ xflat f u y).foldr (acMerge P u m).ins []) [],
        ACU.IsAtom f u v := by
      intro v hv
      rcases mem_insertAll.mp hv with hv | hv
      · exact forall_foldr_ins (fun g h r _ _ hgh hr => hat g h r hgh hr) (by simp)
          (fun w hw => (List.mem_append.mp hw).elim ACU.isAtom_of_mem_xflat
            ACU.isAtom_of_mem_xflat) v hv
      · simp at hv
    rw [ACU.xflat_encode hall]
    obtain ⟨v, hv, hq⟩ := exists_foldr_ins
      (Q := fun s => a ∈ s :: (⟨f, u, inner⟩ : SumLevel TSig).inside (kept Ls) s) hm [] _ (.inl hs)
    exact ⟨v, mem_insertAll.mpr (.inl hv), List.mem_cons.mp hq⟩
  rw [mem_kept] at hx
  obtain ⟨s, hs, hq⟩ := hx
  exact ⟨key x y ⟨s, List.mem_append_left _ hs, List.mem_cons.mpr hq⟩,
    key y x ⟨s, List.mem_append_right _ hs, List.mem_cons.mpr hq⟩⟩

/-! ## The chains -/

/-- What a chain of the table is: a sum without a merge, or with a linear merge into a kept
symbol, followed by the chain of the sum of its values. -/
theorem sumChain_succ {fuel : Nat} {f : TSig.FunSym} {c : List (SumLevel TSig)}
    (h : P.sumChain (fuel + 1) f = some c) :
    ∃ u, (P.lookup f = some (.ac u none) ∧ c = [⟨f, u, none⟩]) ∨
      ∃ g n i h', P.lookup f = some (.ac u (some (.linear g n i h' none))) ∧
        P.keepsArgs g = true ∧ c = ⟨f, u, some (g, i)⟩ :: (P.sumChain fuel h').getD [] := by
  simp only [sumChain] at h
  split at h
  · cases h; exact ⟨_, .inl ⟨by assumption, rfl⟩⟩
  · rename_i u g n i h' hl
    split at h
    · cases h; exact ⟨u, .inr ⟨g, n, i, h', hl, by assumption, rfl⟩⟩
    · cases h
  · cases h

/-- The first level of a chain is the sum of an entry of the table with a unit. -/
theorem sumChain_head {fuel : Nat} {f : TSig.FunSym} {c : List (SumLevel TSig)}
    (h : P.sumChain fuel f = some c) :
    ∃ u m Ls, P.lookup f = some (.ac u m) ∧ ∃ inner, c = ⟨f, u, inner⟩ :: Ls := by
  cases fuel with
  | zero => simp [sumChain] at h
  | succ fuel =>
      obtain ⟨u, ⟨hl, rfl⟩ | ⟨g, n, i, h', hl, -, rfl⟩⟩ := sumChain_succ h
      · exact ⟨u, none, [], hl, none, rfl⟩
      · exact ⟨u, _, _, hl, _, rfl⟩

/-- The sum of two values without merges keeps the names a chain of the table reads in either. -/
theorem mem_kept_baseTop {fuel : Nat} {h : TSig.FunSym} {a va vb : GTerm TSig}
    (hv : a ∈ kept ((P.sumChain fuel h).getD []) va ∨ a ∈ kept ((P.sumChain fuel h).getD []) vb) :
    a ∈ kept ((P.sumChain fuel h).getD []) (P.baseTop h [va, vb]) := by
  cases hc : P.sumChain fuel h with
  | none => rw [hc] at hv; simp [kept] at hv
  | some c =>
      rw [hc] at hv
      obtain ⟨z, mh, Ls, hl, inner, rfl⟩ := sumChain_head hc
      have hb : P.baseTop h [va, vb] = mulN h z va vb := by
        rw [baseTop_of_lookup hl]; rfl
      simp only [Option.getD_some, hb, mem_kept, DHMonoid.xflat_mulN, mem_insertAll,
        List.mem_append, List.not_mem_nil, or_false] at hv ⊢
      rcases hv with ⟨s, hs, hq⟩ | ⟨s, hs, hq⟩
      · exact ⟨s, .inl hs, hq⟩
      · exact ⟨s, .inr hs, hq⟩

/-- **A chain of the table has its law** at the table's normalizer, over symbols of the table. -/
theorem sumChain_law : ∀ {fuel : Nat} {f : TSig.FunSym} {c : List (SumLevel TSig)},
    P.sumChain fuel f = some c →
      Law (norm P.top) c ∧ c.all (fun L => !P.isOpaque L.sum) = true
  | 0, _, _, h => by simp [sumChain] at h
  | fuel + 1, f, c, h => by
      obtain ⟨u, ⟨hop, rfl⟩ | ⟨g, n, i, h', hop, hg, rfl⟩⟩ := sumChain_succ h
      · refine ⟨Law.cons.mpr ⟨fun x y a _ hx => ?_, trivial⟩, by simp [isOpaque_of_lookup hop]⟩
        rw [norm_func, norm_func]
        exact mem_kept_sum hop (fun g h hgh => absurd hgh (not_mergeable_noKeys g h))
          (fun g h _ hgh => absurd hgh (not_mergeable_noKeys g h)) hx
      · have hkept := lookup_of_keepsArgs hg
        have hLs : Law (norm P.top) ((P.sumChain fuel h').getD []) ∧
            ((P.sumChain fuel h').getD []).all (fun L => !P.isOpaque L.sum) = true := by
          cases hc : P.sumChain fuel h' with
          | none => exact ⟨trivial, rfl⟩
          | some c' => exact sumChain_law hc
        refine ⟨Law.cons.mpr ⟨fun x y a ha hx => ?_, hLs.1⟩,
          by simp [isOpaque_of_lookup hop, hLs.2]⟩
        rw [norm_func, norm_func]
        -- two atoms with one key are `g`-applications; their merge is one, at the two values' sum
        have hcomb : ∀ g₁ g₂, Mergeable (acMerge P u (some (.linear g n i h' none))) g₁ g₂ →
            ∃ k va vb, g₁ = .func g (argPut i va k) ∧ g₂ = .func g (argPut i vb k) ∧
              i ≤ k.length ∧ (acMerge P u (some (.linear g n i h' none))).combine g₁ g₂ =
                some (.func g (argPut i (P.baseTop h' [va, vb]) k)) := by
          intro g₁ g₂ hgh
          obtain ⟨k, va, vb, h₁, h₂⟩ := linear_mergeable.mp hgh
          obtain ⟨rfl, hi⟩ := linSplit_none h₁
          obtain ⟨rfl, -⟩ := linSplit_none h₂
          refine ⟨k, va, vb, rfl, rfl, hi, ?_⟩
          show (Merge.linear P.baseTop u g n i h' none).combine _ _ = _
          rw [linear_combine h₁ h₂, linBuild_some, baseTop_of_lookup hkept]
          exact ⟨rfl, fun he => argPut_ne_nil (GTerm.func.inj he).2⟩
        have hin : ∀ (v : GTerm TSig) k, i ≤ k.length →
            (⟨f, u, some (g, i)⟩ : SumLevel TSig).inside (kept ((P.sumChain fuel h').getD []))
              (.func g (argPut i v k)) = kept ((P.sumChain fuel h').getD []) v := by
          intro v k hk
          simp [inside, getElem?_argPut_self v hk]
        have hne : ∀ (k : List (GTerm TSig)) v, a ≠ .func g (argPut i v k) := by
          intro k v he; subst he; simp [isName] at ha
        refine mem_kept_sum hop (fun g₁ g₂ hgh hq => ?_) (fun g₁ g₂ r hgh hr => ?_) hx
        · obtain ⟨k, va, vb, rfl, rfl, hk, hc⟩ := hcomb g₁ g₂ hgh
          refine ⟨_, hc, List.mem_cons.mpr (.inr ?_)⟩
          rw [hin _ _ hk]
          simp only [List.mem_cons, hne, false_or, hin _ _ hk] at hq
          exact mem_kept_baseTop hq
        · obtain ⟨k, va, vb, -, -, -, hc⟩ := hcomb g₁ g₂ hgh
          rw [hc] at hr
          cases hr
          exact isAtom_of_lookup hop hkept rfl argPut_ne_nil

/-- **The table's chains have their law** (`GTheory.sums`). -/
theorem sumChains_sound {c : List (SumLevel TSig)} (hc : c ∈ P.sumChains) :
    Law (norm P.top) c ∧ c.all (fun L => !P.isOpaque L.sum) = true := by
  obtain ⟨e, -, he⟩ := List.mem_filterMap.mp hc
  exact sumChain_law he

end Tamalean.Metatheory.Theories.SymbolNormalizer
