module

public import Tamalean.Examples.Xor.FreshOrigin
public import Tamalean.Metatheory.Theories.Xor.Bag
meta import Tamalean.Examples.Xor.FreshOrigin
meta import Tamalean.Metatheory.Theories.Xor.Bag
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# LAK06: `noninjectiveagreementTAG`

    lemma noninjectiveagreementTAG[use_induction]:
      "All t #i. Commit(<'T','R',t>) @i ==> (Ex #j. Running(<'T','R',t>) @j)"

(Tamarin: verified, 2082 steps.)

## The argument

`Commit(<'T','R',<~k, r0, ~r1>>)` is emitted only by `accepttag`.  That step received
`H = h(X)` with `X = h(r0 ⊕ ~r1 ⊕ ~k) ⊕ ~k ⊕ r0`, and its `TagState1(~k, ~r1, r0)` came from a
`tag1` step `t1` of a key made by `setup`; `t1` consumed `Fr(~r1)` and had received `r0`
earlier.  `H` was attacker knowledge before the commit, so it suffices to prove, by
`knowledge_induction` with `P T := H ⊑ T`, that anything the attacker knows containing `H`
forces the matching `Running(<'T','R',<~k, r0, ~r1>>)`.

Two facts about `X` do the work.  They are computed in summand counts (`cnt`, the xor bag law
of `Tamalean.Metatheory.Theories.Xor.Bag`), with `Y = r0 ⊕ ~r1 ⊕ ~k`:

* `~r1 ∉ r0` (fresh origin: `r0` was known before `t1` consumed `Fr(~r1)`) and `~r1 ≠ ~k`
  (fresh uniqueness), so `~r1 ∈ Y`, so `h(Y) ∉ r0`, so **`h(Y) ∈ X`**;
* `~k ∉ r0` (the key-secrecy invariant `secrecy_invariant`: `r0` is known), so **`~k ∈ X`**,
  i.e. `X` exposes `~k`.

The cases:

* **construction of `H` itself** (at `h`): the attacker knew `X`, which exposes `~k`.  This
  contradicts the secrecy invariant.
* **construction** elsewhere and **deconstruction**: `H` sits in an argument or in the
  carrier.
* **the collapse case** (construction at `xor`/`zero`, and theory deconstruction, Tamarin's
  `d_xor`): `H` is `h`-headed, off the xor layer, so it sits in one of the known arguments
  (`tag_case_theory`, i.e. `subterm_theory_head`).
* **`tag1` output** `<~r1', h(r0' ⊕ ~r1' ⊕ ~k')>` with `X = r0' ⊕ ~r1' ⊕ ~k'` (`caseA`):
  `~r1' ∈ X` forces `~r1' ∈ r0`, and `h(Y) ∈ X` forces `h(Y) ∈ r0'`, so `~r1 ∈ r0'`.  By
  fresh origin each of the two `tag1` steps precedes the other, a contradiction.
* **`acceptreader` output** `h(h(~r0'' ⊕ r1'' ⊕ ~k'') ⊕ ~k'' ⊕ ~r0'')` equal to `H`
  (`caseB`): solving the bag equation gives `~k'' = ~k`, `r0 = ~r0''` and `r1'' = ~r1`, so
  that step logged exactly the `Running` wanted.
* every other occurrence of `H` in an honest output lies in that step's own input (the
  induction hypothesis).
-/

public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.KnowledgeInvariant
  Tamalean.Engine.KnowledgeInvariant Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat)
open Tamalean.Metatheory.Theories.Xor (subterm_theory_head)
open Tamalean.Spec

namespace Tamalean.Examples.Xor.LAK06

/-! ## Summand counts at the model's carrier -/

/-- Multiplicity of `u` among the xor summands of `T`. -/
abbrev cnt (T u : Term) : Nat := List.count u (xflat Fun.xor Fun.zero T)

theorem cnt_xor (a b u : Term) :
    cnt (nrm (.func Fun.xor [a, b])) u = (cnt (nrm a) u + cnt (nrm b) u) % 2 :=
  Tamalean.Metatheory.Theories.Xor.Bag.count_xflat_Nm_xor (TSig := protocolSig.toGTermSignature)
    Fun.xor Fun.zero destructors xor_disjoint a b u

theorem cnt_le_one (T u : Term) : cnt (nrm T) u ≤ 1 :=
  Tamalean.Metatheory.Theories.Xor.Bag.count_xflat_Nm_le_one (TSig := protocolSig.toGTermSignature)
    Fun.xor Fun.zero destructors xor_disjoint T u

theorem nrm_eq_of_cnt {s t : Term} (h : ∀ u, cnt (nrm s) u = cnt (nrm t) u) : nrm s = nrm t :=
  Tamalean.Metatheory.Theories.Xor.Bag.Nm_eq_of_count_eq (TSig := protocolSig.toGTermSignature)
    Fun.xor Fun.zero destructors xor_disjoint h

theorem count_single (x u : Term) : List.count u [x] = if u = x then 1 else 0 := by
  by_cases h : u = x
  · subst h; simp
  · simp [h, Ne.symm h]

theorem cnt_fresh (m : Nat) (u : Term) : cnt (.fresh m) u = if u = .fresh m then 1 else 0 := by
  show List.count u [GTerm.fresh m] = _
  exact count_single _ _

theorem cnt_h (a u : Term) : cnt (.func Fun.h [a]) u = if u = .func Fun.h [a] then 1 else 0 := by
  show List.count u (xflat Fun.xor Fun.zero (.func Fun.h [a])) = _
  have : xflat Fun.xor Fun.zero (.func Fun.h [a] : Term) = [.func Fun.h [a]] := by
    simp [xflat]
  rw [this]
  exact count_single _ _

theorem sub_of_cnt {T u : Term} (h : 0 < cnt T u) : u.IsSubterm T :=
  Tamalean.Metatheory.Theories.Xor.isSubterm_of_mem_xflat (List.count_pos_iff.mp h)

theorem mem_of_cnt {T u : Term} (h : 0 < cnt T u) : u ∈ xflat Fun.xor Fun.zero T :=
  List.count_pos_iff.mp h

/-! ## Normalization congruences -/

theorem nrm_func_nrm (f : Fun) (args : List Term) :
    nrm (.func f (args.map nrm)) = nrm (.func f args) := by
  rw [nrm_eq_norm]
  apply norm_func_congr
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact nrm_nrm a

theorem nrm_xor_nrm (a b : Term) :
    nrm (.func Fun.xor [a, b]) = nrm (.func Fun.xor [nrm a, nrm b]) := by
  have := nrm_func_nrm Fun.xor [a, b]
  simp only [List.map_cons, List.map_nil] at this
  exact this.symm

theorem nrm_xor3 (a b c : Term) :
    nrm (.func Fun.xor [.func Fun.xor [a, b], c]) =
      nrm (.func Fun.xor [.func Fun.xor [nrm a, nrm b], nrm c]) := by
  calc nrm (.func Fun.xor [.func Fun.xor [a, b], c])
      = nrm (.func Fun.xor [nrm (.func Fun.xor [a, b]), nrm c]) := nrm_xor_nrm _ _
    _ = nrm (.func Fun.xor [nrm (.func Fun.xor [nrm a, nrm b]), nrm c]) := by
        rw [nrm_xor_nrm a b]
    _ = nrm (.func Fun.xor [.func Fun.xor [nrm a, nrm b], nrm c]) := by
        rw [nrm_xor_nrm (.func Fun.xor [nrm a, nrm b]) (nrm c), nrm_nrm]

/-! ## The terms of a session -/

/-- `r0 ⊕ ~r1 ⊕ ~k` (the tag's inner hash argument), normalized. -/
def Yc (kn rn : Nat) (r0 : Term) : Term :=
  nrm (.func Fun.xor [.func Fun.xor [r0, .fresh rn], .fresh kn])

/-- `h(r0 ⊕ ~r1 ⊕ ~k) ⊕ ~k ⊕ r0`, normalized. -/
def Xc (kn rn : Nat) (r0 : Term) : Term :=
  nrm (.func Fun.xor [.func Fun.xor [.func Fun.h [Yc kn rn r0], .fresh kn], r0])

/-- `~r0 ⊕ r1 ⊕ ~k` (the reader's inner hash argument), normalized. -/
def Yr (kn r0n : Nat) (r1 : Term) : Term :=
  nrm (.func Fun.xor [.func Fun.xor [.fresh r0n, r1], .fresh kn])

/-- `h(~r0 ⊕ r1 ⊕ ~k) ⊕ ~k ⊕ ~r0`, normalized. -/
def Xr (kn r0n : Nat) (r1 : Term) : Term :=
  nrm (.func Fun.xor [.func Fun.xor [.func Fun.h [Yr kn r0n r1], .fresh kn], .fresh r0n])

theorem nrm_Yc (kn rn : Nat) (r0 : Term) : nrm (Yc kn rn r0) = Yc kn rn r0 := nrm_nrm _
theorem nrm_Yr (kn r0n : Nat) (r1 : Term) : nrm (Yr kn r0n r1) = Yr kn r0n r1 := nrm_nrm _

theorem cnt_Yc {kn rn : Nat} {r0 : Term} (hr0 : nrm r0 = r0) (u : Term) :
    cnt (Yc kn rn r0) u =
      ((cnt r0 u + if u = .fresh rn then 1 else 0) % 2 + if u = .fresh kn then 1 else 0) % 2 := by
  rw [Yc, cnt_xor, cnt_xor, hr0, nrm_fresh, nrm_fresh, cnt_fresh, cnt_fresh]

theorem cnt_Xc {kn rn : Nat} {r0 : Term} (hr0 : nrm r0 = r0) (u : Term) :
    cnt (Xc kn rn r0) u =
      (((if u = .func Fun.h [Yc kn rn r0] then 1 else 0) + if u = .fresh kn then 1 else 0) % 2
        + cnt r0 u) % 2 := by
  rw [Xc, cnt_xor, cnt_xor, hr0, nrm_fresh, nrm_h, nrm_Yc, cnt_fresh, cnt_h]

theorem cnt_Yr {kn r0n : Nat} {r1 : Term} (hr1 : nrm r1 = r1) (u : Term) :
    cnt (Yr kn r0n r1) u =
      (((if u = .fresh r0n then 1 else 0) + cnt r1 u) % 2 + if u = .fresh kn then 1 else 0) % 2 := by
  rw [Yr, cnt_xor, cnt_xor, hr1, nrm_fresh, nrm_fresh, cnt_fresh, cnt_fresh]

theorem cnt_Xr {kn r0n : Nat} {r1 : Term} (u : Term) :
    cnt (Xr kn r0n r1) u =
      (((if u = .func Fun.h [Yr kn r0n r1] then 1 else 0) + if u = .fresh kn then 1 else 0) % 2
        + if u = .fresh r0n then 1 else 0) % 2 := by
  rw [Xr, cnt_xor, cnt_xor, nrm_fresh, nrm_fresh, nrm_h, nrm_Yr, cnt_fresh, cnt_fresh, cnt_h]

/-! ## A tag session -/

/-- The tag session of a `Commit`: the key `~kn` was made by `setup` at `ts`; the nonce `~rn`
was consumed by the `tag1` step `t1`, which received the challenge `r0` (known at `j1 < t1`). -/
structure TagSession (dt : GDetailedTrace protocolSig) (kn rn : Nat) (r0 : Term) where
  r0_norm : nrm r0 = r0
  ts : Nat
  setupAt : SetupAt dt ts (.fresh kn)
  t1 : Nat
  t1_lt : t1 < dt.length
  t1_rule : (dt[t1]'t1_lt).lawfulRule = tag1
  t1_fr : GFact.Fr (.fresh rn) ∈ (dt[t1]'t1_lt).premise
  j1 : Nat
  j1_lt : j1 < t1
  r0_known : KUAt registry dt j1 r0

section Session

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique) {kn rn : Nat} {r0 : Term} (S : TagSession dt kn rn r0)

theorem TagSession.consumes : Consumes dt S.t1 (.fresh rn) := ⟨S.t1_lt, S.t1_fr⟩

include htr hfu in
/-- A name consumed by a `tag1` step is not a key made by `setup`. -/
theorem tag1_ne_setup {i j : Nat} {n m : Nat} (hS : SetupAt dt i (.fresh m))
    (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = tag1)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise) : n ≠ m := by
  rintro rfl
  exact hS.not_other htr hfu ⟨hj, hfr⟩ hrule (by decide)

include htr hfu S in
theorem TagSession.rn_ne_kn : rn ≠ kn :=
  tag1_ne_setup htr hfu S.setupAt S.t1_lt S.t1_rule S.t1_fr

include htr hfu S in
/-- `~r1 ∉ r0`: the challenge was known before the tag drew its nonce. -/
theorem TagSession.cnt_r0_rn : cnt r0 (.fresh rn) = 0 := by
  by_contra hne
  exact not_subterm_before_consumed htr hfu rn S.consumes (Nat.le_of_lt S.j1_lt)
    (.inl S.r0_known) (sub_of_cnt (by omega))

include htr hfu S in
/-- `~k ∉ r0`: the challenge is attacker knowledge, which never exposes the key. -/
theorem TagSession.cnt_r0_kn : cnt r0 (.fresh kn) = 0 := by
  by_contra hne
  have hexp : Exposed kn r0 := exposed_of_mem_xflat (mem_of_cnt (by omega)) .fresh
  exact secrecy_invariant htr hfu S.setupAt S.j1 r0 hexp (.inl S.r0_known)

include htr hfu S in
theorem TagSession.cnt_Y_rn : cnt (Yc kn rn r0) (.fresh rn) = 1 := by
  rw [cnt_Yc S.r0_norm, S.cnt_r0_rn htr hfu]
  have := S.rn_ne_kn htr hfu
  simp [this]

include htr hfu S in
/-- `h(Y) ∉ r0`: it contains `~r1`, which `r0` does not. -/
theorem TagSession.cnt_r0_hY : cnt r0 (.func Fun.h [Yc kn rn r0]) = 0 := by
  by_contra hne
  have h1 : (GTerm.fresh rn).IsSubterm (Yc kn rn r0) :=
    sub_of_cnt (by rw [S.cnt_Y_rn htr hfu]; omega)
  have h2 : (GTerm.func Fun.h [Yc kn rn r0]).IsSubterm r0 := sub_of_cnt (by omega)
  exact not_subterm_before_consumed htr hfu rn S.consumes (Nat.le_of_lt S.j1_lt)
    (.inl S.r0_known) ((GTerm.IsSubterm.func (List.mem_singleton_self _) h1).trans h2)

include htr hfu S in
/-- **`h(Y) ∈ X`.** -/
theorem TagSession.cnt_X_hY : cnt (Xc kn rn r0) (.func Fun.h [Yc kn rn r0]) = 1 := by
  rw [cnt_Xc S.r0_norm, S.cnt_r0_hY htr hfu]
  simp

include htr hfu S in
/-- **`~k ∈ X`.** -/
theorem TagSession.cnt_X_kn : cnt (Xc kn rn r0) (.fresh kn) = 1 := by
  rw [cnt_Xc S.r0_norm, S.cnt_r0_kn htr hfu]
  simp

include htr hfu S in
/-- **`X` exposes the key.** -/
theorem TagSession.X_exposes : Exposed kn (Xc kn rn r0) :=
  exposed_of_mem_xflat (mem_of_cnt (by rw [S.cnt_X_kn htr hfu]; omega)) .fresh

/-! ### Case A: `H` is a `tag1` output's hash -/

include htr hfu S in
/-- **No `tag1` step outputs the session's `H`.**  Its hash argument `r0' ⊕ ~r1' ⊕ ~k'` would
equal `X`: then `~r1' ∈ r0` and `~r1 ∈ r0'`, so by fresh origin each `tag1` step precedes the
other. -/
theorem TagSession.caseA {k' r' : Nat} {r0' : Term} (hr0' : nrm r0' = r0') {r : Nat}
    (hr : r < dt.length) (hrule : (dt[r]'hr).lawfulRule = tag1)
    (hfr : GFact.Fr (.fresh r') ∈ (dt[r]'hr).premise) {ts' : Nat}
    (hS' : SetupAt dt ts' (.fresh k')) {j' : Nat} (hj' : j' < r)
    (hK' : KUAt registry dt j' r0') (hX : Xc kn rn r0 = Yc k' r' r0') : False := by
  have hc' : Consumes dt r (.fresh r') := ⟨hr, hfr⟩
  have hr'k' : r' ≠ k' := tag1_ne_setup htr hfu hS' hr hrule hfr
  have hr'k : r' ≠ kn := tag1_ne_setup htr hfu S.setupAt hr hrule hfr
  -- `~r1' ∉ r0'`, so `~r1' ∈ Y' = X`
  have h1 : cnt r0' (.fresh r') = 0 := by
    by_contra hne
    exact not_subterm_before_consumed htr hfu r' hc' (Nat.le_of_lt hj') (.inl hK')
      (sub_of_cnt (by omega))
  have h2 : cnt (Xc kn rn r0) (.fresh r') = 1 := by
    rw [hX, cnt_Yc hr0', h1]; simp [hr'k']
  -- hence `~r1' ∈ r0`
  have h3 : 0 < cnt r0 (.fresh r') := by
    rw [cnt_Xc S.r0_norm] at h2
    have hne : GTerm.fresh r' ≠ (GTerm.fresh kn : Term) := by simpa using hr'k
    simp [hne] at h2
    omega
  -- `h(Y) ∈ X = Y'`, hence `h(Y) ∈ r0'`, hence `~r1 ∈ r0'`
  have h4 : cnt (Yc k' r' r0') (.func Fun.h [Yc kn rn r0]) = 1 := by
    rw [← hX]; exact S.cnt_X_hY htr hfu
  have h5 : 0 < cnt r0' (.func Fun.h [Yc kn rn r0]) := by
    rw [cnt_Yc hr0'] at h4
    simp at h4
    omega
  have h6 : (GTerm.fresh rn).IsSubterm r0' :=
    (GTerm.IsSubterm.func (List.mem_singleton_self _)
      (sub_of_cnt (by rw [S.cnt_Y_rn htr hfu]; omega))).trans (sub_of_cnt h5)
  -- fresh origin, both ways
  obtain ⟨ja, hja, hca⟩ := fresh_origin htr r' S.j1 r0 (sub_of_cnt h3) (.inl S.r0_known)
  obtain ⟨jb, hjb, hcb⟩ := fresh_origin htr rn j' r0' h6 (.inl hK')
  have ea := Consumes.unique registry_frFromFresh htr hfu hca hc'
  have eb := Consumes.unique registry_frFromFresh htr hfu hcb S.consumes
  have := S.j1_lt
  omega

/-! ### Case B: `H` is an `acceptreader` output -/

include htr hfu S in
/-- **Solving the bag equation.**  If an `acceptreader` step of the key `~k''` and nonce `~r0''`
(from `initiatereader`) that received `r1''` outputs the session's `H`, then it is the tag's
partner: `~k'' = ~k`, `r0 = ~r0''`, `r1'' = ~r1`. -/
theorem TagSession.caseB {k'' r0'' : Nat} {r1'' : Term} (hr1'' : nrm r1'' = r1'') {ti : Nat}
    (hRI : ReaderInitAt dt ti (.fresh k'') (.fresh r0'')) (hX : Xc kn rn r0 = Xr k'' r0'' r1'') :
    k'' = kn ∧ r0 = .fresh r0'' ∧ r1'' = .fresh rn := by
  obtain ⟨hti, hrule, hfr, _⟩ := hRI
  have hne : r0'' ≠ kn := by
    rintro rfl
    exact S.setupAt.not_other htr hfu ⟨hti, hfr⟩ hrule (by decide)
  have hne' : (GTerm.fresh kn : Term) ≠ .fresh r0'' := by simpa using (Ne.symm hne)
  -- the key
  have hk : k'' = kn := by
    have h1 := S.cnt_X_kn htr hfu
    rw [hX, cnt_Xr] at h1
    by_contra hk
    have hk' : (GTerm.fresh kn : Term) ≠ .fresh k'' := by simpa using (Ne.symm hk)
    simp [hk', hne'] at h1
  subst k''
  -- the inner hash
  have hY : Yc kn rn r0 = Yr kn r0'' r1'' := by
    have h1 := S.cnt_X_hY htr hfu
    rw [hX, cnt_Xr] at h1
    by_contra hY
    have hY' : (GTerm.func Fun.h [Yc kn rn r0] : Term) ≠ .func Fun.h [Yr kn r0'' r1''] := by
      simpa using hY
    simp [hY'] at h1
  -- the challenge
  have hc0 : ∀ u, cnt r0 u = if u = .fresh r0'' then 1 else 0 := by
    intro u
    have h1 := congrArg (fun T => cnt T u) hX
    rw [cnt_Xc S.r0_norm, cnt_Xr, ← hY] at h1
    have hb : cnt r0 u ≤ 1 := by have := cnt_le_one r0 u; rwa [S.r0_norm] at this
    split_ifs at h1 ⊢ <;> omega
  have hr0 : r0 = .fresh r0'' := by
    have := nrm_eq_of_cnt (s := r0) (t := .fresh r0'') (by
      intro u; rw [S.r0_norm, nrm_fresh, cnt_fresh]; exact hc0 u)
    rwa [S.r0_norm, nrm_fresh] at this
  refine ⟨rfl, hr0, ?_⟩
  -- the response
  have hc1 : ∀ u, cnt r1'' u = if u = .fresh rn then 1 else 0 := by
    intro u
    have h1 := congrArg (fun T => cnt T u) hY
    rw [cnt_Yc S.r0_norm, cnt_Yr hr1'', hc0 u] at h1
    have hb : cnt r1'' u ≤ 1 := by have := cnt_le_one r1'' u; rwa [hr1''] at this
    split_ifs at h1 ⊢ <;> omega
  have := nrm_eq_of_cnt (s := r1'') (t := .fresh rn) (by
    intro u; rw [hr1'', nrm_fresh, cnt_fresh]; exact hc1 u)
  rwa [hr1'', nrm_fresh] at this

end Session

/-! ## The invariant -/

/-- The session's `H = h(X)`. -/
def Hc (kn rn : Nat) (r0 : Term) : Term := .func Fun.h [Xc kn rn r0]

/-- The `Running` the tag's `Commit` asks for. -/
def target (kn rn : Nat) (r0 : Term) : Term :=
  .func Fun.pair [.const "T", .func Fun.pair [.const "R",
    .func Fun.pair [.fresh kn, .func Fun.pair [r0, .fresh rn]]]]

/-- What the invariant concludes: the matching `Running` was logged. -/
def RunGoal (dt : GDetailedTrace protocolSig) (kn rn : Nat) (r0 : Term) : Prop :=
  ∃ j, dt.actionAtIdx (GAction.ProtoAction Action.Running [target kn rn r0]) j

theorem Hc_offLayer (kn rn : Nat) (r0 : Term) : OffLayer xorL (Hc kn rn r0) :=
  offLayer_of_head (by
    intro g bs h
    simp only [Hc, GTerm.func.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨by decide +kernel, by decide +kernel⟩)

theorem Hc_not_sub_fresh {kn rn m : Nat} {r0 : Term} :
    ¬ (Hc kn rn r0).IsSubterm (.fresh m) := by
  intro h
  have := eq_of_isSubterm_atom h (.inr trivial)
  simp [Hc] at this

theorem Hc_not_sub_atom {kn rn : Nat} {r0 t : Term} (ht : t.IsConst ∨ t.IsFresh) :
    ¬ (Hc kn rn r0).IsSubterm t := by
  intro h
  have heq := eq_of_isSubterm_atom h ht
  rw [← heq] at ht
  rcases ht with ht | ht <;> exact ht

section Invariant

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique) {kn rn : Nat} {r0 : Term} (S : TagSession dt kn rn r0)

/-- Shorthand for the induction hypothesis. -/
abbrev BelowT (dt : GDetailedTrace protocolSig) (kn rn : Nat) (r0 : Term) (p : Nat) : Prop :=
  Below registry dt (fun T => (Hc kn rn r0).IsSubterm T) (fun _ => RunGoal dt kn rn r0) p

theorem fresh_of_side {t : Term} (h : t.IsFresh) : ∃ m, t = .fresh m := by
  cases t with
  | metaVar e => exact e.elim
  | fresh m => exact ⟨m, rfl⟩
  | const _ => exact absurd h id
  | func _ _ => exact absurd h id

/-- **The collapse case**, shared by construction at `xor`/`zero` and by the attacker's KD-side
xor rules (Tamarin's `d_xor`).  `H` is `h`-headed, so off the xor layer; if it sits in the
normal form of an xor symbol applied to known arguments, it sits in one of them
(`subterm_theory_head`). -/
theorem tag_case_theory {p : Nat} (below : BelowT dt kn rn r0 p) {q : Nat} (hqp : q < p)
    {f : Fun} (hf : xorR.isOpaque f = false) (as : List Term)
    (hknown : ∀ a ∈ as, KnownAt registry dt q (nrm a))
    (hsub : (Hc kn rn r0).IsSubterm (nrm (.func f as))) : RunGoal dt kn rn r0 := by
  obtain ⟨a, ha, hsa⟩ := subterm_theory_head (TSig := protocolSig.toGTermSignature) Fun.xor
    Fun.zero destructors xor_disjoint (Hc_offLayer kn rn r0) hf as hsub
  exact below q hqp _ hsa (hknown a ha)

include htr hfu S in
/-- **Network receipt.** -/
theorem tag_case_out : ∀ p, BelowT dt kn rn r0 p → ∀ r (hr : r < dt.length), r < p →
    (dt[r]'hr).lawfulRule ∈ protocolRules → (dt[r]'hr).sideConditionsHold →
    (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
    ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → (Hc kn rn r0).IsSubterm T →
    RunGoal dt kn rn r0 := by
  intro p below r hr hrp hmem hside ⟨s, hpre, hprem⟩ T hOut hsub
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hsc : ∀ c ∈ (dt[r]'hr).lawfulRule.rule.sideConditions,
      c.evalT registry.theory (dt[r]'hr).valuation := by
    intro c hc; have := hside c hc; rwa [hth] at this
  have hoff := Hc_offLayer kn rn r0
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · -- setup: no output
    rw [GStep.conclusion, h] at hOut
    simp [setup, setupRule] at hOut
  · -- initiatereader: `Out(~r0)`, an atom
    rw [GStep.conclusion, h] at hOut
    simp [initiatereader, initiatereaderRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [initiatereader, initiatereaderRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hsub
    exact absurd hsub (Hc_not_sub_atom (.inr hfr))
  · -- tag1: `Out(<~r1', h(r0' ⊕ ~r1' ⊕ ~k')>)`
    rw [GStep.conclusion, h] at hOut
    simp [tag1, tag1Rule, hth, nrm_pair, nrm_h] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    have hfr1 := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [tag1, tag1Rule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr1
    have hfr0 := hsc (.isFresh (.metaVar ⟨0⟩)) (by rw [h]; simp [tag1, tag1Rule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr0
    obtain ⟨r', hr'⟩ := fresh_of_side hfr1
    obtain ⟨k', hk'⟩ := fresh_of_side hfr0
    replace hr' : nrm (ρ ⟨1⟩) = .fresh r' := hr'
    replace hk' : nrm (ρ ⟨0⟩) = .fresh k' := hk'
    have hIn : GFact.In (nrm (ρ ⟨2⟩)) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      exact ⟨.In (.metaVar ⟨2⟩), by simp [tag1, tag1Rule], by simp [hth, hρ]⟩
    obtain ⟨j', hj', hKU⟩ := in_ku registry_split htr hpre hIn
    have hR0 : (Hc kn rn r0).IsSubterm (nrm (ρ ⟨2⟩)) → RunGoal dt kn rn r0 :=
      fun hs => below j' (Nat.lt_trans hj' hrp) _ hs (.inl hKU)
    rw [hOut] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · simp [Hc] at heq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact absurd hsub1 (Hc_not_sub_atom (.inr hfr1))
      · rcases isSubterm_func_cases hsub1 with heq | ⟨c', hc', hsub2⟩
        · -- the hash itself: case A
          exfalso
          simp only [Hc, GTerm.func.injEq, List.cons.injEq, and_true, true_and] at heq
          have hTag : GFact.ProtoFact Fact.Tag [nrm (ρ ⟨0⟩)] ∈ s := by
            apply hprem
            rw [GStep.mem_premise, h]
            exact ⟨.ProtoFact Fact.Tag [.metaVar ⟨0⟩], by simp [tag1, tag1Rule],
              by simp [hth, hρ]⟩
          obtain ⟨ts', _, hS'⟩ := tag_origin htr hpre hTag
          rw [hk'] at hS'
          have hfrp : GFact.Fr (.fresh r') ∈ (dt[r]'hr).premise := by
            rw [GStep.mem_premise, h]
            exact ⟨.Fr (.metaVar ⟨1⟩), by simp [tag1, tag1Rule], by simp [hth]; exact hr'⟩
          refine S.caseA htr hfu (nrm_nrm (ρ ⟨2⟩)) hr h hfrp hS' hj' hKU ?_
          rw [heq, nrm_xor3, hr', hk']
          rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          subst hc'
          rcases subterm_xor hoff _ _ hsub2 with hs | hs
          · rcases subterm_xor hoff _ _ hs with hs' | hs'
            · exact hR0 hs'
            · exact absurd hs' (Hc_not_sub_atom (.inr hfr1))
          · exact absurd hs (Hc_not_sub_atom (.inr hfr0))
  · -- acceptreader: `Out(h(h(~r0'' ⊕ r1'' ⊕ ~k'') ⊕ ~k'' ⊕ ~r0''))`
    rw [GStep.conclusion, h] at hOut
    simp [acceptreader, acceptreaderRule, hth, nrm_h] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    have hfr1 := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [acceptreader, acceptreaderRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr1
    have hfr0 := hsc (.isFresh (.metaVar ⟨0⟩)) (by rw [h]; simp [acceptreader, acceptreaderRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr0
    obtain ⟨r0'', hr0''⟩ := fresh_of_side hfr1
    obtain ⟨k'', hk''⟩ := fresh_of_side hfr0
    replace hr0'' : nrm (ρ ⟨1⟩) = .fresh r0'' := hr0''
    replace hk'' : nrm (ρ ⟨0⟩) = .fresh k'' := hk''
    have hIn : GFact.In (nrm (.func Fun.pair [ρ ⟨2⟩, .func Fun.h [.func Fun.xor
        [.func Fun.xor [ρ ⟨1⟩, ρ ⟨2⟩], ρ ⟨0⟩]]])) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp [hth, hρ]⟩
    obtain ⟨j, hj, hKU⟩ := in_ku registry_split htr hpre hIn
    have hHash : (Hc kn rn r0).IsSubterm (nrm (.func Fun.h [.func Fun.xor
        [.func Fun.xor [ρ ⟨1⟩, ρ ⟨2⟩], ρ ⟨0⟩]])) → RunGoal dt kn rn r0 := by
      intro hs
      refine below j (Nat.lt_trans hj hrp) _ (hs.trans ?_) (.inl hKU)
      rw [nrm_pair]
      exact .func (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (.refl _)
    rw [hOut] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · -- the output itself: case B
      simp only [Hc, GTerm.func.injEq, List.cons.injEq, and_true, true_and] at heq
      have hRS : GFact.ProtoFact Fact.ReaderState1 [nrm (ρ ⟨0⟩), nrm (ρ ⟨1⟩)] ∈ s := by
        apply hprem
        rw [GStep.mem_premise, h]
        exact ⟨.ProtoFact Fact.ReaderState1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
          by simp [acceptreader, acceptreaderRule], by simp [hth, hρ]⟩
      obtain ⟨ti, _, hRI⟩ := readerState1_origin htr hpre hRS
      rw [hk'', hr0''] at hRI
      have hY'' : nrm (.func Fun.xor [.func Fun.xor [ρ ⟨1⟩, ρ ⟨2⟩], ρ ⟨0⟩]) =
          Yr k'' r0'' (nrm (ρ ⟨2⟩)) := by
        rw [nrm_xor3, hk'', hr0'', Yr]
      have hXr : Xc kn rn r0 = Xr k'' r0'' (nrm (ρ ⟨2⟩)) := by
        rw [heq, nrm_xor3 (.func Fun.h [_]) (ρ ⟨0⟩) (ρ ⟨1⟩), nrm_h, hY'', hk'', hr0'', Xr]
      obtain ⟨hk, hr0, hr1⟩ := S.caseB htr hfu (nrm_nrm (ρ ⟨2⟩)) hRI hXr
      refine ⟨r, hr, ?_⟩
      rw [GStep.label, h]
      simp [acceptreader, acceptreaderRule, hth, nrm_pair, target, hr0]
      refine ⟨?_, hr0''.symm, hr1.symm⟩
      rw [← hk]
      exact hk''.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      rcases subterm_xor hoff _ _ hsub1 with hs | hs
      · rcases subterm_xor hoff _ _ hs with hs' | hs'
        · exact hHash hs'
        · exact absurd hs' (Hc_not_sub_atom (.inr hfr0))
      · exact absurd hs (Hc_not_sub_atom (.inr hfr1))
  · -- accepttag: no output
    rw [GStep.conclusion, h] at hOut
    simp [accepttag, accepttagRule] at hOut

include htr hfu S in
/-- **The agreement invariant.**  Whatever the attacker knows that contains the session's
`H = h(X)` forces the matching `Running`. -/
theorem tag_invariant : ∀ p T, (Hc kn rn r0).IsSubterm T → KnownAt registry dt p T →
    RunGoal dt kn rn r0 := by
  refine knowledge_induction registry_freshPayload registry_split htr _ (fun _ => RunGoal dt kn rn r0)
    (fun _ _ _ h => h) ?_ ?_ (tag_case_out htr hfu S) ?_ ?_ (kdPath_vacuous (by decide))
    (by simp [show SplitAttacker.unionSymbols (.embed theories FA) = [] from rfl])
  · -- atoms
    intro p q hq hqp T hsub hT _
    exact absurd hsub (Hc_not_sub_atom hT)
  · -- construction: of `H` itself (the attacker would know `X`), or `H` sits in an argument;
    -- at `xor`/`zero` the collapse case
    intro p below q hq hqp f as hnd hargs _ hsub
    change (Hc kn rn r0).IsSubterm (nrm (.func f as)) at hsub
    rcases fun_cases f hnd with hop | hop
    swap
    · exact tag_case_theory below hqp hop as (fun a ha => .inl (hargs a ha)) hsub
    rw [nrm_argwise hop] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsc⟩
    swap
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact below q hqp _ hsc (.inl (hargs a ha))
    · exfalso
      simp only [Hc, GTerm.func.injEq] at heq
      obtain ⟨rfl, hl⟩ := heq
      obtain ⟨a, rfl, ha⟩ := List.map_eq_singleton_iff.mp hl.symm
      have hK := hargs a (List.mem_singleton_self _)
      rw [show registry.theory.normTerm a = Xc kn rn r0 from ha] at hK
      exact secrecy_invariant htr hfu S.setupAt q _ (S.X_exposes htr hfu) (.inl hK)
  · -- deconstruction
    intro p below q hq hqp ax hax _ hcar _ hsub
    obtain ⟨c, hc, hocc, hsc⟩ := subterm_kd hax _ hsub
    exact below q hqp _ hsc (.inr (hcar c hc hocc))
  · -- theory deconstruction (Tamarin's `d_xor`): the collapse case
    intro p below q _ hqp f hf _ as _ _ _ _ hknown hsub
    exact tag_case_theory below hqp (builtin_theory hf) as hknown hsub

end Invariant

/-! ## `noninjectiveagreementTAG` -/

/-- **`noninjectiveagreementTAG`, in the checker's (normalized) reading**, on the upstream
lemma's formula (`Properties.noninjectiveagreementTAGFormula`). -/
theorem noninjectiveagreementTAG_checker :
    Properties.noninjectiveagreementTAGFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT]
  intro t _ i hCommit
  simp [TermValuation.set, TimeValuation.set] at hCommit ⊢
  obtain ⟨hi, hmem, hrule, hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hCommit
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  have hps := protoAction_emitter registry_split hrule hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hps
  rcases hps with hr | hr | hr | hr | hr
  · rw [GStep.label, hr] at hmem; simp [setup, setupRule] at hmem
  · rw [GStep.label, hr] at hmem; simp [initiatereader, initiatereaderRule] at hmem
  · rw [GStep.label, hr] at hmem; simp [tag1, tag1Rule] at hmem
  · rw [GStep.label, hr] at hmem; simp [acceptreader, acceptreaderRule, hth, nrm_pair] at hmem
  -- `accepttag`: read the session off the step
  rw [GStep.label, hr] at hmem
  simp [accepttag, accepttagRule, hth, nrm_pair] at hmem
  set ρ := (dt[i]'hi).valuation with hρ
  have hsc : ∀ c ∈ (dt[i]'hi).lawfulRule.rule.sideConditions,
      c.evalT registry.theory ρ := by
    intro c hc; have := hside c hc; rwa [hth] at this
  have hfr0 := hsc (.isFresh (.metaVar ⟨0⟩)) (by rw [hr]; simp [accepttag, accepttagRule])
  simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr0
  have hfr1 := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [hr]; simp [accepttag, accepttagRule])
  simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr1
  obtain ⟨kn, hkn⟩ := fresh_of_side hfr0
  obtain ⟨rn, hrn⟩ := fresh_of_side hfr1
  replace hkn : nrm (ρ ⟨0⟩) = .fresh kn := hkn
  replace hrn : nrm (ρ ⟨1⟩) = .fresh rn := hrn
  -- the tag's state: a `tag1` step of a `setup` key
  have hTS : GFact.ProtoFact Fact.TagState1 [nrm (ρ ⟨0⟩), nrm (ρ ⟨1⟩), nrm (ρ ⟨2⟩)] ∈ s₁ := by
    apply hprem
    rw [GStep.mem_premise, hr]
    exact ⟨.ProtoFact Fact.TagState1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩],
      by simp [accepttag, accepttagRule], by simp [hth, hρ]⟩
  obtain ⟨t1, _, ht1, hrule1, hfr1', ⟨ts, _, hS⟩, j1, hj1, hK1⟩ :=
    tagState1_origin htr hpre hTS
  rw [hkn] at hS
  rw [hrn] at hfr1'
  let S : TagSession dt kn rn (nrm (ρ ⟨2⟩)) :=
    { r0_norm := nrm_nrm _, ts := ts, setupAt := hS, t1 := t1, t1_lt := ht1,
      t1_rule := hrule1, t1_fr := hfr1', j1 := j1, j1_lt := hj1, r0_known := hK1 }
  -- the tag's input `H`, known before the commit
  have hIn : GFact.In (nrm (.func Fun.h [.func Fun.xor [.func Fun.xor [.func Fun.h
      [.func Fun.xor [.func Fun.xor [ρ ⟨2⟩, ρ ⟨1⟩], ρ ⟨0⟩]], ρ ⟨0⟩], ρ ⟨2⟩]])) ∈ s₁ := by
    apply hprem
    rw [GStep.mem_premise, hr]
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp [hth, hρ]⟩
  obtain ⟨j0, _, hKU⟩ := in_ku registry_split htr hpre hIn
  have hH : nrm (.func Fun.h [.func Fun.xor [.func Fun.xor [.func Fun.h
      [.func Fun.xor [.func Fun.xor [ρ ⟨2⟩, ρ ⟨1⟩], ρ ⟨0⟩]], ρ ⟨0⟩], ρ ⟨2⟩]]) =
      Hc kn rn (nrm (ρ ⟨2⟩)) := by
    have hYc : nrm (.func Fun.xor [.func Fun.xor [ρ ⟨2⟩, ρ ⟨1⟩], ρ ⟨0⟩]) =
        Yc kn rn (nrm (ρ ⟨2⟩)) := by
      rw [nrm_xor3, hkn, hrn, Yc]
    rw [nrm_h, nrm_xor3 (.func Fun.h [_]) (ρ ⟨0⟩) (ρ ⟨2⟩), nrm_h, hYc, hkn, Hc, Xc]
  rw [hH] at hKU
  obtain ⟨j, hj⟩ := tag_invariant htr hfu S j0 _ (.refl _) (.inl hKU)
  have e : registry.theory.normTerm (.func Fun.pair [.const "T", .func Fun.pair [.const "R",
      registry.theory.normTerm t]]) = target kn rn (nrm (ρ ⟨2⟩)) := by
    show nrm (.func Fun.pair [.const "T", .func Fun.pair [.const "R", nrm t]]) = _
    simp only [nrm_pair, nrm_const, nrm_nrm, hmem, hkn, hrn, nrm_fresh, target]
  exact ⟨j, by rw [e]; exact hj⟩

/-- **`lemma noninjectiveagreementTAG[use_induction]` of `LAK06.spthy`, against the textbook
attacker and modulo xor and the pair projections.**  The invariant above is over the traces of the
registry's attacker; the bridge from the textbook attacker, which also applies the pair
projections, carries the lemma over, with the model's requirements (`registryTextbook`, which the
frontend declared) and the formula's side condition, by `decide`; the model's bridge takes it to
the model's statement, for a closed formula. -/
theorem noninjectiveagreementTAG_proved : Properties.noninjectiveagreementTAG :=
  (model_holds_iff (by decide +kernel)).mpr <| (TextbookAttacker.holds_iff (by decide)).mpr
    ((ModuloTheory.holds_iff registry _).mp
      (ModuloTheory.holds_of_checker registry noninjectiveagreementTAG_checker))

end Tamalean.Examples.Xor.LAK06
