module

public import Tamalean.Theories.DHGroup.Factors
public import Tamalean.Theories.DHGroup.Theory
public import Tamalean.Core.Proof.Constraints.HeadsSound
import Tamalean.Theories.DHMonoid.NormalizeSpec

/-!
# The heads of Diffie–Hellman normal forms

The table of heads of the DH group (`heads`, for `HeadTable`, `Engine/Proof/Constraints/Heads.lean`)
and its law, for every carrier the frontend builds over `diffie-hellman`.

* **Open positions** are the accessible ones (`Accessible`, the paper's Definition 2): every
  argument but the exponent of a binary `exp` (`open_of_accessible`).
* **What normalizing makes**: at `exp`, an exponentiation; at `mult` and `inv`, a product, an
  inverse or `one`, the nodes of a Lankford normal form; at `one` and `DH-neutral`, themselves.
  At every other symbol the table allows every head; the carrier is argument-wise there, or a
  destructor or ground equation decides.
* **The law** (`top_headsClosed`): everything else at an open position of a normal form comes
  from an open position of an argument.  A product or an inverse is a Lankford normal form over
  the atoms of its arguments' signed bags (`open_gNF`), and an atom of a bag sits at an open
  position of its term (`open_gflat`).  An exponentiation is its base, `DH-neutral` (which is
  then its base), the base of its base, or an `exp` node over its base or its base's base: the
  exponent of the result is never open (`DHMonoid.expTop`'s cases).
* **The carriers** (`theory_headsLaw`, `headsLaw_withDestructors`, `headsLaw_withGround`): the
  layers of destructor and ground equations keep the law (`HeadTable.Closed.withDestructors`,
  `HeadTable.Closed.withGround`), since every argument of a symbol foreign to the group is open
  and such a symbol makes every head.
-/

@[expose] public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Sorted
open Tamalean.Theories.Xor (encode)

variable {TSig : GTermSignature}

/-- **The table of heads of the DH group**: every argument is open but the exponent of a binary
`exp`; `exp` makes `exp`, `mult` and `inv` make `mult`, `inv` and `one`, `one` and `DH-neutral`
make themselves, and any other symbol any head. -/
def heads (S : Symbols TSig) : HeadTable TSig where
  opn f i n := !(decide (f = S.exp) && i == 1 && n == 2)
  made f g :=
    if f = S.exp then decide (g = S.exp)
    else if f = S.mult ∨ f = S.inv then decide (g = S.mult ∨ g = S.inv ∨ g = S.one)
    else if f = S.one then decide (g = S.one)
    else if f = S.neutral then decide (g = S.neutral)
    else true

section Table

variable {S : Symbols TSig}

theorem heads_opn_of_ne {f : TSig.FunSym} (hf : f ≠ S.exp) (i n : Nat) :
    (heads S).opn f i n = true := by
  simp [heads, hf]

theorem heads_opn_zero (f : TSig.FunSym) (n : Nat) : (heads S).opn f 0 n = true := by
  simp [heads]

theorem heads_opn_exp_one : (heads S).opn S.exp 1 2 = false := by
  simp [heads]

/-- Every symbol may make itself. -/
theorem heads_made_self (f : TSig.FunSym) : (heads S).made f f = true := by
  unfold heads
  dsimp only
  split_ifs <;> simp_all
  tauto

/-- `mult` and `inv` make the nodes of a Lankford normal form. -/
theorem heads_made_group {f g : TSig.FunSym} (hf : f = S.mult ∨ f = S.inv)
    (hg : g = S.mult ∨ g = S.inv ∨ g = S.one) : (heads S).made f g = true := by
  have hfe : f ≠ S.exp := by
    rcases hf with rfl | rfl
    · exact S.exp_ne_mult.symm
    · exact S.exp_ne_inv.symm
  simp [heads, hfe, hf, hg]

/-- A symbol outside the group makes every head. -/
theorem heads_made_other {f : TSig.FunSym} (he : f ≠ S.exp) (hm : f ≠ S.mult) (hi : f ≠ S.inv)
    (ho : f ≠ S.one) (hn : f ≠ S.neutral) (g : TSig.FunSym) : (heads S).made f g = true := by
  simp [heads, he, hm, hi, ho, hn]

/-- **An accessible position is open.** -/
theorem open_of_accessible {u t : GTerm TSig} (h : Accessible S.exp u t) : (heads S).Open u t := by
  induction h with
  | refl => exact .refl _
  | @arg a f args ha _ ih =>
      match args, ha with
      | [b, e], ha =>
          by_cases hf : f = S.exp
          · subst hf
            rw [accArgs_exp, List.mem_singleton] at ha
            subst ha
            exact .arg (i := 0) rfl (heads_opn_zero _ _) ih
          · rw [accArgs_of_ne hf] at ha
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
            exact .arg hi (heads_opn_of_ne hf _ _) ih
      | [], ha => exact absurd (accArgs_subset ha) (List.not_mem_nil)
      | [b], ha =>
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (accArgs_subset ha)
          exact .arg hi (by simp [heads]) ih
      | b₁ :: b₂ :: b₃ :: bs, ha =>
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (accArgs_subset ha)
          exact .arg hi (by simp [heads]) ih

end Table

/-! ## Lankford normal forms -/

section Group

variable {S : Symbols TSig}

/-- An application at an open position of a `mult`-comb is a `mult` node, or at an open
position of the base or of an element. -/
theorem open_rebuild {g : TSig.FunSym} {bs : List (GTerm TSig)} :
    ∀ (es : List (GTerm TSig)) (base : GTerm TSig),
      (heads S).Open (.func g bs) (Spine.rebuild S.mult base es) →
        g = S.mult ∨ (heads S).Open (.func g bs) base ∨ ∃ e ∈ es, (heads S).Open (.func g bs) e
  | [], base, h => .inr (.inl h)
  | e :: es, base, h => by
      rw [Spine.rebuild_cons] at h
      rcases open_rebuild es _ h with h' | h' | ⟨e', he', h'⟩
      · exact .inl h'
      · rcases HeadTable.open_func h' with heq | ⟨i, a, hi, -, ha⟩
        · injection heq with hg
          exact .inl hg
        · match i, hi with
          | 0, hi =>
              injection hi with hi
              subst hi
              exact .inr (.inl ha)
          | 1, hi =>
              injection hi with hi
              subst hi
              exact .inr (.inr ⟨_, List.mem_cons_self .., ha⟩)
          | _ + 2, hi => simp at hi
      · exact .inr (.inr ⟨e', List.mem_cons_of_mem _ he', h'⟩)

/-- An application at an open position of an encoding is a `mult` node, `one`, or at an open
position of an element. -/
theorem open_encode {g : TSig.FunSym} {bs : List (GTerm TSig)} (l : List (GTerm TSig))
    (h : (heads S).Open (.func g bs) (encode S.mult S.one l)) :
    g = S.mult ∨ g = S.one ∨ ∃ e ∈ l, (heads S).Open (.func g bs) e := by
  match l with
  | [] =>
      simp only [encode, Xor.zeroT] at h
      rcases HeadTable.open_func h with heq | ⟨i, a, hi, -, -⟩
      · injection heq with hg
        exact .inr (.inl hg)
      · simp at hi
  | c :: cs =>
      rcases open_rebuild cs c h with h' | h' | ⟨e, he, h'⟩
      · exact .inl h'
      · exact .inr (.inr ⟨c, List.mem_cons_self .., h'⟩)
      · exact .inr (.inr ⟨e, List.mem_cons_of_mem _ he, h'⟩)

/-- **An application at an open position of a Lankford normal form** is a `mult` or `inv` node,
`one`, or at an open position of an atom of the bag. -/
theorem open_gNF {g : TSig.FunSym} {bs : List (GTerm TSig)} (X : SBag TSig)
    (h : (heads S).Open (.func g bs) (gNF S.mult S.inv S.one X)) :
    (g = S.mult ∨ g = S.inv ∨ g = S.one) ∨ ∃ v, InBag v X ∧ (heads S).Open (.func g bs) v := by
  rw [gNF_def, genc_def] at h
  rcases open_encode _ h with h' | h' | ⟨e, he, h'⟩
  · exact .inl (.inl h')
  · exact .inl (.inr (.inr h'))
  · generalize hP : (nfPair X).1 = P at he
    generalize hQ : (nfPair X).2 = Q at he
    have hmem : ∀ v, v ∈ P ∨ v ∈ Q → InBag v X := fun v hv =>
      mem_nfPair (by rw [InBag, hP, hQ]; exact hv)
    cases Q with
    | nil => exact .inr ⟨e, hmem e (.inl he), h'⟩
    | cons q qs =>
        rw [gList_cons] at he
        rcases sortedInsert_mem he with rfl | he'
        · rcases HeadTable.open_func h' with heq | ⟨i, a, hi, -, ha⟩
          · injection heq with hg
            exact .inl (.inr (.inl hg))
          · match i, hi with
            | 0, hi =>
                injection hi with hi
                subst hi
                rcases open_encode _ ha with h'' | h'' | ⟨e', he'', h''⟩
                · exact .inl (.inl h'')
                · exact .inl (.inr (.inr h''))
                · exact .inr ⟨e', hmem e' (.inr he''), h''⟩
            | _ + 1, hi => simp at hi
        · exact .inr ⟨e, hmem e (.inl he'), h'⟩

/-- **An atom of a term's signed bag sits at an open position of the term**: the bag is read
through `mult` and `inv`, whose arguments are open. -/
theorem open_gflat : ∀ (t v : GTerm TSig), InBag v (gflat S.mult S.inv S.one t) →
    (heads S).Open v t := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      intro v hv
      rw [gflat_mult] at hv
      have hm : S.mult ≠ S.exp := S.exp_ne_mult.symm
      rcases inBag_gadd hv with hv | hv
      · exact .arg (i := 0) rfl (heads_opn_zero _ _) (iha v hv)
      · exact .arg (i := 1) rfl (heads_opn_of_ne hm _ _) (ihb v hv)
  | neg a iha =>
      intro v hv
      rw [gflat_inv] at hv
      exact .arg (i := 0) rfl (heads_opn_zero _ _) (iha v hv.symm)
  | unit => intro v hv; rw [gflat_one] at hv; simp [InBag] at hv
  | atom t ht =>
      intro v hv
      rw [gflat_atom ht] at hv
      rcases hv with hv | hv
      · rw [List.mem_singleton.mp hv]; exact .refl _
      · simp at hv

end Group

/-! ## The law -/

variable (S : Symbols TSig)

/-- **The DH normalizer has the law of its table of heads.** -/
theorem top_headsClosed : (heads S).Closed (top S) := by
  intro f args g bs hu
  have hme : S.mult ≠ S.exp := S.exp_ne_mult.symm
  by_cases hm : f = S.mult ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hm
    match args, hl with
    | [a, b], _ =>
        rw [top_mult] at hu
        rcases open_gNF _ hu with hg | ⟨v, hv, h⟩
        · exact .inl (heads_made_group (.inl rfl) hg)
        · rcases inBag_gadd hv with hv | hv
          · exact .inr ⟨0, a, rfl, heads_opn_zero _ _, h.trans (open_gflat a v hv)⟩
          · exact .inr ⟨1, b, rfl, heads_opn_of_ne hme _ _, h.trans (open_gflat b v hv)⟩
  · by_cases hi : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := hi
      match args, hl with
      | [a], _ =>
          rw [top_inv] at hu
          rcases open_gNF _ hu with hg | ⟨v, hv, h⟩
          · exact .inl (heads_made_group (.inr rfl) hg)
          · exact .inr ⟨0, a, rfl, heads_opn_zero _ _, h.trans (open_gflat a v hv.symm)⟩
    · by_cases he : f = S.exp ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := he
        match args, hl with
        | [a, b], _ =>
            rw [top_exp] at hu
            -- the base, read at argument 0
            have base : ∀ {u : GTerm TSig}, (heads S).Open u a → (heads S).made S.exp g = true ∨
                ∃ i c, [a, b][i]? = some c ∧ (heads S).opn S.exp i [a, b].length = true ∧
                  (heads S).Open u c :=
              fun h => .inr ⟨0, a, rfl, heads_opn_zero _ _, h⟩
            by_cases hb : b = .func S.one []
            · rw [hb, DHMonoid.expTop_one] at hu
              exact base hu
            · by_cases ha : a = .func S.neutral []
              · rw [ha, DHMonoid.expTop_neutral hb] at hu
                exact base (by rw [ha]; exact hu)
              · by_cases hx : Spine.IsApp S.exp a
                · obtain ⟨b', e', rfl⟩ := hx
                  have hb' : (heads S).Open (.func g bs) b' → (heads S).Open (.func g bs)
                      (.func S.exp [b', e']) :=
                    fun h => .arg (i := 0) rfl (heads_opn_zero _ _) h
                  rw [DHMonoid.expTop_exp hb] at hu
                  split at hu
                  · exact base (hb' hu)
                  · rcases HeadTable.open_func hu with heq | ⟨i, c, hci, ho, h⟩
                    · injection heq with hg
                      subst hg
                      exact .inl (heads_made_self _)
                    · match i, hci with
                      | 0, hci =>
                          injection hci with hci
                          subst hci
                          exact base (hb' h)
                      | 1, _ => simp [heads] at ho
                      | _ + 2, hci => simp at hci
                · rw [DHMonoid.expTop_other hb ha hx] at hu
                  rcases HeadTable.open_func hu with heq | ⟨i, c, hci, ho, h⟩
                  · injection heq with hg
                    subst hg
                    exact .inl (heads_made_self _)
                  · match i, hci with
                    | 0, hci =>
                        injection hci with hci
                        subst hci
                        exact base h
                    | 1, _ => simp [heads] at ho
                    | _ + 2, hci => simp at hci
      · rw [top_id S f args (fun h => h.1.elim (fun h' => hm ⟨h', h.2⟩) (fun h' => he ⟨h', h.2⟩))
          hi] at hu
        refine HeadTable.closed_func (fun g' => ?_) hu
        by_cases hg : g' = f
        · subst hg
          exact .inl (heads_made_self _)
        · exact .inr hg

/-! ## The carriers -/

section Carriers

variable {S}

/-- A symbol foreign to a rewrite theory over the DH group is none of the five. -/
theorem OverDH.ne_of_opaque {R : RTheory TSig} (h : OverDH R S) {f : TSig.FunSym}
    (hf : R.isOpaque f = true) :
    f ≠ S.exp ∧ f ≠ S.mult ∧ f ≠ S.inv ∧ f ≠ S.one ∧ f ≠ S.neutral := by
  have h3 : ∀ g, (g = S.exp ∨ g = S.mult ∨ g = S.inv) → f ≠ g := fun g hg hfg => by
    rw [hfg, h.inTheory g hg] at hf
    cases hf
  have h2 : ∀ g, (g = S.one ∨ g = S.neutral) → f ≠ g := fun g hg hfg => by
    rw [hfg, (h.consts g hg).2] at hf
    cases hf
  exact ⟨h3 _ (.inl rfl), h3 _ (.inr (.inl rfl)), h3 _ (.inr (.inr rfl)), h2 _ (.inl rfl),
    h2 _ (.inr rfl)⟩

/-- The table opens every argument of a symbol foreign to the theory. -/
theorem OverDH.heads_opn {R : RTheory TSig} (h : OverDH R S) {f : TSig.FunSym}
    (hf : R.isOpaque f = true) (i n : Nat) : (heads S).opn f i n = true :=
  heads_opn_of_ne (h.ne_of_opaque hf).1 i n

/-- By the table, a symbol foreign to the theory makes every head. -/
theorem OverDH.heads_made {R : RTheory TSig} (h : OverDH R S) {f : TSig.FunSym}
    (hf : R.isOpaque f = true) (g : TSig.FunSym) : (heads S).made f g = true :=
  let ⟨he, hm, hi, ho, hn⟩ := h.ne_of_opaque hf
  heads_made_other he hm hi ho hn g

end Carriers

variable {Sig : GProtocolSignature}

/-- **The DH group's own carrier has the law of its table of heads.** -/
theorem theory_headsLaw (S : Symbols Sig.toGTermSignature) : (heads S).Law (theory Sig S) :=
  HeadTable.Closed.law (R := rtheory S) (top_headsClosed S)

/-- **Tamarin's full DH theory with a model's destructor equations** has the law: the carrier of
a model over `diffie-hellman`. -/
theorem headsLaw_withDestructors (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (rtheory S).Composable)
    (hd : D.DisjointFrom (rtheory S)) :
    (heads S).Law
      (GTheory.ofRTheory (Sig := Sig) (RTheory.withDestructors (rtheory S) D hc hd)) :=
  HeadTable.Closed.law ((top_headsClosed S).withDestructors (R := rtheory S) hd
    fun _ hf => (rtheory_overDH S).heads_opn hf)

/-- …and with the model's ground equations on top: the carrier of a model over `diffie-hellman`
that has ground equations. -/
theorem headsLaw_withGround (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (rtheory S).Composable)
    (hd : D.DisjointFrom (rtheory S)) (G : GroundRules Sig.toGTermSignature)
    (hB : (RTheory.withDestructors (rtheory S) D hc hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors (rtheory S) D hc hd)) :
    (heads S).Law (GTheory.ofRTheory (Sig := Sig)
      (RTheory.withGround (RTheory.withDestructors (rtheory S) D hc hd) G hB hG)) :=
  HeadTable.Closed.law (((top_headsClosed S).withDestructors (R := rtheory S) hd
    fun _ hf => (rtheory_overDH S).heads_opn hf).withGround hG
      fun _ hf => ((rtheory_overDH S).withDestructors D hc hd).heads_made hf)

end Tamalean.Theories.DHGroup
