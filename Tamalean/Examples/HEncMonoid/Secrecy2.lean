module

public import Tamalean.Examples.HEncMonoid.Model2
meta import Tamalean.Examples.HEncMonoid.Model2
public import Tamalean.Metatheory.Proof.Invariants.InvariantCoverSound

/-! # `vote_secrecy` of `HEncMonoid/henc_tally2.spthy`, by a forward invariant

    All pkT v c #i. Cast(pkT, v, c) @ #i
      & (All pk c1 c2 t #k. Tally(pk, c1, c2, t) @ #k ==>
           (Ex v1 #j1. Cast(pk, v1, c1) @ #j1) & (Ex v2 #j2. Cast(pk, v2, c2) @ #j2))
      & not (Ex pk #r. Corrupt(pk) @ #r)
      ==> not (Ex #j. K(v) @ #j)

The tallier publishes the sum it decrypts.  When talliers sum only ballots cast under their key
and none is corrupted, no vote is known.  Every term the attacker knows is **good**: an honest
name (a vote or a tallier's key) occurs in it only under `pk`, under `padd`, or as the plaintext of
a ciphertext under `pk` of an honest key.  The cover check covers every rule but `Corrupt`, which
the premise excludes, and `Tally`, whose two ballots the premise makes cast under the tallier's
key, so that it publishes the sum of two votes (`tally_good`). -/

@[expose] public section
open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory
open Tamalean.Engine.InvariantCover Tamalean.Metatheory.InvariantCover
open Tamalean.Examples.HEncMonoid

namespace Tamalean.Examples.HEncMonoid.HEncTally2.Secrecy

abbrev Term := protocolSig.GTerm

/-! ## Good terms -/

/-- **A good term** for the honest names `hon`. -/
inductive Good (hon : ℕ → Prop) : Term → Prop
  | fresh {n : ℕ} : ¬ hon n → Good hon (.fresh n)
  | const {c : String} : Good hon (.const c)
  | pk {t : Term} : Good hon (.func .pk [t])
  | padd {a b : Term} : Good hon (.func .padd [a, b])
  | pzero : Good hon (.func .pzero [])
  | hunit : Good hon (.func .hunit [])
  | henc {m k : Term} : Good hon m → Good hon k → Good hon (.func .henc [m, k])
  | hencH {m : Term} {n : ℕ} : hon n → Good hon (.func .henc [m, .func .pk [.fresh n]])
  | hdec {c s : Term} : Good hon c → Good hon s → Good hon (.func .hdec [c, s])
  | hadd {a b : Term} : Good hon a → Good hon b → Good hon (.func .hadd [a, b])
  | pair {a b : Term} : Good hon a → Good hon b → Good hon (.func .pair [a, b])
  | fst {a : Term} : Good hon a → Good hon (.func .fst [a])
  | snd {a : Term} : Good hon a → Good hon (.func .snd [a])

/-! ## The domain -/

/-- The classes: an honest name, `pk` of one, a ballot, a good term. -/
inductive Cls | bot | hon | pkH | ballot | good | top
  deriving DecidableEq, Repr

def Cls.le : Cls → Cls → Bool
  | .bot, _ | _, .top | .pkH, .good | .ballot, .good => true
  | a, b => decide (a = b)

/-- Sound for any two classes: the result is one of them. -/
def Cls.meet (a b : Cls) : Cls := if b.le a then b else a

def Cls.join (a b : Cls) : Cls :=
  if a.le b then b else if b.le a then a else if a.le .good && b.le .good then .good else .top

def arity : Fun → ℕ
  | .henc | .hdec | .hadd | .padd | .pair => 2
  | .pk | .fst | .snd => 1
  | .hunit | .pzero => 0

def evF (f : Fun) (cs : List Cls) : Cls :=
  if cs.contains .bot then .bot
  else if f = .pk ∧ cs = [.hon] then .pkH
  else if f = .henc ∧ cs = [.hon, .pkH] then .ballot
  else if cs.all (·.le .good) ∧ cs.length = arity f then .good
  else .top

mutual
def ev (env : TermMetaId → Cls) : protocolSig.GTermPattern → Cls
  | .metaVar m => env m
  | .const _ => .good
  | .fresh _ => .top
  | .func f ps => evF f (evL env ps)
def evL (env : TermMetaId → Cls) : List protocolSig.GTermPattern → List Cls
  | [] => []
  | p :: ps => ev env p :: evL env ps
end

/-- A premise's pattern: a pair gives its two components, `pk` of an honest key its key. -/
def decF (a : Cls) (f : Fun) (ps : List protocolSig.GTermPattern) : List (TermMetaId × Cls) :=
  match f, ps with
  | .pair, [.metaVar x, .metaVar y] => if a.le .good then [(x, .good), (y, .good)] else []
  | .pk, [.metaVar x] => if a = .pkH then [(x, .hon)] else []
  | _, _ => []

def dec (a : Cls) : protocolSig.GTermPattern → List (TermMetaId × Cls)
  | .metaVar m => [(m, a)]
  | .func f ps => decF a f ps
  | _ => []

def domain : CoverDomain protocolSig Cls where
  top := .top
  bot := .bot
  le := Cls.le
  meet := Cls.meet
  join := Cls.join
  know := .good
  pubC := .good
  frIn := .hon
  frOut := .good
  eval := ev
  dec := fun p a => dec a p

/-- The rules whose fresh names are honest. -/
def names : List String := ["Setup_Tallier", "Cast_Vote"]

/-- Every rule but `Corrupt`, which leaks a tallier's key, and `Tally`, whose output is good only
because the ballots it sums were cast (`tally_good`). -/
def honestRules : List (GLawfulProtocolRule protocolSig) :=
  registry.rules.filter fun R => R.rule.name != "Corrupt" && R.rule.name != "Tally"

def table : PosTable protocolSig Cls := leastTable domain names honestRules

theorem table_valid : coverCheck domain names table honestRules = true := by decide +kernel

/-! ## The registry's normalizer -/

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

abbrev S : HEnc.Symbols protocolSig.toGTermSignature := theorySymbols
abbrev R : RTheory protocolSig.toGTermSignature := HEnc.rtheory S
abbrev nmT : NormConstructor protocolSig.toGTermSignature := destrTop R destructors
abbrev N : Term → Term := registry.theory.normTerm

theorem hd : destructors.DisjointFrom R := ⟨by decide, by decide, by decide⟩

theorem N_eq (t : Term) : N t = norm nmT t := rfl

theorem N_func (f : Fun) (ts : List Term) : N (.func f ts) = nmT f (ts.map N) := by
  show norm nmT _ = nmT f (ts.map (norm nmT)); exact norm_func _ _ _

theorem N_fresh (n : ℕ) : N (.fresh n) = .fresh n := rfl

theorem normTerm_func (f : Fun) (ts : List Term) :
    registry.theory.normTerm (.func f ts) = nmT f (ts.map registry.theory.normTerm) := N_func f ts

theorem canonN (t : Term) : Canon (HEnc.top S) (N t) :=
  canon_c_to_r R destructors hd
    (canon_norm (destrTop_topCanon R destructors (HEnc.rtheory_composable S) hd) t)

theorem nmT_of_none {f : Fun} (h : destructors.ruleFor f = none) (args : List Term) :
    nmT f args = HEnc.top S f args := destrTop_of_none R destructors h args

theorem top_unary (f : Fun) (x : Term) : HEnc.top S f [x] = .func f [x] := rfl

theorem nmT_fst (x : Term) :
    (∃ a b, x = .func .pair [a, b] ∧ nmT .fst [x] = a) ∨ nmT .fst [x] = .func .fst [x] := by
  have hr : destructors.ruleFor .fst = some fstAxiom := rfl
  have nomatch_ : dmatchList fstAxiom.args [x] [] = none → nmT .fst [x] = .func .fst [x] :=
    fun hm => (destrTop_of_nomatch R destructors hr hm).trans (top_unary _ _)
  rcases x with e | n | c | ⟨g, bs⟩
  · exact e.elim
  · exact .inr (nomatch_ rfl)
  · exact .inr (nomatch_ rfl)
  · by_cases hg : g = .pair
    · subst hg
      match bs with
      | [a, b] =>
          exact .inl ⟨a, b, rfl, destrTop_of_match R destructors hr (σ := [(⟨1⟩, b), (⟨0⟩, a)]) rfl⟩
      | [] => exact .inr (nomatch_ rfl)
      | [_] => exact .inr (nomatch_ rfl)
      | _ :: _ :: _ :: _ => exact .inr (nomatch_ (by simp [fstAxiom, dmatchList, dmatch, DBind.lookup?]))
    · exact .inr (nomatch_ (by simp [fstAxiom, dmatchList, dmatch, Ne.symm hg]))

theorem nmT_snd (x : Term) :
    (∃ a b, x = .func .pair [a, b] ∧ nmT .snd [x] = b) ∨ nmT .snd [x] = .func .snd [x] := by
  have hr : destructors.ruleFor .snd = some sndAxiom := rfl
  have nomatch_ : dmatchList sndAxiom.args [x] [] = none → nmT .snd [x] = .func .snd [x] :=
    fun hm => (destrTop_of_nomatch R destructors hr hm).trans (top_unary _ _)
  rcases x with e | n | c | ⟨g, bs⟩
  · exact e.elim
  · exact .inr (nomatch_ rfl)
  · exact .inr (nomatch_ rfl)
  · by_cases hg : g = .pair
    · subst hg
      match bs with
      | [a, b] =>
          exact .inl ⟨a, b, rfl, destrTop_of_match R destructors hr (σ := [(⟨1⟩, b), (⟨0⟩, a)]) rfl⟩
      | [] => exact .inr (nomatch_ rfl)
      | [_] => exact .inr (nomatch_ rfl)
      | _ :: _ :: _ :: _ => exact .inr (nomatch_ (by simp [sndAxiom, dmatchList, dmatch, DBind.lookup?]))
    · exact .inr (nomatch_ (by simp [sndAxiom, dmatchList, dmatch, Ne.symm hg]))


/-! ## Good terms are closed under the attacker's constructions -/

open Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open Tamalean.Metatheory.Theories

variable {hon : ℕ → Prop}

theorem rebuild_cons (op : Fun) (c d : Term) (ds : List Term) :
    ∃ x y, Spine.rebuild op c (d :: ds) = .func op [x, y] := by
  induction ds generalizing c d with
  | nil => exact ⟨c, d, rfl⟩
  | cons e es ih =>
      obtain ⟨x, y, h⟩ := ih (.func op [c, d]) e
      exact ⟨x, y, h⟩

/-- A canonical term with one atom at `padd` is that atom. -/
theorem padd_single {a u : Term} (ha : Canon (HEnc.top S) a)
    (h : xflat S.padd S.pzero a = [u]) : u = a := by
  have := HEnc.encode_xflat_padd S a ha
  rw [h] at this
  exact this

/-- **A sum of good plaintexts is good**: it is `pzero`, a `padd` node, or the one atom of a
summand that is no sum. -/
theorem good_mulN {a b : Term} (ha : Canon (HEnc.top S) a) (hb : Canon (HEnc.top S) b)
    (ga : Good hon a) (gb : Good hon b) : Good hon (mulN S.padd S.pzero a b) := by
  have hp : (insertAll (xflat S.padd S.pzero a ++ xflat S.padd S.pzero b) []).Perm
      (xflat S.padd S.pzero a ++ xflat S.padd S.pzero b) := by
    simpa using insertAll_perm (xflat S.padd S.pzero a ++ xflat S.padd S.pzero b) []
  show Good hon (encode S.padd S.pzero (insertAll _ []))
  generalize hL : insertAll (xflat S.padd S.pzero a ++ xflat S.padd S.pzero b) [] = L at hp
  match L, hp with
  | [], _ => exact .pzero
  | c :: d :: ds, _ =>
      obtain ⟨x, y, h⟩ := rebuild_cons .padd c d ds
      show Good hon (Spine.rebuild _ c (d :: ds))
      rw [show (S.padd : Fun) = .padd from rfl, h]
      exact .padd
  | [u], hp =>
      show Good hon u
      have hlen := hp.length_eq
      simp only [List.length_singleton, List.length_append] at hlen
      have hu : u ∈ xflat S.padd S.pzero a ++ xflat S.padd S.pzero b := hp.mem_iff.mp (by simp)
      rcases List.mem_append.mp hu with hu | hu
      · have h1 : xflat S.padd S.pzero a = [u] := by
          have : (xflat S.padd S.pzero a).length = 1 := by
            have := List.length_pos_of_mem hu; omega
          obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp this
          rw [hv] at hu ⊢; simp at hu; rw [hu]
        rw [padd_single ha h1]; exact ga
      · have h1 : xflat S.padd S.pzero b = [u] := by
          have : (xflat S.padd S.pzero b).length = 1 := by
            have := List.length_pos_of_mem hu; omega
          obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp this
          rw [hv] at hu ⊢; simp at hu; rw [hu]
        rw [padd_single hb h1]; exact gb

/-- The factors of a good term at `hadd` are good. -/
theorem good_xflat_hadd : ∀ t : Term, Good hon t → ∀ u ∈ xflat S.hadd S.hunit t, Good hon u := by
  intro t
  induction t using ACU.atomInduction (op := S.hadd) (u := S.hunit) with
  | fresh n => intro h u hu; rw [ACU.xflat_atom (ACU.isAtom_fresh n)] at hu; simp at hu; rw [hu]; exact h
  | const c => intro h u hu; rw [ACU.xflat_atom (ACU.isAtom_const c)] at hu; simp at hu; rw [hu]; exact h
  | unit => intro _ u hu; rw [ACU.xflat_unit] at hu; simp at hu
  | other f args _ hat => intro h u hu; rw [ACU.xflat_atom hat] at hu; simp at hu; rw [hu]; exact h
  | app a b iha ihb =>
      intro h u hu
      rw [ACU.xflat_app] at hu
      cases h with
      | hadd ga gb =>
          rcases List.mem_append.mp hu with hu | hu
          · exact iha ga u hu
          · exact ihb gb u hu

theorem good_henc_inv {m k : Term} (h : Good hon (.func .henc [m, k])) :
    (Good hon m ∧ Good hon k) ∨ ∃ n, hon n ∧ k = .func .pk [.fresh n] := by
  cases h with
  | henc gm gk => exact .inl ⟨gm, gk⟩
  | hencH hn => exact .inr ⟨_, hn, rfl⟩

/-- **Merging two good ciphertexts gives a good one.** -/
theorem good_merge {g f h : Term} (cg : Canon (HEnc.top S) g) (cf : Canon (HEnc.top S) f)
    (gg : Good hon g) (gf : Good hon f) (hm : HEnc.merge S g f = some h) : Good hon h := by
  obtain ⟨m, m', k, rfl, rfl, rfl⟩ := (HEnc.merge_eq_some S).mp hm
  rcases good_henc_inv gg with ⟨gm, gk⟩ | ⟨n, hn, rfl⟩
  · rcases good_henc_inv gf with ⟨gm', -⟩ | ⟨n, hn, rfl⟩
    · exact .henc (good_mulN (canon_args cg m (by simp)) (canon_args cf m' (by simp)) gm gm') gk
    · exact .hencH hn
  · exact .hencH hn

theorem good_encode_hadd : ∀ {L : List Term}, (∀ u ∈ L, Good hon u) →
    Good hon (encode S.hadd S.hunit L)
  | [], _ => .hunit
  | c :: cs, h => by
      show Good hon (Spine.rebuild _ c cs)
      have key : ∀ (acc : Term) (es : List Term), Good hon acc → (∀ u ∈ es, Good hon u) →
          Good hon (Spine.rebuild (S.hadd : Fun) acc es) := by
        intro acc es
        induction es generalizing acc with
        | nil => intro ha _; exact ha
        | cons e es ih =>
            intro ha he
            exact ih (.func .hadd [acc, e]) (.hadd ha (he e (by simp))) fun u hu => he u (by simp [hu])
      exact key c cs (h c (by simp)) fun u hu => h u (by simp [hu])

/-- **A sum of good ciphertexts is good.** -/
theorem good_haddTop {a b : Term} (ca : Canon (HEnc.top S) a) (cb : Canon (HEnc.top S) b)
    (ga : Good hon a) (gb : Good hon b) : Good hon (HEnc.haddTop S a b) := by
  refine good_encode_hadd fun u hu => ?_
  rcases mem_insertAll.mp hu with hu | hu
  · exact (HEnc.forall_foldr_ins S (P := fun v => Good hon v ∧ Canon (HEnc.top S) v)
      (fun g f h pg pf hm => ⟨good_merge pg.2 pf.2 pg.1 pf.1 hm, HEnc.canon_merge S pg.2 pf.2 hm⟩)
      (fun v hv => ⟨good_xflat_hadd a ga v hv, (HEnc.canon_xflat_hadd S a ca).2.1 v hv⟩)
      (fun v hv => ⟨good_xflat_hadd b gb v hv, (HEnc.canon_xflat_hadd S b cb).2.1 v hv⟩) u hu).1
  · simp at hu

/-- **Decrypting with a good key gives a good term**: the key of a ciphertext under an honest
key is not good. -/
theorem good_hdecTop {c s : Term} (gc : Good hon c) (gs : Good hon s) :
    Good hon (HEnc.hdecTop S c s) := by
  rcases HEnc.hdecTop_cases S c s with ⟨m, rfl, he⟩ | ⟨-, he⟩
  · rw [he]
    rcases good_henc_inv gc with ⟨gm, -⟩ | ⟨n, hn, hk⟩
    · exact gm
    · simp only [GTerm.func.injEq, List.cons.injEq, and_true] at hk
      obtain ⟨-, rfl⟩ := hk
      cases gs with
      | fresh hn' => exact absurd hn hn'
  · rw [he]; exact .hdec gc gs


/-- **The closure law**: an application of a good term at its arity normalizes to a good one. -/
theorem good_nmT (f : Fun) (args : List Term) (hlen : args.length = arity f)
    (hg : ∀ a ∈ args, Good hon a) (hc : ∀ a ∈ args, Canon (HEnc.top S) a) :
    Good hon (nmT f args) := by
  cases f with
  | fst =>
      match args, hlen with
      | [x], _ =>
          rcases nmT_fst x with ⟨a, b, rfl, he⟩ | he
          · rw [he]
            have := hg (.func .pair [a, b]) (by simp)
            cases this with | pair ga _ => exact ga
          · rw [he]; exact .fst (hg x (by simp))
  | snd =>
      match args, hlen with
      | [x], _ =>
          rcases nmT_snd x with ⟨a, b, rfl, he⟩ | he
          · rw [he]
            have := hg (.func .pair [a, b]) (by simp)
            cases this with | pair _ gb => exact gb
          · rw [he]; exact .snd (hg x (by simp))
  | henc =>
      match args, hlen with
      | [a, b], _ =>
          rw [nmT_of_none rfl, show HEnc.top S .henc [a, b] = .func .henc [a, b] from HEnc.top_henc S _]
          exact .henc (hg a (by simp)) (hg b (by simp))
  | pk =>
      match args, hlen with
      | [a], _ => rw [nmT_of_none rfl, top_unary]; exact .pk
  | pair =>
      match args, hlen with
      | [a, b], _ =>
          rw [nmT_of_none rfl, HEnc.top_of_ne S (show Fun.pair ≠ Fun.padd by decide)
            (show Fun.pair ≠ Fun.hadd by decide) (show Fun.pair ≠ Fun.hdec by decide)]
          exact .pair (hg a (by simp)) (hg b (by simp))
  | hunit => match args, hlen with | [], _ => exact .hunit
  | pzero => match args, hlen with | [], _ => exact .pzero
  | padd =>
      match args, hlen with
      | [a, b], _ =>
          rw [nmT_of_none rfl, show HEnc.top S .padd [a, b] = mulN S.padd S.pzero a b from
            HEnc.top_padd S a b]
          exact good_mulN (hc a (by simp)) (hc b (by simp)) (hg a (by simp)) (hg b (by simp))
  | hadd =>
      match args, hlen with
      | [a, b], _ =>
          rw [nmT_of_none rfl, show HEnc.top S .hadd [a, b] = HEnc.haddTop S a b from
            HEnc.top_hadd S a b]
          exact good_haddTop (hc a (by simp)) (hc b (by simp)) (hg a (by simp)) (hg b (by simp))
  | hdec =>
      match args, hlen with
      | [a, b], _ =>
          rw [nmT_of_none rfl, show HEnc.top S .hdec [a, b] = HEnc.hdecTop S a b from
            HEnc.top_hdec S a b]
          exact good_hdecTop (hg a (by simp)) (hg b (by simp))

/-! ## The meaning of the classes -/

def γ (hon : ℕ → Prop) : Cls → Term → Prop
  | .bot, _ => False
  | .hon, t => ∃ n, t = .fresh n ∧ hon n
  | .pkH, t => ∃ n, t = .func .pk [.fresh n] ∧ hon n
  | .ballot, t => ∃ n k, t = .func .henc [.fresh n, .func .pk [.fresh k]] ∧ hon n ∧ hon k
  | .good, t => Good hon t
  | .top, _ => True

theorem good_of_le {a : Cls} {t : Term} (ha : a.le .good = true) (h : γ hon a t) : Good hon t := by
  cases a with
  | bot => exact h.elim
  | pkH => obtain ⟨n, rfl, -⟩ := h; exact .pk
  | ballot => obtain ⟨n, k, rfl, -, hk⟩ := h; exact .hencH hk
  | good => exact h
  | hon | top => simp [Cls.le] at ha

theorem γ_le (a b : Cls) (t : Term) (hab : a.le b = true) (h : γ hon a t) : γ hon b t := by
  cases a <;> cases b <;> simp [Cls.le] at hab
  all_goals first
    | exact h
    | trivial
    | exact good_of_le (by rfl) h

theorem γ_meet (a b : Cls) (t : Term) (ha : γ hon a t) (hb : γ hon b t) :
    γ hon (Cls.meet a b) t := by
  unfold Cls.meet; split <;> assumption


/-! ## Soundness of the domain -/

theorem forall₂_no_bot {cs : List Cls} {ts : List Term}
    (h : List.Forall₂ (fun c t => γ hon c t ∧ Canon (HEnc.top S) t) cs ts) : cs.contains .bot = false := by
  induction h with
  | nil => rfl
  | @cons c t cs ts hct _ ih =>
      simp only [List.contains_cons, ih, Bool.or_false]
      cases c <;> first | rfl | exact (hct.1 : False).elim

theorem forall₂_mem_right {cs : List Cls} {ts : List Term}
    (h : List.Forall₂ (fun c t => γ hon c t ∧ Canon (HEnc.top S) t) cs ts) :
    ∀ t ∈ ts, ∃ c ∈ cs, γ hon c t ∧ Canon (HEnc.top S) t := by
  induction h with
  | nil => simp
  | cons hct _ ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨_, by simp, hct⟩
      · obtain ⟨c, hc, h⟩ := ih t ht
        exact ⟨c, by simp [hc], h⟩

/-- **An application, evaluated on the classes of its arguments.** -/
theorem evF_sound (f : Fun) {cs : List Cls} {ts : List Term}
    (h : List.Forall₂ (fun c t => γ hon c t ∧ Canon (HEnc.top S) t) cs ts) :
    γ hon (evF f cs) (nmT f ts) := by
  unfold evF
  split_ifs with h0 h1 h2 h5
  · rw [forall₂_no_bot h] at h0; cases h0
  · obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := by
      cases h with | cons h' h'' => cases h'' with | nil => exact ⟨_, rfl⟩
    have ht := (List.forall₂_cons.mp h).1.1
    obtain ⟨n, rfl, hn⟩ := ht
    exact ⟨n, by rw [nmT_of_none rfl, top_unary], hn⟩
  · obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨t₁, t₂, rfl⟩ : ∃ t₁ t₂, ts = [t₁, t₂] := by
      cases h with | cons _ h'' => cases h'' with | cons _ h3 => cases h3 with | nil => exact ⟨_, _, rfl⟩
    obtain ⟨⟨n, rfl, hn⟩, -⟩ := (List.forall₂_cons.mp h).1
    obtain ⟨⟨k, rfl, hk⟩, -⟩ := (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).1
    exact ⟨n, k, by rw [nmT_of_none rfl]; exact HEnc.top_henc S _, hn, hk⟩
  · obtain ⟨hle, hlen⟩ := h5
    show Good hon _
    refine good_nmT f ts (h.length_eq ▸ hlen) (fun t ht => ?_) (fun t ht => ?_)
    · obtain ⟨c, hc, hγ, -⟩ := forall₂_mem_right h t ht
      exact good_of_le (List.all_eq_true.mp hle c hc) hγ
    · obtain ⟨c, -, -, hc⟩ := forall₂_mem_right h t ht
      exact hc
  · trivial

theorem evL_eq (env : TermMetaId → Cls) :
    ∀ ps : List protocolSig.GTermPattern, evL env ps = ps.map (ev env)
  | [] => rfl
  | p :: ps => by simp [evL, evL_eq env ps]

theorem ev_sound (env : TermMetaId → Cls) (ρ : protocolSig.TermValuation)
    (henv : ∀ m, γ hon (env m) (N (ρ m))) :
    ∀ p : protocolSig.GTermPattern, γ hon (ev env p) (N (p.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => simpa [ev] using henv m
  | const c => exact .const
  | fresh _ => trivial
  | func f ps ih =>
      rw [ev, evL_eq, GTermPattern.eval_func, N_func, List.map_map]
      refine evF_sound f ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro q hq
      exact ⟨ih q hq, canonN _⟩

theorem dec_sound (ρ : protocolSig.TermValuation) : ∀ (p : protocolSig.GTermPattern) (a : Cls),
    γ hon a (N (p.eval ρ)) → ∀ e ∈ dec a p, γ hon e.2 (N (ρ e.1)) := by
  intro p a h e he
  match p with
  | .metaVar m =>
      simp only [dec, List.mem_singleton] at he
      subst he; simpa using h
  | .fresh _ => simp [dec] at he
  | .const _ => simp [dec] at he
  | .func f ps =>
      simp only [dec] at he
      unfold decF at he
      split at he
      · rename_i x y
        split_ifs at he with hle
        · have hg := good_of_le hle h
          rw [GTermPattern.eval_func, N_func] at hg
          simp only [List.map_cons, List.map_nil, GTermPattern.eval_metaVar] at hg
          rw [nmT_of_none rfl, HEnc.top_of_ne S (show Fun.pair ≠ Fun.padd by decide)
            (show Fun.pair ≠ Fun.hadd by decide) (show Fun.pair ≠ Fun.hdec by decide)] at hg
          cases hg with
          | pair gx gy =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact gx
              · exact gy
        · simp at he
      · rename_i x
        split_ifs at he with ha
        · subst ha
          simp only [List.mem_singleton] at he
          subst he
          rw [GTermPattern.eval_func, N_func] at h
          simp only [List.map_cons, List.map_nil, GTermPattern.eval_metaVar] at h
          rw [nmT_of_none rfl, top_unary] at h
          obtain ⟨n, hn, hh⟩ := h
          simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at hn
          exact ⟨n, hn, hh⟩
        · simp at he
      · simp at he

theorem domain_sound : Sound domain registry.theory (γ hon) where
  top _ := trivial
  bot _ h := h
  le a b t hab h := γ_le a b t hab h
  meet a b t ha hb := γ_meet a b t ha hb
  pubC t h := by cases t <;> simp_all [GTerm.IsConst]; exact .const
  eval env ρ p henv := ev_sound env ρ henv p
  dec p a ρ h e he := dec_sound ρ p a h e he

/-! ## Over every trace without `Corrupt`, whose tallies sum cast ballots -/

theorem payload : registry.freshPayloadCheck = true := by decide +kernel

theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide +kernel)

/-- **`InvariantCover.invariant` on a trace without a step of `Corrupt`**, with the conclusions of
its `Tally` steps given: the cover check need not pass on these two rules.  The proof is
`invariant`'s. -/
theorem invariant_honest {P : PosTable protocolSig Cls} {γ' : Cls → Term → Prop}
    (hcheck : coverCheck domain names P honestRules = true)
    {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hno : ∀ p (hp : p < dt.length), (dt[p]'hp).lawfulRule.rule.name ≠ "Corrupt")
    (htally : ∀ p (hp : p < dt.length), (dt[p]'hp).lawfulRule.rule.name = "Tally" →
      ∀ f ∈ (dt[p]'hp).conclusion, FactInv domain γ' P f)
    (hγ : Sound domain registry.theory γ')
    (hin : ∀ n, EphUse names dt n → γ' domain.frIn (.fresh n))
    (hout : ∀ n, ¬ EphUse names dt n → γ' domain.frOut (.fresh n)) :
    ∀ (i : Nat) {s : GState protocolSig}, GSteps registry initialState (dt.take i) s →
      ∀ f ∈ s, FactInv domain γ' P f := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro s hpre f hf
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
  by_cases hT : (dt[p]'hp).lawfulRule.rule.name = "Tally"
  · exact htally p hp hT f hconcl
  have hthy := registry.step_theory htr hp
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨s0, _s1, hpre0, htrans⟩ := hsteps.decompose hp
  have hprem : ∀ g ∈ (dt[p]'hp).premise, FactInv domain γ' P g :=
    fun g hg => ih p hpi hpre0 g (htrans.premise_avail g hg)
  have hcheckR : ruleCheck domain names P (dt[p]'hp).lawfulRule = true :=
    List.all_eq_true.mp hcheck _ (List.mem_filter.mpr ⟨hrule, by simpa using ⟨hno p hp, hT⟩⟩)
  refine step_sound hγ (dt[p]'hp) hthy hside hprem ?_ hcheckR f hconcl
  intro m hFm
  have hFr : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
      (dt[p]'hp).premise := by
    have := GStep.mem_premise.mpr ⟨_, hFm, rfl⟩
    rwa [hthy, KnowledgeInvariant.evalT_Fr, GTermPattern.eval_metaVar] at this
  have hfresh := reachable_Fr_isFresh registry payload hpre0 (htrans.premise_avail _ hFr)
  obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm ((dt[p]'hp).valuation m) = .fresh n := by
    revert hfresh
    cases registry.theory.normTerm ((dt[p]'hp).valuation m) with
    | metaVar e => exact e.elim
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  have hlin : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[p]'hp).premise := by
    rw [hn] at hFr
    exact Multiset.mem_filter.mpr ⟨hFr, by simp [GFact.isPersistent]⟩
  rw [hn]
  split
  · rename_i hname
    exact hin n ⟨p, hp, hlin, hname⟩
  · rename_i hname
    refine hout n ?_
    rintro ⟨r, hr, hFr', hname'⟩
    have := fresh_consumed_unique frFromFresh htr hfu hp hr hlin hFr'
    subst this
    exact hname hname'

/-! ### The rules, read off the registry -/

def isCast : GActionPattern protocolSig → Bool
  | .ProtoAction .Cast _ => true
  | _ => false

/-- The one rule that logs `Cast` is `Cast_Vote`, which draws its vote fresh. -/
theorem cast_rule : ∀ R ∈ registry.rules, ∀ ap ∈ R.rule.actions, isCast ap = true →
    ap = .ProtoAction .Cast [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .func .henc [.metaVar ⟨1⟩, .metaVar ⟨0⟩]] ∧
      GFactPattern.Fr (.metaVar ⟨1⟩) ∈ R.rule.premises := by decide

/-- The one rule named `Tally`. -/
theorem tally_rule : ∀ R ∈ registry.rules, R.rule.name = "Tally" →
    R.rule.actions = [.ProtoAction .Tally [.func .pk [.metaVar ⟨0⟩], .metaVar ⟨1⟩, .metaVar ⟨2⟩,
      .func .hdec [.func .hadd [.metaVar ⟨1⟩, .metaVar ⟨2⟩], .metaVar ⟨0⟩]]] ∧
    R.rule.conclusions = [.Out (.func .hdec [.func .hadd [.metaVar ⟨1⟩, .metaVar ⟨2⟩], .metaVar ⟨0⟩])] := by
  decide

/-- The one rule named `Corrupt` logs `Corrupt(pk(skT))`. -/
theorem corrupt_actions : ∀ R ∈ registry.rules, R.rule.name = "Corrupt" →
    R.rule.actions = [.ProtoAction .Corrupt [.func .pk [.metaVar ⟨0⟩]]] := by decide

theorem evalT_proto (a : Action) (ps : List protocolSig.GTermPattern) (ρ : protocolSig.TermValuation) :
    (GAction.ProtoAction a ps : GActionPattern protocolSig).evalT registry.theory ρ =
      .ProtoAction a (ps.map fun q => N (q.eval ρ)) := by
  simp [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval, GAction.mapTerms,
    List.map_map, Function.comp_def]

theorem isCast_of_evalT {ap : GActionPattern protocolSig} {ρ : protocolSig.TermValuation}
    {args : List Term} (h : ap.evalT registry.theory ρ = .ProtoAction .Cast args) : isCast ap = true := by
  cases ap with
  | ProtoAction a ps =>
      rw [evalT_proto] at h
      simp only [GAction.ProtoAction.injEq] at h
      rw [h.1]; rfl
  | _ => simp [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval, GAction.mapTerms] at h

/-- **A cast ballot is the encryption of a fresh vote under the key it was cast for.** -/
theorem cast_shape {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {a b c : Term} {k : ℕ} (h : dt.actionAtIdx (.ProtoAction .Cast [a, b, c]) k) :
    ∃ n, b = .fresh n ∧ c = .func .henc [.fresh n, a] := by
  obtain ⟨hk, hmem, hrule, -, s₁, hpre, havail⟩ := actionAtIdx_origin htr h
  obtain ⟨ap, hap, heq⟩ := GStep.mem_label.mp hmem
  have hthy := registry.step_theory htr hk
  rw [hthy] at heq
  obtain ⟨rfl, hFr⟩ := cast_rule _ hrule ap hap (isCast_of_evalT heq)
  rw [evalT_proto] at heq
  simp only [List.map_cons, List.map_nil, GTermPattern.eval_metaVar, GTermPattern.eval_func,
    GAction.ProtoAction.injEq, List.cons.injEq, and_true, true_and] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have hFrm : GFact.Fr (N ((dt[k]'hk).valuation ⟨1⟩)) ∈ (dt[k]'hk).premise := by
    have := GStep.mem_premise.mpr ⟨_, hFr, rfl⟩
    rwa [hthy, KnowledgeInvariant.evalT_Fr, GTermPattern.eval_metaVar] at this
  have hfresh := reachable_Fr_isFresh registry payload hpre (havail _ hFrm)
  obtain ⟨n, hn⟩ : ∃ n, N ((dt[k]'hk).valuation ⟨1⟩) = .fresh n := by
    revert hfresh
    cases N ((dt[k]'hk).valuation ⟨1⟩) with
    | metaVar e => exact e.elim
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  refine ⟨n, hn, ?_⟩
  rw [N_func, nmT_of_none rfl]
  simp only [List.map_cons, List.map_nil, hn]
  exact HEnc.top_henc S _

theorem mulN_fresh (a b : ℕ) :
    ∃ x y, mulN S.padd S.pzero (.fresh a : Term) (.fresh b) = .func .padd [x, y] := by
  have hl : (insertAll (xflat S.padd S.pzero (.fresh a : Term) ++ xflat S.padd S.pzero (.fresh b)) []).length = 2 := by
    rw [insertAll_length, ACU.xflat_atom (ACU.isAtom_fresh a), ACU.xflat_atom (ACU.isAtom_fresh b)]; rfl
  show ∃ x y, encode S.padd S.pzero (insertAll _ []) = _
  generalize insertAll (xflat S.padd S.pzero (.fresh a : Term) ++ xflat S.padd S.pzero (.fresh b)) [] = L at hl
  match L, hl with
  | [c, d], _ => exact rebuild_cons .padd c d []

/-- The lemma's premise, as `realize` states it: every tally sums two ballots cast under its
key. -/
def TalliesCast (dt : GDetailedTrace protocolSig) : Prop :=
  ∀ t : Term, N t = t → ∀ t₁ : Term, N t₁ = t₁ → ∀ t₂ : Term, N t₂ = t₂ → ∀ t₃ : Term, N t₃ = t₃ →
    ∀ k, ¬ dt.actionAtIdx (.ProtoAction .Tally [t, t₁, t₂, t₃]) k ∨
      (∃ t₄, N t₄ = t₄ ∧ ∃ k, dt.actionAtIdx (.ProtoAction .Cast [t, t₄, t₁]) k) ∧
      ∃ t₄, N t₄ = t₄ ∧ ∃ k, dt.actionAtIdx (.ProtoAction .Cast [t, t₄, t₂]) k

/-- **A tally of two cast ballots publishes a good term**: the ballots are under the tallier's
own key, so its result is the sum of two votes, a `padd` node. -/
theorem tally_good {hon : ℕ → Prop} {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (hcast : TalliesCast dt) :
    ∀ p (hp : p < dt.length), (dt[p]'hp).lawfulRule.rule.name = "Tally" →
      ∀ f ∈ (dt[p]'hp).conclusion, FactInv domain (γ hon) table f := by
  intro p hp hname f hf
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨_s0, _s1, _hpre0, htrans⟩ := hsteps.decompose hp
  obtain ⟨hacts, hconcs⟩ := tally_rule _ htrans.rule_mem hname
  have hthy := registry.step_theory htr hp
  set ρ := (dt[p]'hp).valuation
  -- the step logs the tally
  have hlog : dt.actionAtIdx (.ProtoAction .Tally [N (.func .pk [ρ ⟨0⟩]), N (ρ ⟨1⟩), N (ρ ⟨2⟩),
      N (.func .hdec [.func .hadd [ρ ⟨1⟩, ρ ⟨2⟩], ρ ⟨0⟩])]) p := by
    refine ⟨hp, GStep.mem_label.mpr ⟨_, by rw [hacts]; exact List.mem_singleton_self _, ?_⟩⟩
    rw [hthy, evalT_proto]
    simp [GTermPattern.eval_func, GTermPattern.eval_metaVar, ρ]
  have hidem : ∀ t : Term, N (N t) = N t := fun t => registry.theory.normTerm_idempotent t
  rcases hcast _ (hidem _) _ (hidem _) _ (hidem _) _ (hidem _) p with h | ⟨⟨_, -, k₁, h₁⟩, ⟨_, -, k₂, h₂⟩⟩
  · exact absurd hlog h
  obtain ⟨n₁, -, e₁⟩ := cast_shape htr h₁
  obtain ⟨n₂, -, e₂⟩ := cast_shape htr h₂
  -- the conclusion
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hf
  rw [hconcs] at hF
  simp only [List.mem_singleton] at hF
  subst hF
  rw [hthy]
  simp only [KnowledgeInvariant.evalT_Out, FactInv]
  show Good hon _
  have epk : N (.func .pk [ρ ⟨0⟩]) = .func .pk [N (ρ ⟨0⟩)] := by
    rw [N_func, nmT_of_none rfl]; rfl
  rw [epk] at e₁ e₂
  simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
  rw [normTerm_func, nmT_of_none rfl, List.map_cons, List.map_cons, List.map_nil, normTerm_func,
    nmT_of_none rfl, List.map_cons, List.map_cons, List.map_nil]
  change Good hon (HEnc.top S .hdec [HEnc.top S .hadd [N (ρ ⟨1⟩), N (ρ ⟨2⟩)], N (ρ ⟨0⟩)])
  rw [e₁, e₂,
    show HEnc.top S .hadd [_, _] = HEnc.haddTop S _ _ from HEnc.top_hadd S _ _,
    show HEnc.haddTop S (.func .henc _) (.func .henc _) = _ from HEnc.haddTop_henc S _ _ _,
    show HEnc.top S .hdec [_, _] = HEnc.hdecTop S _ _ from HEnc.top_hdec S _ _,
    show HEnc.hdecTop S (.func S.henc [mulN S.padd S.pzero (.fresh n₁) (.fresh n₂),
      .func Fun.pk [N (ρ ⟨0⟩)]]) (N (ρ ⟨0⟩)) = mulN S.padd S.pzero (.fresh n₁) (.fresh n₂) from
      HEnc.hdecTop_henc S _ _]
  obtain ⟨x, y, hxy⟩ := mulN_fresh n₁ n₂
  rw [hxy]; exact .padd

/-- **Every term the attacker knows is good**, on a trace without `Corrupt` whose tallies sum
cast ballots. -/
theorem good_of_inState {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique)
    (hno : ∀ p (hp : p < dt.length), (dt[p]'hp).lawfulRule.rule.name ≠ "Corrupt")
    (hcast : TalliesCast dt) {t : Term} {k : ℕ}
    (h : Refutation.Leaf.InState registry dt (.KU t) k) : Good (EphUse names dt) t := by
  obtain ⟨s, hs, ht⟩ := h
  exact invariant_honest (P := table) (γ' := γ (EphUse names dt)) table_valid htr hfu hno
    (tally_good htr hcast) domain_sound (fun n hn => ⟨n, rfl, hn⟩) (fun n hn => Good.fresh hn)
    k hs _ ht

/-- **A trace that logs no `Corrupt` has no step of `Corrupt`.** -/
theorem no_corrupt_step {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (h : ∀ t : Term, registry.theory.normTerm t = t → ∀ k,
      ¬ dt.actionAtIdx (.ProtoAction .Corrupt [t]) k) :
    ∀ p (hp : p < dt.length), (dt[p]'hp).lawfulRule.rule.name ≠ "Corrupt" := by
  intro p hp hname
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨_s0, _s1, _hpre0, htrans⟩ := hsteps.decompose hp
  have hacts := corrupt_actions _ htrans.rule_mem hname
  have hthy := registry.step_theory htr hp
  refine h (N (.func .pk [(dt[p]'hp).valuation ⟨0⟩])) (registry.theory.normTerm_idempotent _) p
    ⟨hp, GStep.mem_label.mpr ⟨_, by rw [hacts]; exact List.mem_singleton_self _, ?_⟩⟩
  rw [hthy, evalT_proto]
  simp [GTermPattern.eval_func, GTermPattern.eval_metaVar]

/-- A fresh name a step of a rule of `names` consumes is honest. -/
theorem ephUse_of_step {dt : GDetailedTrace protocolSig} {R : GLawfulProtocolRule protocolSig}
    {i : ℕ} {x : Term} (hR : Refutation.Leaf.RuleAt dt R i)
    (hn : names.contains R.rule.name = true) (hx : Refutation.Leaf.LinPremAt dt (.Fr x) i)
    (hf : x.IsFresh) : ∃ n, x = .fresh n ∧ EphUse names dt n := by
  obtain ⟨hi, hRi⟩ := hR
  obtain ⟨hi', hmem⟩ := hx
  cases x with
  | metaVar e => exact e.elim
  | fresh n => exact ⟨n, rfl, i, hi, hmem, by rw [hRi]; exact hn⟩
  | const _ | func _ _ => exact hf.elim

/-- **A vote is never known**, on a trace without corruption whose tallies sum cast ballots. -/
theorem vote_unknown {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {i k : ℕ} {x : Term}
    (hcast : TalliesCast dt)
    (hnc : ∀ t : Term, registry.theory.normTerm t = t → ∀ k,
      ¬ dt.actionAtIdx (.ProtoAction .Corrupt [t]) k)
    (h₁ : Refutation.Leaf.RuleAt dt Cast_Vote i)
    (hx : Refutation.Leaf.LinPremAt dt (.Fr x) i) (hxf : x.IsFresh)
    (hk : Refutation.Leaf.InState registry dt (.KU x) k) : False := by
  obtain ⟨n, rfl, hn⟩ := ephUse_of_step h₁ rfl hx hxf
  cases good_of_inState htr hfu (no_corrupt_step htr hnc) hcast hk with
  | fresh h => exact h hn

/-- **`lemma vote_secrecy`, over every trace**: when talliers sum only ballots cast under their key
and none is corrupted, no vote is known. -/
theorem vote_secrecy : Lemmas.vote_secrecy := by
  refute_enter
  origin Cast
  chase
  chase
  origin K
  realize
  apply vote_unknown htr hfu
  all_goals first | with_reducible assumption | assumption


end Tamalean.Examples.HEncMonoid.HEncTally2.Secrecy
