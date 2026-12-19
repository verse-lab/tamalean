module

public import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Metatheory.Proof.Invariants.InvariantCoverSound

/-! # `vote_secrecy` of `HEncMonoid/henc_tally.spthy`, by a forward invariant

    All pkT v c #i. Cast(pkT, v, c) @ #i
      ==> (not (Ex #j. K(v) @ #j)) | (Ex #r. Corrupt(pkT) @ #r)

Which names are honest depends on the trace: a tallier's key is honest when its public key is
never corrupted (`HonKey`), and a vote is honest when it is cast under such a key (`HonVote`).
Every term the attacker knows is **good** for them: an honest name occurs in it only under `pk`,
under `padd`, or as the plaintext of a ciphertext under `pk` of an honest key.

The attacker's rules keep the invariant by the cover check of `domain` (`attackerRules`), the
three protocol rules with outputs by hand: `Setup_Tallier` publishes a public key; `Cast_Vote`
publishes a ciphertext under an honest key, or one of a vote that is not honest; `Corrupt`
publishes the key of a corrupted tallier, which is not honest.  `Tally` publishes nothing. -/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory
open Tamalean.Engine.InvariantCover Tamalean.Metatheory.InvariantCover
open Tamalean.Examples.HEncMonoid

namespace Tamalean.Examples.HEncMonoid.HEncTally.Secrecy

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

/-- The protocol's rules, which the invariant treats by hand. -/
def protoNames : List String := ["Setup_Tallier", "Cast_Vote", "Tally", "Corrupt"]

/-- The attacker's rules. -/
def attackerRules : List (GLawfulProtocolRule protocolSig) :=
  registry.rules.filter fun R => !protoNames.contains R.rule.name

def table : PosTable protocolSig Cls := leastTable domain names attackerRules

theorem table_valid : coverCheck domain names table attackerRules = true := by decide +kernel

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

/-! ## The rules, read off the registry -/

theorem payload : registry.freshPayloadCheck = true := by decide +kernel

theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide +kernel)

abbrev mv (n : ℕ) : protocolSig.GTermPattern := .metaVar ⟨n⟩

def isProto : GFactPattern protocolSig → Bool
  | .ProtoFact _ _ => true
  | _ => false

/-- The attacker's rules have no protocol fact. -/
theorem attacker_rules : ∀ R ∈ registry.rules, protoNames.contains R.rule.name = false →
    ∀ F ∈ R.rule.premises ++ R.rule.conclusions, isProto F = false := by decide

theorem setup_rule : ∀ R ∈ registry.rules, R.rule.name = "Setup_Tallier" →
    R.rule.premises = [.Fr (mv 0)] ∧
    R.rule.conclusions = [.ProtoFact .SkT [mv 0], .ProtoFact .PkT [.func .pk [mv 0]],
      .Out (.func .pk [mv 0])] := by decide

theorem cast_rule : ∀ R ∈ registry.rules, R.rule.name = "Cast_Vote" →
    R.rule.premises = [.ProtoFact .PkT [mv 0], .Fr (mv 1)] ∧
    R.rule.conclusions = [.Out (.func .henc [mv 1, mv 0])] := by decide

theorem tally_rule : ∀ R ∈ registry.rules, R.rule.name = "Tally" → R.rule.conclusions = [] := by
  decide

theorem corrupt_rule : ∀ R ∈ registry.rules, R.rule.name = "Corrupt" →
    R.rule.premises = [.ProtoFact .SkT [mv 0]] ∧
    R.rule.actions = [.ProtoAction .Corrupt [.func .pk [mv 0]]] ∧
    R.rule.conclusions = [.Out (mv 0)] := by decide

theorem N_pk (t : Term) : N (.func .pk [t]) = .func .pk [N t] := by
  rw [N_func, nmT_of_none rfl]; rfl

theorem N_henc (m k : Term) : N (.func .henc [m, k]) = .func .henc [N m, N k] := by
  rw [N_func, nmT_of_none rfl]; exact HEnc.top_henc S _

/-! ## Honest names, per trace -/

section Trace

variable {dt : GDetailedTrace protocolSig}

theorem step_facts (htr : registry.DetailedTraces dt) {p : ℕ} (hp : p < dt.length) :
    (dt[p]'hp).lawfulRule ∈ registry.rules ∧ (dt[p]'hp).theory = registry.theory ∧
    ∃ s₀, GSteps registry initialState (dt.take p) s₀ ∧ ∀ f ∈ (dt[p]'hp).premise, f ∈ s₀ := by
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨s₀, _s₁, hpre, htrans⟩ := hsteps.decompose hp
  exact ⟨htrans.rule_mem, registry.step_theory htr hp, s₀, hpre, htrans.premise_avail⟩

/-- A fresh premise of a step is a fresh name the step consumes. -/
theorem fr_fresh (htr : registry.DetailedTraces dt) {p : ℕ} (hp : p < dt.length) {m : TermMetaId}
    (hFm : GFactPattern.Fr (.metaVar m) ∈ (dt[p]'hp).lawfulRule.rule.premises) :
    ∃ n, N ((dt[p]'hp).valuation m) = .fresh n ∧
      GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise := by
  obtain ⟨-, hthy, s₀, hpre, havail⟩ := step_facts htr hp
  have hFr : GFact.Fr (N ((dt[p]'hp).valuation m)) ∈ (dt[p]'hp).premise := by
    have := GStep.mem_premise.mpr ⟨_, hFm, rfl⟩
    rwa [hthy, KnowledgeInvariant.evalT_Fr, GTermPattern.eval_metaVar] at this
  have hfresh := reachable_Fr_isFresh registry payload hpre (havail _ hFr)
  obtain ⟨n, hn⟩ : ∃ n, N ((dt[p]'hp).valuation m) = .fresh n := by
    revert hfresh
    cases N ((dt[p]'hp).valuation m) with
    | metaVar e => exact e.elim
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  rw [hn] at hFr
  exact ⟨n, hn, Multiset.mem_filter.mpr ⟨hFr, by simp [GFact.isPersistent]⟩⟩

variable (dt) in
/-- `~n` is drawn by a step of the rule named `r`. -/
def DrawnBy (r : String) (n : ℕ) : Prop :=
  ∃ p, ∃ hp : p < dt.length, GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise ∧
    (dt[p]'hp).lawfulRule.rule.name = r

variable (dt) in
/-- **An honest key**: drawn by a tallier, whose public key is never corrupted. -/
def HonKey (n : ℕ) : Prop :=
  DrawnBy dt "Setup_Tallier" n ∧
    ∀ k, ¬ dt.actionAtIdx (.ProtoAction .Corrupt [.func .pk [.fresh n]]) k

variable (dt) in
/-- **An honest vote**: cast under the public key of an honest key. -/
def HonVote (n : ℕ) : Prop :=
  ∃ p, ∃ hp : p < dt.length, GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise ∧
    (dt[p]'hp).lawfulRule.rule.name = "Cast_Vote" ∧
    ∃ k, (GFact.ProtoFact Fact.PkT [.func Fun.pk [.fresh k]] : GFact protocolSig) ∈
      (dt[p]'hp).premise ∧ HonKey dt k

variable (dt) in
def Honest (n : ℕ) : Prop := HonKey dt n ∨ HonVote dt n

/-- Two steps that consume one fresh name are one step. -/
theorem same_step (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {n p q : ℕ}
    (hp : p < dt.length) (hq : q < dt.length)
    (h₁ : GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise)
    (h₂ : GFact.Fr (.fresh n) ∈ filterLinear (dt[q]'hq).premise) : p = q :=
  fresh_consumed_unique frFromFresh htr hfu hp hq h₁ h₂

/-- A name drawn by a step of neither `Setup_Tallier` nor `Cast_Vote` is not honest. -/
theorem not_honest_of_drawn (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {n p : ℕ}
    {hp : p < dt.length} (hfr : GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise)
    (h₁ : (dt[p]'hp).lawfulRule.rule.name ≠ "Setup_Tallier")
    (h₂ : (dt[p]'hp).lawfulRule.rule.name ≠ "Cast_Vote") : ¬ Honest dt n := by
  rintro (⟨⟨q, hq, hfrq, hnq⟩, -⟩ | ⟨q, hq, hfrq, hnq, -⟩)
  · obtain rfl := same_step htr hfu hp hq hfr hfrq; exact h₁ hnq
  · obtain rfl := same_step htr hfu hp hq hfr hfrq; exact h₂ hnq

/-! ## The invariant -/

variable (dt) in
/-- The invariant on the protocol's facts: a tallier's key, and its public key. -/
def ProtoInv : Fact → List Term → Prop
  | .SkT, [t] => ∃ n, t = .fresh n ∧ DrawnBy dt "Setup_Tallier" n
  | .PkT, [t] => ∃ n, t = .func .pk [.fresh n] ∧ DrawnBy dt "Setup_Tallier" n
  | _, _ => False

variable (dt) in
/-- **The invariant**: the protocol's facts as `ProtoInv` says, and every term the attacker knows
or the network holds good for the honest names. -/
def Inv : GFact protocolSig → Prop
  | .ProtoFact s args => ProtoInv dt s args
  | f => FactInv domain (γ (Honest dt)) table f

theorem inv_eq {f : GFact protocolSig} (h : ∀ s a, f ≠ .ProtoFact s a) :
    Inv dt f = FactInv domain (γ (Honest dt)) table f := by
  cases f with
  | ProtoFact s a => exact absurd rfl (h s a)
  | _ => rfl

theorem evalT_not_proto {F : GFactPattern protocolSig} (hF : isProto F = false)
    (ρ : protocolSig.TermValuation) : ∀ s a, F.evalT registry.theory ρ ≠ .ProtoFact s a := by
  intro s a h
  cases F <;> simp_all [isProto]

/-- **The invariant holds of every fact of every reachable state.** -/
theorem inv_all (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ∀ (i : ℕ) {s : GState protocolSig}, GSteps registry initialState (dt.take i) s →
      ∀ f ∈ s, Inv dt f := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro s hpre f hf
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
  obtain ⟨-, hthy, s₀, hpre₀, havail⟩ := step_facts htr hp
  have hprem : ∀ g ∈ (dt[p]'hp).premise, Inv dt g := fun g hg => ih p hpi hpre₀ g (havail g hg)
  have hpremF : ∀ G ∈ (dt[p]'hp).lawfulRule.rule.premises,
      Inv dt (G.evalT registry.theory (dt[p]'hp).valuation) := fun G hG => by
    have := hprem _ (GStep.mem_premise.mpr ⟨G, hG, rfl⟩); rwa [hthy] at this
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hconcl
  rw [hthy]
  by_cases hproto : protoNames.contains (dt[p]'hp).lawfulRule.rule.name = true
  · simp only [protoNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hproto
    rcases hproto with hn | hn | hn | hn
    · -- `Setup_Tallier`: a key and its public key
      obtain ⟨hprems, hconcs⟩ := setup_rule _ hrule hn
      obtain ⟨n, hN, hfr⟩ := fr_fresh htr hp (m := ⟨0⟩) (by rw [hprems]; simp)
      have hd : DrawnBy dt "Setup_Tallier" n := ⟨p, hp, hfr, hn⟩
      rw [hconcs] at hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      · simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
          GTermPattern.eval_metaVar]
        exact ⟨n, hN, hd⟩
      · simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
          GTermPattern.eval_func, GTermPattern.eval_metaVar]
        exact ⟨n, by simp only [N_pk]; rw [hN], hd⟩
      · simp only [KnowledgeInvariant.evalT_Out, GTermPattern.eval_func, GTermPattern.eval_metaVar,
          List.map_cons, List.map_nil]
        show Good _ _
        simp only [N_pk]; exact .pk
    · -- `Cast_Vote`: a ballot
      obtain ⟨hprems, hconcs⟩ := cast_rule _ hrule hn
      have hpk := hpremF _ (by rw [hprems]; simp :
        (GFactPattern.ProtoFact Fact.PkT [mv 0] : GFactPattern protocolSig) ∈ _)
      simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
        GTermPattern.eval_metaVar] at hpk
      obtain ⟨k, hk, -⟩ := hpk
      obtain ⟨m, hm, hfr⟩ := fr_fresh htr hp (m := ⟨1⟩) (by rw [hprems]; simp)
      rw [hconcs] at hF
      simp only [List.mem_singleton] at hF
      subst hF
      simp only [KnowledgeInvariant.evalT_Out, GTermPattern.eval_func, GTermPattern.eval_metaVar,
        List.map_cons, List.map_nil]
      show Good _ _
      simp only [N_henc]
      rw [hm, show N ((dt[p]'hp).valuation ⟨0⟩) = .func .pk [.fresh k] from hk]
      by_cases hhk : HonKey dt k
      · exact .hencH (Or.inl hhk)
      · refine .henc (.fresh ?_) .pk
        rintro (⟨⟨q, hq, hfrq, hnq⟩, -⟩ | ⟨q, hq, hfrq, -, k', hpk', hk'⟩)
        · obtain rfl := same_step htr hfu hp hq hfr hfrq
          rw [hn] at hnq; exact absurd hnq (by decide)
        · obtain rfl := same_step htr hfu hp hq hfr hfrq
          obtain ⟨G, hG, hGe⟩ := GStep.mem_premise.mp hpk'
          rw [hprems] at hG
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
          rcases hG with rfl | rfl
          · rw [hthy] at hGe
            simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
              GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
              true_and] at hGe
            rw [hk] at hGe
            simp only [GTerm.func.injEq, List.cons.injEq, GTerm.fresh.injEq, and_true,
              true_and] at hGe
            subst hGe
            exact hhk hk'
          · rw [hthy] at hGe; simp at hGe
    · -- `Tally`: nothing
      rw [tally_rule _ hrule hn] at hF; cases hF
    · -- `Corrupt`: the key of a corrupted tallier
      obtain ⟨hprems, hacts, hconcs⟩ := corrupt_rule _ hrule hn
      have hsk := hpremF _ (by rw [hprems]; simp :
        (GFactPattern.ProtoFact Fact.SkT [mv 0] : GFactPattern protocolSig) ∈ _)
      simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
        GTermPattern.eval_metaVar] at hsk
      obtain ⟨n, hN, q, hq, hfrq, hnq⟩ := hsk
      rw [hconcs] at hF
      simp only [List.mem_singleton] at hF
      subst hF
      simp only [KnowledgeInvariant.evalT_Out, GTermPattern.eval_metaVar]
      show Good _ (N ((dt[p]'hp).valuation ⟨0⟩))
      rw [show N ((dt[p]'hp).valuation ⟨0⟩) = .fresh n from hN]
      refine .fresh ?_
      rintro (⟨-, hnc⟩ | ⟨q', hq', hfr', hn', -⟩)
      · refine hnc p ⟨hp, GStep.mem_label.mpr ⟨_, by rw [hacts]; exact List.mem_singleton_self _, ?_⟩⟩
        rw [hthy]
        simp [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval, GAction.mapTerms]
        simp only [N_pk]
        rw [show N ((dt[p]'hp).valuation ⟨0⟩) = .fresh n from hN]
      · obtain rfl := same_step htr hfu hq hq' hfrq hfr'
        rw [hnq] at hn'; exact absurd hn' (by decide)
  · -- the attacker's rules: the cover check
    have hnp := attacker_rules _ hrule (by simpa using hproto)
    have hprem' : ∀ g ∈ (dt[p]'hp).premise, FactInv domain (γ (Honest dt)) table g := by
      intro g hg
      obtain ⟨G, hG, rfl⟩ := GStep.mem_premise.mp hg
      have := hprem _ hg
      rw [hthy] at this ⊢
      rwa [inv_eq (evalT_not_proto (hnp G (List.mem_append_left _ hG)) _)] at this
    have hcheckR : ruleCheck domain names table (dt[p]'hp).lawfulRule = true :=
      List.all_eq_true.mp table_valid _ (List.mem_filter.mpr ⟨hrule, by simpa using hproto⟩)
    have hnames : names.contains (dt[p]'hp).lawfulRule.rule.name = false := by
      revert hproto
      simp only [names, protoNames, List.contains_cons, List.contains_nil, Bool.or_false]
      intro h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
      simp [h.1, h.2.1]
    have hfr : ∀ m, GFactPattern.Fr (.metaVar m) ∈ (dt[p]'hp).lawfulRule.rule.premises →
        γ (Honest dt) (if names.contains (dt[p]'hp).lawfulRule.rule.name then domain.frIn
          else domain.frOut) (registry.theory.normTerm ((dt[p]'hp).valuation m)) := by
      intro m hFm
      rw [hnames]
      obtain ⟨n, hN, hfrn⟩ := fr_fresh htr hp hFm
      show Good _ (N _)
      rw [hN]
      refine .fresh (not_honest_of_drawn htr hfu hfrn ?_ ?_) <;> intro h <;>
        simp [h, protoNames] at hproto
    have := step_sound domain_sound (dt[p]'hp) hthy hside hprem' hfr hcheckR _ hconcl
    rw [hthy] at this
    rwa [inv_eq (evalT_not_proto (hnp F (List.mem_append_right _ hF)) _)]

/-- **A vote cast under the public key of a tallier that is never corrupted is never known.** -/
theorem vote_unknown (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {i k : ℕ}
    {pkT v : Term}
    (hR : Refutation.Leaf.RuleAt dt Cast_Vote i)
    (hpk : Refutation.Leaf.InState registry dt (.ProtoFact .PkT [pkT]) i)
    (hpkp : Refutation.Leaf.PremAt dt (.ProtoFact .PkT [pkT]) i)
    (hv : Refutation.Leaf.LinPremAt dt (.Fr v) i) (hvf : v.IsFresh)
    (hnc : ∀ k, ¬ dt.actionAtIdx (.ProtoAction .Corrupt [pkT]) k)
    (hk : Refutation.Leaf.InState registry dt (.KU v) k) : False := by
  obtain ⟨hi, hRi⟩ := hR
  obtain ⟨n, rfl⟩ : ∃ n, v = .fresh n := by
    cases v with
    | metaVar e => exact e.elim
    | fresh n => exact ⟨n, rfl⟩
    | const _ | func _ _ => exact hvf.elim
  obtain ⟨s, hs, hmem⟩ := hpk
  obtain ⟨kk, rfl, hdrawn⟩ := inv_all htr hfu i hs _ hmem
  obtain ⟨hi', hpkmem⟩ := hpkp
  obtain ⟨hi'', hvmem⟩ := hv
  have hhon : Honest dt n :=
    .inr ⟨i, hi, hvmem, by rw [hRi]; rfl, kk, hpkmem, hdrawn, hnc⟩
  obtain ⟨s', hs', hmem'⟩ := hk
  have hg := inv_all htr hfu k hs' _ hmem'
  cases hg with
  | fresh h => exact h hhon

end Trace

/-- **`lemma vote_secrecy`, over every trace**:

    All pkT v c #i. Cast(pkT, v, c) @ #i
      ==> (not (Ex #j. K(v) @ #j)) | (Ex #r. Corrupt(pkT) @ #r)

The steps reach the attacker's `KU` of the vote; `realize` states the leaf's constraints, and
the invariant closes it. -/
theorem vote_secrecy : Lemmas.vote_secrecy := by
  refute_enter
  origin Cast
  chase
  chase
  chase
  origin K
  realize
  apply vote_unknown htr hfu
  all_goals with_reducible assumption

end Tamalean.Examples.HEncMonoid.HEncTally.Secrecy
