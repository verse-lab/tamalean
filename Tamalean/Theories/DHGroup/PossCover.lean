import Tamalean.Theories.DHGroup.Possible
import Tamalean.Core.Proof.Invariants.InvariantCoverSound
import Tamalean.Core.Proof.Invariants.ExposureCoverSound
import Tamalean.Core.Proof.Sources.GraphSourceCasesSound

/-!
# The DH possibility domain, and the zero-case source for honest DH keys

An instance of `Tamalean.Core.InvariantCover` for every `DHGroup ⊎ destructors` carrier.  Its
classes: `pub` (a public constant), `poss` (possible for the honest names: `Possible.poss` with
`adm1`), `eph` (an honest name itself), with `bot` and `top`; exponents are classified `zero`
(possible) or `unit` (possible, with one honest atom).  The evaluator applies `poss_top` at DH
heads, the open positions at argument-wise heads, and the share law at `exp` (a flat possible
base raised to a unit is possible).  `domain_sound` proves the classes' meaning once.

Per model, the data is the view (the DH symbols, the carrier's argument-wise heads, and the open
positions read off the destructor rules by `destructorOpen`), the rules whose fresh names are
honest, and a position table; `coverCheck` decides it.  `keyRefined` then refines `KU(t)`, for
a tower `t` over a constant whose exponents are pinned honest names, to **no case at all**
(`tower_secret`): that is how the search closes a DH key's secrecy.
-/

namespace Tamalean.Theories.DHGroup.PossCover

open Tamalean.Core Tamalean.Theories.DHGroup Tamalean.Core.InvariantCover
  Tamalean.Theories.DHGroup.Possible

variable {Sig : GProtocolSignature}

inductive PC | bot | pub | poss | eph | top deriving DecidableEq, Repr, Inhabited
inductive EC | bot | zero | unit | top deriving DecidableEq, Repr, Inhabited

def PC.le : PC → PC → Bool
  | .bot, _ => true
  | .pub, .pub | .pub, .poss | .pub, .top => true
  | .poss, .poss | .poss, .top => true
  | .eph, .eph | .eph, .top => true
  | .top, .top => true
  | _, _ => false

def PC.join (a b : PC) : PC :=
  if a.le b then b else if b.le a then a
  else match a, b with
    | .pub, .poss | .poss, .pub => .poss
    | _, _ => .top

def PC.meet (a b : PC) : PC :=
  if a.le b then a else if b.le a then b
  else match a, b with
    | .poss, .eph | .eph, .poss => .poss
    | _, _ => .bot

def PC.ok : PC → Bool | .pub | .poss => true | _ => false

def allOk (vs : List PC) : PC :=
  if vs.any (· = .bot) then .bot else if vs.all PC.ok then .poss else .top

def ecOf : PC → EC | .bot => .bot | .pub | .poss => .zero | .eph => .unit | .top => .top

def ecMul : EC → EC → EC
  | .bot, _ | _, .bot => .bot
  | .zero, .zero => .zero
  | .zero, .unit | .unit, .zero => .unit
  | _, _ => .top

def ecInv : EC → EC | .bot => .bot | .zero => .zero | _ => .top

def pexp (vb : PC) (ce : EC) (flatB : Bool) : PC :=
  if vb = .bot || ce = .bot then .bot
  else if vb.ok && ce = .zero then .poss
  else if flatB && vb.ok && ce = .unit then .poss
  else .top

structure View (Sig : GProtocolSignature) where
  S : Symbols Sig.toGTermSignature
  argw : Sig.FunSym → Bool
  opn : Sig.FunSym → Nat → Nat → Bool

variable (V : View Sig)

def isDH (f : Sig.FunSym) : Bool :=
  decide (f = V.S.exp) || decide (f = V.S.mult) || decide (f = V.S.inv) ||
    decide (f = V.S.one) || decide (f = V.S.neutral)

def pcFunc (f : Sig.FunSym) (vs : List PC) (es : List EC) (fl : List Bool) : PC :=
  if isDH V f then
    match vs, es, fl with
    | [vb, _], [_, ee], [fb, _] => if decide (f = V.S.exp) then pexp vb ee fb else allOk vs
    | _, _, _ => allOk vs
  else if V.argw f then
    allOk ((vs.zipIdx).filterMap fun (v, i) => if V.opn f i vs.length then some v else none)
  else .top

def ecFunc (f : Sig.FunSym) (vs : List PC) (es : List EC) (fl : List Bool) : EC :=
  match es with
  | [ea, eb] => if decide (f = V.S.mult) then ecMul ea eb else ecOf (pcFunc V f vs es fl)
  | [ea] => if decide (f = V.S.inv) then ecInv ea else ecOf (pcFunc V f vs es fl)
  | _ => ecOf (pcFunc V f vs es fl)

variable (env : TermMetaId → PC)

mutual
def pv : Sig.GTermPattern → PC
  | .metaVar m => env m
  | .const _ => .pub
  | .fresh _ => .top
  | .func f ps => pcFunc V f (pvL ps) (peL ps) (pfL ps)
def pe : Sig.GTermPattern → EC
  | .metaVar m => ecOf (env m)
  | .const _ => .zero
  | .fresh _ => .top
  | .func f ps => ecFunc V f (pvL ps) (peL ps) (pfL ps)
def pf : Sig.GTermPattern → Bool
  | .metaVar m => decide (env m = .pub)
  | .const _ => true
  | .fresh _ => false
  | .func f ps => V.argw f && (pcFunc V f (pvL ps) (peL ps) (pfL ps)).ok
def pvL : List Sig.GTermPattern → List PC
  | [] => []
  | p :: ps => pv p :: pvL ps
def peL : List Sig.GTermPattern → List EC
  | [] => []
  | p :: ps => pe p :: peL ps
def pfL : List Sig.GTermPattern → List Bool
  | [] => []
  | p :: ps => pf p :: pfL ps
end

theorem pvL_eq : ∀ ps : List Sig.GTermPattern, pvL V env ps = ps.map (pv V env)
  | [] => by simp [pvL]
  | p :: ps => by simp [pvL, pvL_eq ps]
theorem peL_eq : ∀ ps : List Sig.GTermPattern, peL V env ps = ps.map (pe V env)
  | [] => by simp [peL]
  | p :: ps => by simp [peL, peL_eq ps]
theorem pfL_eq : ∀ ps : List Sig.GTermPattern, pfL V env ps = ps.map (pf V env)
  | [] => by simp [pfL]
  | p :: ps => by simp [pfL, pfL_eq ps]

mutual
def pdec (a : PC) : Sig.GTermPattern → List (TermMetaId × PC)
  | .metaVar m => [(m, a)]
  | .fresh _ | .const _ => []
  | .func f ps => if V.argw f && a.ok then pdecL f ps.length 0 ps else []
def pdecL (f : Sig.FunSym) (k : Nat) : Nat → List Sig.GTermPattern → List (TermMetaId × PC)
  | _, [] => []
  | i, p :: ps => (if V.opn f i k then pdec .poss p else []) ++ pdecL f k (i + 1) ps
end

def domain : CoverDomain Sig PC where
  top := .top
  bot := .bot
  le := PC.le
  meet := PC.meet
  join := PC.join
  know := .poss
  pubC := .pub
  frIn := .eph
  frOut := .poss
  eval := fun env => pv V env
  dec := fun p a => pdec V a p

/-! ## Meaning -/

section Meaning

variable (names : List String) (dt : GDetailedTrace Sig) (H : List Nat)

/-- The meaning of a value class, over the honest names `H`. -/
def γ : PC → Sig.GTerm → Prop
  | .bot, _ => False
  | .pub, t => t.IsConst
  | .poss, t => poss V.S V.opn H adm1 false t = true
  | .eph, t => ∃ n, t = .fresh n ∧ EphUse names dt n
  | .top, _ => True

/-- The meaning of an exponent class. -/
def γE : EC → Sig.GTerm → Prop
  | .bot, _ => False
  | .zero, t => poss V.S V.opn H adm1 false t = true
  | .unit, t => poss V.S V.opn H adm1 true t = true ∧ adm1 (hcoef V.S H t) = true
  | .top, _ => True

/-- The meaning of a flat base. -/
def Flat (t : Sig.GTerm) : Prop :=
  poss V.S V.opn H adm1 false t = true ∧ t ≠ .func V.S.neutral [] ∧ ¬ Spine.IsApp V.S.exp t

end Meaning

variable {V} {names : List String} {dt : GDetailedTrace Sig} {H : List Nat}

theorem poss_const (m : Bool) (c : String) : poss V.S V.opn H adm1 m (.const c : Sig.GTerm) = true := by
  simp [poss]

theorem poss_of_isConst {t : Sig.GTerm} (h : t.IsConst) (m : Bool) :
    poss V.S V.opn H adm1 m t = true := by
  cases t with
  | const c => exact poss_const m c
  | fresh _ => exact h.elim
  | func _ _ => exact h.elim

theorem γ_ok {a : PC} (ha : a.ok = true) {t : Sig.GTerm} (h : γ V names dt H a t) :
    poss V.S V.opn H adm1 false t = true := by
  cases a with
  | pub => exact poss_of_isConst h false
  | poss => exact h
  | bot | eph | top => simp [PC.ok] at ha

theorem γE_ecOf (hnd : H.Nodup) {a : PC} {t : Sig.GTerm} (h : γ V names dt H a t) :
    γE V H (ecOf a) t := by
  cases a with
  | bot => exact h.elim
  | pub => exact poss_of_isConst h false
  | poss => exact h
  | eph =>
      obtain ⟨n, rfl, -⟩ := h
      exact ⟨by simp [poss], adm1_fresh V.S hnd n⟩
  | top => trivial

/-- **Meet and order are sound.** -/
theorem γ_meet (a b : PC) (t : Sig.GTerm) (ha : γ V names dt H a t) (hb : γ V names dt H b t) :
    γ V names dt H (PC.meet a b) t := by
  cases a <;> cases b <;> simp [PC.meet, PC.le] at ha hb ⊢ <;> try assumption
  · -- pub ⊓ eph
    obtain ⟨n, rfl, -⟩ := hb; exact ha.elim
  · obtain ⟨n, rfl, -⟩ := ha; exact hb.elim

theorem γ_le (a b : PC) (t : Sig.GTerm) (hab : PC.le a b = true) (ha : γ V names dt H a t) :
    γ V names dt H b t := by
  cases a <;> cases b <;> simp [PC.le] at hab <;> simp only [γ] at ha ⊢ <;>
    first | exact ha | exact poss_of_isConst ha false

theorem allOk_bot {vs : List PC} (h : allOk vs = .bot) : PC.bot ∈ vs := by
  unfold allOk at h
  split_ifs at h with h1
  · simpa using h1

theorem allOk_poss {vs : List PC} (h : allOk vs = .poss) : ∀ v ∈ vs, v.ok = true := by
  unfold allOk at h
  split_ifs at h with h1 h2
  · exact List.all_eq_true.mp h2

/-! ### `poss` off the DH layer -/

theorem possArgs_iff (S : Symbols Sig.toGTermSignature) (opn) (H) (adm) (f : Sig.FunSym) (k : Nat) :
    ∀ (as : List Sig.GTerm) (i : Nat), possArgs S opn H adm f k i as = true ↔
      ∀ j a, as[j]? = some a → opn f (i + j) k = true → poss S opn H adm false a = true
  | [], i => by simp [possArgs]
  | a :: as, i => by
      rw [possArgs, Bool.and_eq_true, possArgs_iff S opn H adm f k as (i + 1)]
      constructor
      · rintro ⟨h0, hs⟩ j b hb hopn
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb
            simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h0
            rcases h0 with h0 | h0
            · rw [Nat.add_zero, h0] at hopn; cases hopn
            · exact h0
        | succ j =>
            simp only [List.getElem?_cons_succ] at hb
            exact hs j b hb (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hopn)
      · intro h
        refine ⟨?_, fun j b hb hopn => h (j + 1) b (by simpa using hb)
          (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hopn)⟩
        cases hk : opn f i k
        · simp
        · simp [h 0 a rfl (by simpa using hk)]

theorem poss_nonDH (S : Symbols Sig.toGTermSignature) (opn) (H) (adm) (m : Bool)
    {f : Sig.FunSym} (hf : dhLayer S f = false) (args : List Sig.GTerm) :
    poss S opn H adm m (.func f args) = possArgs S opn H adm f args.length 0 args := by
  have h : ¬ (f = S.exp ∨ f = S.mult ∨ f = S.inv ∨ f = S.one ∨ f = S.neutral) := fun h' => by
    rw [(dhLayer_iff S (f := f)).mpr h'] at hf; cases hf
  simp only [not_or] at h
  obtain ⟨he, hm, hi, -, -⟩ := h
  match args with
  | [] => simp [poss]
  | [a] => simp [poss, hi]
  | [a, b] => simp [poss, he, hm]
  | a :: b :: c :: rest => simp [poss]

theorem isDH_iff {f : Sig.FunSym} : isDH V f = dhLayer V.S f := by
  cases h : dhLayer V.S f with
  | true =>
      rcases (dhLayer_iff V.S).mp h with rfl | rfl | rfl | rfl | rfl <;> simp [isDH]
  | false =>
      have : ¬ (f = V.S.exp ∨ f = V.S.mult ∨ f = V.S.inv ∨ f = V.S.one ∨ f = V.S.neutral) :=
        fun h' => by rw [(dhLayer_iff V.S (f := f)).mpr h'] at h; cases h
      simp only [not_or] at this
      simp [isDH, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]

/-! ### The evaluator -/

section Eval

variable {T : GTheory Sig} (hcar : DHCarrier T V.S) (hargw : V.argw = T.argwise)
  (hnd : H.Nodup) (ρ : Sig.TermValuation)

/-- What the induction carries for one pattern. -/
def Tri (p : Sig.GTermPattern) : Prop :=
  γ V names dt H (pv V env p) (T.normTerm (p.eval ρ)) ∧
  γE V H (pe V env p) (T.normTerm (p.eval ρ)) ∧
  (pf V env p = true → Flat V H (T.normTerm (p.eval ρ)))

include hcar hargw in
theorem pcFunc_sound (f : Sig.FunSym) (ps : List Sig.GTermPattern)
    (ih : ∀ p ∈ ps, Tri (names := names) (dt := dt) (H := H) (V := V) (T := T) env ρ p) :
    γ V names dt H (pcFunc V f (ps.map (pv V env)) (ps.map (pe V env)) (ps.map (pf V env)))
      (T.normTerm (GTerm.func f (ps.map (·.eval ρ)))) := by
  have hbotv : ∀ p ∈ ps, pv V env p ≠ .bot := by
    intro p hp h; have := (ih p hp).1; rw [h] at this; exact this
  have hbote : ∀ p ∈ ps, pe V env p ≠ .bot := by
    intro p hp h; have := (ih p hp).2.1; rw [h] at this; exact this
  have hallpos : allOk (ps.map (pv V env)) = .poss →
      ∀ a ∈ (ps.map (·.eval ρ)).map T.normTerm, poss V.S V.opn H adm1 false a = true := by
    intro h a ha
    simp only [List.map_map, List.mem_map, Function.comp_apply] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact γ_ok (allOk_poss h _ (List.mem_map_of_mem hp)) (ih p hp).1
  have hallbot : allOk (ps.map (pv V env)) = .bot → False := by
    intro h
    obtain ⟨p, hp, hpb⟩ := List.mem_map.mp (allOk_bot h)
    exact hbotv p hp hpb
  have hallok : γ V names dt H (allOk (ps.map (pv V env)))
      (T.normTerm (GTerm.func f (ps.map (·.eval ρ)))) → True := fun _ => trivial
  clear hallok
  unfold pcFunc
  by_cases hdh : isDH V f = true
  · rw [ite_eq_left hdh]
    have hdl : dhLayer V.S f = true := by rwa [isDH_iff] at hdh
    rw [hcar.dh f hdl]
    -- the generic branch: every argument possible
    have hgen : γ V names dt H (allOk (ps.map (pv V env)))
        (top V.S f ((ps.map (·.eval ρ)).map T.normTerm)) := by
      cases hc : allOk (ps.map (pv V env)) with
      | bot => exact (hallbot hc).elim
      | poss => exact poss_top (adm1_zero H) f _ (hallpos hc)
      | top => trivial
      | pub => simp [allOk] at hc; split_ifs at hc
      | eph => simp [allOk] at hc; split_ifs at hc
    match ps, ih, hbotv, hbote, hgen with
    | [b, e], ih, hbotv, hbote, hgen =>
        simp only [List.map_cons, List.map_nil]
        by_cases hfe : f = V.S.exp
        · subst hfe
          simp only [decide_true, ite_true]
          simp only [top_exp]
          have hb := ih b (by simp)
          have he := ih e (by simp)
          unfold pexp
          split_ifs with h1 h2 h3
          · simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
            rcases h1 with h1 | h1
            · exact hbotv b (by simp) h1
            · exact hbote e (by simp) h1
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            have hbp := γ_ok h2.1 hb.1
            have hep : poss V.S V.opn H adm1 false (T.normTerm (e.eval ρ)) = true := by
              have := he.2.1; rw [h2.2] at this; exact this
            exact poss_expTop (adm1_zero H) hbp hep
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
            obtain ⟨⟨hfb, hok⟩, hu⟩ := h3
            obtain ⟨hbp, hbn, hba⟩ := hb.2.2 hfb
            have heu := he.2.1; rw [hu] at heu
            exact poss_expTop_flat V.S hbp hbn hba heu.1 heu.2
          · trivial
        · simp only [hfe, decide_false]
          exact hgen
    | [], _, _, _, hgen => exact hgen
    | [_], _, _, _, hgen => exact hgen
    | _ :: _ :: _ :: _, _, _, _, hgen => exact hgen
  · rw [ite_eq_right hdh]
    by_cases hw : V.argw f = true
    · rw [ite_eq_left hw]
      have hta : T.argwise f = true := by rw [← hargw]; exact hw
      rw [T.argwise_sound f hta]
      set vs := ps.map (pv V env)
      set sel := (vs.zipIdx).filterMap fun (v, i) => if V.opn f i vs.length then some v else none
      have hsel : ∀ v ∈ sel, ∃ j p, ps[j]? = some p ∧ V.opn f j ps.length = true ∧
          v = pv V env p := by
        intro v hv
        simp only [sel, List.mem_filterMap, Prod.exists] at hv
        obtain ⟨v', j, hmem, hsome⟩ := hv
        split at hsome
        · rename_i hopn
          cases hsome
          have := List.mem_zipIdx_iff_getElem?.mp hmem
          simp only [vs, List.getElem?_map, Option.map_eq_some_iff] at this
          obtain ⟨p, hp, rfl⟩ := this
          exact ⟨j, p, hp, by simpa [vs] using hopn, rfl⟩
        · simp at hsome
      cases hc : allOk sel with
      | bot =>
          exfalso
          obtain ⟨j, p, hp, -, hv⟩ := hsel _ (allOk_bot hc)
          exact hbotv p (List.mem_of_getElem? hp) hv.symm
      | poss =>
          show poss V.S V.opn H adm1 false _ = true
          rw [poss_nonDH V.S V.opn H adm1 false (hcar.argw_not_dh f hta), possArgs_iff]
          intro j a ha hopn
          simp only [List.map_map, List.getElem?_map, Option.map_eq_some_iff,
            Function.comp_apply] at ha
          obtain ⟨p, hp, rfl⟩ := ha
          have hsel' : pv V env p ∈ sel := by
            simp only [sel, List.mem_filterMap, Prod.exists]
            refine ⟨pv V env p, j, List.mem_zipIdx_iff_getElem?.mpr ?_, ?_⟩
            · simp [vs, List.getElem?_map, hp]
            · have hopn' : V.opn f j ps.length = true := by simpa using hopn
              simp [vs, hopn']
          exact γ_ok (allOk_poss hc _ hsel') (ih p (List.mem_of_getElem? hp)).1
      | top => trivial
      | pub => simp [allOk] at hc; split_ifs at hc
      | eph => simp [allOk] at hc; split_ifs at hc
    · rw [ite_eq_right hw]; trivial

include hcar hargw hnd in
theorem ecFunc_sound (f : Sig.FunSym) (ps : List Sig.GTermPattern)
    (ih : ∀ p ∈ ps, Tri (names := names) (dt := dt) (H := H) (V := V) (T := T) env ρ p) :
    γE V H (ecFunc V f (ps.map (pv V env)) (ps.map (pe V env)) (ps.map (pf V env)))
      (T.normTerm (GTerm.func f (ps.map (·.eval ρ)))) := by
  have hpc := pcFunc_sound (names := names) (dt := dt) (H := H) env hcar hargw ρ f ps ih
  have hfallback := γE_ecOf hnd hpc
  unfold ecFunc
  match ps, ih, hfallback with
  | [a, b], ih, hfallback =>
      simp only [List.map_cons, List.map_nil]
      by_cases hfm : f = V.S.mult
      · subst hfm
        simp only [decide_true, ite_true]
        rw [hcar.dh _ (by simp [dhLayer, opaqueGate])]
        simp only [List.map_cons, List.map_nil, top_mult]
        have ha := (ih a (by simp)).2.1
        have hb := (ih b (by simp)).2.1
        cases hea : pe V env a <;> cases heb : pe V env b <;> rw [hea] at ha <;>
          rw [heb] at hb <;> simp only [ecMul, γE] at ha hb ⊢
        all_goals first
          | exact poss_gmul false ha hb
          | exact (unit_gmul V.S hb.1 hb.2 ha).2.2
          | exact ⟨(unit_gmul V.S ha.1 ha.2 hb).1, (unit_gmul V.S ha.1 ha.2 hb).2.1⟩
      · simp only [hfm, decide_false]; exact hfallback
  | [a], ih, hfallback =>
      simp only [List.map_cons, List.map_nil]
      by_cases hfi : f = V.S.inv
      · subst hfi
        simp only [decide_true, ite_true]
        rw [hcar.dh _ (by simp [dhLayer, opaqueGate])]
        simp only [List.map_cons, List.map_nil, top_inv]
        have ha := (ih a (by simp)).2.1
        cases hea : pe V env a <;> rw [hea] at ha <;> simp only [ecInv, γE] at ha ⊢
        all_goals exact poss_ginv false ha
      · simp only [hfi, decide_false]; exact hfallback
  | [], _, hfallback => exact hfallback
  | _ :: _ :: _ :: _, _, hfallback => exact hfallback

include hcar hargw in
theorem pfFunc_sound (f : Sig.FunSym) (ps : List Sig.GTermPattern)
    (ih : ∀ p ∈ ps, Tri (names := names) (dt := dt) (H := H) (V := V) (T := T) env ρ p)
    (hflat : (V.argw f && (pcFunc V f (ps.map (pv V env)) (ps.map (pe V env))
      (ps.map (pf V env))).ok) = true) :
    Flat V H (T.normTerm (GTerm.func f (ps.map (·.eval ρ)))) := by
  simp only [Bool.and_eq_true] at hflat
  obtain ⟨hw, hok⟩ := hflat
  have hpc := pcFunc_sound (names := names) (dt := dt) (H := H) env hcar hargw ρ f ps ih
  have hta : T.argwise f = true := by rw [← hargw]; exact hw
  have hnd' := hcar.argw_not_dh f hta
  refine ⟨γ_ok hok hpc, ?_, ?_⟩
  · rw [T.argwise_sound f hta]
    intro h
    simp only [GTerm.func.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [(dhLayer_iff V.S).mpr (.inr (.inr (.inr (.inr rfl))))] at hnd'; cases hnd'
  · rw [T.argwise_sound f hta]
    rintro ⟨_, _, h⟩
    simp only [GTerm.func.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [(dhLayer_iff V.S).mpr (.inl rfl)] at hnd'; cases hnd'

include hcar hargw hnd in
/-- **The evaluator is sound.** -/
theorem tri_sound (henv : ∀ m, γ V names dt H (env m) (T.normTerm (ρ m))) :
    ∀ p : Sig.GTermPattern, Tri (names := names) (dt := dt) (H := H) (V := V) (T := T) env ρ p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      refine ⟨henv m, γE_ecOf hnd (henv m), fun h => ?_⟩
      simp only [pf, decide_eq_true_eq] at h
      have hc := henv m
      rw [h] at hc
      simp only [γ] at hc
      simp only [GTermPattern.eval_metaVar]
      refine ⟨poss_of_isConst hc false, ?_, ?_⟩
      · intro he; rw [he] at hc; exact hc
      · rintro ⟨_, _, he⟩; rw [he] at hc; exact hc
  | const c =>
      refine ⟨?_, ?_, fun _ => ?_⟩
      · simp [pv, γ, GTermPattern.eval_const, hcar.const, GTerm.IsConst]
      · simp only [pe, γE, GTermPattern.eval_const, hcar.const]; exact poss_const false c
      · simp only [GTermPattern.eval_const, hcar.const]
        refine ⟨poss_const false c, ?_, ?_⟩
        · intro h; cases h
        · rintro ⟨_, _, h⟩; cases h
  | fresh _ => simp [Tri, pv, pe, pf, γ, γE]
  | func f ps ih =>
      simp only [Tri, pv, pe, pf, pvL_eq, peL_eq, pfL_eq, GTermPattern.eval_func]
      exact ⟨pcFunc_sound env hcar hargw ρ f ps ih, ecFunc_sound env hcar hargw hnd ρ f ps ih,
        pfFunc_sound env hcar hargw ρ f ps ih⟩

include hcar hargw in
/-- **Premise decomposition is sound.** -/
theorem pdec_sound : ∀ (p : Sig.GTermPattern) (a : PC),
    γ V names dt H a (T.normTerm (p.eval ρ)) →
      ∀ e ∈ pdec V a p, γ V names dt H e.2 (T.normTerm (ρ e.1)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro a h e he
      simp only [pdec, List.mem_singleton] at he
      subst he; simpa using h
  | fresh _ | const _ => intro a h e he; simp [pdec] at he
  | func f ps ih =>
      intro a h e he
      simp only [pdec] at he
      split_ifs at he with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨hw, hok⟩ := hc
        have hta : T.argwise f = true := by rw [← hargw]; exact hw
        have hposs := γ_ok hok h
        rw [GTermPattern.eval_func, T.argwise_sound f hta,
          poss_nonDH V.S V.opn H adm1 false (hcar.argw_not_dh f hta), possArgs_iff] at hposs
        -- walk the argument list
        have key : ∀ (qs : List Sig.GTermPattern) (i : Nat), (∀ q ∈ qs, q ∈ ps) →
            (∀ j q, qs[j]? = some q → V.opn f (i + j) ps.length = true →
              poss V.S V.opn H adm1 false (T.normTerm (q.eval ρ)) = true) →
            ∀ e ∈ pdecL V f ps.length i qs, γ V names dt H e.2 (T.normTerm (ρ e.1)) := by
          intro qs
          induction qs with
          | nil => intro i _ _ e he; simp [pdecL] at he
          | cons q qs ihq =>
              intro i hsub hq e he
              simp only [pdecL, List.mem_append] at he
              rcases he with he | he
              · split_ifs at he with hopn
                · exact ih q (hsub q (by simp)) .poss (hq 0 q rfl (by simpa using hopn)) e he
                · simp at he
              · exact ihq (i + 1) (fun r hr => hsub r (by simp [hr]))
                  (fun j r hr hopn => hq (j + 1) r (by simpa using hr)
                    (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hopn)) e he
        refine key ps 0 (fun q hq => hq) ?_ e he
        intro j q hq hopn
        have := hposs j (T.normTerm (q.eval ρ)) (by simp [List.getElem?_map, hq])
          (by simpa using hopn)
        exact this
      · simp at he

end Eval

/-! ## The `Sound` record, and the trace-level results -/

variable {T : GTheory Sig}

theorem domain_sound (hcar : DHCarrier T V.S) (hargw : V.argw = T.argwise) (hnd : H.Nodup) :
    Sound (domain V) T (γ V names dt H) where
  top := fun _ => trivial
  bot := fun _ h => h
  le := fun a b t hab ha => γ_le a b t hab ha
  meet := fun a b t ha hb => γ_meet a b t ha hb
  pubC := fun _ h => h
  eval := fun env ρ p henv => (tri_sound env hcar hargw hnd ρ henv p).1
  dec := fun p a ρ h e he => pdec_sound hcar hargw ρ p a h e he

/-- **The possibility invariant**, for every registry over a `DHGroup ⊎ destructors` carrier
whose cover check passes: every `KU` term is possible for every duplicate-free list of names
consumed by the checked rules. -/
theorem poss_invariant (registry : GRuleRegistry Sig) (hcar : DHCarrier registry.theory V.S)
    (hargw : V.argw = registry.theory.argwise) {P : PosTable Sig PC}
    (hcheck : coverCheck (domain V) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (H : List Nat) (hnd : H.Nodup) (hH : ∀ n ∈ H, EphUse names dt n) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      ∀ t, GFact.KU t ∈ s → poss V.S V.opn H adm1 false t = true := by
  intro i s hpre t ht
  have := invariant (D := domain V) (names := names) (P := P) (γ := γ V names dt H) registry
    hcheck hpayload hwf htr hfu (domain_sound hcar hargw hnd)
    (fun n hn => ⟨n, rfl, hn⟩)
    (fun n hn => by
      show poss V.S V.opn H adm1 false (.fresh n) = true
      have : n ∉ H := fun h => hn (hH n h)
      simp [poss, this])
    i hpre _ ht
  exact this

/-- **Honest DH keys stay secret**: a tower over a constant whose exponent metavariables (at
least two) are pinned to names consumed by the checked rules is never known. -/
theorem tower_secret (registry : GRuleRegistry Sig) (hcar : DHCarrier registry.theory V.S)
    (hargw : V.argw = registry.theory.argwise) {P : PosTable Sig PC}
    (hcheck : coverCheck (domain V) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {p : Sig.GTermPattern} {c : String} {xs : List TermMetaId}
    (htw : towerMetas V.S p = some (c, xs)) (hk : 2 ≤ xs.length)
    {ρ : Sig.TermValuation} {ν : TermMetaId → Nat}
    (hν : ∀ m ∈ xs, registry.theory.normTerm (ρ m) = .fresh (ν m))
    (heph : ∀ m ∈ xs, EphUse names dt (ν m)) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      GFact.KU (registry.theory.normTerm (p.eval ρ)) ∉ s := by
  intro i s hpre hKU
  have hposs := poss_invariant (names := names) registry hcar hargw hcheck hpayload hwf htr hfu
    ((xs.map ν).dedup) (List.nodup_dedup _)
    (fun n hn => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hn)
      exact heph m hm) i hpre _ hKU
  rw [not_poss_tower V.S hcar htw hk hν] at hposs
  cases hposs

/-! ## The zero-case source for honest DH keys -/

open Tamalean.Core Tamalean.Theories.DHGroup Tamalean.Core.InvariantCover
  Tamalean.Theories.DHGroup.Possible
open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- `KU(t)` for an honest DH key: `t` resolves to a tower over a constant whose exponent
metavariables (at least two) are names consumed by rules of `names`. -/
def keyGuard (registry : GRuleRegistry Sig) (S : Symbols Sig.toGTermSignature)
    (names : List String) (ctx : Ctx Sig) (t : Sig.GTermPattern) : Bool :=
  let defs := ctxDefs registry.theory ctx
  match towerMetas S (resolveN defs (defs.length + 1) t) with
  | some (_, xs) => decide (2 ≤ xs.length) && xs.all (ephSlotN names ctx)
  | none => false

/-- **The DH-key closure**, derived: no source case at all. -/
def keyRefined (registry : GRuleRegistry Sig) (V : View Sig)
    (_hcar : DHCarrier registry.theory V.S) (_hargw : V.argw = registry.theory.argwise)
    (names : List String) (P : PosTable Sig PC)
    (_hcheck : coverCheck (domain V) names P registry.rules = true)
    (_hpayload : registry.freshPayloadCheck = true) (_hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := fun _ ctx => if keyGuard registry V.S names ctx t then some [] else none

/-- **An honest DH key is no attacker knowledge**: where a context that holds says that `t`, after
its definitions, is a tower over a constant of at least two honest exponents (`keyGuard`), the
attacker never knows `KU` of `t`'s value (`tower_secret`). -/
theorem keyGuard_secret (registry : GRuleRegistry Sig) (V : View Sig)
    (hcar : DHCarrier registry.theory V.S) (hargw : V.argw = registry.theory.argwise)
    (names : List String) (P : PosTable Sig PC)
    (hcheck : coverCheck (domain V) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {t : Sig.GTermPattern} (hg : keyGuard registry V.S names ctx t = true) {i : Nat}
    {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state) : False := by
  simp only [keyGuard] at hg
  split at hg
  · rename_i c xs htw
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
    obtain ⟨hk, heph⟩ := hg
    have hslot : ∀ m ∈ xs, ∃ n, registry.theory.normTerm (tv m) = .fresh n ∧
        EphUse names dt n := fun m hm => ephSlotN_sound hpayload htr henv (heph m hm)
    classical
    let ν : TermMetaId → Nat := fun m =>
      if h : ∃ n, registry.theory.normTerm (tv m) = .fresh n ∧ EphUse names dt n
      then h.choose else 0
    have hν : ∀ m ∈ xs, registry.theory.normTerm (tv m) = .fresh (ν m) ∧
        EphUse names dt (ν m) := by
      intro m hm
      have h := hslot m hm
      simp only [ν, dite_eq_left h]
      exact h.choose_spec
    have hr := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
      ((ctxDefs registry.theory ctx).length + 1) t
    rw [← hr] at hKU
    exact tower_secret registry hcar hargw hcheck hpayload hwf htr hfu htw hk
      (fun m hm => (hν m hm).1) (fun m hm => (hν m hm).2) _ hpre hKU
  · simp at hg

/-- The certificate of `keyRefined`: an honest DH key is no attacker knowledge
(`keyGuard_secret`). -/
theorem keyRefined_sound (registry : GRuleRegistry Sig) (V : View Sig)
    (hcar : DHCarrier registry.theory V.S) (hargw : V.argw = registry.theory.argwise)
    (names : List String) (P : PosTable Sig PC)
    (hcheck : coverCheck (domain V) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) :
    (keyRefined registry V hcar hargw names P hcheck hpayload hwf t).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  dsimp only at hcases
  split_ifs at hcases with hg
  simp only [Option.some.injEq] at hcases
  subst cases
  exfalso
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  obtain ⟨state, hpre, hKU⟩ := henv _ hknow
  rw [KnowledgeInvariant.evalT_KU] at hKU
  exact keyGuard_secret registry V hcar hargw names P hcheck hpayload hwf htr hfu henv hg hpre hKU

/-- **The DH-key closure as a graph source** of `KU(?0)`: no case at all where the use's term
for `?0` is an honest DH key (`keyGuard`, read on the context's source view as the fact-state
source reads it) and the registry logs every `KU` it concludes (`RegistryEvidence.kuConcluded`);
it declines elsewhere. -/
def keyGraphSource (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (S : Symbols Sig.toGTermSignature) (names : List String) : GraphSource Sig where
  goal := kuGoal (.metaVar ⟨0⟩)
  cases := fun u ctx =>
    if E.kuConcluded && keyGuard registry S names ctx.sourceView (u.termOf ⟨0⟩) then some []
    else none

/-- **The certificate of the DH-key closure as a graph source**, over every trace: where it gives
its no case, the step at the goal's slot logs `KU` of an honest DH key, which it then concludes,
and no attacker knows that (`keyGuard_secret`, on the context's source view, which holds). -/
theorem keyGraphSource_extendsOn (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (V : View Sig) (hcar : DHCarrier registry.theory V.S)
    (hargw : V.argw = registry.theory.argwise) (names : List String) (P : PosTable Sig PC)
    (hcheck : coverCheck (domain V) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (NR : GDetailedTrace Sig → Prop) :
    (keyGraphSource registry V.S names).ExtendsOn registry NR := by
  refine GraphSource.extendsOn_of_goalCoversOn ?_
  intro dt hv _ π hπ ctx u cs hcs tv iv henv hgoal
  simp only [keyGraphSource] at hcs
  split_ifs at hcs with hg
  simp only [Option.some.injEq] at hcs
  subst hcs
  exfalso
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hkc, hg⟩ := hg
  have hobs := hgoal _ (List.mem_singleton_self _)
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    KnowledgeInvariant.evalT_actKU, GTermPattern.eval_metaVar] at hobs
  obtain ⟨state, hpre, hKU⟩ := kuLogged_known hkc hv.1 hobs
  exact keyGuard_secret registry V hcar hargw names P hcheck hpayload hwf hv.1 hv.2
    (Ctx.sourceView_holds hv.1 henv) hg hpre hKU

end Tamalean.Theories.DHGroup.PossCover
