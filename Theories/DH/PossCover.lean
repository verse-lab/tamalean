import Theories.DH.Possible
import Theories.DHGroup.PossCover

/-!
# The fragment's possibility domain, and the zero-case source for honest DH keys

An instance of `TamaleanCore.InvariantCover` for every carrier made of the
exponent-commutation fragment and destructor equations: the counterpart of
`Theories.DHGroup.PossCover`, with the same classes (`PC`: `pub`, `poss`, `eph`, with
`bot` and `top`) read through the fragment's own `Possible.poss`.  The evaluator applies
`poss_towerTop` at `exp` (possible arguments), the share law there (a flat possible base raised
to an honest name), and the open positions at argument-wise heads.  `domain_sound` proves the
classes' meaning once.  No exponent classes are needed: without `mult` an exponent is a single
term, and an honest exponent is an honest name.

Per model, the data is the view (the `exp` symbol, the carrier's argument-wise heads, and the
open positions read off the destructor rules by `destructorOpen`), the rules whose fresh names
are honest, and a position table; `coverCheck` decides it.  `keyRefined` then refines `KU(t)`,
for a tower `t` over a constant whose exponents are pinned honest names, to **no case at all**
(`tower_secret`).  Tamarin reaches the same verdict for `KU('g'^(~x*~y))` by splitting it into
its precomputed DH sources and closing each.
-/

namespace Theories.DH.PossCover

open TamaleanCore TamaleanCore.Spine TamaleanCore.InvariantCover Theories.DH.Possible
open Theories.DHGroup.PossCover (PC PC.le PC.meet PC.join PC.ok allOk allOk_bot
  allOk_poss)

variable {Sig : GProtocolSignature}

/-- The view: the exponentiation symbol, the carrier's argument-wise heads, and the open
positions. -/
structure View (Sig : GProtocolSignature) where
  exp : Sig.FunSym
  argw : Sig.FunSym → Bool
  opn : Sig.FunSym → Nat → Nat → Bool

/-- The class of `b^e`: possible from possible arguments, and from a flat possible base raised
to an honest name. -/
def pexp (vb ve : PC) (flatB : Bool) : PC :=
  if vb = .bot || ve = .bot then .bot
  else if vb.ok && ve.ok then .poss
  else if flatB && vb.ok && ve = .eph then .poss
  else .top

variable (V : View Sig)

def pcFunc (f : Sig.FunSym) (vs : List PC) (fl : List Bool) : PC :=
  if f = V.exp then
    match vs, fl with
    | [vb, ve], [fb, _] => pexp vb ve fb
    | _, _ => allOk vs
  else if V.argw f then
    allOk ((vs.zipIdx).filterMap fun (v, i) => if V.opn f i vs.length then some v else none)
  else .top

variable (env : TermMetaId → PC)

mutual
def pv : Sig.GTermPattern → PC
  | .metaVar m => env m
  | .concrete (.const _) => .pub
  | .concrete _ => .top
  | .func f ps => pcFunc V f (pvL ps) (pfL ps)
def pf : Sig.GTermPattern → Bool
  | .metaVar m => decide (env m = .pub)
  | .concrete (.const _) => true
  | .concrete _ => false
  | .func f ps => V.argw f && (pcFunc V f (pvL ps) (pfL ps)).ok
def pvL : List Sig.GTermPattern → List PC
  | [] => []
  | p :: ps => pv p :: pvL ps
def pfL : List Sig.GTermPattern → List Bool
  | [] => []
  | p :: ps => pf p :: pfL ps
end

theorem pvL_eq : ∀ ps : List Sig.GTermPattern, pvL V env ps = ps.map (pv V env)
  | [] => by simp [pvL]
  | p :: ps => by simp [pvL, pvL_eq ps]
theorem pfL_eq : ∀ ps : List Sig.GTermPattern, pfL V env ps = ps.map (pf V env)
  | [] => by simp [pfL]
  | p :: ps => by simp [pfL, pfL_eq ps]

mutual
def pdec (a : PC) : Sig.GTermPattern → List (TermMetaId × PC)
  | .metaVar m => [(m, a)]
  | .concrete _ => []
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

/-- The meaning of a class, over the honest names `H`. -/
def γ : PC → Sig.GTerm → Prop
  | .bot, _ => False
  | .pub, t => t.IsConst
  | .poss, t => poss V.exp V.opn H t = true
  | .eph, t => ∃ n, t = .fresh n ∧ EphUse names dt n
  | .top, _ => True

/-- A flat base: possible, and not itself a tower. -/
def Flat (t : Sig.GTerm) : Prop := poss V.exp V.opn H t = true ∧ ¬ IsApp V.exp t

end Meaning

variable {V} {names : List String} {dt : GDetailedTrace Sig} {H : List Nat}

theorem γ_ok {a : PC} (ha : a.ok = true) {t : Sig.GTerm} (h : γ V names dt H a t) :
    poss V.exp V.opn H t = true := by
  cases a with
  | pub => exact poss_of_isConst h
  | poss => exact h
  | bot | eph | top => simp [PC.ok] at ha

/-- **Meet and order are sound.** -/
theorem γ_meet (a b : PC) (t : Sig.GTerm) (ha : γ V names dt H a t) (hb : γ V names dt H b t) :
    γ V names dt H (PC.meet a b) t := by
  cases a <;> cases b <;> simp [PC.meet, PC.le] at ha hb ⊢ <;> try assumption
  · obtain ⟨n, rfl, -⟩ := hb; exact ha.elim
  · obtain ⟨n, rfl, -⟩ := ha; exact hb.elim

theorem γ_le (a b : PC) (t : Sig.GTerm) (hab : PC.le a b = true) (ha : γ V names dt H a t) :
    γ V names dt H b t := by
  cases a <;> cases b <;> simp [PC.le] at hab <;> simp only [γ] at ha ⊢ <;>
    first | exact ha | trivial | exact ha.elim | exact poss_of_isConst ha

/-! ### The evaluator -/

section Eval

variable {T : GTheory Sig} (hcar : TowerCarrier T V.exp) (hargw : V.argw = T.argwise)
  (ρ : Sig.TermValuation)

/-- What the induction carries for one pattern. -/
def Tri (p : Sig.GTermPattern) : Prop :=
  γ V names dt H (pv V env p) (T.normTerm (p.eval ρ)) ∧
  (pf V env p = true → Flat V H (T.normTerm (p.eval ρ)))

include hcar hargw in
theorem pcFunc_sound (f : Sig.FunSym) (ps : List Sig.GTermPattern)
    (ih : ∀ p ∈ ps, Tri (names := names) (dt := dt) (H := H) (V := V) (T := T) env ρ p) :
    γ V names dt H (pcFunc V f (ps.map (pv V env)) (ps.map (pf V env)))
      (T.normTerm (GTerm.func f (ps.map (·.eval ρ)))) := by
  have hbotv : ∀ p ∈ ps, pv V env p ≠ .bot := by
    intro p hp h; have := (ih p hp).1; rw [h] at this; exact this
  have hallpos : allOk (ps.map (pv V env)) = .poss →
      ∀ a ∈ (ps.map (·.eval ρ)).map T.normTerm, poss V.exp V.opn H a = true := by
    intro h a ha
    simp only [List.map_map, List.mem_map, Function.comp_apply] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact γ_ok (allOk_poss h _ (List.mem_map_of_mem hp)) (ih p hp).1
  have hallbot : allOk (ps.map (pv V env)) = .bot → False := by
    intro h
    obtain ⟨p, hp, hpb⟩ := List.mem_map.mp (allOk_bot h)
    exact hbotv p hp hpb
  unfold pcFunc
  by_cases hfe : f = V.exp
  · subst hfe
    rw [ite_eq_left rfl, hcar.exp_norm]
    -- the generic branch: every argument possible
    have hgen : γ V names dt H (allOk (ps.map (pv V env)))
        (canonTop V.exp (.func V.exp ((ps.map (·.eval ρ)).map T.normTerm))) := by
      cases hc : allOk (ps.map (pv V env)) with
      | bot => exact (hallbot hc).elim
      | poss => exact poss_towerTop V.exp _ (hallpos hc)
      | top => trivial
      | pub => simp [allOk] at hc; split_ifs at hc
      | eph => simp [allOk] at hc; split_ifs at hc
    match ps, ih, hbotv, hgen with
    | [b, e], ih, hbotv, _ =>
        simp only [List.map_cons, List.map_nil]
        have hb := ih b (by simp)
        have he := ih e (by simp)
        unfold pexp
        split_ifs with h1 h2 h3
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
          rcases h1 with h1 | h1
          · exact hbotv b (by simp) h1
          · exact hbotv e (by simp) h1
        · simp only [Bool.and_eq_true] at h2
          exact poss_canonTop (γ_ok h2.1 hb.1) (γ_ok h2.2 he.1)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
          obtain ⟨⟨hfb, _⟩, hu⟩ := h3
          obtain ⟨hbp, hba⟩ := hb.2 hfb
          have heu := he.1
          rw [hu] at heu
          obtain ⟨n, hn, -⟩ := heu
          rw [hn]
          exact poss_share hbp hba n
        · trivial
    | [], _, _, hgen => exact hgen
    | [_], _, _, hgen => exact hgen
    | _ :: _ :: _ :: _, _, _, hgen => exact hgen
  · rw [ite_eq_right hfe]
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
          show poss V.exp V.opn H _ = true
          rw [poss_off (fun h => hfe h.1), possArgs_iff]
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

include hcar hargw in
theorem pfFunc_sound (f : Sig.FunSym) (ps : List Sig.GTermPattern)
    (ih : ∀ p ∈ ps, Tri (names := names) (dt := dt) (H := H) (V := V) (T := T) env ρ p)
    (hflat : (V.argw f && (pcFunc V f (ps.map (pv V env)) (ps.map (pf V env))).ok) = true) :
    Flat V H (T.normTerm (GTerm.func f (ps.map (·.eval ρ)))) := by
  simp only [Bool.and_eq_true] at hflat
  obtain ⟨hw, hok⟩ := hflat
  have hpc := pcFunc_sound (names := names) (dt := dt) (H := H) env hcar hargw ρ f ps ih
  have hta : T.argwise f = true := by rw [← hargw]; exact hw
  refine ⟨γ_ok hok hpc, ?_⟩
  rw [T.argwise_sound f hta]
  exact not_expApp_of_ne (hcar.argw_ne f hta)

include hcar hargw in
/-- **The evaluator is sound.** -/
theorem tri_sound (henv : ∀ m, γ V names dt H (env m) (T.normTerm (ρ m))) :
    ∀ p : Sig.GTermPattern,
      Tri (names := names) (dt := dt) (H := H) (V := V) (T := T) env ρ p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      refine ⟨henv m, fun h => ?_⟩
      simp only [pf, decide_eq_true_eq] at h
      have hc := henv m
      rw [h] at hc
      simp only [γ] at hc
      simp only [GTermPattern.eval_metaVar]
      refine ⟨poss_of_isConst hc, ?_⟩
      rintro ⟨_, _, he⟩; rw [he] at hc; exact hc
  | concrete t =>
      cases t with
      | const c =>
          refine ⟨?_, fun _ => ?_⟩
          · simp [pv, γ, GTermPattern.eval_concrete, hcar.const, GTerm.IsConst]
          · simp only [GTermPattern.eval_concrete, hcar.const]
            exact ⟨poss_const c, not_expApp_const c⟩
      | fresh _ => simp [Tri, pv, pf, γ]
      | func _ _ => simp [Tri, pv, pf, γ]
  | func f ps ih =>
      simp only [Tri, pv, pf, pvL_eq, pfL_eq, GTermPattern.eval_func]
      exact ⟨pcFunc_sound env hcar hargw ρ f ps ih, pfFunc_sound env hcar hargw ρ f ps ih⟩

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
  | concrete t => intro a h e he; simp [pdec] at he
  | func f ps ih =>
      intro a h e he
      simp only [pdec] at he
      split_ifs at he with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨hw, hok⟩ := hc
        have hta : T.argwise f = true := by rw [← hargw]; exact hw
        have hposs := γ_ok hok h
        rw [GTermPattern.eval_func, T.argwise_sound f hta,
          poss_off (fun h' => hcar.argw_ne f hta h'.1), possArgs_iff] at hposs
        -- walk the argument list
        have key : ∀ (qs : List Sig.GTermPattern) (i : Nat), (∀ q ∈ qs, q ∈ ps) →
            (∀ j q, qs[j]? = some q → V.opn f (i + j) ps.length = true →
              poss V.exp V.opn H (T.normTerm (q.eval ρ)) = true) →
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
        exact hposs j (T.normTerm (q.eval ρ)) (by simp [List.getElem?_map, hq])
          (by simpa using hopn)
      · simp at he

end Eval

/-! ## The `Sound` record, and the trace-level results -/

variable {T : GTheory Sig}

theorem domain_sound (hcar : TowerCarrier T V.exp) (hargw : V.argw = T.argwise) :
    Sound (domain V) T (γ V names dt H) where
  top := fun _ => trivial
  bot := fun _ h => h
  le := fun a b t hab ha => γ_le a b t hab ha
  meet := fun a b t ha hb => γ_meet a b t ha hb
  pubC := fun _ h => h
  eval := fun env ρ p henv => (tri_sound env hcar hargw ρ henv p).1
  dec := fun p a ρ h e he => pdec_sound hcar hargw ρ p a h e he

/-- **The possibility invariant**, for every registry over a fragment-with-destructors carrier
whose cover check passes: every `KU` term is possible for every list of names consumed by the
checked rules. -/
theorem poss_invariant (registry : GRuleRegistry Sig) (hcar : TowerCarrier registry.theory V.exp)
    (hargw : V.argw = registry.theory.argwise) {P : PosTable Sig PC}
    (hcheck : coverCheck (domain V) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (H : List Nat) (hH : ∀ n ∈ H, EphUse names dt n) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      ∀ t, GFact.KU t ∈ s → poss V.exp V.opn H t = true := by
  intro i s hpre t ht
  exact invariant (D := domain V) (names := names) (P := P) (γ := γ V names dt H) registry
    hcheck hpayload hwf htr hfu (domain_sound hcar hargw)
    (fun n hn => ⟨n, rfl, hn⟩)
    (fun n hn => by
      show poss V.exp V.opn H (.fresh n) = true
      have : n ∉ H := fun h => hn (hH n h)
      simp [poss, this])
    i hpre _ ht

/-- **Honest DH keys stay secret**: a tower over a constant whose exponent metavariables (at
least two) are pinned to names consumed by the checked rules is never known. -/
theorem tower_secret (registry : GRuleRegistry Sig) (hcar : TowerCarrier registry.theory V.exp)
    (hargw : V.argw = registry.theory.argwise) {P : PosTable Sig PC}
    (hcheck : coverCheck (domain V) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {p : Sig.GTermPattern} {c : String} {xs : List TermMetaId}
    (htw : towerMetas V.exp p = some (c, xs)) (hk : 2 ≤ xs.length)
    {ρ : Sig.TermValuation} {ν : TermMetaId → Nat}
    (hν : ∀ m ∈ xs, registry.theory.normTerm (ρ m) = .fresh (ν m))
    (heph : ∀ m ∈ xs, EphUse names dt (ν m)) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      GFact.KU (registry.theory.normTerm (p.eval ρ)) ∉ s := by
  intro i s hpre hKU
  have hposs := poss_invariant (names := names) registry hcar hargw hcheck hpayload hwf htr hfu
    ((xs.map ν).dedup)
    (fun n hn => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hn)
      exact heph m hm) i hpre _ hKU
  rw [not_poss_tower hcar htw hk hν
    (fun m hm => List.mem_dedup.mpr (List.mem_map_of_mem hm))] at hposs
  cases hposs

/-! ## The zero-case source for honest DH keys -/

open TamaleanCore.Refutation.Checker

/-- `KU(t)` for an honest DH key: `t` resolves to a tower over a constant whose exponent
metavariables (at least two) are names consumed by rules of `names`. -/
def keyGuard (registry : GRuleRegistry Sig) (exp : Sig.FunSym) (names : List String)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) : Bool :=
  let defs := ctxDefs registry.theory ctx
  match towerMetas exp (resolveN defs (defs.length + 1) t) with
  | some (_, xs) => decide (2 ≤ xs.length) && xs.all (ephSlotN names ctx)
  | none => false

/-- **The DH-key closure**, derived: no source case at all. -/
def keyRefined (registry : GRuleRegistry Sig) (V : View Sig)
    (_hcar : TowerCarrier registry.theory V.exp) (_hargw : V.argw = registry.theory.argwise)
    (names : List String) (P : PosTable Sig PC)
    (_hcheck : coverCheck (domain V) names P registry.rules = true)
    (_hpayload : registry.freshPayloadCheck = true) (_hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := fun ctx => if keyGuard registry V.exp names ctx t then some [] else none

/-- The certificate of `keyRefined`. -/
theorem keyRefined_sound (registry : GRuleRegistry Sig) (V : View Sig)
    (hcar : TowerCarrier registry.theory V.exp) (hargw : V.argw = registry.theory.argwise)
    (names : List String) (P : PosTable Sig PC)
    (hcheck : coverCheck (domain V) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) :
    (keyRefined registry V hcar hargw names P hcheck hpayload hwf t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  dsimp only at hcases
  split_ifs at hcases with hg
  simp only [Option.some.injEq] at hcases
  subst cases
  exfalso
  obtain ⟨tv, iv, henv⟩ := hreal
  obtain ⟨state, hpre, hKU⟩ := henv _ hknow
  rw [KnowledgeInvariant.evalT_KU] at hKU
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

end Theories.DH.PossCover
