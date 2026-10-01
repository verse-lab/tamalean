import TamaleanCore.Proof.Sources.AtomicSources
import TamaleanCore.Proof.Constraints.OpenEquality

/-!
# Where an honest fresh name can reach the attacker

Tamarin's precomputed source for `KU(~k)`, a key registered by

    rule Register_key: [ Fr(~k) ] --> [ !Sk($A, ~k), !Pubk($A, pk(~k)), Out(pk(~k)) ]

has the single case `Corrupt_Ltk` (the rule that outputs `~k`): `pk(~k)` hides the key, and
no other rule outputs it.  This file derives such sources generically, from the rules.

## Exposure

A fresh name `~n` is **exposed** in a term when it is reachable from the root through
*open* argument positions (`OpenTable`): the positions an attacker's deconstruction or the
theory's collapse can bring to the root, such as a signature's message or every argument of
a DH symbol, but not the argument of `pk` or a signature's key.  One law of the carrier is
assumed (`ExposureLaw`): normalizing an application never exposes what no normalized
argument exposes.

## The analysis

The attacker learns `~n` only by learning some term that exposes it.  Tracing such knowledge
backwards (`CyclicFactCover`-style, by strong induction on the trace), every step concluding
an exposing fact is examined through its rule, *uniformly* for protocol and attacker rules.
An exposing conclusion exposes `~n` in the value of some metavariable at a **site**
(`sites`), and each site is either

* a public name (an `isConst` side condition) — impossible;
* exposed in a premise the analysis follows (`strictSites`) — a back-edge;
* the name of an `Fr` premise of a rule other than the one that consumed `Fr(~n)` — ruled out
  by fresh-name uniqueness;
* otherwise **terminal**: a protocol output that the source case then records.

The facts followed are the attacker's (`KU`, `KD`, `In`, `Out`) and the positions of protocol
facts that never carry an exposing value (`cleanPositions`, a greatest fixpoint), so that
state-carried public names and other rules' nonces do not become terminal.  The check that
every site is classified (`coverCheck`) is decided when the source is used.
-/

namespace TamaleanCore.Exposure

open TamaleanCore TamaleanCore.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- `opn f i k`: argument `i` of an application of `f` to `k` arguments exposes. -/
abbrev OpenTable (Sig : GProtocolSignature) := Sig.FunSym → Nat → Nat → Bool

/-! ## Exposure of ground terms -/

mutual

/-- `~n` is reachable from the root of `t` through open positions. -/
def exposes (opn : OpenTable Sig) (n : Nat) : Sig.GTerm → Bool
  | .fresh m => decide (m = n)
  | .const _ => false
  | .func f args => exposesArgs opn n f args.length 0 args

/-- Some argument, from index `i` on, exposes at an open position. -/
def exposesArgs (opn : OpenTable Sig) (n : Nat) (f : Sig.FunSym) (k : Nat) :
    Nat → List Sig.GTerm → Bool
  | _, [] => false
  | i, a :: as => (opn f i k && exposes opn n a) || exposesArgs opn n f k (i + 1) as

end

theorem exposesArgs_iff (opn : OpenTable Sig) (n : Nat) (f : Sig.FunSym) (k : Nat) :
    ∀ (args : List Sig.GTerm) (i : Nat), exposesArgs opn n f k i args = true ↔
      ∃ j a, args[j]? = some a ∧ opn f (i + j) k = true ∧ exposes opn n a = true
  | [], i => by simp [exposesArgs]
  | a :: as, i => by
      rw [exposesArgs, Bool.or_eq_true, Bool.and_eq_true, exposesArgs_iff opn n f k as (i + 1)]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨j, b, hb, h1, h2⟩)
        · exact ⟨0, a, rfl, by simpa using h1, h2⟩
        · exact ⟨j + 1, b, by simpa using hb,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, b, hb, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
            subst hb
            exact .inl ⟨by simpa using h1, h2⟩
        | succ j =>
            simp only [List.getElem?_cons_succ] at hb
            exact .inr ⟨j, b, hb, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem exposes_func_iff {opn : OpenTable Sig} {n : Nat} {f : Sig.FunSym}
    {args : List Sig.GTerm} :
    exposes opn n (.func f args) = true ↔
      ∃ j a, args[j]? = some a ∧ opn f j args.length = true ∧ exposes opn n a = true := by
  rw [exposes, exposesArgs_iff]
  simp

/-- **The carrier's exposure law**: normalizing an application exposes a name only if some
normalized argument does. -/
def ExposureLaw (T : GTheory Sig) (opn : OpenTable Sig) : Prop :=
  ∀ n f ts, exposes opn n (T.normTerm (.func f ts)) = true →
    ∃ t ∈ ts, exposes opn n (T.normTerm t) = true

/-- The carrier fixes constants. -/
def ConstsFixed (T : GTheory Sig) : Prop := ∀ c, T.normTerm (.const c) = .const c

/-! ## Sites of a pattern -/

section Sites

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)

mutual

/-- The metavariables through which `p`'s normalized value can expose a name: at an
argument-wise head the open positions, elsewhere every position (`ExposureLaw`). -/
def sites : Sig.GTermPattern → List TermMetaId
  | .metaVar m => [m]
  | .concrete _ => []
  | .func f ps => sitesArgs f (argw f) ps.length 0 ps

def sitesArgs (f : Sig.FunSym) (strict : Bool) (k : Nat) :
    Nat → List Sig.GTermPattern → List TermMetaId
  | _, [] => []
  | i, p :: ps => (if !strict || opn f i k then sites p else []) ++ sitesArgs f strict k (i + 1) ps

end

mutual

/-- The metavariables whose exposure `p`'s normalized value certainly inherits: along
argument-wise heads, at open positions. -/
def strictSites : Sig.GTermPattern → List TermMetaId
  | .metaVar m => [m]
  | .concrete _ => []
  | .func f ps => if argw f then strictArgs f ps.length 0 ps else []

def strictArgs (f : Sig.FunSym) (k : Nat) : Nat → List Sig.GTermPattern → List TermMetaId
  | _, [] => []
  | i, p :: ps => (if opn f i k then strictSites p else []) ++ strictArgs f k (i + 1) ps

end

mutual

/-- Every concrete part of the pattern is a constant. -/
def concretesConst : Sig.GTermPattern → Bool
  | .metaVar _ => true
  | .concrete t => match t with
    | .const _ => true
    | _ => false
  | .func _ ps => concretesConstList ps

def concretesConstList : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => concretesConst p && concretesConstList ps

end

end Sites

theorem mem_sitesArgs {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {f : Sig.FunSym}
    {strict : Bool} {k : Nat} {m : TermMetaId} :
    ∀ (ps : List Sig.GTermPattern) (i : Nat),
      m ∈ sitesArgs argw opn f strict k i ps ↔
        ∃ j p, ps[j]? = some p ∧ (!strict || opn f (i + j) k) = true ∧ m ∈ sites argw opn p
  | [], i => by simp [sitesArgs]
  | p :: ps, i => by
      rw [sitesArgs, List.mem_append, mem_sitesArgs ps (i + 1)]
      constructor
      · rintro (h | ⟨j, q, hq, h1, h2⟩)
        · split at h
          · rename_i hc; exact ⟨0, p, rfl, by simpa using hc, h⟩
          · simp at h
        · exact ⟨j + 1, q, by simpa using hq,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, q, hq, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            left
            simp only [show (!strict || opn f i k) = true by simpa using h1, ↓reduceIte]
            exact h2
        | succ j =>
            simp only [List.getElem?_cons_succ] at hq
            exact .inr ⟨j, q, hq, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem mem_strictArgs {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {f : Sig.FunSym}
    {k : Nat} {m : TermMetaId} :
    ∀ (ps : List Sig.GTermPattern) (i : Nat),
      m ∈ strictArgs argw opn f k i ps ↔
        ∃ j p, ps[j]? = some p ∧ opn f (i + j) k = true ∧ m ∈ strictSites argw opn p
  | [], i => by simp [strictArgs]
  | p :: ps, i => by
      rw [strictArgs, List.mem_append, mem_strictArgs ps (i + 1)]
      constructor
      · rintro (h | ⟨j, q, hq, h1, h2⟩)
        · split at h
          · rename_i hc; exact ⟨0, p, rfl, by simpa using hc, h⟩
          · simp at h
        · exact ⟨j + 1, q, by simpa using hq,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, q, hq, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            left
            simp only [show opn f i k = true by simpa using h1, ↓reduceIte]
            exact h2
        | succ j =>
            simp only [List.getElem?_cons_succ] at hq
            exact .inr ⟨j, q, hq, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem concretesConstList_iff {ps : List Sig.GTermPattern} :
    concretesConstList ps = true ↔ ∀ p ∈ ps, concretesConst p = true := by
  induction ps with
  | nil => simp [concretesConstList]
  | cons p ps ih => simp [concretesConstList, ih]

/-- **Sites are complete.**  If the normalized value of `p` exposes `~n`, so does the
normalized value of one of its sites. -/
theorem sites_sound (T : GTheory Sig) (opn : OpenTable Sig) (hlaw : ExposureLaw T opn)
    (hconst : ConstsFixed T) (ρ : Sig.TermValuation) (n : Nat) :
    ∀ p : Sig.GTermPattern, concretesConst p = true →
      exposes opn n (T.normTerm (p.eval ρ)) = true →
        ∃ m ∈ sites T.argwise opn p, exposes opn n (T.normTerm (ρ m)) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact ⟨m, by simp [sites], h⟩
  | concrete t =>
      intro hc h
      cases t with
      | const c => rw [GTermPattern.eval_concrete, hconst] at h; simp [exposes] at h
      | fresh _ => simp [concretesConst] at hc
      | func _ _ => simp [concretesConst] at hc
  | func f ps ih =>
      intro hc h
      have hcs : ∀ q ∈ ps, concretesConst q = true := by
        rw [concretesConst] at hc
        exact concretesConstList_iff.mp hc
      rw [GTermPattern.eval_func] at h
      cases hf : T.argwise f with
      | true =>
          rw [T.argwise_sound f hf, exposes_func_iff] at h
          obtain ⟨j, a, ha, hopn, hexp⟩ := h
          simp only [List.map_map, List.getElem?_map, Option.map_eq_some_iff,
            Function.comp_apply] at ha
          obtain ⟨q, hq, rfl⟩ := ha
          have hqmem := List.mem_of_getElem? hq
          obtain ⟨m, hm, hme⟩ := ih q hqmem (hcs q hqmem) hexp
          refine ⟨m, ?_, hme⟩
          rw [sites, mem_sitesArgs]
          refine ⟨j, q, hq, ?_, hm⟩
          simp only [hf, Bool.not_true, Bool.false_or, Nat.zero_add]
          simpa using hopn
      | false =>
          obtain ⟨t, ht, hexp⟩ := hlaw n f _ h
          obtain ⟨q, hqmem, rfl⟩ := List.mem_map.mp ht
          obtain ⟨m, hm, hme⟩ := ih q hqmem (hcs q hqmem) hexp
          refine ⟨m, ?_, hme⟩
          rw [sites, mem_sitesArgs]
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hqmem
          exact ⟨j, q, hj, by simp [hf], hm⟩

/-- **Strict sites pass exposure up.**  A strict site's exposure is the pattern's. -/
theorem strictSites_sound (T : GTheory Sig) (opn : OpenTable Sig) (ρ : Sig.TermValuation)
    (n : Nat) :
    ∀ p : Sig.GTermPattern, ∀ m ∈ strictSites T.argwise opn p,
      exposes opn n (T.normTerm (ρ m)) = true →
        exposes opn n (T.normTerm (p.eval ρ)) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' => intro m hm h; simp [strictSites] at hm; subst hm; exact h
  | concrete t => intro m hm; simp [strictSites] at hm
  | func f ps ih =>
      intro m hm h
      rw [strictSites] at hm
      split at hm
      · rename_i hf
        rw [mem_strictArgs] at hm
        obtain ⟨j, q, hq, hopn, hmq⟩ := hm
        have hqmem := List.mem_of_getElem? hq
        have hexp := ih q hqmem m hmq h
        rw [GTermPattern.eval_func, T.argwise_sound f hf, exposes_func_iff]
        refine ⟨j, T.normTerm (q.eval ρ), ?_, by simpa using hopn, hexp⟩
        simp [List.getElem?_map, hq]
      · simp at hm


/-! ## The facts the analysis follows -/

/-- The terms through which a fact pattern is followed: an attacker fact's term, and the
positions `P` lists of a protocol fact. -/
def focusArgs (P : List (Sig.FactSym × Nat)) : GFactPattern Sig → List Sig.GTermPattern
  | .KU t | .KD t | .In t | .Out t => [t]
  | .Fr _ => []
  | .ProtoFact s args =>
      (args.zipIdx).filterMap fun (a, j) => if (s, j) ∈ P then some a else none

/-- The same on ground facts. -/
def focusTerms (P : List (Sig.FactSym × Nat)) : GFact Sig → List Sig.GTerm
  | .KU t | .KD t | .In t | .Out t => [t]
  | .Fr _ => []
  | .ProtoFact s args =>
      (args.zipIdx).filterMap fun (a, j) => if (s, j) ∈ P then some a else none

/-- A ground fact the analysis follows exposes `~n` in one of its followed terms. -/
def Focused (opn : OpenTable Sig) (P : List (Sig.FactSym × Nat)) (n : Nat) (f : GFact Sig) :
    Prop :=
  ∃ u ∈ focusTerms P f, exposes opn n u = true

private theorem mem_selected {α β : Type} [DecidableEq β] {l : List α} {s : β}
    {P : List (β × Nat)} {u : α} :
    u ∈ (l.zipIdx).filterMap (fun (a, j) => if (s, j) ∈ P then some a else none) ↔
      ∃ j, l[j]? = some u ∧ (s, j) ∈ P := by
  simp only [List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨a, j, hmem, h⟩
    split at h
    · rename_i hP
      cases h
      exact ⟨j, by simpa using List.mem_zipIdx_iff_getElem?.mp hmem, hP⟩
    · simp at h
  · rintro ⟨j, hj, hP⟩
    exact ⟨u, j, List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj), by simp [hP]⟩

theorem mem_focusTerms_evalT (T : GTheory Sig) (P : List (Sig.FactSym × Nat))
    (F : GFactPattern Sig) (ρ : Sig.TermValuation) {u : Sig.GTerm} :
    u ∈ focusTerms P (F.evalT T ρ) ↔ ∃ q ∈ focusArgs P F, u = T.normTerm (q.eval ρ) := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq]
  cases F with
  | In t | Out t | KD t | KU t =>
      simp [focusTerms, focusArgs, GFactPattern.eval, GFact.mapTerms]
  | Fr t => simp [focusTerms, focusArgs, GFactPattern.eval, GFact.mapTerms]
  | ProtoFact s args =>
      simp only [GFactPattern.eval, GFact.mapTerms, focusTerms, focusArgs, List.map_map,
        mem_selected, List.getElem?_map, Option.map_eq_some_iff, Function.comp_apply]
      constructor
      · rintro ⟨j, ⟨q, hq, rfl⟩, hP⟩
        exact ⟨q, ⟨j, hq, hP⟩, rfl⟩
      · rintro ⟨q, ⟨j, hq, hP⟩, rfl⟩
        exact ⟨j, ⟨q, hq, rfl⟩, hP⟩

/-! ## Classifying sites -/

/-- How a site of a conclusion of a rule is accounted for. -/
inductive SiteKind
  /-- a public name: its value exposes nothing -/
  | pub
  /-- exposed in a followed premise: a back-edge -/
  | backEdge
  /-- the name of an `Fr` premise of a rule other than the registering one -/
  | freshOther
  /-- none of the above: an output the source records -/
  | terminal
  deriving DecidableEq

section Check

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (P : List (Sig.FactSym × Nat))
  (Rs : GLawfulProtocolRule Sig)

/-- The kind of the site `m` of a conclusion of `R`, with `Rs` the rule that consumed the
name. -/
def classify (R : GLawfulProtocolRule Sig) (m : TermMetaId) : SiteKind :=
  if GTermCondition.isConst (.metaVar m) ∈ R.rule.sideConditions then .pub
  else if R.rule.premises.any (fun G =>
      (focusArgs P G).any fun q => decide (m ∈ strictSites argw opn q)) then .backEdge
  else if GFactPattern.Fr (.metaVar m) ∈ R.rule.premises ∧ R ≠ Rs then .freshOther
  else .terminal

/-- Whether a fact pattern is an output. -/
def isOut : GFactPattern Sig → Bool
  | .Out _ => true
  | _ => false

/-- Whether a rule concludes no attacker knowledge. -/
def noKnowledge (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F => match F with
    | .KU _ | .KD _ => false
    | _ => true

/-- Every followed conclusion of `R` has only accounted-for sites; terminal ones only in
outputs of a rule that concludes no attacker knowledge. -/
def ruleCheck (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F =>
    (focusArgs P F).all fun q => concretesConst q &&
      (sites argw opn q).all fun m =>
        classify argw opn P Rs R m != .terminal || (isOut F && noKnowledge R)

/-- **The cover check**, over every rule of the registry. -/
def coverCheck (rules : List (GLawfulProtocolRule Sig)) : Bool :=
  rules.all (ruleCheck argw opn P Rs)

/-- The terminal sites: an output pattern of a rule and its site. -/
def terminalSites (rules : List (GLawfulProtocolRule Sig)) :
    List (GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId) :=
  rules.flatMap fun R => R.rule.conclusions.flatMap fun F => match F with
    | .Out q => (sites argw opn q).filterMap fun m =>
        if classify argw opn P Rs R m = .terminal then some (R, q, m) else none
    | _ => []

end Check

/-- A step the backward analysis stops at: it consumed the name in an `Fr` premise but is
not the registering rule (then fresh-name uniqueness refutes it), or it is an instance of a
terminal site. -/
def TerminalStep (T : GTheory Sig) (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)
    (rules : List (GLawfulProtocolRule Sig)) (n : Nat) (step : GStep Sig) : Prop :=
  (∃ m, GFactPattern.Fr (.metaVar m) ∈ step.lawfulRule.rule.premises ∧ step.lawfulRule ≠ Rs ∧
      exposes opn n (T.normTerm (step.valuation m)) = true)
  ∨ (∃ site ∈ terminalSites argw opn P Rs rules, step.lawfulRule = site.1 ∧
      exposes opn n (T.normTerm (step.valuation site.2.2)) = true)

/-- **One backward step.**  A step of the registry concluding a followed exposing fact is
terminal, or had a followed exposing premise. -/
theorem step_covers (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)
    (hcheck : coverCheck registry.theory.argwise opn P Rs registry.rules = true) (n : Nat)
    (step : GStep Sig) (hrule : step.lawfulRule ∈ registry.rules)
    (hside : step.sideConditionsHold) (hthy : step.theory = registry.theory)
    {f : GFact Sig} (hf : f ∈ step.conclusion) (hfocus : Focused opn P n f) :
    TerminalStep registry.theory registry.theory.argwise opn P Rs registry.rules n step
      ∨ ∃ g ∈ step.premise, Focused opn P n g := by
  set T := registry.theory
  set R := step.lawfulRule
  set ρ := step.valuation
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hf
  obtain ⟨u, hu, hexp⟩ := hfocus
  rw [hthy] at hu
  obtain ⟨q, hq, rfl⟩ := (mem_focusTerms_evalT T P F ρ).mp hu
  have hR := List.all_eq_true.mp hcheck R hrule
  have hRF := List.all_eq_true.mp hR F hF
  have hRq := List.all_eq_true.mp hRF q hq
  simp only [Bool.and_eq_true, List.all_eq_true] at hRq
  obtain ⟨hcc, hsites⟩ := hRq
  obtain ⟨m, hm, hme⟩ := sites_sound T opn hlaw hconst ρ n q hcc hexp
  have hkind := hsites m hm
  cases hk : classify T.argwise opn P Rs R m with
  | pub =>
      exfalso
      simp only [classify] at hk
      split_ifs at hk with hc
      have := hside _ hc
      rw [hthy] at this
      simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at this
      revert hme
      cases hN : T.normTerm (ρ m) with
      | const _ => simp [exposes]
      | fresh _ => rw [hN] at this; simp [GTerm.IsConst] at this
      | func _ _ => rw [hN] at this; simp [GTerm.IsConst] at this
  | backEdge =>
      right
      simp only [classify] at hk
      split_ifs at hk with hc hb
      simp only [List.any_eq_true, decide_eq_true_eq] at hb
      obtain ⟨G, hG, q', hq', hmq'⟩ := hb
      refine ⟨G.evalT step.theory ρ, GStep.mem_premise.mpr ⟨G, hG, rfl⟩, ?_⟩
      refine ⟨T.normTerm (q'.eval ρ), ?_, strictSites_sound T opn ρ n q' m hmq' hme⟩
      rw [hthy]
      exact (mem_focusTerms_evalT T P G ρ).mpr ⟨q', hq', rfl⟩
  | freshOther =>
      left
      left
      simp only [classify] at hk
      split_ifs at hk with hc hb hfr
      exact ⟨m, hfr.1, hfr.2, hme⟩
  | terminal =>
      left
      right
      rw [hk] at hkind
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hkind
      obtain ⟨hout, -⟩ := hkind
      cases F with
      | Out q0 =>
          simp only [focusArgs, List.mem_singleton] at hq
          subst hq
          refine ⟨(R, q, m), ?_, rfl, hme⟩
          simp only [terminalSites, List.mem_flatMap]
          refine ⟨R, hrule, .Out q, hF, ?_⟩
          exact List.mem_filterMap.mpr ⟨m, hm, by simp [hk]⟩
      | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ => simp [isOut] at hout

/-- **The backward analysis**, by strong induction on the trace position: a reachable
followed fact exposing `~n` has a terminal step strictly before, and — unless that step
concluded the fact itself — at least two positions before. -/
theorem exposure_origin (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)
    (hcheck : coverCheck registry.theory.argwise opn P Rs registry.rules = true) (n : Nat)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig},
      GSteps registry initialState (dt.take i) s →
      ∀ {f : GFact Sig}, f ∈ s → Focused opn P n f →
        ∃ p, ∃ hp : p < dt.length, p < i ∧
          TerminalStep registry.theory registry.theory.argwise opn P Rs registry.rules n
            (dt[p]'hp) ∧ (p + 1 < i ∨ f ∈ (dt[p]'hp).conclusion) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s hpre f hf hfocus
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
    have hthy := registry.step_theory htr hp
    rcases step_covers registry opn hlaw hconst P Rs hcheck n (dt[p]'hp) hrule hside hthy
        hconcl hfocus with hterminal | hfollow
    · exact ⟨p, hp, hpi, hterminal, .inr hconcl⟩
    · obtain ⟨g, hgPremise, hgFocus⟩ := hfollow
      obtain ⟨final, hsteps⟩ := htr
      obtain ⟨sBefore, sAfter, hbefore, htransition⟩ := hsteps.decompose hp
      have hgBefore : g ∈ sBefore := htransition.premise_avail g hgPremise
      obtain ⟨q, hq, hqp, hterminal, -⟩ := ih p hpi hbefore hgBefore hgFocus
      exact ⟨q, hq, Nat.lt_trans hqp hpi, hterminal, .inl (by omega)⟩

/-! ## The protocol positions that never carry an exposing value -/

section Clean

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (Rs : GLawfulProtocolRule Sig)
  (rules : List (GLawfulProtocolRule Sig))

/-- Every protocol fact position some rule concludes. -/
def protoPositions : List (Sig.FactSym × Nat) :=
  (rules.flatMap fun R => R.rule.conclusions.flatMap fun F => match F with
    | .ProtoFact s args => (List.range args.length).map (s, ·)
    | _ => []).eraseDups

/-- Every rule concluding the position has only accounted-for, non-terminal sites there,
assuming the positions `P` clean. -/
def positionClean (P : List (Sig.FactSym × Nat)) (sj : Sig.FactSym × Nat) : Bool :=
  rules.all fun R => R.rule.conclusions.all fun F => match F with
    | .ProtoFact s args =>
        if s = sj.1 then
          match args[sj.2]? with
          | some q => concretesConst q &&
              (sites argw opn q).all fun m => classify argw opn P Rs R m != .terminal
          | none => true
        else true
    | _ => true

/-- Drop the positions not clean under the current assumption, until nothing changes. -/
def cleanIter : Nat → List (Sig.FactSym × Nat) → List (Sig.FactSym × Nat)
  | 0, P => P
  | k + 1, P =>
      let P' := P.filter (positionClean argw opn Rs rules P)
      if P'.length = P.length then P else cleanIter k P'

/-- **The clean positions**: the greatest set of protocol fact positions that only ever
receive values exposing no name of `Rs`'s class, as far as the site analysis can tell.
(Untrusted: `coverCheck` re-checks the result.) -/
def cleanPositions : List (Sig.FactSym × Nat) :=
  let all := protoPositions rules
  cleanIter argw opn Rs rules (all.length + 1) all

end Clean

/-! ## The source refinement -/

/-- The rule the context records at `slot` (its first `ruleAt … slot`). -/
def ruleAtSlot? (ctx : Ctx Sig) (slot : TimeMetaId) : Option (GLawfulProtocolRule Sig) :=
  (ctx.filterMap fun c => match c with
    | .ruleAt R s => if s = slot then some R else none
    | _ => none).head?

theorem ruleAtSlot?_mem {ctx : Ctx Sig} {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (h : ruleAtSlot? ctx slot = some R) : Constraint.ruleAt R slot ∈ ctx := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, hcR⟩ := hmem
  cases c with
  | ruleAt R' s =>
      simp only at hcR
      split at hcR
      · rename_i hs
        cases hcR
        rw [hs] at hc
        exact hc
      · simp at hcR
  | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
  | conclusionAt _ _ => simp at hcR

/-- The renaming of a terminal site's pattern into the case: the site's metavariable is the
queried name when the rule pins it fresh, every other metavariable goes above `off`. -/
def siteSubst (t : Sig.GTermPattern) (off : Nat) (pinned : Bool) (m : TermMetaId) :
    TermMetaId → Sig.GTermPattern :=
  fun x => if pinned && decide (x = m) then t else .metaVar ⟨off + x.val⟩

/-- The source case of a terminal site: its output happened earlier. -/
def siteCase (t : Sig.GTermPattern) (off : Nat)
    (site : GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId) : FactSourceCase Sig :=
  let pinned := decide (GTermCondition.isFresh (.metaVar site.2.2) ∈ site.1.rule.sideConditions)
  ⟨s!"{site.1.rule.name} outputs it", [.Out (site.2.1.subst (siteSubst t off pinned site.2.2))]⟩

/-- **The alternatives for `KU(t)`**, when the context pins `t` as a name an honest rule
`Rs` consumed: one case per terminal site of the exposure analysis for `Rs`'s names. -/
def exposureAlternatives (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (t : Sig.GTermPattern) (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match AtomicSources.honestFreshSlot? t ctx with
  | none => none
  | some s =>
    match ruleAtSlot? ctx s with
    | none => none
    | some Rs =>
      let argw := registry.theory.argwise
      let P := cleanPositions argw opn Rs registry.rules
      if coverCheck argw opn P Rs registry.rules then
        some ((terminalSites argw opn P Rs registry.rules).map
          (siteCase t (ctxTermCeil ctx)))
      else none

private theorem evalT_KU (T : GTheory Sig) (k : Sig.GTermPattern) (tv : Sig.TermValuation) :
    (GFactPattern.KU k).evalT T tv = GFact.KU (T.normTerm (k.eval tv)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.mapTerms, GFactPattern.eval]

private theorem evalT_Out (T : GTheory Sig) (k : Sig.GTermPattern) (tv : Sig.TermValuation) :
    (GFactPattern.Out k).evalT T tv = GFact.Out (T.normTerm (k.eval tv)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.mapTerms, GFactPattern.eval]

private theorem evalT_Fr (T : GTheory Sig) (k : Sig.GTermPattern) (tv : Sig.TermValuation) :
    (GFactPattern.Fr k).evalT T tv = GFact.Fr (T.normTerm (k.eval tv)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.mapTerms, GFactPattern.eval]

/-- A normalized value that exposes `~n` and is a fresh name is `~n`. -/
private theorem eq_of_exposes_fresh {opn : OpenTable Sig} {n : Nat} {u : Sig.GTerm}
    (hf : u.IsFresh) (h : exposes opn n u = true) : u = .fresh n := by
  cases u with
  | fresh j => simp [exposes] at h; rw [h]
  | const _ => simp [GTerm.IsFresh] at hf
  | func _ _ => simp [GTerm.IsFresh] at hf

/-- **Soundness of the terminal sites**: if the context pins `t` as a name the rule `Rs`
consumed and the attacker knows it, then — the analysis for `Rs`'s names checking with the
positions `P` — the output of one of the terminal sites happened strictly before. -/
theorem sites_realized (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTermPattern} {ctx : Ctx Sig} {s : TimeMetaId} {Rs : GLawfulProtocolRule Sig}
    (hslot : AtomicSources.honestFreshSlot? t ctx = some s)
    (hRs : ruleAtSlot? ctx s = some Rs) {P : List (Sig.FactSym × Nat)}
    (hcheck : coverCheck registry.theory.argwise opn P Rs registry.rules = true)
    {querySlot : TimeMetaId} (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (hreal : CtxRealized registry dt ctx) :
    ∃ sourceCase ∈ (terminalSites registry.theory.argwise opn P Rs registry.rules).map
        (siteCase t (ctxTermCeil ctx)),
      CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  obtain ⟨tv, iv, henv⟩ := hreal
  -- the queried name
  have huse := AtomicSources.honestFreshUse_of_slot henv hslot
  have hfresh := HonestFreshUse.isFresh hpayload htr huse
  obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm (t.eval tv) = .fresh n := by
    revert hfresh
    cases registry.theory.normTerm (t.eval tv) with
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  -- the registering step consumed it
  obtain ⟨hfr, -⟩ := AtomicSources.honestFreshSlot_mem hslot
  obtain ⟨hslen, hsfr⟩ := henv _ hfr
  have hsfr' : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[iv s]'hslen).premise := by
    have := hsfr
    rw [evalT_Fr, hn] at this
    exact this
  obtain ⟨_, hsrule⟩ := henv _ (ruleAtSlot?_mem hRs)
  -- the attacker knows it
  obtain ⟨st, hpre, hKU⟩ := henv _ hknow
  rw [evalT_KU, hn] at hKU
  have hfocus : Focused opn P n (GFact.KU (.fresh n)) :=
    ⟨.fresh n, by simp [focusTerms], by simp [exposes]⟩
  obtain ⟨p, hp, hpq, hterm, hstrict⟩ :=
    exposure_origin registry opn hlaw hconst _ Rs hcheck n htr (iv querySlot) hpre hKU hfocus
  have hthy := registry.step_theory htr hp
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨sBefore, sAfter, hbefore, htrans⟩ := hsteps.decompose hp
  have hside : (dt[p]'hp).sideConditionsHold := by cases htrans; assumption
  rcases hterm with ⟨m, hmFr, hne, hme⟩ | ⟨site, hsite, hrule, hme⟩
  · -- another rule consumed the name: fresh-name uniqueness
    exfalso
    have hprem : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
        (dt[p]'hp).premise := by
      have := GStep.mem_premise.mpr ⟨_, hmFr, rfl⟩
      rw [hthy, evalT_Fr] at this
      simpa using this
    have hfresh' := reachable_Fr_isFresh registry hpayload hbefore
      (htrans.premise_avail _ hprem)
    have hval := eq_of_exposes_fresh hfresh' hme
    rw [hval] at hprem
    have hlin : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[p]'hp).premise :=
      Multiset.mem_filter.mpr ⟨hprem, by simp [GFact.isPersistent]⟩
    have hps := fresh_consumed_unique hwf htr hfu hp hslen hlin hsfr'
    subst hps
    exact hne hsrule
  · -- a terminal site: its output happened strictly before, and is the case
    obtain ⟨R, q', m⟩ := site
    simp only at hrule hme
    have hsite' := hsite
    simp only [terminalSites, List.mem_flatMap] at hsite'
    obtain ⟨R', hR', F, hF, hmemF⟩ := hsite'
    cases F with
    | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ => simp at hmemF
    | Out q0 =>
    simp only [List.mem_filterMap] at hmemF
    obtain ⟨m', hm', hsm⟩ := hmemF
    split at hsm
    rotate_left
    · simp at hsm
    rename_i hkind
    simp only [Option.some.injEq, Prod.mk.injEq] at hsm
    obtain ⟨rfl, rfl, rfl⟩ := hsm
    -- the rule concludes no attacker knowledge, so the query came later
    have hRcheck := List.all_eq_true.mp hcheck R' hR'
    have hFcheck := List.all_eq_true.mp hRcheck (.Out q0) hF
    have hqcheck := List.all_eq_true.mp hFcheck q0 (by simp [focusArgs])
    simp only [Bool.and_eq_true, List.all_eq_true] at hqcheck
    have hmcheck := hqcheck.2 m' hm'
    rw [hkind] at hmcheck
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hmcheck
    obtain ⟨-, hnok⟩ := hmcheck
    have hlt : p + 1 < iv querySlot := by
      rcases hstrict with h | h
      · exact h
      · exfalso
        obtain ⟨F', hF', hF'eq⟩ := GStep.mem_conclusion.mp h
        rw [hrule] at hF'
        have := List.all_eq_true.mp hnok F' hF'
        cases F' with
        | KU _ => simp at this
        | KD _ =>
            rw [hthy] at hF'eq
            simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
              GFactPattern.eval] at hF'eq
        | In _ | Out _ | Fr _ | ProtoFact _ _ =>
            rw [hthy] at hF'eq
            simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
              GFactPattern.eval] at hF'eq
    -- the case, realized with the site's valuation above the context
    set ρ := (dt[p]'hp).valuation
    set off := ctxTermCeil ctx
    let tv' : Sig.TermValuation := fun x => if off ≤ x.val then ρ ⟨x.val - off⟩ else tv x
    refine ⟨siteCase t off (R', q0, m'), List.mem_map.mpr ⟨_, hsite, rfl⟩, ?_⟩
    have hq : querySlot.val < ctxSlotCeil ctx :=
      slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
    have hagree : ∀ c ∈ ctx, ∀ id ∈ c.termMetas, tv' id = tv id := by
      intro c hc id hid
      have := le_ctxTermCeil_of_mem hc hid
      simp only [tv', show ¬ off ≤ id.val by omega, ↓reduceIte]
    apply FactSourceCase.realized_of_reachable _ tv iv henv hq tv' hagree
    intro F hFmem
    simp only [siteCase, List.mem_singleton] at hFmem
    subst hFmem
    -- the ingredient is the site's output
    have hteval : t.eval tv' = t.eval tv := by
      apply GTermPattern.eval_congr
      intro id hid
      exact hagree _ hknow id (by simpa [Constraint.termMetas, GFactPattern.metas] using hid)
    have hout : (GFactPattern.Out (q0.subst (siteSubst t off
        (decide (GTermCondition.isFresh (.metaVar m') ∈ R'.rule.sideConditions)) m'))).evalT
        registry.theory tv' = GFact.Out (registry.theory.normTerm (q0.eval ρ)) := by
      rw [evalT_Out, GTermPattern.eval_subst]
      congr 1
      apply normEval_congr
      intro x _
      simp only [siteSubst]
      by_cases hx : (decide (GTermCondition.isFresh (.metaVar m') ∈ R'.rule.sideConditions)
          && decide (x = m')) = true
      · simp only [hx, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        obtain ⟨hpin, rfl⟩ := hx
        rw [hteval, hn]
        have hsc := hside _ (by rw [hrule]; exact hpin)
        rw [hthy] at hsc
        simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hsc
        exact (eq_of_exposes_fresh hsc hme).symm
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, GTermPattern.eval_metaVar, tv',
          Nat.le_add_right, Nat.add_sub_cancel_left]
    refine ⟨p + 1, hlt, sAfter, ?_, ?_⟩
    · rw [List.take_succ_eq_append_getElem hp]
      exact GSteps.ext hbefore htrans
    · rw [hout, registry.theory.normFact_eq]
      simp only [GFact.mapTerms, registry.theory.normTerm_idempotent]
      have hmem : GFact.Out (registry.theory.normTerm (q0.eval ρ)) ∈ (dt[p]'hp).conclusion := by
        refine GStep.mem_conclusion.mpr ⟨.Out q0, by rw [hrule]; exact hF, ?_⟩
        rw [hthy, evalT_Out]
      cases htrans with
      | mk ra frame hmemR htheory hside' hpers =>
          refine GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
          exact Multiset.mem_filter.mpr ⟨hmem, by simp [GFact.isPersistent]⟩

/-- **Soundness of the alternatives.** -/
theorem exposureAlternatives_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTermPattern} {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)}
    (hcases : exposureAlternatives registry opn t ctx = some cases)
    {querySlot : TimeMetaId} (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (hreal : CtxRealized registry dt ctx) :
    ∃ sourceCase ∈ cases, CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  simp only [exposureAlternatives] at hcases
  split at hcases
  · simp at hcases
  rename_i s hslot
  split at hcases
  · simp at hcases
  rename_i Rs hRs
  split_ifs at hcases with hcheck
  simp only [Option.some.injEq] at hcases
  subst hcases
  exact sites_realized registry opn hlaw hconst hpayload hwf htr hfu hslot hRs hcheck hknow hreal

/-! ## Precomputed analyses

The analysis depends on the registry and on the rule that consumed the name, not on the
query's context, so a model can compute it once (Tamarin's precomputed sources): one entry
per registering rule, checked by `decide` (`entryValid`) where the model states it. -/

/-- The analysis for the names one rule consumes: its terminal sites. -/
structure ExposureEntry (Sig : GProtocolSignature) where
  rule : GLawfulProtocolRule Sig
  sites : List (GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId)

/-- An entry is the analysis': its check passes, and its sites are the terminal ones. -/
def entryValid (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (rules : List (GLawfulProtocolRule Sig)) (e : ExposureEntry Sig) : Bool :=
  let P := cleanPositions argw opn e.rule rules
  coverCheck argw opn P e.rule rules && decide (e.sites = terminalSites argw opn P e.rule rules)

/-- Compute the table: an entry for every non-attacker rule consuming an `Fr` fact whose
analysis checks. -/
def exposureTable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (rules : List (GLawfulProtocolRule Sig)) : List (ExposureEntry Sig) :=
  (rules.filter fun R => R.rule.premises.any fun F => match F with
    | .Fr _ => true
    | _ => false).filterMap fun R =>
      let P := cleanPositions argw opn R rules
      if coverCheck argw opn P R rules then some ⟨R, terminalSites argw opn P R rules⟩
      else none

/-- The alternatives for `KU(t)` read off a precomputed table. -/
def tableAlternatives (table : List (ExposureEntry Sig)) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match AtomicSources.honestFreshSlot? t ctx with
  | none => none
  | some s =>
    match ruleAtSlot? ctx s with
    | none => none
    | some Rs =>
      -- the name comparison first: cheap, and it fails for every entry but one
      match table.find? (fun e => e.rule.rule.name == Rs.rule.name && decide (e.rule = Rs)) with
      | none => none
      | some e => some (e.sites.map (siteCase t (ctxTermCeil ctx)))

theorem tableAlternatives_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {table : List (ExposureEntry Sig)}
    (htable : table.all (entryValid registry.theory.argwise opn registry.rules) = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTermPattern} {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)}
    (hcases : tableAlternatives table t ctx = some cases)
    {querySlot : TimeMetaId} (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (hreal : CtxRealized registry dt ctx) :
    ∃ sourceCase ∈ cases, CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  simp only [tableAlternatives] at hcases
  split at hcases
  · simp at hcases
  rename_i s hslot
  split at hcases
  · simp at hcases
  rename_i Rs hRs
  split at hcases
  · simp at hcases
  rename_i e he
  simp only [Option.some.injEq] at hcases
  subst hcases
  have hemem := List.mem_of_find?_eq_some he
  have hrule : e.rule = Rs := by
    have := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hvalid := List.all_eq_true.mp htable e hemem
  simp only [entryValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  rw [hrule] at hcheck hsites
  rw [hsites]
  exact sites_realized registry opn hlaw hconst hpayload hwf htr hfu hslot hRs hcheck hknow hreal

/-- **The exposure refinement** for `KU(t)`, from a precomputed table. -/
def tableRefined (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (_hlaw : ExposureLaw registry.theory opn) (_hconst : ConstsFixed registry.theory)
    (_hpayload : registry.freshPayloadCheck = true) (_hwf : registry.frFromFresh)
    (table : List (ExposureEntry Sig))
    (_htable : table.all (entryValid registry.theory.argwise opn registry.rules) = true)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := tableAlternatives table t

/-- The certificate of `tableRefined`. -/
theorem tableRefined_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (table : List (ExposureEntry Sig))
    (htable : table.all (entryValid registry.theory.argwise opn registry.rules) = true)
    (t : Sig.GTermPattern) :
    (tableRefined registry opn hlaw hconst hpayload hwf table htable t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  exact tableAlternatives_sound registry opn hlaw hconst hpayload hwf htable htr hfu hcases
    hknow hreal

/-- **The exposure refinement** for `KU(t)`. -/
def exposureRefined (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (_hlaw : ExposureLaw registry.theory opn) (_hconst : ConstsFixed registry.theory)
    (_hpayload : registry.freshPayloadCheck = true) (_hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := exposureAlternatives registry opn t

/-- The certificate of `exposureRefined`. -/
theorem exposureRefined_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) :
    (exposureRefined registry opn hlaw hconst hpayload hwf t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  exact exposureAlternatives_sound registry opn hlaw hconst hpayload hwf htr hfu hcases hknow
    hreal

/-- Two refinements of one query, the second consulted when the first declines. -/
def _root_.TamaleanCore.RefinedSources.orElse {registry : GRuleRegistry Sig}
    {F : GFactPattern Sig} (r₁ r₂ : RefinedSources registry F) : RefinedSources registry F where
  alternatives := fun ctx => match r₁.alternatives ctx with
    | some cases => some cases
    | none => r₂.alternatives ctx

/-- The certificate of `RefinedSources.orElse`: two sound refinements make a sound one. -/
theorem _root_.TamaleanCore.RefinedSources.orElse_sound {registry : GRuleRegistry Sig}
    {F : GFactPattern Sig} {r₁ r₂ : RefinedSources registry F} (h₁ : r₁.Sound)
    (h₂ : r₂.Sound) : (r₁.orElse r₂).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  dsimp only at hcases
  split at hcases
  · rename_i cases' h
    cases hcases
    exact h₁ htr hfu h hknow hreal
  · exact h₂ htr hfu hcases hknow hreal

/-- A source for every `KU` query: the raw sources, with the given refinement. -/
def kuSources (registry : GRuleRegistry Sig)
    (refined : (t : Sig.GTermPattern) → RefinedSources registry (.KU t)) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    { registry.rawSources (GFactPattern.KU t) with refined := some (refined t) }

/-- The certificate of `kuSources`, for refinements that are all sound. -/
theorem kuSources_sound (registry : GRuleRegistry Sig)
    {refined : (t : Sig.GTermPattern) → RefinedSources registry (.KU t)}
    (h : ∀ t, (refined t).Sound) : (kuSources registry refined).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined (h _)

/-- **The exposure source**: every `KU` query, refined when the context pins its term as a
name an honest rule consumed and the analysis succeeds; otherwise the raw sources. -/
def exposureSources (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (exposureRefined registry opn hlaw hconst hpayload hwf t) }

/-- The certificate of `exposureSources`. -/
theorem exposureSources_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh) :
    (exposureSources registry opn hlaw hconst hpayload hwf).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (exposureRefined_sound registry opn hlaw hconst hpayload hwf _)

/-- **The exposure source** from a precomputed table. -/
def tableSources (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (table : List (ExposureEntry Sig))
    (htable : table.all (entryValid registry.theory.argwise opn registry.rules) = true) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (tableRefined registry opn hlaw hconst hpayload hwf table htable t) }

/-- The certificate of `tableSources`. -/
theorem tableSources_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (table : List (ExposureEntry Sig))
    (htable : table.all (entryValid registry.theory.argwise opn registry.rules) = true) :
    (tableSources registry opn hlaw hconst hpayload hwf table htable).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (tableRefined_sound registry opn hlaw hconst hpayload hwf table htable _)

/-! ## A name with no terminal site

When the analysis for the names a rule consumes finds no terminal site at all, it proves more
than a source: such a name is never exposed in any fact the analysis follows, in any reachable
state.  In particular the attacker never knows (`KU` or `KD`) a term exposing it.  This is the
knowledge invariant a hand proof of key secrecy would establish by induction over the
attacker's rules; here it is read off a table entry with no sites. -/

/-- **No terminal site, no exposure.**  If the cover check for `Rs` passes and finds no
terminal site, a name consumed by an `Rs` step is exposed in no followed fact of any reachable
state. -/
theorem exposure_secret (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {P : List (Sig.FactSym × Nat)} {Rs : GLawfulProtocolRule Sig}
    (hcheck : coverCheck registry.theory.argwise opn P Rs registry.rules = true)
    (hnone : terminalSites registry.theory.argwise opn P Rs registry.rules = [])
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {j n : Nat} (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = Rs)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {f : GFact Sig} (hf : f ∈ s) : ¬ Focused opn P n f := by
  intro hfocus
  obtain ⟨p, hp, -, hterm, -⟩ :=
    exposure_origin registry opn hlaw hconst P Rs hcheck n htr i hpre hf hfocus
  rcases hterm with ⟨m, hmFr, hne, hme⟩ | ⟨site, hsite, -⟩
  · -- another rule consumed the name: fresh-name uniqueness
    have hthy := registry.step_theory htr hp
    have htr' := htr
    obtain ⟨_final, hsteps⟩ := htr'
    obtain ⟨sBefore, _sAfter, hbefore, htrans⟩ := hsteps.decompose hp
    have hprem : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
        (dt[p]'hp).premise := by
      have := GStep.mem_premise.mpr ⟨_, hmFr, rfl⟩
      rw [hthy, evalT_Fr] at this
      simpa using this
    have hfresh := reachable_Fr_isFresh registry hpayload hbefore
      (htrans.premise_avail _ hprem)
    rw [eq_of_exposes_fresh hfresh hme] at hprem
    have hps := fresh_consumed_unique hwf htr hfu hp hj
      (Multiset.mem_filter.mpr ⟨hprem, by simp [GFact.isPersistent]⟩)
      (Multiset.mem_filter.mpr ⟨hfr, by simp [GFact.isPersistent]⟩)
    subst hps
    exact hne hrule
  · rw [hnone] at hsite
    cases hsite

/-- **A table entry with no sites is a secrecy invariant**: the attacker never knows, by
construction or deconstruction, a term exposing a name that the entry's rule consumed. -/
theorem entry_secret (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {table : List (ExposureEntry Sig)}
    (htable : table.all (entryValid registry.theory.argwise opn registry.rules) = true)
    {e : ExposureEntry Sig} (he : e ∈ table) (hnone : e.sites = [])
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {j n : Nat} (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = e.rule)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {t : Sig.GTerm} (ht : exposes opn n t = true) :
    GFact.KU t ∉ s ∧ GFact.KD t ∉ s := by
  have hvalid := List.all_eq_true.mp htable e he
  simp only [entryValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  rw [hnone] at hsites
  have key := fun {f : GFact Sig} (hf : f ∈ s) =>
    exposure_secret registry opn hlaw hconst hpayload hwf hcheck hsites.symm htr hfu
      hj hrule hfr i hpre hf
  exact ⟨fun hK => key hK ⟨t, by simp [focusTerms], ht⟩,
    fun hK => key hK ⟨t, by simp [focusTerms], ht⟩⟩

end TamaleanCore.Exposure
