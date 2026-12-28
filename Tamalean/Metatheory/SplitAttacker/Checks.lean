module

public import Tamalean.Metatheory.SplitAttacker.Model
public import Tamalean.Metatheory.Textbook.Requirements
public import Tamalean.Metatheory.ModuloE.EquationsSound
public import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant

/-!
# The checks a model's split attacker passes, proved once

The frontend used to decide these per model by `decide +kernel`; they hold of every model's split
registry:

* **the textbook check** (`TextbookAttacker.okB`, the `ok` field of `TextbookRequirements`): every
  rule of the split registry is derived from the textbook attacker by constructions and at most
  one equation (`okB_registry`).  The general form, `okB_of_split`, holds of every registry built
  the standard way: the default attacker for some destructor equations, theory symbols and union
  symbols, then rules of protocol role;
* **the protocol split** (`KnowledgeInvariant.ProtocolSplit`): the registry is the default attacker
  followed by the model's protocol rules (`protocolSplit`);
* **the constructor-only flag**: proved in `SplitAttacker.registry` itself;
* **the union laws**, for a model without a union builtin (`unionLaws_of_unions_nil`).

**The order of the equations.**  The normalizer's rewrite theory lists the base theories'
equations, then the destructor equations, then the ground ones; a model lists its theories'
equations in its own order.  Given the per-model kind check (`wellKinded`), the layers have the
same members in both (`mem_equations_iff`, `mem_layerEquations_iff`), and where the base rewrite
theory's equations prove what the base theories' prove (`equationalEq_baseEquations_of_impl`), a
normalizer for one is one for the other (`isNormalizingFor_equations`).  So the carrier's
certificate, proved over the engine's order, serves the model's equations.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.SplitAttacker
open Tamalean.Engine

open Tamalean.Metatheory.TextbookAttacker Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Engine.SplitAttacker (isLayer)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The textbook check of a split registry -/

/-- A premise is built from the premises. -/
theorem builtFrom_of_mem {prems : List Sig.GTermPattern} {p : Sig.GTermPattern}
    (h : p ∈ prems) : builtFrom prems p = true := by
  cases p with
  | func f args => rw [builtFrom_func]; simp [h]
  | metaVar m => simp [builtFrom, h]
  | fresh n => simp [builtFrom, h]
  | const c => simp [builtFrom, h]

/-- An application at its arity whose arguments are built is built. -/
theorem builtFrom_app {prems : List Sig.GTermPattern} {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (hlen : args.length = Sig.funArity f)
    (h : ∀ a ∈ args, builtFrom prems a = true) : builtFrom prems (.func f args) = true := by
  rw [builtFrom_func]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact .inr ⟨hlen, h⟩

/-- A member of a list is the element at `i` or a member of the list without it. -/
theorem eq_or_mem_eraseIdx {α : Type} {as : List α} {a t : α} {i : Nat} (ha : a ∈ as)
    (ht : as[i]? = some t) : a = t ∨ a ∈ as.eraseIdx i := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp ha
  by_cases hni : n = i
  · subst hni; rw [ht] at hn; exact .inl (Option.some.inj hn).symm
  · exact .inr (List.mem_eraseIdx_iff_getElem?.mpr ⟨n, hni, hn⟩)

/-- **Tamarin's walk keeps what it met**: every rule it emits below a node with arguments `as`
lists the premises met above as keys, and builds every argument from its own premises. -/
theorem walk_built {rhs : Sig.GTermPattern} :
    ∀ (pos : List Nat) (uprems : List Sig.GTermPattern) (funs pd : String)
      (as : List Sig.GTermPattern),
      pos ∈ AttackerRules.positionsList rhs 0 as → (∀ a ∈ as, a.wellFormed = true) →
      ∀ d ∈ AttackerRules.destructionWalk Sig rhs uprems funs pd as pos,
        (∀ u ∈ uprems, u ∈ d.keys) ∧ ∀ a ∈ as, builtFrom (d.carrier :: d.keys) a = true := by
  intro pos
  induction pos with
  | nil => intro _ _ _ _ _ _ d hd; simp [AttackerRules.destructionWalk] at hd
  | cons i rest ih =>
      intro uprems funs pd as hpos hwf d hd
      obtain ⟨i', rest', a, hpeq, -, ha', hrest⟩ := AttackerRules.mem_positionsList hpos
      obtain ⟨rfl, rfl⟩ := List.cons.inj hpeq
      rw [Nat.sub_zero] at ha'
      rw [AttackerRules.destructionWalk] at hd
      split at hd
      · simp at hd
      · rename_i hne
        rw [ha'] at hd
        rcases List.mem_append.mp hd with hd | hd
        · split at hd
          · rw [List.mem_singleton] at hd
            subst hd
            refine ⟨fun u hu => List.mem_append_left _ hu, fun b hb => ?_⟩
            rcases eq_or_mem_eraseIdx hb ha' with rfl | hb
            · exact builtFrom_of_mem List.mem_cons_self
            · exact builtFrom_of_mem (List.mem_cons_of_mem _ (List.mem_append_right _ hb))
          · simp at hd
        · split at hd
          · rename_i g bs _
            have hrne : rest ≠ [] := by
              intro h; rw [h] at hne; exact hne rfl
            have hwfa := hwf _ (List.mem_of_getElem? ha')
            simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq,
              List.all_eq_true] at hwfa
            obtain ⟨hk, hb⟩ := ih _ _ _ bs (AttackerRules.positions_func hrest hrne) hwfa.2 d hd
            refine ⟨fun u hu => hk u (List.mem_append_left _ hu), fun b hb' => ?_⟩
            rcases eq_or_mem_eraseIdx hb' ha' with rfl | hb'
            · exact builtFrom_app hwfa.1 hb
            · exact builtFrom_of_mem (List.mem_cons_of_mem _ (hk _ (List.mem_append_right _ hb')))
          · simp at hd

/-- **A destruction rule below the root rebuilds the equation's left-hand side** from its
premises. -/
theorem pathDestructions_built {rule : GRewriteRule Sig.toGTermSignature}
    (hv : rule.valid = true) {d : AttackerRules.Destruction Sig}
    (hd : d ∈ AttackerRules.pathDestructions Sig rule) :
    builtFrom (d.carrier :: d.keys) (.func rule.head rule.args) = true := by
  simp only [GRewriteRule.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨-, harity⟩, -⟩, hwf⟩, -⟩, -⟩, -⟩ := hv
  rw [AttackerRules.pathDestructions] at hd
  split at hd
  · simp at hd
  · split at hd
    · -- below the root
      rw [AttackerRules.deeperDestructions, List.mem_flatMap] at hd
      obtain ⟨pos, hpos, hd⟩ := hd
      obtain ⟨i, rest, a, rfl, -, ha, hrest⟩ := AttackerRules.mem_positionsList hpos
      rw [Nat.sub_zero] at ha
      simp only [ha] at hd
      split at hd
      · rename_i g bs heq
        cases heq
        by_cases hr : rest = []
        · subst hr; simp [AttackerRules.destructionWalk] at hd
        · have hwfa := hwf _ (List.mem_of_getElem? ha)
          simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq,
            List.all_eq_true] at hwfa
          obtain ⟨hk, hb⟩ := walk_built rest _ _ _ bs (AttackerRules.positions_func hrest hr)
            hwfa.2 d hd
          refine builtFrom_app harity fun x hx => ?_
          rcases eq_or_mem_eraseIdx hx ha with rfl | hx
          · exact builtFrom_app hwfa.1 hb
          · exact builtFrom_of_mem (List.mem_cons_of_mem _ (hk _ hx))
      · simp at hd
    · -- every rule
      rw [AttackerRules.destructions, List.mem_flatMap] at hd
      obtain ⟨pos, hpos, hd⟩ := hd
      exact builtFrom_app harity (walk_built pos [] _ _ _ hpos hwf d hd).2

/-- The terms of a rule's knowledge premises, for premises that are all knowledge. -/
theorem filterMap_kd_ku (args : List Sig.GTermPattern) (P : Sig.GTermPattern → Prop)
    [DecidablePred P] :
    (args.map fun a => if P a then (GFactPattern.KD a) else .KU a).filterMap knowledgeTerm
      = args := by
  induction args with
  | nil => rfl
  | cons a as ih =>
      by_cases h : P a <;> simp_all [knowledgeTerm]

/-- **Every destruction rule of an axiom is derived**, modulo equations that contain the axiom's
equation. -/
theorem derivedB_kdRulesOf {E : Equations Sig.toGTermSignature}
    {ax : GLawfulRewriteRule Sig.toGTermSignature} (hE : eqOf ax.rule ∈ E)
    {lr : GLawfulProtocolRule Sig} (h : lr ∈ AttackerRules.kdRulesOf Sig ax) :
    derivedB E lr = true := by
  have hv := ax.valid
  rcases AttackerRules.mem_kdRulesOf Sig h with ⟨-, rfl⟩ | ⟨d, hd, hr, -⟩
  · -- the outermost rule: its premises are the axiom's arguments
    have harity : ax.rule.args.length = Sig.funArity ax.rule.head := by
      simp only [GRewriteRule.valid, Bool.and_eq_true, beq_iff_eq] at hv
      exact hv.1.1.1.1.1.2
    simp only [derivedB, AttackerRules.kdApply, AttackerRules.kdApplyRule, List.isEmpty_nil,
      List.all_nil, Bool.true_and, List.all_map, List.all_cons, Bool.and_true,
      filterMap_kd_ku, Bool.and_eq_true, List.all_eq_true, Function.comp_apply]
    refine ⟨fun a _ => by split <;> rfl, ?_⟩
    simp only [knowledgeTerm, derivable, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    exact .inr ⟨eqOf ax.rule, hE, rfl,
      builtFrom_app harity fun a ha => builtFrom_of_mem ha⟩
  · -- a rule below the root
    rw [derivedB, hr]
    simp only [AttackerRules.kdRule, List.isEmpty_nil, List.all_nil, Bool.true_and,
      List.all_cons, List.all_map, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
      Function.comp_apply, List.filterMap_cons, List.filterMap_map]
    refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_⟩
    have hk : List.filterMap (knowledgeTerm ∘ GFactPattern.KU) d.keys = d.keys := by
      simp [Function.comp_def, knowledgeTerm]
    simp only [knowledgeTerm, derivable, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq]
    exact .inr ⟨eqOf ax.rule, hE, rfl, by simpa [eqOf] using pathDestructions_built hv hd⟩

/-- A construction rule is derived. -/
theorem derivedB_kuApply {E : Equations Sig.toGTermSignature} (f : Sig.FunSym) :
    derivedB E (AttackerRules.kuApplyLawful Sig f) = true := by
  simp only [derivedB, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule,
    List.isEmpty_nil, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, List.all_map,
    Bool.and_eq_true, List.all_eq_true, Function.comp_apply, List.filterMap_map]
  refine ⟨⟨rfl, fun _ _ => rfl⟩, ?_⟩
  simp only [knowledgeTerm, derivable, Bool.or_eq_true]
  refine .inl (builtFrom_app (by simp) fun a ha => builtFrom_of_mem ?_)
  simpa [Function.comp_def] using ha

/-- A theory deconstruction is derived. -/
theorem derivedB_kdTheory {E : Equations Sig.toGTermSignature} {lr : GLawfulProtocolRule Sig}
    {f : Sig.FunSym} {i : Nat} (hr : lr.rule = AttackerRules.kdTheoryRule Sig f i) :
    derivedB E lr = true := by
  rw [derivedB, hr]
  simp only [AttackerRules.kdTheoryRule, List.isEmpty_nil, Bool.true_and, List.all_nil,
    List.all_cons, Bool.and_true, List.all_map, Bool.and_eq_true, List.all_eq_true,
    Function.comp_apply]
  refine ⟨fun k _ => by split <;> rfl, ?_⟩
  simp only [knowledgeTerm, derivable, Bool.or_eq_true]
  refine .inl (builtFrom_app (by simp) fun a ha => builtFrom_of_mem ?_)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_filterMap]
  refine ⟨if k = i then .KD (.metaVar ⟨k⟩) else .KU (.metaVar ⟨k⟩),
    List.mem_map.mpr ⟨k, hk, rfl⟩, ?_⟩
  split <;> rfl

/-- The rule-by-rule check passes on a rule that is derived. -/
theorem ruleOkB_of_derived {E : Equations Sig.toGTermSignature}
    {us : List (Theories.Multiset.Symbols Sig.toGTermSignature)} {lr : GLawfulProtocolRule Sig}
    (h : derivedB E lr = true) : ruleOkB E us lr = true := by
  simp [ruleOkB, h]

/-- **The textbook check holds of every split registry**: the default attacker for some axioms,
theory symbols and union symbols, then rules of protocol role, against equations that contain
the axioms' equations, with every union symbol a union of the equations. -/
theorem okB_of_split (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    {E : Equations Sig.toGTermSignature}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys us : List Sig.FunSym}
    {ps : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys us ++ ps)
    (hrole : ∀ lr ∈ ps, lr.role = .protocol)
    (hE : ∀ ax ∈ axioms, eqOf ax.rule ∈ E)
    (hu : ∀ u ∈ us, ∃ S ∈ ModuloTheory.unions registry, S.mun = u) :
    okB registry E = true := by
  have hmem : ∀ lr ∈ defaultAttackerRules Sig axioms thys us, lr ∈ registry.rules :=
    fun lr h => hrules ▸ List.mem_append_left _ h
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hmem _ (by simp [defaultAttackerRules]), hmem _ (by simp [defaultAttackerRules])⟩,
    hmem _ (by simp [defaultAttackerRules])⟩, hmem _ (by simp [defaultAttackerRules])⟩,
    hmem _ (by simp [defaultAttackerRules])⟩, hmem _ (by simp [defaultAttackerRules])⟩, ?_⟩, ?_⟩
  · -- a construction rule for every constructor
    intro f _
    cases hf : Sig.isDestructor f
    · simp only [Bool.false_or, decide_eq_true_eq]
      refine hmem _ ?_
      simp only [defaultAttackerRules, List.mem_append]
      refine .inl (.inl (.inl (.inr ?_)))
      rw [AttackerRules.kuApplyRules, List.mem_map]
      exact ⟨⟨f, List.mem_filter.mpr ⟨Sig.funSymbols_complete f, by simp [hf]⟩⟩,
        List.mem_attach _ _, rfl⟩
    · rfl
  · -- every rule has a counterpart
    intro lr hlr
    rw [hrules, List.mem_append] at hlr
    rcases hlr with hlr | hlr
    · simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hlr
      rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
      · rcases hlr with h | h | h | h | h | h <;> subst h
        · simp [ruleOkB]
        · exact ruleOkB_of_derived (by
            simp [derivedB, AttackerRules.coerce, knowledgeTerm, logsKU, derivable, builtFrom,
              GTermPattern.x])
        · simp [ruleOkB]
        · simp [ruleOkB]
        · simp [ruleOkB]
        · simp [ruleOkB]
      · rw [AttackerRules.kuApplyRules, List.mem_map] at hlr
        obtain ⟨⟨f, -⟩, -, rfl⟩ := hlr
        exact ruleOkB_of_derived (derivedB_kuApply f)
      · obtain ⟨ax, hax, h⟩ := AttackerRules.mem_kdApplyRules Sig hlr
        exact ruleOkB_of_derived (derivedB_kdRulesOf (hE ax hax) h)
      · obtain ⟨f, -, -, i, -, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hlr
        exact ruleOkB_of_derived (derivedB_kdTheory hr)
      · obtain ⟨f, hf, -, -, hr, -⟩ := AttackerRules.mem_kdUnionRules Sig hlr
        obtain ⟨S, hS, rfl⟩ := hu f hf
        have h1 : unionOf? lr = some S.mun := unionOf?_of_rule hr
        have h2 : unionRuleB (ModuloTheory.unions registry) lr = true := by
          simp only [unionRuleB, h1, List.any_eq_true, decide_eq_true_eq]
          exact ⟨S, hS, rfl⟩
        simp [ruleOkB, h2]
    · simp [ruleOkB, hrole lr hlr]

/-! ## Equations that prove the same equalities -/

/-- Two lists with the same members prove the same equalities. -/
theorem equationalEq_iff_of_mem {TSig : GTermSignature} {E E' : Equations TSig}
    (h : ∀ e, e ∈ E ↔ e ∈ E') (s t : GTerm TSig) :
    EquationalEq E s t ↔ EquationalEq E' s t :=
  ⟨EquationalEq.mono fun e he => (h e).mp he, EquationalEq.mono fun e he => (h e).mpr he⟩

/-- Two lists that prove the same equalities prove the same with further equations `B`. -/
theorem equationalEq_append_iff {TSig : GTermSignature} {A A' B : Equations TSig}
    (h : ∀ s t, EquationalEq A s t ↔ EquationalEq A' s t) (s t : GTerm TSig) :
    EquationalEq (A ++ B) s t ↔ EquationalEq (A' ++ B) s t := by
  have key : ∀ {A A' : Equations TSig}, (∀ s t, EquationalEq A s t → EquationalEq A' s t) →
      ∀ {s t}, EquationalEq (A ++ B) s t → EquationalEq (A' ++ B) s t := fun hA =>
    EquationalEq.of_instances fun _ _ he tv => by
      rcases List.mem_append.mp he with ha | hb
      · exact EquationalEq.mono (List.subset_append_left _ _) (hA _ _ (.equation ha tv))
      · exact .equation (List.mem_append_right _ hb) tv
  exact ⟨key fun s t => (h s t).mp, key fun s t => (h s t).mpr⟩

/-! ## The checks of a model's split registry -/

section Model

variable {FA : FASig} (M : DYModel FA)

/-- A member of the model's equations, as its theory's equation. -/
theorem mem_equations_iff_exists
    (e : GTermPattern (Model.sig M.theories FA).toGTermSignature ×
      GTermPattern (Model.sig M.theories FA).toGTermSignature) :
    e ∈ M.equations ↔ ∃ T, ∃ hT : T ∈ M.theories, e ∈ T.equations.rename (Theory.embed FA hT).fn := by
  change e ∈ M.theories.attach.flatMap (fun p => p.1.equations.rename (Theory.embed FA p.2).fn) ↔ _
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]

/-- **A model's equations are its base theories' and its layers'.** -/
theorem mem_equations_iff
    (e : GTermPattern (Model.sig M.theories FA).toGTermSignature ×
      GTermPattern (Model.sig M.theories FA).toGTermSignature) :
    e ∈ M.equations ↔ e ∈ baseEquations M ∨ e ∈ layerEquations M := by
  rw [mem_equations_iff_exists]
  simp only [baseEquations, layerEquations, List.mem_flatMap, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨T, hT, he⟩
    cases hl : isLayer T
    · exact .inl ⟨T, hT, by simpa [hl] using he⟩
    · exact .inr ⟨T, hT, by simpa [hl] using he⟩
  · rintro (⟨T, hT, he⟩ | ⟨T, hT, he⟩) <;> refine ⟨T, hT, ?_⟩ <;> split at he <;> simp_all

/-- **With one base theory `T`, the base equations are `T`'s.** -/
theorem mem_baseEquations_of_eq {T : Theory} (hb : baseTheories M = [T])
    (e : GTermPattern (Model.sig M.theories FA).toGTermSignature ×
      GTermPattern (Model.sig M.theories FA).toGTermSignature) :
    e ∈ baseEquations M ↔
      e ∈ T.equations.rename (Theory.embed FA (mem_of_baseTheories_eq M hb)).fn := by
  have hmem : ∀ T', T' ∈ M.theories → isLayer T' = false → T' = T := fun T' h hl => by
    have : T' ∈ baseTheories M := List.mem_filter.2 ⟨h, by simp [hl]⟩
    rw [hb] at this
    exact List.mem_singleton.1 this
  simp only [baseEquations, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨T', hT', he⟩
    cases hl : isLayer T'
    · obtain rfl := hmem T' hT' hl
      simpa [hl] using he
    · simp [hl] at he
  · intro he
    have hl : isLayer T = false := by
      have : T ∈ baseTheories M := by rw [hb]; exact List.mem_singleton_self T
      simpa using (List.mem_filter.1 this).2
    exact ⟨T, mem_of_baseTheories_eq M hb, by simpa [hl] using he⟩

/-- **With one base theory `T`, the base equations prove what its implementation's prove**, at
`T`'s symbols in the model. -/
theorem equationalEq_baseEquations_of_impl {T : Theory} {Symbols : GTermSignature → Type}
    [EquationalTheory Symbols] [TheoryImpl T Symbols] (hb : baseTheories M = [T])
    (s t : (Model.sig M.theories FA).GTerm) :
    EquationalEq (baseEquations M) s t ↔
      EquationalEq (EquationalTheory.equations (TheoryImpl.symbolsIn (T := T) FA
        (mem_of_baseTheories_eq M hb))) s t :=
  (equationalEq_iff_of_mem (mem_baseEquations_of_eq M hb) s t).trans
    (TheoryImpl.equations_symbolsIn _ _ s t)

variable [Destructors (Model.sig M.theories FA).toGTermSignature]

/-- **The textbook check holds of every model's split registry**, with no hypothesis. -/
theorem okB_registry [RegistryCarrier (registry M)] [LawfulCarrier (registry M)] :
    okB (registry M) M.equations = true :=
  okB_of_split (registry M) rfl (fun lr h => by
      have := List.all_eq_true.mp M.protocol_wf lr h
      simpa using this)
    (fun ax hax => by
      obtain ⟨e, he, hr⟩ := List.mem_filterMap.mp hax
      rw [eqOf_destructorRule? hr]
      exact (mem_equations_iff M e).mpr (.inr he))
    (fun u hu => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hu
      exact ⟨T, hT, rfl⟩)

/-- Without a union the union laws hold. -/
theorem unionLaws_of_unions_nil [RegistryCarrier (registry M)] [LawfulCarrier (registry M)]
    (h : unions M = []) : UnionLaws (registry M) := .inl h

/-- The registry's shape, proved once, given the engine's check of the model's protocol rules
(`protocolConstructorOnly`), which a model decides. -/
theorem protocolSplit [RegistryCarrier (registry M)] (hco : protocolConstructorOnly M = true) :
    KnowledgeInvariant.ProtocolSplit (registry M) (destructorRules M) M.protocolRules
      (theorySymbols M) (unionSymbols M) :=
  ⟨rfl, fun R h => ⟨by simpa using List.all_eq_true.mp M.protocol_wf R h,
    List.all_eq_true.mp hco R h⟩⟩

/-- **The layer equations in the engine's order have the model's members**, given the per-model
kind check: the normalizer's rewrite theory lists its destructor equations before its ground
ones. -/
theorem mem_layerEquations_iff (h : wellKinded M = true)
    (e : GTermPattern (Model.sig M.theories FA).toGTermSignature ×
      GTermPattern (Model.sig M.theories FA).toGTermSignature) :
    e ∈ layerEquations M ↔ e ∈ (destructorRules M).map (eqOf ·.rule) ++ groundEquations M := by
  constructor
  · intro he
    have hk := List.all_eq_true.mp h e he
    rcases Bool.or_eq_true_iff.mp hk with hd | hg
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hd
      refine List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_filterMap.mpr ⟨e, he, hr⟩, ?_⟩)
      exact eqOf_destructorRule? hr
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨he, hg⟩)
  · intro he
    rcases List.mem_append.mp he with hd | hg
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
      obtain ⟨e', he', hr'⟩ := List.mem_filterMap.mp hr
      rw [eqOf_destructorRule? hr']
      exact he'
    · exact (List.mem_filter.mp hg).1

/-- **The carrier's certificate, in the engine's order, is one for the model's equations**, so
the base rewrite theory's equations (`base`) need only prove what the base theories' prove. -/
theorem isNormalizingFor_equations (h : wellKinded M = true)
    {base : Equations (Model.sig M.theories FA).toGTermSignature}
    (hbase : ∀ s t, EquationalEq base s t ↔ EquationalEq (baseEquations M) s t)
    {N : (Model.sig M.theories FA).GTerm → (Model.sig M.theories FA).GTerm}
    (hN : IsNormalizingFor (base ++
      ((destructorRules M).map (eqOf ·.rule) ++ groundEquations M)) N) :
    IsNormalizingFor M.equations N := by
  have hmem : ∀ e, e ∈ baseEquations M ++
      ((destructorRules M).map (eqOf ·.rule) ++ groundEquations M) ↔ e ∈ M.equations := by
    intro e
    rw [mem_equations_iff, List.mem_append, mem_layerEquations_iff M h e]
  intro s t
  rw [← equationalEq_iff_of_mem hmem, ← equationalEq_append_iff hbase]
  exact hN s t

end Model

end Tamalean.Metatheory.SplitAttacker
