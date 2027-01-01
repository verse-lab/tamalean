module

public import Tamalean.Metatheory.SplitAttacker.Model
public import Tamalean.Metatheory.SymbolRenaming.Syntax
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Engine.SplitAttacker.Sharing
import Tamalean.Metatheory.Theory.FreshSubstSound

/-!
# A model's layers, from constructor sharing

Given constructor sharing and each layer's own check (`SharesOnlyConstructors`, `LayersOk`,
`Tamalean/Engine/SplitAttacker/Sharing.lean`), the destructor and ground equations of the model's
theories, renamed into a signature along a map with a left inverse (a generated model's numbered
twin), form the destructor layer (`destructorsOf`, `groundRulesOf`, `heads_of_layers`), each of
them is a destructor equation or a ground one (`wellKinded_of_layers`), and a base rewrite theory
that moves only base theories' symbols leaves the layer alone (`disjointFrom_of_layers`).  A model
decides only the pairs and the checks that involve a theory other than a builtin
(`sharesOnlyConstructors_of_coded`, `layersOk_of_coded`), and that its base moves only base
theories' symbols (`movesOnlyBaseB`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.SplitAttacker
open Tamalean.Engine Tamalean.Engine.SplitAttacker

/-! ## Symbols and renaming -/

section Rename

variable {TSig T₂ : GTermSignature}

theorem symbolsOfList_eq (ps : List (GTermPattern TSig)) :
    symbolsOfList ps = ps.flatMap symbolsOf := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [symbolsOfList, ih]

@[simp] theorem symbolsOf_func (f : TSig.FunSym) (ps : List (GTermPattern TSig)) :
    symbolsOf (.func f ps) = f :: ps.flatMap symbolsOf := by
  simp [symbolsOf, symbolsOfList_eq]

theorem symbolsOf_rename (ρ : TSig.FunSym → T₂.FunSym) (p : GTermPattern TSig) :
    symbolsOf (p.rename ρ) = (symbolsOf p).map ρ := by
  induction p using GTerm.induction with
  | metaVar x => simp [symbolsOf]
  | fresh n => simp [symbolsOf]
  | const s => simp [symbolsOf]
  | func f args ih =>
    simp only [GTerm.rename_func, symbolsOf_func, List.flatMap_map, List.map_cons,
      List.map_flatMap]
    exact congrArg _ (List.flatMap_congr ih)

theorem patConstructor_of_symbols {isOpaque hasRule : TSig.FunSym → Bool} (p : GTermPattern TSig)
    (h : ∀ g ∈ symbolsOf p, isOpaque g = true ∧ hasRule g = false) :
    patConstructor isOpaque hasRule p = true := by
  induction p using GTerm.induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [symbolsOf_func, List.mem_cons, List.mem_flatMap, forall_eq_or_imp] at h
    simp only [patConstructor, h.1.1, h.1.2, Bool.not_false, Bool.true_and]
    exact patConstructorList_iff.mpr fun a ha => ih a ha fun g hg => h.2 g ⟨a, ha, hg⟩

theorem patAvoids_symbols {heads : TSig.FunSym → Bool} {p : GTermPattern TSig}
    (h : patAvoids heads p = true) : ∀ g ∈ symbolsOf p, heads g = false := by
  induction p using GTerm.induction with
  | metaVar x => simp [symbolsOf]
  | fresh n => simp [symbolsOf]
  | const s => simp [symbolsOf]
  | func f args ih =>
    simp only [patAvoids, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [symbolsOf_func, List.mem_cons, List.mem_flatMap, forall_eq_or_imp]
    exact ⟨h.1, fun g ⟨a, ha, hg⟩ => ih a ha (patAvoidsList_iff.mp h.2 a ha) g hg⟩

theorem freshFree_rename (ρ : TSig.FunSym → T₂.FunSym) (p : GTermPattern TSig) :
    (p.rename ρ).freshFree = p.freshFree := by
  induction p using GTerm.induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [GTerm.rename_func, GTerm.freshFree_func, List.all_map]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp_apply]
    exact forall₂_congr fun a ha => by rw [ih a ha]

/-- The rule with each symbol `f` replaced by `ρ f`. -/
def renameRule (ρ : TSig.FunSym → T₂.FunSym) (r : GRewriteRule TSig) : GRewriteRule T₂ :=
  ⟨ρ r.head, GTerm.renameList ρ r.args, r.rhs.rename ρ⟩

theorem ruleOf?_rename (ρ : TSig.FunSym → T₂.FunSym) (e : GTermPattern TSig × GTermPattern TSig) :
    ruleOf? (e.1.rename ρ, e.2.rename ρ) = (ruleOf? e).map (renameRule ρ) := by
  rcases e with ⟨l, r⟩
  cases l <;> rfl

theorem rhsAdmitted_rename (ρ : TSig.FunSym → T₂.FunSym) (r : GRewriteRule TSig) :
    (renameRule ρ r).rhsAdmitted = r.rhsAdmitted := by
  rcases r with ⟨f, args, rhs⟩
  cases rhs with
  | metaVar x =>
    have h := GTerm.metas_rename ρ (.func f args)
    simp only [GTerm.rename_func, GTermPattern.metas_func] at h
    simp [renameRule, GRewriteRule.rhsAdmitted, GRewriteRule.rhsIsArgVar,
      GRewriteRule.publicGround, h]
  | fresh n => rfl
  | const s => rfl
  | func c ps => cases ps <;> rfl

theorem freshFreeList_rename (ρ : TSig.FunSym → T₂.FunSym) (r : GRewriteRule TSig) :
    GTerm.freshFreeList (renameRule ρ r).args = GTerm.freshFreeList r.args := by
  simp only [renameRule, GTerm.freshFreeList_eq, GTerm.renameList_eq, List.all_map,
    Function.comp_def, freshFree_rename]

theorem ruleOf?_eq_some {e : GTermPattern TSig × GTermPattern TSig} {r : GRewriteRule TSig}
    (h : ruleOf? e = some r) : e = (.func r.head r.args, r.rhs) := by
  rcases e with ⟨l, rhs⟩
  cases l <;> simp [ruleOf?] at h
  cases h; rfl

theorem constructorOnly_of_symbols [Destructors TSig] (p : GTermPattern TSig)
    (h : ∀ g ∈ symbolsOf p, TSig.isDestructor g = false) : p.constructorOnly = true := by
  induction p using GTerm.induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [symbolsOf_func, List.mem_cons, List.mem_flatMap, forall_eq_or_imp] at h
    simp only [GTermPattern.constructorOnly_func, h.1, Bool.not_false, Bool.true_and,
      List.all_eq_true]
    exact fun a ha => ih a ha fun g hg => h.2 g ⟨a, ha, hg⟩

theorem occursIn_metaVar {x} {p : GTermPattern TSig} (h : x ∈ p.metas) :
    (GTerm.metaVar x : GTermPattern TSig).occursIn p = true := by
  induction p using GTerm.induction with
  | metaVar y =>
    simp only [GTermPattern.metas_metaVar, List.mem_singleton] at h
    subst h
    simp [GTermPattern.occursIn]
  | fresh n => simp [GTerm.metas] at h
  | const s => simp [GTerm.metas] at h
  | func f args ih =>
    simp only [GTermPattern.metas_func, List.mem_flatMap] at h
    obtain ⟨a, ha, hx⟩ := h
    have hl : ∀ ps : List (GTermPattern TSig), a ∈ ps →
        GTermPattern.occursInList (.metaVar x) ps = true := by
      intro ps hps
      induction ps with
      | nil => cases hps
      | cons p ps ihps =>
        rcases List.mem_cons.mp hps with rfl | hps
        · simp [GTermPattern.occursInList, ih a ha hx]
        · simp [GTermPattern.occursInList, ihps hps]
    simp [GTermPattern.occursIn, hl args ha]

end Rename

/-! ## A layer on its own -/

section Layer

variable {T : Theory}

/-- A rule of a layer: its head is a defined symbol of the layer; every symbol of its arguments
and right-hand side is a symbol of the layer that the layer does not define. -/
theorem theoryRules_facts (hL : inDestructorLayer T = true) (hok : layerOk T = true)
    {r : GRewriteRule (Decl.tsig T.decls)} (hr : r ∈ rewriteRulesOf T) :
    r.head.1 ∈ definedDecls T ∧ ∀ g ∈ symbolsOfList r.args ++ symbolsOf r.rhs,
      g.1 ∈ sharingDecls T ∧ g.1 ∉ definedDecls T := by
  simp only [layerOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨-, havoid⟩, -⟩ := hok
  refine ⟨by simp only [definedDecls, hL, ↓reduceIte]; exact List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
  intro g hg
  obtain ⟨e, he, hre⟩ := List.mem_filterMap.mp hr
  rw [ruleOf?_eq_some hre] at he
  refine ⟨?_, ?_⟩
  · simp only [sharingDecls, hL, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨_, he, List.mem_map.mpr ⟨g, ?_, rfl⟩⟩
    show g ∈ symbolsOf (.func r.head r.args) ++ symbolsOf r.rhs
    rw [symbolsOf_func, ← symbolsOfList_eq]
    rcases List.mem_append.mp hg with h | h
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
    · exact List.mem_append_right _ h
  · simp only [definedDecls, hL, ↓reduceIte, List.mem_map]
    rintro ⟨r', hr', hrg⟩
    have hav := havoid r hr
    have hfalse : (rewriteRulesOf T).any (·.head == g) = false := by
      rcases List.mem_append.mp hg with hg | hg
      · rw [symbolsOfList_eq] at hg
        obtain ⟨p, hp, hg⟩ := List.mem_flatMap.mp hg
        exact patAvoids_symbols (patAvoidsList_iff.mp hav.1 p hp) g hg
      · exact patAvoids_symbols hav.2 g hg
    have : (rewriteRulesOf T).any (·.head == g) = true :=
      List.any_eq_true.mpr ⟨r', hr', beq_iff_eq.mpr (Subtype.ext hrg)⟩
    rw [hfalse] at this
    cases this

theorem definedDecls_sub (hL : inDestructorLayer T = true) {d : Decl}
    (hd : d ∈ definedDecls T) : d ∈ sharingDecls T := by
  have hd' := hd
  simp only [definedDecls, hL, ↓reduceIte, List.mem_map] at hd'
  obtain ⟨r, hr, rfl⟩ := hd'
  obtain ⟨e, he, hre⟩ := List.mem_filterMap.mp hr
  rw [ruleOf?_eq_some hre] at he
  simp only [sharingDecls, hL, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨_, he, List.mem_map.mpr ⟨r.head, by simp, rfl⟩⟩

end Layer

/-! ## Sharing -/

private theorem pairwise_of_mem_ne {α : Type _} {R : α → α → Prop} {a b : α} :
    ∀ {l : List α}, l.Pairwise R → a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | _ :: _, .cons h hl, ha, hb, hne => by
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact .inl (h _ hb')
    · exact .inr (h _ ha')
    · exact pairwise_of_mem_ne hl ha' hb' hne

theorem not_mem_of_definesNoneOf {A B : Theory} (h : definesNoneOf A B = true) {d : Decl}
    (hA : d ∈ definedDecls A) : d ∉ sharingDecls B := fun hB => by
  have := List.all_eq_true.mp h d hA
  simp [hB] at this

/-- Under constructor sharing, a defined symbol of a theory of the list is a symbol of no other. -/
theorem eq_of_sharing {ts : List Theory} (hs : SharesOnlyConstructors ts) {T T' : Theory}
    (hT : T ∈ ts) (hT' : T' ∈ ts) {d : Decl} (hd : d ∈ definedDecls T)
    (hd' : d ∈ sharingDecls T') : T = T' := by
  refine Classical.byContradiction fun hne => ?_
  rcases pairwise_of_mem_ne hs hT hT' hne with h | h
  · exact not_mem_of_definesNoneOf h.1 hd hd'
  · exact not_mem_of_definesNoneOf h.2 hd hd'

/-! ## The layer rules of the theories in a signature -/

variable {FA : FASig} {theories : List Theory} {Sig : GProtocolSignature}
  {m : SigMap (Model.sig theories FA) Sig} {m' : SigMap Sig (Model.sig theories FA)}
  {ts : List (TheoryImage Sig)}

/-- The theories' destructor equations: their layers' equations of the destructor shape. -/
def destructorEquations (ts : List (TheoryImage Sig)) : Equations Sig.toGTermSignature :=
  (layerEquations ts).filter isDestructorShape

/-- The theories' layers' equations, as rules. -/
def layerRules (ts : List (TheoryImage Sig)) : List (GRewriteRule Sig.toGTermSignature) :=
  (layerEquations ts).filterMap ruleOf?

theorem layerRules_eq (hts : images ((Interpretation.embed theories FA).rename m) = ts) :
    layerRules ts = theories.attach.flatMap fun ⟨T, hT⟩ =>
      if inDestructorLayer T then
        (rewriteRulesOf T).map (renameRule (m.comp (Theory.embed FA hT)).fn)
      else [] := by
  subst hts
  simp only [layerRules, layerEquations, images, List.flatMap_map, List.filterMap_flatMap]
  refine List.flatMap_congr fun ⟨T, hT⟩ _ => ?_
  split
  · simp only [Equations.rename, List.filterMap_map, rewriteRulesOf, List.map_filterMap]
    exact List.filterMap_congr rfl fun e _ => ruleOf?_rename _ e
  · rfl

/-- A layer rule of the theories is a layer's rule, renamed into the signature. -/
theorem mem_layerRules (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    {r : GRewriteRule Sig.toGTermSignature} (hr : r ∈ layerRules ts) :
    ∃ T, ∃ hT : T ∈ theories, inDestructorLayer T = true ∧
      ∃ r₀ ∈ rewriteRulesOf T, r = renameRule (m.comp (Theory.embed FA hT)).fn r₀ := by
  rw [layerRules_eq hts] at hr
  obtain ⟨⟨T, hT⟩, -, hr⟩ := List.mem_flatMap.mp hr
  by_cases hL : inDestructorLayer T = true
  · simp only [hL, ↓reduceIte, List.mem_map] at hr
    obtain ⟨r₀, hr₀, rfl⟩ := hr
    exact ⟨T, hT, hL, r₀, hr₀, rfl⟩
  · simp [hL] at hr

theorem symbols_renameRule {TSig T₂ : GTermSignature} (ρ : TSig.FunSym → T₂.FunSym)
    (r₀ : GRewriteRule TSig) :
    symbolsOfList (renameRule ρ r₀).args ++ symbolsOf (renameRule ρ r₀).rhs =
      (symbolsOfList r₀.args ++ symbolsOf r₀.rhs).map ρ := by
  simp only [renameRule, symbolsOfList_eq, GTerm.renameList_eq, List.flatMap_map,
    symbolsOf_rename, List.map_append, List.map_flatMap]

theorem layerRules_rhsAdmitted (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    (hl : LayersOk theories) : ∀ r ∈ layerRules ts, r.rhsAdmitted = true := by
  intro r hr
  obtain ⟨T, hT, hL, r₀, hr₀, rfl⟩ := mem_layerRules hts hr
  have hok := hl T hT hL
  simp only [layerOk, Bool.and_eq_true, List.all_eq_true] at hok
  rw [rhsAdmitted_rename]
  exact hok.1.1.1.1 r₀ hr₀

theorem layerRules_freshFree (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    (hl : LayersOk theories) : ∀ r ∈ layerRules ts, GTerm.freshFreeList r.args = true := by
  intro r hr
  obtain ⟨T, hT, hL, r₀, hr₀, rfl⟩ := mem_layerRules hts hr
  have hok := hl T hT hL
  simp only [layerOk, Bool.and_eq_true, List.all_eq_true] at hok
  rw [freshFreeList_rename]
  exact hok.1.1.2 r₀ hr₀

theorem layerRules_wellFormed (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    (hl : LayersOk theories) :
    ∀ r ∈ layerRules ts, (GTerm.func r.head r.args : GTermPattern _).wellFormed = true := by
  intro r hr
  obtain ⟨T, hT, hL, r₀, hr₀, rfl⟩ := mem_layerRules hts hr
  have hok := hl T hT hL
  simp only [layerOk, Bool.and_eq_true, List.all_eq_true] at hok
  have h := GTerm.wellFormed_rename _ (m.comp (Theory.embed FA hT)).fn_arity
    (GTerm.func r₀.head r₀.args : GTermPattern _)
  simp only [GTerm.rename_func] at h
  simpa only [renameRule, GTerm.renameList_eq, h] using hok.2 r₀ hr₀

/-- A theory's symbol renamed into the signature and back is its declaration. -/
theorem back_comp (hm : m'.LeftInv m) {T : Theory} (hT : T ∈ theories)
    (g : (Decl.tsig T.decls).FunSym) : (m'.fn ((m.comp (Theory.embed FA hT)).fn g)).1 = g.1 :=
  congrArg Subtype.val (hm.fn ((Theory.embed FA hT).fn g))

/-- **The layers' rules have distinct heads**: within a layer by its own check, across two by
sharing. -/
theorem layerRules_heads (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    (hm : m'.LeftInv m) (hs : SharesOnlyConstructors theories) (hl : LayersOk theories) :
    (layerRules ts).Pairwise fun a b => a.head ≠ b.head := by
  rw [layerRules_eq hts, List.pairwise_flatMap]
  refine ⟨fun ⟨T, hT⟩ _ => ?_, ?_⟩
  · dsimp only
    by_cases hL : inDestructorLayer T = true
    · have hok := hl T hT hL
      simp only [layerOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      simp only [hL, ↓reduceIte, List.pairwise_map]
      refine hok.1.1.1.2.imp ?_
      intro a b hne heq
      exact hne (Subtype.ext ((back_comp hm hT a.head).symm.trans
        ((congrArg (fun g => (m'.fn g).1) heq).trans (back_comp hm hT b.head))))
    · simp [hL]
  · have hs' := List.pairwise_map.mp ((List.attach_map_subtype_val theories).symm ▸ hs)
    refine hs'.imp fun {x y} hxy a ha b hb heq => ?_
    obtain ⟨T, hT⟩ := x
    obtain ⟨T', hT'⟩ := y
    have mem : ∀ {U : Theory} (hU : U ∈ theories) {c},
        c ∈ (if inDestructorLayer U then
              (rewriteRulesOf U).map (renameRule (m.comp (Theory.embed FA hU)).fn)
            else []) → inDestructorLayer U = true ∧ (m'.fn c.head).1 ∈ definedDecls U := by
      intro U hU c hc
      by_cases hL : inDestructorLayer U = true
      · simp only [hL, ↓reduceIte, List.mem_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        refine ⟨hL, ?_⟩
        show (m'.fn ((m.comp (Theory.embed FA hU)).fn c₀.head)).1 ∈ definedDecls U
        rw [back_comp hm hU]
        exact (theoryRules_facts hL (hl U hU hL) hc₀).1
      · simp [hL] at hc
    obtain ⟨-, ha⟩ := mem hT ha
    obtain ⟨hL', hb⟩ := mem hT' hb
    rw [← heq] at hb
    exact not_mem_of_definesNoneOf hxy.1 ha (definedDecls_sub hL' hb)

/-- A symbol of a theory of the list that the theory does not define heads no layer rule. -/
theorem head_ne_of_layers (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    (hm : m'.LeftInv m) (hs : SharesOnlyConstructors theories) (hl : LayersOk theories)
    {T : Theory} (hT : T ∈ theories) {g : (Model.sig theories FA).FunSym}
    (hs₁ : g.1 ∈ sharingDecls T) (hs₂ : g.1 ∉ definedDecls T)
    {r : GRewriteRule Sig.toGTermSignature} (hr : r ∈ layerRules ts) : r.head ≠ m.fn g := by
  intro hhead
  obtain ⟨T', hT', hL', r₀, hr₀, rfl⟩ := mem_layerRules hts hr
  have hd := (theoryRules_facts hL' (hl T' hT' hL') hr₀).1
  have hg : r₀.head.1 = g.1 :=
    (back_comp hm hT' r₀.head).symm.trans (congrArg (fun f => (m'.fn f).1) hhead |>.trans
      (congrArg Subtype.val (hm.fn g)))
  rw [hg] at hd
  have := eq_of_sharing hs hT' hT hd hs₁
  subst this
  exact hs₂ hd

/-! ## The destructor layer of the theories -/

theorem destructorRules_sub {ds : List (GRewriteRule Sig.toGTermSignature)}
    (hd : ds = (destructorEquations ts).filterMap ruleOf?) : ds.Sublist (layerRules ts) :=
  hd ▸ List.filter_sublist.filterMap _

theorem groundRules_sub {gs : List (GRewriteRule Sig.toGTermSignature)}
    (hg : gs = (groundEquations ts).filterMap ruleOf?) : gs.Sublist (layerRules ts) :=
  hg ▸ List.filter_sublist.filterMap _

/-- **The theories' destructor equations, as the destructor layer.**  `rules` is the frontend's
literal list, which the kernel identifies with the theories'. -/
@[instance_reducible] def destructorsOf
    (hts : images ((Interpretation.embed theories FA).rename m) = ts) (hm : m'.LeftInv m)
    (hs : SharesOnlyConstructors theories) (hl : LayersOk theories)
    (rules : List (GRewriteRule Sig.toGTermSignature))
    (hr : rules = (destructorEquations ts).filterMap ruleOf? := by rfl) :
    DestructorRules Sig.toGTermSignature where
  rules := rules
  rhs_admitted r h := layerRules_rhsAdmitted hts hl r ((destructorRules_sub hr).subset h)
  heads_nodup := (layerRules_heads hts hm hs hl).sublist (destructorRules_sub hr)
  args_freshFree r h := layerRules_freshFree hts hl r ((destructorRules_sub hr).subset h)

/-- **The theories' ground equations, as ground rules.**  `rules` is the frontend's literal
list. -/
def groundRulesOf (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    (hm : m'.LeftInv m) (hs : SharesOnlyConstructors theories) (hl : LayersOk theories)
    (rules : List (GRewriteRule Sig.toGTermSignature))
    (hr : rules = (groundEquations ts).filterMap ruleOf? := by rfl) :
    GroundRules Sig.toGTermSignature where
  rules := rules
  rhs_ground r h := by
    subst hr
    obtain ⟨e, he, hre⟩ := List.mem_filterMap.mp h
    have hg := (List.mem_filter.mp he).2
    rw [ruleOf?_eq_some hre] at hg
    revert hg
    rcases r with ⟨f, args, rhs⟩
    rcases rhs with _ | _ | _ | ⟨c, _ | _⟩ <;> simp [isGround, GRewriteRule.publicGround]
  heads_nodup := (layerRules_heads hts hm hs hl).sublist (groundRules_sub hr)
  args_freshFree r h := layerRules_freshFree hts hl r ((groundRules_sub hr).subset h)

/-- The destructor rules and the ground ones have distinct heads. -/
theorem heads_of_layers {hts : images ((Interpretation.embed theories FA).rename m) = ts}
    {hm : m'.LeftInv m} {hs : SharesOnlyConstructors theories} {hl : LayersOk theories}
    {ds gs : List (GRewriteRule Sig.toGTermSignature)}
    {hd : ds = (destructorEquations ts).filterMap ruleOf?}
    {hg : gs = (groundEquations ts).filterMap ruleOf?} :
    ((destructorsOf hts hm hs hl ds hd).rules ++ (groundRulesOf hts hm hs hl gs hg).rules).Pairwise
      fun a b => a.head ≠ b.head := by
  have hall := layerRules_heads hts hm hs hl
  refine List.pairwise_append.mpr ⟨(destructorsOf hts hm hs hl ds hd).heads_nodup,
    (groundRulesOf hts hm hs hl gs hg).heads_nodup, fun a ha b hb => ?_⟩
  have hne : a ≠ b := by
    rintro rfl
    subst hd hg
    obtain ⟨e, he, hre⟩ := List.mem_filterMap.mp ha
    obtain ⟨e', he', hre'⟩ := List.mem_filterMap.mp hb
    have hd := (List.mem_filter.mp he).2
    have hg := (List.mem_filter.mp he').2
    rw [ruleOf?_eq_some hre] at hd
    rw [ruleOf?_eq_some hre'] at hg
    revert hd hg
    rcases a with ⟨f, args, rhs⟩
    rcases rhs with _ | _ | _ | ⟨c, _ | _⟩ <;> simp [isGround, isDestructorShape]
  rcases pairwise_of_mem_ne hall ((destructorRules_sub hd).subset ha)
    ((groundRules_sub hg).subset hb) hne with h | h
  · exact h
  · exact fun heq => h heq.symm

theorem destructorsOf_sub {hts : images ((Interpretation.embed theories FA).rename m) = ts}
    {hm : m'.LeftInv m} {hs : SharesOnlyConstructors theories} {hl : LayersOk theories}
    {ds : List (GRewriteRule Sig.toGTermSignature)}
    {hd : ds = (destructorEquations ts).filterMap ruleOf?} :
    ∀ r ∈ (destructorsOf hts hm hs hl ds hd).rules, r ∈ layerRules ts :=
  fun _ h => (destructorRules_sub hd).subset h

theorem destructorsOf_rules {hts : images ((Interpretation.embed theories FA).rename m) = ts}
    {hm : m'.LeftInv m} {hs : SharesOnlyConstructors theories} {hl : LayersOk theories}
    {ds : List (GRewriteRule Sig.toGTermSignature)}
    {hd : ds = (destructorEquations ts).filterMap ruleOf?} :
    (destructorsOf hts hm hs hl ds hd).rules = (destructorEquations ts).filterMap ruleOf? := hd

theorem addGround_sub {hts : images ((Interpretation.embed theories FA).rename m) = ts}
    {hm : m'.LeftInv m} {hs : SharesOnlyConstructors theories} {hl : LayersOk theories}
    {ds gs : List (GRewriteRule Sig.toGTermSignature)}
    {hd : ds = (destructorEquations ts).filterMap ruleOf?}
    {hg : gs = (groundEquations ts).filterMap ruleOf?} {h} :
    ∀ r ∈ ((destructorsOf hts hm hs hl ds hd).addGround
      (groundRulesOf hts hm hs hl gs hg) h).rules, r ∈ layerRules ts :=
  fun _ h => (List.mem_append.mp h).elim
    (fun h => (destructorRules_sub hd).subset h) (fun h => (groundRules_sub hg).subset h)

/-! ## Every layer equation is of a kind the split attacker represents -/

/-- A layer equation of the theories is a layer's equation, renamed into the signature. -/
theorem mem_layerEquations (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    {e : GTermPattern Sig.toGTermSignature × GTermPattern Sig.toGTermSignature}
    (he : e ∈ layerEquations ts) :
    ∃ T, ∃ hT : T ∈ theories, inDestructorLayer T = true ∧ ∃ e₀ ∈ T.equations,
      e = (e₀.1.rename (m.comp (Theory.embed FA hT)).fn,
        e₀.2.rename (m.comp (Theory.embed FA hT)).fn) := by
  subst hts
  simp only [layerEquations, images, List.flatMap_map, List.mem_flatMap] at he
  obtain ⟨⟨T, hT⟩, -, he⟩ := he
  by_cases hL : inDestructorLayer T = true
  · simp only [hL, ↓reduceIte, Equations.rename, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact ⟨T, hT, hL, e₀, he₀, rfl⟩
  · simp [hL] at he

/-- **Every layer equation is a destructor equation or a ground one** (`wellKinded`), for the
destructors of the theories' destructor equations: by the layers' checks and sharing. -/
theorem wellKinded_of_layers (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    (hm : m'.LeftInv m) (hs : SharesOnlyConstructors theories) (hl : LayersOk theories)
    [D : DestructorRules Sig.toGTermSignature]
    (hD : D.rules = (destructorEquations ts).filterMap ruleOf?) : wellKinded ts = true := by
  rw [wellKinded, List.all_eq_true]
  intro e he
  obtain ⟨T, hT, hL, ⟨l, r⟩, he₀, rfl⟩ := mem_layerEquations hts he
  have hkind := List.all_eq_true.mp hL (l, r) he₀
  -- a ground equation stays one
  by_cases hg : isGround (l, r) = true
  · refine Bool.or_eq_true_iff.mpr (.inr ?_)
    revert hg
    rcases l with _ | _ | _ | ⟨f, args⟩ <;> rcases r with _ | _ | _ | ⟨c, _ | _⟩ <;>
      simp [isGround, GTerm.rename_func]
  simp only [hg, Bool.or_false] at hkind
  -- a destructor equation `f(args) = x`
  rcases l with _ | _ | _ | ⟨f, args⟩ <;> rcases r with x | _ | _ | _ <;>
    simp only [isDestructorShape, Bool.false_eq_true] at hkind
  refine Bool.or_eq_true_iff.mpr (.inl ?_)
  let ρ := (m.comp (Theory.embed FA hT)).fn
  have hr₀ : (⟨f, args, .metaVar x⟩ : GRewriteRule _) ∈ rewriteRulesOf T :=
    List.mem_filterMap.mpr ⟨_, he₀, rfl⟩
  let rr := renameRule ρ ⟨f, args, .metaVar x⟩
  have hrr : ruleOf? ((GTerm.func f args).rename ρ, (GTerm.metaVar x).rename ρ) = some rr :=
    ruleOf?_rename ρ (GTerm.func f args, GTerm.metaVar x)
  have hrrL : rr ∈ layerRules ts := List.mem_filterMap.mpr ⟨_, he, hrr⟩
  have hrrD : rr ∈ D.rules := by
    rw [hD]
    exact List.mem_filterMap.mpr ⟨_, List.mem_filter.mpr ⟨he, rfl⟩, hrr⟩
  have hDL : ∀ r' ∈ D.rules, r' ∈ layerRules ts := fun r' h =>
    (destructorRules_sub hD).subset h
  have hArg : rr.rhsIsArgVar = true := by
    have h := layerRules_rhsAdmitted hts hl rr hrrL
    simpa [GRewriteRule.rhsAdmitted, GRewriteRule.publicGround, rr, renameRule] using h
  have hwf := layerRules_wellFormed hts hl rr hrrL
  simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at hwf
  have hsyms := (theoryRules_facts hL (hl T hT hL) hr₀).2
  have hvalid : rr.valid = true := by
    simp only [GRewriteRule.valid, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨⟨?_, hwf.1⟩, ?_⟩, hwf.2⟩, rfl⟩, rfl⟩, .inl ?_⟩
    · exact List.any_eq_true.mpr ⟨rr, hrrD, by simp [hArg]⟩
    · refine List.all_eq_true.mpr fun a ha => constructorOnly_of_symbols a fun g hg => ?_
      have hg' : g ∈ symbolsOfList rr.args ++ symbolsOf rr.rhs := by
        rw [symbolsOfList_eq]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hg⟩)
      rw [symbols_renameRule, List.mem_map] at hg'
      obtain ⟨g₀, hg₀, rfl⟩ := hg'
      refine Bool.of_not_eq_true fun hd => ?_
      obtain ⟨r', hr', hhead⟩ := List.any_eq_true.mp hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead
      exact head_ne_of_layers hts hm hs hl hT (g := (Theory.embed FA hT).fn g₀)
        (hsyms g₀ hg₀).1 (hsyms g₀ hg₀).2 (hDL r' hr') hhead.1
    · have hx : x ∈ GTerm.metasList rr.args := of_decide_eq_true hArg
      rw [GTermPattern.metasList_eq, List.mem_flatMap] at hx
      obtain ⟨a, ha, hx⟩ := hx
      exact List.any_eq_true.mpr ⟨a, ha, occursIn_metaVar hx⟩
  change (destructorRule? (.func (ρ f) (GTerm.renameList ρ args), .metaVar x)).isSome = true
  have hv : (⟨ρ f, GTerm.renameList ρ args, .metaVar x⟩ : GRewriteRule _).valid = true :=
    hvalid
  simp only [destructorRule?, hv, dite_true, Option.isSome_some]

/-! ## The base theory leaves the layers alone -/

variable (m) in
/-- **A base rewrite theory moves only base theories' symbols.** -/
def MovesOnlyBase (R : RTheory Sig.toGTermSignature) : Prop :=
  ∀ f : (Model.sig theories FA).FunSym, R.isOpaque (m.fn f) = false →
    ∃ T ∈ theories, inDestructorLayer T = false ∧ f.1 ∈ T.decls

variable (m') in
/-- The check of `MovesOnlyBase`, over the signature's symbols: each one the rewrite theory moves
is, read back along `m'`, a base theory's declaration. -/
def movesOnlyBaseB (R : RTheory Sig.toGTermSignature) : Bool :=
  Sig.funSymbols.all fun g =>
    R.isOpaque g || (baseTheories theories).any (·.decls.contains (m'.fn g).1)

theorem movesOnlyBase_of_check (hm : m'.LeftInv m) {R : RTheory Sig.toGTermSignature}
    (h : movesOnlyBaseB m' R = true) : MovesOnlyBase m R := by
  intro f hf
  have := List.all_eq_true.mp h (m.fn f) (Sig.funSymbols_complete _)
  simp only [hf, Bool.false_or, List.any_eq_true, List.contains_iff_mem, hm.fn f] at this
  obtain ⟨T, hT, hd⟩ := this
  simp only [baseTheories, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hT
  exact ⟨T, hT.1, hT.2, hd⟩

/-- **The base theory leaves the layers alone**: a destructor layer of the theories' layer rules
is foreign to a base rewrite theory that moves only base theories' symbols. -/
theorem disjointFrom_of_layers (hts : images ((Interpretation.embed theories FA).rename m) = ts)
    (hm : m'.LeftInv m) (hs : SharesOnlyConstructors theories) (hl : LayersOk theories)
    {D : DestructorRules Sig.toGTermSignature} (hD : ∀ r ∈ D.rules, r ∈ layerRules ts)
    {R : RTheory Sig.toGTermSignature} (hR : MovesOnlyBase m R) :
    D.DisjointFrom R := by
  -- a symbol of a layer that the layer does not define is opaque and has no rule
  have sym : ∀ {T}, T ∈ theories → inDestructorLayer T = true →
      ∀ g : (Model.sig theories FA).FunSym, g.1 ∈ sharingDecls T → g.1 ∉ definedDecls T →
        R.isOpaque (m.fn g) = true ∧ (D.ruleFor (m.fn g)).isSome = false := by
    intro T hT hL g hs₁ hs₂
    refine ⟨?_, ?_⟩
    · refine Bool.of_not_eq_false fun hg => ?_
      obtain ⟨T', hT', hL', hd⟩ := hR g hg
      have hdef : g.1 ∈ definedDecls T' := by simpa [definedDecls, hL'] using hd
      have := eq_of_sharing hs hT' hT hdef hs₁
      subst this
      rw [hL] at hL'
      cases hL'
    · cases hr' : D.ruleFor (m.fn g) with
      | none => rfl
      | some r' =>
      exfalso
      obtain ⟨hr'D, hhead⟩ := DestructorRules.ruleFor_some D hr'
      exact head_ne_of_layers hts hm hs hl hT hs₁ hs₂ (hD r' hr'D) hhead
  have cons : ∀ r ∈ D.rules, ∀ p, (∀ g ∈ symbolsOf p, g ∈ symbolsOfList r.args ++ symbolsOf r.rhs) →
      patConstructor R.isOpaque (fun g => (D.ruleFor g).isSome) p = true := by
    intro r hr p hp
    obtain ⟨T, hT, hL, r₀, hr₀, rfl⟩ := mem_layerRules hts (hD r hr)
    have hsyms := (theoryRules_facts hL (hl T hT hL) hr₀).2
    refine patConstructor_of_symbols p fun g hg => ?_
    have hg' := hp g hg
    rw [symbols_renameRule, List.mem_map] at hg'
    obtain ⟨g₀, hg₀, rfl⟩ := hg'
    exact sym hT hL ((Theory.embed FA hT).fn g₀) (hsyms g₀ hg₀).1 (hsyms g₀ hg₀).2
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨T, hT, hL, r₀, hr₀, rfl⟩ := mem_layerRules hts (hD r hr)
    have hhead := (theoryRules_facts hL (hl T hT hL) hr₀).1
    refine Bool.of_not_eq_false fun hg => ?_
    obtain ⟨T', hT', hL', hd⟩ := hR ((Theory.embed FA hT).fn r₀.head) hg
    have hd : r₀.head.1 ∈ T'.decls := hd
    have := eq_of_sharing hs hT hT' hhead (by simpa [sharingDecls, hL'] using hd)
    subst this
    rw [hL] at hL'
    cases hL'
  · refine patConstructorList_iff.mpr fun p hp => cons r hr p fun g hg => ?_
    rw [symbolsOfList_eq]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hg⟩)
  · exact cons r hr r.rhs fun g hg => List.mem_append_right _ hg

end Tamalean.Metatheory.SplitAttacker
