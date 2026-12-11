module

public import Tamalean.Core.Search.SearchConcrete
public import Tamalean.Core.Search.Invariant.Replacements
import Tamalean.Core.Search.MatchModuloShapes
import Tamalean.Core.Search.MatchedForm
import Tamalean.Core.Search.VariableCarry
public import Tamalean.Core.Theory.NamesKept
import Tamalean.Core.Search.GuardsMatch
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Search.UniversalsHold
import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Search.GuardsApart
import Tamalean.Core.Search.SearchInstances
import Tamalean.Core.Proof.Matching.UnifySound
import Tamalean.Core.Search.OccursStops

/-!
# The search's moves take their data's metavariables from the context

Six reductions carry data of their own (`Reduction.dataMetas`): the bindings of an instance, the
term an equation of a group is solved for, the two atoms a split of an equation in a group makes
equal or apart, the term of a change of variables in a group, the two sides of the root of an
equation in a group, and the two sides of a split by variants.  Every other reduction builds its
cases from patterns of the context, of the registry's rules and tables, of its graph sources, and
from names it takes from the supply.  This file shows that the data the search supplies mention
only metavariables the context has free (`Constraint.freeMetas`), at every move it takes
(`dataMetas_of_mem_acceptedMoves`) and at every substitution of a round, as the search builds its
data from the context:

* the saturation binds a guard's variables to parts of the context's observations, of their
  values after its definitions, and, over a carrier matched modulo the theory, of the normal forms
  of these, whose metavariables are the patterns' (`Carries.mem_metas`, where normalization invents
  no name, `GTheory.NamesKept`); an equation guard is matched against its other side, whose
  binders are bound by then and whose other metavariables are free in the universal
  (`dataMetas_of_saturationMove?`);
* the solution of an equation in a group is the normal form of a quotient of the equation's sides
  (`dataMetas_of_mem_groupEquationMoves`);
* the two atoms split into equal or apart are atoms of the sides of an equation of the context
  after its definitions, two applications the context marks irreducible among them
  (`dataMetas_of_mem_groupAtomMoves`);
* a change of variables supplies a power of a metavariable of the equation it works on, and a
  root that metavariable and a product of powers of atoms of the normal form of a quotient of the
  equation's sides (`linearMove_dataMetas`, `dataMetas_of_nameTermMove?`);
* a split by variants splits the sides of an equation of the context, an application inside one
  or inside the term of a sort condition, after the definitions, or the term of a `KU` it observes
  or a node reads (`dataMetas_of_mem_variantEquationMoves`, `MetasIn.groupTargets`,
  `metasIn_condPattern`, `dataMetas_of_kuSplit?`).

The metavariable a change of variables defines is a name, not a term, and the metavariable it
defines it by comes from the supply; neither is data here.

The proof follows the one for the names of the data (`SearchConcrete.lean`), generator by
generator, with the metavariables the context has free in place of a test of names.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Metavariables in a set -/

/-- **Every metavariable of the pattern satisfies `S`.** -/
def MetasIn (S : TermMetaId → Prop) (p : Sig.GTermPattern) : Prop := ∀ m ∈ p.metas, S m

/-- **Every metavariable of the action satisfies `S`.** -/
def ActMetasIn (S : TermMetaId → Prop) (A : GActionPattern Sig) : Prop := ∀ m ∈ A.metas, S m

/-- **Every binding's pattern has its metavariables in `S`.** -/
def BindMetasIn (S : TermMetaId → Prop) (σ : Bindings Sig) : Prop := ∀ b ∈ σ, MetasIn S b.2

/-- **A pair of an equation below argument-wise heads has only metavariables of the equation.** -/
theorem metas_of_alignArgwise_pair {argwise : Sig.FunSym → Bool} {m : TermMetaId} :
    ∀ (n : Nat) (A B : Sig.GTermPattern), ∀ g ∈ alignArgwise argwise n A B,
      m ∈ g.1.metas ∨ m ∈ g.2.metas → m ∈ A.metas ∨ m ∈ B.metas
  | 0, A, B, g, hg, hm => by
      simp only [alignArgwise, List.mem_singleton] at hg
      subst hg
      exact hm
  | n + 1, A, B, g, hg, hm => by
      simp only [alignArgwise, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact hm
      · split at hg
        · rename_i f as f' bs
          split_ifs at hg with hc
          · obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.mp hg
            have hp' := List.of_mem_zip hp
            rcases metas_of_alignArgwise_pair n p.1 p.2 g hgp hm with h | h
            · exact .inl (by simp only [GTermPattern.metas_func, List.mem_flatMap]
                             exact ⟨p.1, hp'.1, h⟩)
            · exact .inr (by simp only [GTermPattern.metas_func, List.mem_flatMap]
                             exact ⟨p.2, hp'.2, h⟩)
          · simp at hg
        · simp at hg

/-- **A metavariable of a pair of the context's equations is one of a constraint of the
context.** -/
theorem freeMetas_of_mem_ctxEqPairs {T : GTheory Sig} {C : Ctx Sig}
    {g : Sig.GTermPattern × Sig.GTermPattern}
    (hg : g ∈ ctxEqPairs T C) {m : TermMetaId} (hm : m ∈ g.1.metas ∨ m ∈ g.2.metas) :
    ∃ c ∈ C, m ∈ c.freeMetas := by
  unfold ctxEqPairs at hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatMap.mp hg
  split at hgc
  case h_2 => simp at hgc
  rename_i A B
  refine ⟨_, hc, ?_⟩
  rcases metas_of_alignArgwise_pair _ A B g hgc hm with h | h <;>
    simp [Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
      TraceFormula.termMetas, h]

variable {S : TermMetaId → Prop}

theorem MetasIn.arg {f : Sig.FunSym} {as : List Sig.GTermPattern} (h : MetasIn S (.func f as))
    {a : Sig.GTermPattern} (ha : a ∈ as) : MetasIn S a := fun m hm => h m (by
  simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)

theorem MetasIn.func {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (h : ∀ a ∈ as, MetasIn S a) : MetasIn S (.func f as) := fun m hm => by
  simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
  obtain ⟨a, ha, hm⟩ := hm
  exact h a ha m hm

theorem BindMetasIn.lookup {σ : Bindings Sig} (h : BindMetasIn S σ) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : MetasIn S v := by
  unfold Bindings.lookup at hv
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact h e (List.mem_of_find?_eq_some he)

theorem BindMetasIn.cons {σ : Bindings Sig} (hσ : BindMetasIn S σ) {v : TermMetaId}
    {s : Sig.GTermPattern} (hs : MetasIn S s) : BindMetasIn S ((v, s) :: σ) :=
  List.forall_mem_cons.mpr ⟨hs, hσ⟩

theorem BindMetasIn.bind {σ σ' : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (hσ : BindMetasIn S σ) (hq : MetasIn S q) (h : σ.bind p q = some σ') :
    BindMetasIn S σ' := by
  unfold Bindings.bind at h
  split at h
  · split at h
    · cases h; exact hσ
    · cases h
  · cases h; exact hσ.cons hq

/-- **A pattern with the bindings put in has its metavariables in `S`** where each metavariable of
it is bound, to a pattern with its metavariables in `S`, or satisfies `S`. -/
theorem MetasIn.subst_toSubst {σ : Bindings Sig} (hσ : BindMetasIn S σ) {p : Sig.GTermPattern}
    (hp : ∀ m ∈ p.metas, σ.lookup m = none → S m) : MetasIn S (p.subst σ.toSubst) := by
  intro k hk
  obtain ⟨m, hm, hkm⟩ := exists_of_mem_metas_subst _ p hk
  unfold Bindings.toSubst at hkm
  cases hv : σ.lookup m with
  | none =>
      rw [hv] at hkm
      simp only [Option.getD_none, GTermPattern.metas, List.mem_singleton] at hkm
      exact hkm ▸ hp m hm hv
  | some v =>
      rw [hv] at hkm
      exact hσ.lookup hv k hkm

/-- **A pattern after definitions with their metavariables in `S` has its metavariables in `S`**,
where the pattern does (`mem_metas_resolveN`). -/
theorem MetasIn.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, MetasIn S d.2) (n : Nat) {p : Sig.GTermPattern} (hp : MetasIn S p) :
    MetasIn S (resolveN defs n p) := fun m hm => by
  rcases SolvedForm.mem_metas_resolveN n p hm with hm | ⟨d, hd, hm⟩
  · exact hp m hm
  · exact hdefs d hd m hm

/-- **The open normal form of a pattern without destructors has its metavariables in `S`** where
the pattern does, over a carrier whose normal forms invent no name (`Carries.mem_metas`). -/
theorem MetasIn.normPat {T : GTheory Sig} (hK : T.NamesKept) {p : Sig.GTermPattern}
    (hco : p.constructorOnly = true) (hp : MetasIn S p) : MetasIn S (normPat T p) :=
  fun m hm => hp m (Carries.mem_metas hK hco hm)

/-! ## Metavariables in a group's terms -/

/-- **An atom of a pattern in a group has its metavariables in `S`** where the pattern does: it is
a subterm of the pattern (`SymbolGroup.atomsP`, as `atomsP_passes`). -/
theorem MetasIn.atomsP (G : SymbolGroup Sig.toGTermSignature) :
    ∀ p : Sig.GTermPattern, MetasIn S p → ∀ q ∈ G.atomsP p, MetasIn S q := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro hp q hq
      match args, ih, hp, hq with
      | [a, b], ih, hp, hq =>
          by_cases hf : f = G.op
          · subst hf
            simp only [SymbolGroup.atomsP, ↓reduceIte, List.mem_append] at hq
            rcases hq with hq | hq
            · exact ih a (by simp) (hp.arg (by simp)) q hq
            · exact ih b (by simp) (hp.arg (by simp)) q hq
          · simp only [SymbolGroup.atomsP, hf, ↓reduceIte, List.mem_singleton] at hq
            rw [hq]
            exact hp
      | [a], ih, hp, hq =>
          by_cases hi : G.inv = some f
          · simp only [SymbolGroup.atomsP, hi, ↓reduceIte] at hq
            exact ih a (by simp) (hp.arg (by simp)) q hq
          · simp only [SymbolGroup.atomsP, hi, ↓reduceIte, List.mem_singleton] at hq
            rw [hq]
            exact hp
      | [], _, hp, hq =>
          by_cases hu : f = G.unit
          · subst hu
            simp [SymbolGroup.atomsP] at hq
          · simp only [SymbolGroup.atomsP, hu, ↓reduceIte, List.mem_singleton] at hq
            rw [hq]
            exact hp
      | _ :: _ :: _ :: _, _, hp, hq =>
          simp only [SymbolGroup.atomsP, List.mem_singleton] at hq
          rw [hq]
          exact hp
  | metaVar _ | fresh _ | const _ =>
      intro hp q hq
      simp only [SymbolGroup.atomsP, List.mem_singleton] at hq
      rw [hq]
      exact hp

/-- **An atom below a group's symbols of terms with their metavariables in `S` has its
metavariables in `S`** (`groupTargets`): it is an atom of one of them (`MetasIn.atomsP`). -/
theorem MetasIn.groupTargets {T : GTheory Sig} {ps : List Sig.GTermPattern} {t : Sig.GTermPattern}
    (ht : t ∈ Search.groupTargets T ps) (hps : ∀ p ∈ ps, MetasIn S p) : MetasIn S t := by
  obtain ⟨G, -, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp (List.mem_filter.mp ht).1
  exact MetasIn.atomsP G p (hps p (List.mem_filter.mp hp).1) t ht

/-- A quotient in a group has the metavariables of its two terms. -/
theorem MetasIn.divP {G : SymbolGroup Sig.toGTermSignature} {a b : Sig.GTermPattern}
    (ha : MetasIn S a) (hb : MetasIn S b) : MetasIn S (G.divP a b) := by
  unfold SymbolGroup.divP
  refine MetasIn.func fun y hy => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ha
  · split
    · exact MetasIn.func fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz; exact hb
    · exact hb

/-- A power of a pattern has the pattern's metavariables. -/
theorem MetasIn.groupPow1 {G : SymbolGroup Sig.toGTermSignature} {p : Sig.GTermPattern}
    (hp : MetasIn S p) : ∀ n, MetasIn S (groupPow1 G p n)
  | 0 => hp
  | n + 1 => MetasIn.func fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hp
      · exact MetasIn.groupPow1 hp n

/-- A power of a pattern has the pattern's metavariables, the inverse it may apply having none. -/
theorem MetasIn.groupZPow {G : SymbolGroup Sig.toGTermSignature} {p : Sig.GTermPattern}
    (hp : MetasIn S p) (n : Int) : MetasIn S (groupZPow G p n) := by
  unfold Search.groupZPow
  split
  · refine MetasIn.groupPow1 ?_ _
    split
    · exact MetasIn.func fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha; exact hp
    · exact hp
  · exact MetasIn.groupPow1 hp _

/-- A product of powers of patterns has their metavariables. -/
theorem MetasIn.groupProd {G : SymbolGroup Sig.toGTermSignature} :
    ∀ (a : Sig.GTermPattern × Int) (rest : List (Sig.GTermPattern × Int)), MetasIn S a.1 →
      (∀ e ∈ rest, MetasIn S e.1) → MetasIn S (groupProd G a rest)
  | a, [], ha, _ => MetasIn.groupZPow ha _
  | a, b :: rest, ha, hr => MetasIn.func fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact MetasIn.groupZPow ha _
      · exact MetasIn.groupProd b rest (hr b List.mem_cons_self) fun e he =>
          hr e (List.mem_cons_of_mem _ he)

/-! ## Syntactic matching -/

mutual

/-- **A match against a pattern with its metavariables in `S` binds such patterns**, beyond those
the bindings it extends bind: it binds a metavariable to a part of the pattern it matches. -/
theorem matchTermPat_metas : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → MetasIn S q → BindMetasIn S σ → BindMetasIn S σ'
  | .metaVar p, q, σ, σ', h, hq, hσ => by
      simp only [matchTermPat] at h
      exact hσ.bind hq h
  | .fresh _, .fresh _, σ, σ', h, _, hσ | .const _, .const _, σ, σ', h, _, hσ => by
      simp only [matchTermPat] at h
      split at h
      · cases h; exact hσ
      · cases h
  | .func f xs, .func g ys, σ, σ', h, hq, hσ => by
      simp only [matchTermPat] at h
      split at h
      · exact matchTermPatList_metas h (fun _ hy => hq.arg hy) hσ
      · cases h
  | .fresh _, .metaVar _, _, _, h, _, _ | .fresh _, .const _, _, _, h, _, _
  | .fresh _, .func _ _, _, _, h, _, _ | .const _, .metaVar _, _, _, h, _, _
  | .const _, .fresh _, _, _, h, _, _ | .const _, .func _ _, _, _, h, _, _
  | .func _ _, .metaVar _, _, _, h, _, _ | .func _ _, .fresh _, _, _, h, _, _
  | .func _ _, .const _, _, _, h, _, _ => by
      simp [matchTermPat] at h

/-- `matchTermPat_metas`, argument by argument. -/
theorem matchTermPatList_metas : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → (∀ y ∈ ys, MetasIn S y) → BindMetasIn S σ →
      BindMetasIn S σ'
  | [], [], σ, σ', h, _, hσ => by
      simp only [matchTermPatList, Option.some.injEq] at h; exact h ▸ hσ
  | x :: xs, y :: ys, σ, σ', h, hy, hσ => by
      simp only [matchTermPatList] at h
      obtain ⟨σ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact matchTermPatList_metas h₂ (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (matchTermPat_metas h₁ (hy y List.mem_cons_self) hσ)
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchTermPatList] at h

end

/-- An action's arguments have their metavariables in `S` where the action does. -/
theorem ActMetasIn.args {a : Sig.ActionSym} {as : List Sig.GTermPattern}
    (h : ActMetasIn S (.ProtoAction a as)) : ∀ t ∈ as, MetasIn S t := fun t ht m hm =>
  h m (by simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]; exact ⟨t, ht, hm⟩)

theorem matchActionPat_metas {A₀ A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat A₀ A σ = some σ') (hA : ActMetasIn S A) (hσ : BindMetasIn S σ) :
    BindMetasIn S σ' := by
  cases A₀ <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | exact matchTermPat_metas h hA hσ
      | (split at h
         · exact matchTermPatList_metas h hA.args hσ
         · cases h)
      | cases h

/-! ## Matching modulo AC -/

/-- The elements of an `f`-spine of a pattern with its metavariables in `S` have theirs in it:
they are subterms. -/
theorem acElemsN_metas {f : Sig.FunSym} :
    ∀ (fuel : Nat) (p : Sig.GTermPattern), MetasIn S p →
      ∀ x ∈ acElemsN f fuel p, MetasIn S x := by
  intro fuel
  induction fuel with
  | zero =>
      intro p hp x hx
      simp only [acElemsN, List.mem_singleton] at hx
      exact hx ▸ hp
  | succ fuel ih =>
      intro p hp x hx
      match p, hp, hx with
      | .func g [a, b], hp, hx =>
          simp only [acElemsN] at hx
          split at hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact ih a (hp.arg (by simp)) x hx
            · exact ih b (hp.arg (by simp)) x hx
          · rw [List.mem_singleton.mp hx]; exact hp
      | .metaVar _, hp, hx | .fresh _, hp, hx | .const _, hp, hx
      | .func _ [], hp, hx | .func _ [_], hp, hx | .func _ (_ :: _ :: _ :: _), hp, hx =>
          simp only [acElemsN, List.mem_singleton] at hx
          exact hx ▸ hp

/-- An `f`-spine of patterns with their metavariables in `S` has its metavariables in it. -/
theorem acSpine_metas {f : Sig.FunSym} :
    ∀ hs : List Sig.GTermPattern, (∀ x ∈ hs, MetasIn S x) → MetasIn S (acSpine f hs)
  | [], _ => fun m hm => by simp [acSpine] at hm
  | [p], h => h p List.mem_cons_self
  | p :: q :: hs, h => by
      have hrest := acSpine_metas (f := f) (q :: hs) fun x hx => h x (List.mem_cons_of_mem _ hx)
      show MetasIn S (GTermPattern.func f [p, acSpine f (q :: hs)])
      refine MetasIn.func fun a ha => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h _ List.mem_cons_self
      · exact hrest

/-- Matching pattern elements against distinct subject elements binds what the matcher binds, and
leaves subject elements over. -/
theorem matchDistinct_metas
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ r s σ, MetasIn S s → BindMetasIn S σ →
      ∀ σ' ∈ m r s σ, BindMetasIn S σ') :
    ∀ (rs ss : List Sig.GTermPattern) (σ : Bindings Sig), (∀ s ∈ ss, MetasIn S s) →
      BindMetasIn S σ →
      ∀ x ∈ matchDistinct m rs ss σ, BindMetasIn S x.1 ∧ ∀ s ∈ x.2, MetasIn S s
  | [], ss, σ, hss, hσ, x, hx => by
      simp only [matchDistinct, List.mem_singleton] at hx
      subst hx
      exact ⟨hσ, hss⟩
  | r :: rs, ss, σ, hss, hσ, x, hx => by
      simp only [matchDistinct, List.mem_flatMap] at hx
      obtain ⟨⟨s, k⟩, hsk, σ', hσ', hx⟩ := hx
      have hs : s ∈ ss := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hsk)
      exact matchDistinct_metas hm rs (ss.eraseIdx k) σ'
        (fun s' hs' => hss s' (List.mem_of_mem_eraseIdx hs'))
        (hm r s σ (hss s hs) hσ σ' hσ') x hx

/-- Folding matchers over bindings with their metavariables in `S` keeps them there, where each
matcher does. -/
theorem foldl_flatMap_metas {α : Type} {xs : List α}
    {g : α → Bindings Sig → List (Bindings Sig)}
    (hg : ∀ x ∈ xs, ∀ σ : Bindings Sig, BindMetasIn S σ →
      ∀ σ' ∈ g x σ, BindMetasIn S σ') :
    ∀ σs : List (Bindings Sig), (∀ σ ∈ σs, BindMetasIn S σ) →
      ∀ σ' ∈ xs.foldl (fun σs x => σs.flatMap (g x)) σs, BindMetasIn S σ' := by
  induction xs with
  | nil => intro σs h σ' hσ'; exact h σ' hσ'
  | cons x xs ih =>
      intro σs h σ' hσ'
      simp only [List.foldl_cons] at hσ'
      refine ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) _ (fun σ hσ => ?_) σ' hσ'
      obtain ⟨σ₀, hσ₀, hσ⟩ := List.mem_flatMap.mp hσ
      exact hg x List.mem_cons_self σ₀ (h σ₀ hσ₀) σ hσ

/-- Binding variables to `f`-spines of hands of patterns with their metavariables in `S` keeps
the bindings' there. -/
theorem foldl_spines_metas {f : Sig.FunSym} :
    ∀ (vs : List (TermMetaId × List Sig.GTermPattern)) (σ : Bindings Sig),
      (∀ v ∈ vs, ∀ x ∈ v.2, MetasIn S x) → BindMetasIn S σ →
      BindMetasIn S (vs.foldl (fun σ (v, h) => (v, acSpine f h) :: σ) σ)
  | [], σ, _, hσ => hσ
  | (v, h) :: vs, σ, hvs, hσ => by
      simp only [List.foldl_cons]
      exact foldl_spines_metas vs _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        (hσ.cons (acSpine_metas h (hvs (v, h) List.mem_cons_self)))

/-- Matching the elements of an AC pattern against those of the subject binds what the matcher
binds, and spines of subject elements. -/
theorem matchElems_metas {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {f : Sig.FunSym}
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ r s σ, MetasIn S s → BindMetasIn S σ → ∀ σ' ∈ m r s σ, BindMetasIn S σ')
    {ps ss : List Sig.GTermPattern} {σ : Bindings Sig} {capped : Bool}
    (hss : ∀ s ∈ ss, MetasIn S s) (hσ : BindMetasIn S σ) :
    ∀ σ' ∈ matchElems vars eq f m ps ss σ capped, BindMetasIn S σ' := by
  intro σ' hσ'
  simp only [matchElems, List.mem_flatMap] at hσ'
  obtain ⟨⟨σ₁, rest⟩, hd, hσ'⟩ := hσ'
  obtain ⟨hσ₁, hrest⟩ := matchDistinct_metas hm _ ss σ hss hσ _ hd
  dsimp only at hσ₁ hrest hσ'
  split at hσ'
  · cases hσ'
  · rename_i rest' hre
    have hrest' : ∀ x ∈ rest', MetasIn S x :=
      fun x hx => hrest x (mem_of_removeEach _ _ _ hre x hx)
    split at hσ'
    · cases hσ'
    split at hσ'
    · split at hσ'
      · rw [List.mem_singleton.mp hσ']; exact hσ₁
      · cases hσ'
    split at hσ'
    · cases hσ'
    obtain ⟨hands, hh, rfl⟩ := List.mem_map.mp hσ'
    refine foldl_spines_metas _ σ₁ (fun v hv x hx => hrest' x ?_) hσ₁
    exact mem_of_mem_deals hh v.2 (List.of_mem_zip hv).2 x hx

/-- **A match modulo AC against a subject with its metavariables in `S` binds patterns with
theirs in it**, from bindings that do: a variable is bound to a part of the subject, or to an
`f`-spine of elements of the subject's `f`-spine. -/
theorem matchModAC_metas {acs : List Sig.FunSym} {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {capped : Bool} :
    ∀ (fuel : Nat) (p s : Sig.GTermPattern) (σ : Bindings Sig), MetasIn S s →
      BindMetasIn S σ →
      ∀ σ' ∈ matchModAC acs vars eq capped fuel p s σ, BindMetasIn S σ'
  | 0, _, _, _, _, _, σ', h => by simp [matchModAC] at h
  | _ + 1, .metaVar v, s, σ, hs, hσ, σ', h => by
      simp only [matchModAC] at h
      repeat' split at h
      all_goals first
        | (rw [List.mem_singleton.mp h]; exact hσ)
        | (rw [List.mem_singleton.mp h]; exact hσ.cons hs)
        | cases h
  | _ + 1, .fresh _, _, σ, _, hσ, σ', h | _ + 1, .const _, _, σ, _, hσ, σ', h => by
      simp only [matchModAC] at h
      split at h
      · rw [List.mem_singleton.mp h]; exact hσ
      · cases h
  | fuel + 1, .func f ps, .func g ss, σ, hs, hσ, σ', h => by
      simp only [matchModAC] at h
      split at h
      · cases h
      split at h
      · exact matchElems_metas (fun r s σ hs hσ => matchModAC_metas fuel r s σ hs hσ)
          (acElemsN_metas _ _ hs) hσ σ' h
      split at h
      · cases h
      refine foldl_flatMap_metas (fun x hx σ hσ => ?_) [σ] (by simpa using hσ) σ' h
      exact matchModAC_metas fuel x.1 x.2 σ (hs.arg (List.of_mem_zip hx).2) hσ
  | _ + 1, .func _ _, .metaVar _, _, _, _, _, h | _ + 1, .func _ _, .fresh _, _, _, _, _, h
  | _ + 1, .func _ _, .const _, _, _, _, _, h => by simp [matchModAC] at h

/-- **A guard matched modulo the theory against an observation with its metavariables in `S`
binds patterns with theirs in it**, from bindings that do: the guard's normal form is matched
modulo AC against the observation. -/
theorem matchActModE_metas {T : GTheory Sig} {acs : List Sig.FunSym}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {G An : GActionPattern Sig} {σ : Bindings Sig} {capped : Bool} (hAn : ActMetasIn S An)
    (hσ : BindMetasIn S σ) :
    ∀ σ' ∈ matchActModE T acs defs n xs G An σ capped, BindMetasIn S σ' := by
  intro σ' h
  unfold matchActModE at h
  dsimp only at h
  generalize normActPat T (resolveAct defs n (G.subst σ.toSubst)) = A at h
  cases A <;> cases An
  all_goals try first
    | (simp at h; done)
    | (exact matchModAC_metas _ _ _ σ hAn hσ σ' h)
  simp only at h
  split at h
  · cases h
  refine foldl_flatMap_metas (fun x hx σ hσ => ?_) [σ] (by simpa using hσ) σ' h
  exact matchModAC_metas _ x.1 x.2 σ (hAn.args _ (List.of_mem_zip hx).2) hσ

/-! ## The metavariables a context has free -/

/-- **The context has `m` free** in one of its constraints (`Constraint.freeMetas`). -/
def CtxFree (X : Ctx Sig) (m : TermMetaId) : Prop := ∃ c ∈ X, m ∈ c.freeMetas

theorem CtxFree.of_mem {X : Ctx Sig} {c : Constraint Sig} (hc : c ∈ X) {m : TermMetaId}
    (hm : m ∈ c.freeMetas) : CtxFree X m := ⟨c, hc, hm⟩

/-- An equation of the context has its sides' metavariables free in it. -/
theorem metasIn_of_eq_mem {X : Ctx Sig} {a b : Sig.GTermPattern}
    (h : Constraint.formula (.atom true (.mEq a b)) ∈ X) :
    MetasIn (CtxFree X) a ∧ MetasIn (CtxFree X) b :=
  ⟨fun m hm => ⟨_, h, by simp [Constraint.freeMetas, NNFFormula.freeTermMetas,
      FormulaAtom.toTrace, TraceFormula.termMetas, hm]⟩,
    fun m hm => ⟨_, h, by simp [Constraint.freeMetas, NNFFormula.freeTermMetas,
      FormulaAtom.toTrace, TraceFormula.termMetas, hm]⟩⟩

/-- **The definitions of a context have their metavariables free in it**: each is a part of an
equation (`ctxDefs_both_of`). -/
theorem metasIn_ctxDefs (T : GTheory Sig) (X : Ctx Sig) :
    ∀ d ∈ ctxDefs T X, MetasIn (CtxFree X) d.2 :=
  fun d hd => (SolvedForm.ctxDefs_both_of T (MetasIn (CtxFree X)) (fun _ _ h _ ha => h.arg ha)
    (fun _ _ h => metasIn_of_eq_mem h) d hd).1

/-- **The term of a sort condition of a context has its metavariables free in it**: a sort
condition's metavariables are those of its term (`GTermCondition.metas`). -/
theorem metasIn_condPattern {X : Ctx Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : c ∈ sortConds X) : MetasIn (CtxFree X) (condPattern c) := by
  obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.mp hc
  intro m hm
  refine ⟨d, hd, ?_⟩
  cases c <;> cases d <;>
    simp_all [Constraint.freeMetas, Constraint.termMetas, GTermCondition.metas, condPattern]

/-- The expansion of a context has free only metavariables the context has free: it adds time
orderings only (`Ctx.mem_expand`). -/
theorem CtxFree.of_expand {X : Ctx Sig} {m : TermMetaId} (h : CtxFree X.expand m) :
    CtxFree X m := by
  obtain ⟨c, hc, hm⟩ := h
  rcases Ctx.mem_expand hc with hc | ⟨s, k, t, l, -, rfl⟩
  · exact ⟨c, hc, hm⟩
  · simp [Constraint.ltIdx, Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
      TraceFormula.termMetas] at hm

/-! ## The saturation's bindings -/

theorem mem_freeTermMetas_of_mem_disjuncts' : ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts →
    ∀ {y : TermMetaId}, y ∈ d.freeTermMetas → y ∈ φ.freeTermMetas
  | .or l r, d, hd, y, hy => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      simp only [NNFFormula.freeTermMetas, List.mem_append]
      exact hd.imp (fun hd => mem_freeTermMetas_of_mem_disjuncts' hd hy)
        (fun hd => mem_freeTermMetas_of_mem_disjuncts' hd hy)
  | .tt, d, hd, _, hy | .ff, d, hd, _, hy | .atom _ _, d, hd, _, hy | .and _ _, d, hd, _, hy
  | .allM _ _ _, d, hd, _, hy | .exM _ _ _, d, hd, _, hy | .allT _ _, d, hd, _, hy
  | .exT _ _, d, hd, _, hy => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact hy

/-- The prefix the check peels keeps the binders it is given. -/
theorem mem_peelAllAux_xs : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId)
    {y : TermMetaId}, y ∈ xs → y ∈ (φ.peelAllAux xs is).1
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux]; exact mem_peelAllAux_xs b _ _ (List.mem_cons_of_mem _ h)
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux]; exact mem_peelAllAux_xs b _ _ h
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by simpa [NNFFormula.peelAllAux] using h

/-- A free variable of the peeled body is free in the formula or a peeled binder. -/
theorem mem_freeTermMetas_peelAllAux : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId)
    (is : List TimeMetaId) {y : TermMetaId}, y ∈ (φ.peelAllAux xs is).2.2.freeTermMetas →
    y ∈ φ.freeTermMetas ∨ y ∈ (φ.peelAllAux xs is).1
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      rcases mem_freeTermMetas_peelAllAux b _ _ h with h | h
      · by_cases hyx : y = x
        · subst hyx
          exact .inr (mem_peelAllAux_xs b _ _ List.mem_cons_self)
        · exact .inl (by simp [NNFFormula.freeTermMetas, h, hyx])
      · exact .inr h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      simpa [NNFFormula.freeTermMetas] using mem_freeTermMetas_peelAllAux b _ _ h
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      exact .inl h

/-- **A variable of a guarded universal's guards is one of its binders or free in it.** -/
theorem guardedOf_metas_free {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    (∀ q ∈ g.guards, ∀ m ∈ q.1.metas, m ∈ g.xs ∨ m ∈ φ.freeTermMetas) ∧
      ∀ a ∈ g.eqs, ∀ m ∈ a.toTrace.termMetas, m ∈ g.xs ∨ m ∈ φ.freeTermMetas := by
  obtain ⟨hxs, -, -, hgd, hge⟩ := SolvedForm.guardedOf_spec h
  have hbody : ∀ d ∈ φ.peelAll.2.2.disjuncts, ∀ m ∈ d.freeTermMetas,
      m ∈ g.xs ∨ m ∈ φ.freeTermMetas := fun d hd m hm => by
    rw [hxs]
    exact (mem_freeTermMetas_peelAllAux φ [] [] (mem_freeTermMetas_of_mem_disjuncts' hd hm)).symm
  refine ⟨fun q hq m hm => hbody _ (hgd q hq) m ?_, fun a ha m hm => hbody _ (hge a ha) m ?_⟩
  · simpa [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas] using hm
  · simpa [NNFFormula.freeTermMetas] using hm

/-- The resolution of an action with its metavariables in `S` has them in `S`, under definitions
that do. -/
theorem ActMetasIn.resolveAct {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, MetasIn S d.2) (n : Nat) {A : GActionPattern Sig}
    (hA : ActMetasIn S A) : ActMetasIn S (resolveAct defs n A) := by
  cases A with
  | Fresh a | K a | KU a => exact MetasIn.resolveN hdefs n hA
  | ProtoAction x as =>
      intro m hm
      change m ∈ (GActionPattern.ProtoAction x (as.map (resolveN defs n))).metas at hm
      simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      exact MetasIn.resolveN hdefs n (hA.args a ha) m hm

/-- The normal form of an action without destructors with its metavariables in `S` has them in
`S`, argument by argument (`MetasIn.normPat`). -/
theorem ActMetasIn.normActPat {T : GTheory Sig} (hK : T.NamesKept) {A : GActionPattern Sig}
    (hco : A.passes ShapeTest.noDestructor = true) (hA : ActMetasIn S A) :
    ActMetasIn S (normActPat T A) := by
  cases A with
  | Fresh t | K t | KU t =>
      exact MetasIn.normPat hK
        (by simpa [GTermPattern.passes_noDestructor] using hco) hA
  | ProtoAction a args =>
      intro m hm
      change m ∈ (GActionPattern.ProtoAction a (args.map (normPat T))).metas at hm
      simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨t, ht, rfl⟩, hm⟩ := hm
      simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true, List.all_eq_true] at hco
      exact MetasIn.normPat hK
        (by simpa [GTermPattern.passes_noDestructor] using hco.2 t ht) (hA.args t ht) m hm

/-- **What a guard can match has its metavariables in `S`**, where the observations of the context
and its definitions do: an observation of the context, or the same after the definitions. -/
theorem reuseObs_metas {rc : Ctx Sig} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    (hobs : ∀ A s, Constraint.formula (.atom true (.action A s)) ∈ readCtx rc →
      ActMetasIn S A)
    (hdefs : ∀ d ∈ defs, MetasIn S d.2) {o : GActionPattern Sig × TimeMetaId × Bool}
    (h : o ∈ reuseObs rc defs n) : ActMetasIn S o.1 := by
  unfold reuseObs at h
  dsimp only at h
  obtain ⟨⟨A, s⟩, hAs, ho⟩ := List.mem_flatMap.mp h
  have hA : ActMetasIn S A := by
    obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp hAs
    split at hcs
    · cases hcs
      exact hobs _ _ hc
    · cases hcs
  dsimp only at ho
  split at ho
  · rw [List.mem_singleton.mp ho]; exact hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hA
    · exact hA.resolveAct hdefs n

/-- An observed action of the context has its metavariables free in it. -/
theorem actMetasIn_of_observed {X : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (h : Constraint.formula (.atom true (.action A s)) ∈ X) : ActMetasIn (CtxFree X) A :=
  fun m hm => ⟨_, h, by simp [Constraint.freeMetas, NNFFormula.freeTermMetas,
    FormulaAtom.toTrace, TraceFormula.termMetas, hm]⟩

/-- **The matching of action guards keeps an invariant of the bindings** that each syntactic match
of an observation, and each match modulo the theory against an observation's normal form, keeps,
where the observations have the property `O`. -/
theorem findGuardMatch_inv {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α} {a : α}
    {O Gp : GActionPattern Sig → Prop} {I : Bindings Sig → Prop}
    (hobs : ∀ o ∈ obs, O o.1 ∧ ∀ An ∈ o.2.2, O An.get)
    (hsyn : ∀ G A σ σ', Gp G → O A → I σ → matchActionPat G A σ = some σ' → I σ')
    (hmodE : ∀ G An σ, Gp G → O An → I σ → ∀ σ' ∈ modE G An σ, I σ') :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)), (∀ G ∈ gs, Gp G.1) → I σ →
      findGuardMatch obs modE same p gs σ ρ = some a → ∃ σ' ρ', p σ' ρ' = some a ∧ I σ'
  | [], σ, ρ, _, hσ, h => ⟨σ, ρ, by simpa [findGuardMatch] using h, hσ⟩
  | (G, i) :: gs, σ, ρ, hgs, hσ, h => by
      have hG : Gp G := hgs _ List.mem_cons_self
      have hgs' : ∀ G ∈ gs, Gp G.1 := fun G hG => hgs G (List.mem_cons_of_mem _ hG)
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, An⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨hA, hAn⟩ := hobs _ hmem
      dsimp only at hA hAn h
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ₁, hσ₁, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact findGuardMatch_inv hobs hsyn hmodE gs _ _ hgs'
            (hsyn G A σ σ₁ hG hA hσ hσ₁) hσ'
        · obtain ⟨An', rfl, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ₁, hσ₁, h⟩ := List.exists_of_findSome?_eq_some h
          exact findGuardMatch_inv hobs hsyn hmodE gs _ _ hgs'
            (hmodE G An'.get σ hG (hAn An' rfl) hσ σ₁ (List.mem_filter.mp hσ₁).1) h

/-- **The matcher at an equation guard binds patterns with their metavariables in `S`**, from
bindings that do, for a guard whose variables are binders or in `S`, and definitions in `S`: it
matches a side against the other side's value, as it stands, after the definitions, or modulo the
theory against its normal form, and the other side's binders are bound by then. -/
theorem matchEqGuard_metas {T : GTheory Sig} (hK : T.NamesKept) {acs : Thunk (List Sig.FunSym)}
    {modE : Bool} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefsK : DefsPasses ShapeTest.kept defs) (hdefs : ∀ d ∈ defs, MetasIn S d.2) {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped : Bool} {e : FormulaAtom Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (heK : e.toTrace.passes ShapeTest.kept = true)
    (he : ∀ m ∈ e.toTrace.termMetas, m ∈ xs ∨ S m)
    (hσK : σ.Passes ShapeTest.kept) (hσ : BindMetasIn S σ)
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, BindMetasIn S b.1 := by
  cases e with
  | mEq s t =>
      simp only [FormulaAtom.toTrace, TraceFormula.passes, Bool.and_eq_true] at heK
      simp only [FormulaAtom.toTrace, TraceFormula.termMetas, List.mem_append] at he
      -- the fixed side, with the bindings put in, has its metavariables in `S`
      have hfix : ∀ x, (x = s ∨ x = t) →
          (x.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false →
          MetasIn S (x.subst σ.toSubst) ∧ (x.subst σ.toSubst).passes ShapeTest.kept = true := by
        rintro x hx hu
        have hxK : x.passes ShapeTest.kept = true := by
          rcases hx with rfl | rfl
          exacts [heK.1, heK.2]
        refine ⟨MetasIn.subst_toSubst hσ fun m hm hnone => ?_,
          GTermPattern.passes_subst hσK.toSubst _ hxK⟩
        have hm' : m ∈ s.metas ∨ m ∈ t.metas := by rcases hx with rfl | rfl <;> simp [hm]
        rcases he m hm' with hx' | hS
        · exfalso
          have := List.any_eq_false.mp hu m hm
          simp [hx', hnone] at this
        · exact hS
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hσ
      · split at h
        · cases h
        · rename_i h₁ h₂
          cases h
          intro b hb
          obtain ⟨σ₁, hσ₁, rfl⟩ := List.mem_map.mp hb
          have hfacts : ∃ pat fixed, (if (s.metas.any fun y => xs.contains y &&
                (σ.lookup y).isNone) = true then (s, t) else (t, s)) = (pat, fixed) ∧
              (fixed = s ∨ fixed = t) ∧
              (fixed.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false := by
            by_cases hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = true
            · refine ⟨s, t, by rw [ite_eq_left hs], .inr rfl, ?_⟩
              cases ht : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone)
              · rfl
              · exact absurd (by rw [hs, ht]; rfl) h₂
            · exact ⟨t, s, by rw [ite_eq_right hs], .inl rfl, by simpa using hs⟩
          obtain ⟨pat, fixed, hpf, hfx, hfu⟩ := hfacts
          rw [hpf] at hσ₁
          dsimp only at hσ₁
          obtain ⟨hqS, hqK⟩ := hfix fixed hfx hfu
          rcases List.mem_append.mp hσ₁ with hσ₁ | hσ₁
          · simp only [List.mem_eraseDups, List.mem_append, Option.mem_toList] at hσ₁
            rcases hσ₁ with hσ₁ | hσ₁
            · exact matchTermPat_metas hσ₁ hqS hσ
            · exact matchTermPat_metas hσ₁ (MetasIn.resolveN hdefs n hqS) hσ
          · split at hσ₁
            · cases hσ₁
            · have hco := hdefsK.resolveN n _ hqK
              rw [GTermPattern.passes_kept, Bool.and_eq_true] at hco
              exact matchModAC_metas _ _ _ σ (MetasIn.normPat hK hco.1
                (MetasIn.resolveN hdefs n hqS)) hσ σ₁ (List.mem_filter.mp hσ₁).1
  | tEq i j =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hσ
      · split at h
        · cases h
          simpa using hσ
        · split at h
          · cases h
            simpa using hσ
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      simpa using hσ

/-- **The matching of equation guards keeps the bindings' metavariables in `S` and the two shape
tests**, for guards whose variables are binders or in `S`, and definitions in `S`
(`matchEqGuard_metas`, `SearchNames.matchEqGuard_kept`, at every guard, `matchEqGuards_inv`). -/
theorem matchEqGuards_metas {T : GTheory Sig} (hK : T.NamesKept) (hlaw : T.ShapeLaw)
    {acs : Thunk (List Sig.FunSym)} {modE : Bool} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefsK : DefsPasses ShapeTest.kept defs) (hdefs : ∀ d ∈ defs, MetasIn S d.2) {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped : Bool} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      (BindMetasIn S σ ∧ σ.Passes ShapeTest.kept) →
      (∀ a ∈ es, a.toTrace.passes ShapeTest.kept = true ∧
        ∀ m ∈ a.toTrace.termMetas, m ∈ xs ∨ S m) →
      ∀ σ' ρ', (σ', ρ') ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ →
        BindMetasIn S σ' ∧ σ'.Passes ShapeTest.kept :=
  fun es σ ρ hσ hes σ' ρ' h =>
    SearchInstances.matchEqGuards_inv (E := fun a => a.toTrace.passes ShapeTest.kept = true ∧
        ∀ m ∈ a.toTrace.termMetas, m ∈ xs ∨ S m)
      (I := fun σ _ => BindMetasIn S σ ∧ σ.Passes ShapeTest.kept)
      (fun _ _ _ _ he hσ hm b hb =>
        ⟨matchEqGuard_metas hK hdefsK hdefs he.1 he.2 hσ.2 hσ.1 hm b hb,
          SearchNames.matchEqGuard_kept hlaw hdefsK he.1 hσ.2 hm b hb⟩)
      es σ ρ hes hσ (σ', ρ') h

/-- **A variable of the universal as the saturation matches it is one of its binders or free in
the universal**: the renaming renames the binders only (`free_of_mem_apart`). -/
theorem toMatch_metas_free {φ : NNFFormula Sig} {g : Guarded Sig} (hg : guardedOf φ = some g)
    (modE : Bool) {k : Nat} (hk : ∀ m ∈ φ.termMetas, m.val < k) :
    ∀ m, m ∈ (g.toMatch modE k).guards.flatMap (fun (G, _) => G.metas) ++
        (g.toMatch modE k).eqs.flatMap (·.toTrace.termMetas) →
      m ∈ (g.toMatch modE k).xs ∨ m ∈ φ.freeTermMetas := by
  obtain ⟨hgs, hes⟩ := guardedOf_metas_free hg
  have hfree : ∀ m, m ∈ g.guards.flatMap (fun (G, _) => G.metas) ++
      g.eqs.flatMap (·.toTrace.termMetas) → m ∈ g.xs ∨ m ∈ φ.freeTermMetas := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
      exact hgs q hq m hmq
    · obtain ⟨a, ha, hma⟩ := List.mem_flatMap.mp hm
      exact hes a ha m hma
  intro m hm
  cases modE
  · simp only [Guarded.toMatch, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    exact hfree m hm
  · simp only [Guarded.toMatch, ↓reduceIte] at hm ⊢
    by_cases hmx : m ∈ (g.apart k).xs
    · exact .inl hmx
    · obtain ⟨hm', hmx'⟩ := SolvedForm.free_of_mem_apart
        (SolvedForm.below_of_guardedOf hg hk) hm hmx
      exact .inr ((hfree m hm').resolve_left hmx')

/-! ## The data of a move -/

/-- **The data the reduction supplies have their metavariables in `S`**, the sides of a split by
variants theirs in `Sv`: the bindings of an instance, the term an equation of a group is solved
for, the two atoms a split of an equation in a group makes equal or apart, the term of a change of
variables in a group, the two sides of the root of an equation in a group, and the sides of a
split by variants (`Reduction.dataPasses`).  Every other reduction supplies none.  The
metavariable a change of variables defines is a name, not a term, and the metavariable it defines
it by comes from the supply, not from the reduction. -/
def _root_.Tamalean.Core.Refutation.Reduction.dataMetas (S Sv : TermMetaId → Bool) :
    Reduction Sig → Bool
  | .instantiate _ σ _ => σ.all fun b => b.2.metas.all S
  | .solveFor _ _ _ t => t.metas.all S
  | .splitGroupAtoms _ _ u v => u.metas.all S && v.metas.all S
  | .changeVar _ _ s => s.metas.all S
  | .root _ _ a b _ => a.metas.all S && b.metas.all S
  | .variants l r => l.metas.all Sv && r.metas.all Sv
  | _ => true

instance (X : Ctx Sig) : DecidablePred (CtxFree X) :=
  fun m => inferInstanceAs (Decidable (∃ c ∈ X, m ∈ c.freeMetas))

/-- **The context has the metavariable free**, as a test. -/
abbrev freeIn (X : Ctx Sig) (m : TermMetaId) : Bool := decide (CtxFree X m)

theorem all_freeIn_iff {X : Ctx Sig} {p : Sig.GTermPattern} :
    p.metas.all (freeIn X) = true ↔ MetasIn (CtxFree X) p := by
  simp [MetasIn, List.all_eq_true, freeIn]

/-- **The instance the saturation proposes binds patterns with metavariables the context has
free**, over a carrier whose normal forms invent no name and that has the shape law, on a context
that passes the scope's tests: the guards are matched against observations of the context, after
its definitions too, and, over a carrier matched modulo the theory, against their normal forms
(`reuseObs_metas`, `matchActModE_metas`), from bindings of the guards' free variables to their
values under the definitions (`findGuardMatch_inv`); the equation guards are matched against the
value of their other side (`matchEqGuards_metas`).  The free variables of the guards are the
universal's (`toMatch_metas_free`), which the context has free. -/
theorem dataMetas_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx)
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.dataMetas (freeIn ctx) (freeIn ctx) = true := by
  have hrc : Passes ShapeTest.kept (readCtx ctx) := hd.expand.kept
  have hdefs := ctxDefs_passes registry.theory hrc
  have hdefsM : ∀ d ∈ ctxDefs registry.theory (readCtx ctx), MetasIn (CtxFree ctx) d.2 :=
    fun d hd m hm => CtxFree.of_expand (metasIn_ctxDefs _ _ d hd m hm)
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨φ, g⟩, hcl, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨φ', hφ', hφg⟩ := List.mem_filterMap.mp (List.mem_filter.mp hcl).1
  obtain ⟨g', hg', heq⟩ := Option.map_eq_some_iff.mp hφg
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hφmem := SearchNames.formula_mem_of_mem_formulaList hφ'
  have hφ : φ'.passes ShapeTest.kept = true := hrc _ hφmem
  have hφfree : ∀ m ∈ φ'.freeTermMetas, CtxFree ctx m :=
    fun m hm => CtxFree.of_expand ⟨_, hφmem, hm⟩
  generalize hk : apartBase next φ' = k at h
  have hkφ : ∀ m ∈ φ'.termMetas, m.val < k := fun m hm => by
    rw [← hk]
    exact Nat.lt_of_lt_of_le (metaCeil_gt hm) (Nat.le_max_right _ _)
  have hfreeM := toMatch_metas_free hg' (!registry.theory.constructorStructural) hkφ
  obtain ⟨hguards, heqs⟩ := SearchNames.toMatch_passes (SearchNames.guardedOf_passes hg' hφ)
    (!registry.theory.constructorStructural) k
  dsimp only at h
  obtain ⟨σ', ρ', hp, hσ'⟩ := findGuardMatch_inv
    (O := fun A => ActMetasIn (CtxFree ctx) A ∧ A.passes ShapeTest.kept = true)
    (I := fun σ => BindMetasIn (CtxFree ctx) σ ∧ σ.Passes ShapeTest.kept)
    (Gp := fun G => G.passes ShapeTest.kept = true)
    (fun o ho => by
      obtain ⟨⟨A₀, s, e⟩, ho', rfl⟩ := List.mem_map.mp ho
      have hA₀M : ActMetasIn (CtxFree ctx) A₀ :=
        reuseObs_metas (rc := readCtx ctx) (o := (A₀, s, e))
          (fun A s hA m hm => CtxFree.of_expand (CtxFree.of_expand
            (actMetasIn_of_observed hA m hm))) hdefsM (List.mem_filter.mp ho').1
      have hA₀K : A₀.passes ShapeTest.kept = true :=
        SearchNames.reuseObs_passes (rc := readCtx ctx) (o := (A₀, s, e)) hrc.expand hdefs
          (List.mem_filter.mp ho').1
      refine ⟨⟨hA₀M, hA₀K⟩, fun An hAn => ?_⟩
      dsimp only at hAn
      split at hAn
      · rw [Option.mem_def, Option.some.injEq] at hAn
        subst hAn
        have hRK := resolveAct_passes hdefs ((ctxDefs registry.theory (readCtx ctx)).length + 1)
          hA₀K
        refine ⟨ActMetasIn.normActPat hK ?_ (hA₀M.resolveAct hdefsM _),
          normActPat_kept hlaw hRK⟩
        rw [GActionPattern.passes_inf] at hRK
        exact (Bool.and_eq_true _ _ ▸ hRK).1
      · cases hAn)
    (fun _ _ _ _ _ hA hσ hm => ⟨matchActionPat_metas hm hA.1 hσ.1,
      matchActionPat_passes hm hA.2 hσ.2⟩)
    (fun _ _ _ hG hAn hσ σ' hσ' => ⟨matchActModE_metas hAn.1 hσ.1 σ' hσ',
      matchActModE_kept hlaw hdefs hG hAn.2 hσ.2 σ' hσ'⟩)
    _ _ _ hguards (by
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        have hy' := (List.mem_filter.mp (List.mem_eraseDups.mp hy))
        have hyx : y ∉ (g'.toMatch (!registry.theory.constructorStructural) k).xs := by
          simpa using hy'.2
        have hyF := (hfreeM y hy'.1).resolve_left hyx
        exact MetasIn.resolveN hdefsM _ (fun m hm => by
          simp only [GTermPattern.metas, List.mem_singleton] at hm
          exact hm ▸ hφfree y hyF)
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
        exact hdefs.resolveN _ _ rfl) h
  obtain ⟨⟨σ'', ρ''⟩, hm, hr⟩ := List.exists_of_findSome?_eq_some hp
  have hσ'' := matchEqGuards_metas hK hlaw hdefs hdefsM _ σ' ρ' hσ' (fun a ha => ⟨heqs a ha,
    fun m hm => (hfreeM m (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hm⟩))).imp id
      (hφfree m)⟩) σ'' ρ'' (by simpa using hm)
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at hr
  obtain ⟨-, -, -, hr⟩ := hr
  cases hr
  simp only [Reduction.dataMetas, List.all_eq_true]
  intro b hb
  obtain ⟨b', hb', hbe⟩ := mem_bindingsBack hb
  rw [hbe]
  exact List.all_eq_true.mp (all_freeIn_iff.mpr (hσ''.1 b' hb'))

/-! ## The generators that supply no data -/

namespace SearchMetasMoves

open FormulaMoves AttackerMoves SearchInstances

variable {S Sv : TermMetaId → Bool}

/-- A move of a `filterMap` whose function yields only moves that supply no data. -/
theorem dme_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.dataMetas S Sv = true)
    (h : r ∈ l.filterMap f) : r.dataMetas S Sv = true := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

/-- The substitution supplies no data of its own. -/
theorem dme_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.dataMetas S Sv = true := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  unfold substitutionFor? at hx
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · cases hx; rfl
  · cases hx


/-- The collisions supply no data of their own. -/
theorem dme_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.dataMetas S Sv = true := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rw [List.mem_singleton.mp h]; rfl
    · split at h
      · rw [List.mem_singleton.mp h]; rfl
      · cases h
  · unfold chainUniqueMoves at h
    exact dme_of_mem_filterMap (fun _ _ h => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl) h
  · unfold consumerCollideMoves at h
    split at h
    · cases h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨F, s⟩, -, hx⟩ := List.mem_filterMap.mp (mem_of_mem_dedupFirstAux hx)
      dsimp only at hx
      obtain ⟨-, hx⟩ := Option.ite_none_right_eq_some.mp hx
      obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      rfl
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dme_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals cases h
        rfl) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact dme_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals cases h
        all_goals rfl) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
  · obtain ⟨_, _, rfl⟩ := mem_lastEqualityMoves h; rfl

/-- The merges, the orderings and the eager splits supply no data of their own. -/
theorem dme_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataMetas S Sv = true := by
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold mergeMoves at h
    simp only [List.mem_append] at h
    rcases h with h | h <;> (split at h <;> [skip; cases h]) <;>
      (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl)
  · unfold kdBeforeKuMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h <;> exact dme_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals cases h
        all_goals rfl) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · exact dme_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals cases h
        all_goals rfl) h
  · unfold eagerGroupSplitMoves at h
    split at h
    · cases h
    · exact dme_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals cases h
        rfl) h

/-- The moves on the goal's equations supply no data of their own. -/
theorem dme_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.dataMetas S Sv = true := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · unfold argwiseEquationMoves at h
    exact dme_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact dme_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact dme_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h


theorem dme_of_evaluationMove? {registry : GRuleRegistry Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry ctx next = some m) : m.1.dataMetas S Sv = true := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataMetas S Sv = true) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → b.1.dataMetas S Sv = true) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → b.1.dataMetas S Sv = true := by
    intro rs
    induction rs with
    | nil => exact fun _ best hb => hb
    | cons r rs ih =>
        intro hrs best hb
        refine ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _ fun b hb' => ?_
        have hr := hrs r List.mem_cons_self
        dsimp only at hb'
        split at hb'
        · split at hb'
          · split at hb'
            · cases hb'; exact hr
            · exact hb b hb'
          · cases hb'; exact hr
        · exact hb b hb'
  refine key _ (fun r hr => ?_) none (fun _ h => by cases h) m h
  unfold evaluationMoves at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact dme_of_mem_filterMap (fun _ _ h => by
        simp only [Option.ite_none_right_eq_some] at h
        obtain ⟨-, h⟩ := h
        cases h
        rfl) hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl


theorem dme_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.dataMetas S Sv = true := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dme_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.dataMetas S Sv = true := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dme_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.dataMetas S Sv = true := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · cases h

theorem dme_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.dataMetas S Sv = true := by
  unfold chainMoves at h
  exact dme_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dme_of_mem_formulaMoves {T : GTheory Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ formulaMoves T ctx memo) :
    r.dataMetas S Sv = true := by
  rw [formulaMoves_eq] at h
  refine dme_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  dco_cases ho

theorem dme_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.dataMetas S Sv = true := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled ctx A s (.solveAction s A) kdF tab =
      some r → r.dataMetas S Sv = true := by
    intro A s r h
    unfold originMove? at h
    dco_cases h
  rcases List.mem_append.mp h with h | h
  · exact dme_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact dme_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

theorem dme_premiseMove {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {r : Reduction Sig} (h : premiseMove ctx F s = some r) : r.dataMetas S Sv = true := by
  unfold premiseMove at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem dme_of_mem_producerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry D ctx memo bounded backstops) :
    r.dataMetas S Sv = true := by
  rw [producerMoves_eq] at h
  dsimp only at h
  exact dme_of_mem_filterMap (fun _ _ h => dme_premiseMove h) h

theorem dme_of_mem_chaseMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry D ctx memo next) : r.dataMetas S Sv = true := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves registry.theory ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → x.dataMetas S Sv = true :=
    fun _ hx => dme_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins →
      x.dataMetas S Sv = true :=
    fun _ hx => dme_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → x.dataMetas S Sv = true := by
    intro x hx
    have hx := mem_of_partition hdg hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact dme_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact dme_of_mem_falsumMoves h
  · exact dme_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem dme_of_mem_supplyMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves ctx) : r.dataMetas S Sv = true := by
  obtain ⟨s, l, rfl⟩ := mem_supplyMoves h
  rfl


end SearchMetasMoves

/-! ## The generators that supply data -/

open FormulaMoves AttackerMoves SearchInstances SearchMetasMoves

variable {Sd Sv : TermMetaId → Bool}

/-- **The saturation step binds patterns with metavariables the context has free**: an instance
does (`dataMetas_of_saturationMove?`), and a simplification in place binds none. -/
theorem dataMetas_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx)
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    r.dataMetas (freeIn ctx) (freeIn ctx) = true := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h1] at h
      cases h
      exact dataMetas_of_saturationMove? hK hlaw hd h1
  | none =>
      rw [h1] at h
      obtain ⟨_, _, rfl, -⟩ := simplifyInPlace?_spec h
      rfl

/-- **A solution of an equation in a group has metavariables the context has free**, over a
carrier whose normal forms invent no name and that has the shape law, on a context that passes
the scope's tests: it is the normal form of a quotient of the equation's sides and of one of their
metavariables by the group's operations, which are no destructors (`GTheory.ShapeLaw.groups`), so
its metavariables are the sides' (`MetasIn.normPat`). -/
theorem dataMetas_of_mem_groupEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (h : r ∈ groupEquationMoves registry ctx) :
    r.dataMetas (freeIn ctx) Sv = true := by
  unfold groupEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨G, hG, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨l, r'⟩, hlr, h⟩ := List.mem_flatMap.mp h
  have hmem := SearchNames.eq_mem_of_mem_eqTermList (List.mem_filter.mp hlr).1
  have he := hd.kept _ hmem
  simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
    Bool.and_eq_true] at he
  obtain ⟨hlM, hrM⟩ := metasIn_of_eq_mem hmem
  obtain ⟨hop, hinv⟩ := hlaw.groups G hG
  have hdiv : ∀ x a b : Sig.GTermPattern, x.passes ShapeTest.kept = true →
      a.passes ShapeTest.kept = true → b.passes ShapeTest.kept = true →
      (G.divP (.func G.op [x, a]) b).passes ShapeTest.kept = true := by
    intro x a b hx ha hb
    unfold SymbolGroup.divP
    cases hi : G.inv with
    | none => simp [GTermPattern.passes_func, hop, hx, ha, hb]
    | some i =>
        simp only [hi, Option.all_some, Bool.not_eq_eq_eq_not, Bool.not_true] at hinv
        simp [GTermPattern.passes_func, hop, hinv, hx, ha, hb]
  have hdivM : ∀ x a b : Sig.GTermPattern, MetasIn (CtxFree ctx) x → MetasIn (CtxFree ctx) a →
      MetasIn (CtxFree ctx) b → MetasIn (CtxFree ctx) (G.divP (.func G.op [x, a]) b) := by
    intro x a b hx ha hb
    unfold SymbolGroup.divP
    refine MetasIn.func fun y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact MetasIn.func fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> assumption
    · split
      · exact MetasIn.func fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          subst hz; exact hb
      · exact hb
  have hsol : ∀ x a b, x ∈ l.metas ++ r'.metas → a.passes ShapeTest.kept = true →
      b.passes ShapeTest.kept = true → MetasIn (CtxFree ctx) a → MetasIn (CtxFree ctx) b →
      (normPat registry.theory (G.divP (.func G.op [.metaVar x, a]) b)).metas.all
        (freeIn ctx) = true := by
    intro x a b hx ha hb haM hbM
    have hk := hdiv (.metaVar x) _ _ rfl ha hb
    rw [show ShapeTest.kept = ShapeTest.noDestructor.inf (.concrete GTerm.unprimed) from rfl,
      GTermPattern.passes_inf, Bool.and_eq_true, GTermPattern.passes_noDestructor] at hk
    refine all_freeIn_iff.mpr (MetasIn.normPat hK hk.1 (hdivM _ _ _ ?_ haM hbM))
    intro m hm
    simp only [GTermPattern.metas, List.mem_singleton] at hm
    subst hm
    rcases List.mem_append.mp hx with hx | hx
    · exact hlM _ hx
    · exact hrM _ hx
  split at h
  · unfold groupSolutions at h
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp h
    have hx' := List.mem_eraseDups.mp (List.mem_filter.mp
      (mem_sortBy.mp hx)).1
    dsimp only at h
    split at h
    · cases h
      exact hsol _ _ _ hx' he.2 he.1 hrM hlM
    · split at h
      · cases h
        exact hsol _ _ _ hx' he.1 he.2 hlM hrM
      · cases h
  · cases h

/-- A solution of an equation in a group the search takes has metavariables the context has free
(`dataMetas_of_mem_groupEquationMoves`). -/
theorem dataMetas_of_groupSolveMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (h : groupSolveMove? registry ctx next = some m) :
    m.1.dataMetas (freeIn ctx) Sv = true := by
  unfold groupSolveMove? at h
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  have hr' := dataMetas_of_mem_groupEquationMoves (Sv := Sv) hK hlaw hd hr
  split at h
  · split at h
    · cases h
    split at h
    · split at h
      · cases h
      · cases h; exact hr'
    · cases h
  · cases h

/-- A quotient in a group of the carrier of two patterns that pass the tests the scope keeps applies
no destructor, over a carrier with the shape law (`GTheory.ShapeLaw.groups`). -/
theorem constructorOnly_divP_of_kept {T : GTheory Sig} (hlaw : T.ShapeLaw)
    {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ T.groups) {a b : Sig.GTermPattern}
    (ha : a.passes ShapeTest.kept = true) (hb : b.passes ShapeTest.kept = true) :
    (G.divP a b).constructorOnly = true := by
  obtain ⟨hop, hinv⟩ := hlaw.groups G hG
  have hk : (G.divP a b).passes ShapeTest.kept = true := by
    unfold SymbolGroup.divP
    cases hi : G.inv with
    | none => simp [GTermPattern.passes_func, hop, ha, hb]
    | some i =>
        simp only [hi, Option.all_some, Bool.not_eq_eq_eq_not, Bool.not_true] at hinv
        simp [GTermPattern.passes_func, hop, hinv, ha, hb]
  rw [show ShapeTest.kept = ShapeTest.noDestructor.inf (.concrete GTerm.unprimed) from rfl,
    GTermPattern.passes_inf, Bool.and_eq_true, GTermPattern.passes_noDestructor] at hk
  exact hk.1

/-- **The data of a linear move have metavariables the context has free** where the normal form of
the quotient of the equation's sides has, and where the normal form of the unit that a root writes
has for a metavariable the context has free: a change of variables supplies a power of a variable
of the equation, and a root that variable and a product of powers of the other atoms of that
normal form, or the unit (`linearRootTerm`).  A variable is an atom of the normal form too
(`mem_atomsP_of_mem_groupCoefs`, `MetasIn.atomsP`). -/
theorem linearMove_dataMetas {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    {X : Ctx Sig} {l r : Sig.GTermPattern}
    (hn : MetasIn (CtxFree X) (normPat T (G.divP l r)))
    (hunit : ∀ x, CtxFree X x →
      MetasIn (CtxFree X) (normPat T (G.divP (.metaVar x) (.metaVar x))))
    {sorted defined : TermMetaId → Bool} {m : Reduction Sig}
    (h : linearMove T sorted defined G l r = some m) : m.dataMetas (freeIn X) Sv = true := by
  have hatom : ∀ e ∈ groupCoefs G (normPat T (G.divP l r)), MetasIn (CtxFree X) e.1 :=
    fun e he => MetasIn.atomsP G _ hn _ (SearchNames.mem_atomsP_of_mem_groupCoefs he)
  have hvar : ∀ e ∈ linearVars sorted (groupCoefs G (normPat T (G.divP l r))),
      MetasIn (CtxFree X) (Sig := Sig) (.metaVar e.1) := by
    intro e he
    unfold linearVars at he
    obtain ⟨⟨a, c⟩, ha, he⟩ := List.mem_filterMap.mp he
    cases a with
    | metaVar _ => cases he; exact hatom _ (List.mem_filter.mp ha).1
    | fresh _ | const _ | func _ _ => cases he
  unfold linearMove at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i x a y b _ hsort
    cases h
    have hy := hvar (y, b) (mem_sortBy.mp (by
      rw [hsort]; exact List.mem_cons_of_mem _ List.mem_cons_self))
    exact all_freeIn_iff.mpr (MetasIn.groupZPow hy _)
  · rename_i x g hsort
    have hx := hvar (x, g) (mem_sortBy.mp (by rw [hsort]; exact List.mem_cons_self))
    have hb : MetasIn (CtxFree X) (linearRootTerm T G x g
        (linearOthers sorted (groupCoefs G (normPat T (G.divP l r))))) := by
      have ho : ∀ e ∈ linearOthers sorted (groupCoefs G (normPat T (G.divP l r))),
          MetasIn (CtxFree X) e.1 := fun e he => hatom e (List.mem_filter.mp he).1
      generalize linearOthers sorted (groupCoefs G (normPat T (G.divP l r))) = os at ho
      match os, ho with
      | [], _ => exact hunit x (hx x (by simp [GTermPattern.metas]))
      | o :: os, ho =>
          exact MetasIn.groupProd _ _ (ho o List.mem_cons_self) fun e he => by
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            exact ho e' (List.mem_cons_of_mem _ he')
    split at h
    · cases h
    split at h <;> cases h <;>
      exact Bool.and_eq_true_iff.mpr ⟨all_freeIn_iff.mpr hx, all_freeIn_iff.mpr hb⟩
  · cases h

/-- **The linear moves and the naming supply data with metavariables the context has free**, over a
carrier whose normal forms invent no name and that has the shape law, on a context that passes the
scope's tests: the naming supplies no data of its own, and a linear move the powers of atoms of the
normal form of a quotient of the sides of an equation of the context, or the normal form of a
metavariable of the equation divided by itself (`linearMove_dataMetas`, `MetasIn.normPat`). -/
theorem dataMetas_of_nameTermMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hK : registry.theory.NamesKept)
    (hlaw : registry.theory.ShapeLaw) (hd : Passes ShapeTest.scope ctx)
    (h : nameTermMove? registry ctx next = some m) : m.1.dataMetas (freeIn ctx) Sv = true := by
  unfold nameTermMove? at h
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  have hm : m.1 = r := by
    cases r <;> simp only at h <;> try cases h
    all_goals
      split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h
  rw [hm]
  rcases List.mem_append.mp (List.mem_filter.mp hr).1 with hr | hr
  · obtain ⟨G, hG, l, r', hlr, sorted, defined, hm⟩ := SearchNames.mem_linearMoves hr
    have hmem := SearchNames.eq_mem_of_mem_eqTermList hlr
    have he := hd.kept _ hmem
    simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
      Bool.and_eq_true] at he
    obtain ⟨hlM, hrM⟩ := metasIn_of_eq_mem hmem
    have hxM : ∀ x, CtxFree ctx x → MetasIn (Sig := Sig) (CtxFree ctx) (.metaVar x) :=
      fun x hx m hm => by
        simp only [GTermPattern.metas, List.mem_singleton] at hm
        exact hm ▸ hx
    exact linearMove_dataMetas
      (MetasIn.normPat hK (constructorOnly_divP_of_kept hlaw hG he.1 he.2) (hlM.divP hrM))
      (fun x hx => MetasIn.normPat hK (constructorOnly_divP_of_kept hlaw hG rfl rfl)
        ((hxM x hx).divP (hxM x hx))) hm
  · unfold nameTermMoves at hr
    dsimp only at hr
    split at hr
    · cases hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr
      rfl

/-- **A split of two atoms of an equation in a group has atoms with metavariables the context has
free**: they are atoms of the sides of an equation of the context after the context's definitions
(`MetasIn.atomsP`, `MetasIn.resolveN`).  The kinds of pairs the search splits, two applications
of one symbol that the context marks irreducible among them, only choose among these atoms. -/
theorem dataMetas_of_mem_groupAtomMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ groupAtomMoves registry ctx memo) :
    r.dataMetas (freeIn ctx) Sv = true := by
  unfold groupAtomMoves at h
  dsimp only at h
  split at h
  · cases h
  have hres : ∀ p, MetasIn (CtxFree ctx) p → MetasIn (CtxFree ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p) :=
    fun p hp => MetasIn.resolveN (metasIn_ctxDefs _ _) _ hp
  generalize resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) =
    res at h hres
  obtain ⟨G, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨l, r'⟩, hlr, h⟩ := List.mem_flatMap.mp h
  obtain ⟨hlM, hrM⟩ :=
    metasIn_of_eq_mem (SearchNames.eq_mem_of_mem_eqTermList (List.mem_filter.mp hlr).1)
  split at h
  · cases h
  have hat : ∀ w ∈ (G.atomsP (res l) ++ G.atomsP (res r')).eraseDups,
      MetasIn (CtxFree ctx) w := by
    intro w hw
    rcases List.mem_append.mp (List.mem_eraseDups.mp hw) with hw | hw
    · exact MetasIn.atomsP G _ (hres l hlM) w hw
    · exact MetasIn.atomsP G _ (hres r' hrM) w hw
  obtain ⟨⟨u, i⟩, hu, h⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hv, h⟩ := List.mem_filterMap.mp h
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨-, h⟩ := h
  cases h
  have hu' : u ∈ (G.atomsP (res l) ++ G.atomsP (res r')).eraseDups :=
    List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hu)
  exact Bool.and_eq_true_iff.mpr ⟨all_freeIn_iff.mpr (hat u hu'),
    all_freeIn_iff.mpr (hat v (List.mem_of_mem_drop hv))⟩

/-- **Every move that completes a trace supplies data with metavariables the context has free**:
the splits of two atoms of an equation in a group (`dataMetas_of_mem_groupAtomMoves`); the other
moves supply none. -/
theorem dataMetas_of_mem_completionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ completionMoves registry ctx memo) :
    r.dataMetas (freeIn ctx) Sv = true := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dme_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dme_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dme_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact dme_of_mem_filterMap (fun _ _ h => by
        split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h) h
  · exact dataMetas_of_mem_groupAtomMoves h

/-- **An application to split on the way to a metavariable has the metavariables of a side of its
equation** (`of_mem_occursSplitTargets`). -/
theorem metas_of_mem_occursTargetsOf {argwise : Sig.FunSym → Bool}
    {irrs : List Sig.GTermPattern} {a b t : Sig.GTermPattern}
    (ht : t ∈ occursTargetsOf argwise irrs a b) : ∀ y ∈ t.metas, y ∈ a.metas ∨ y ∈ b.metas := by
  cases a with
  | metaVar x =>
      exact fun y hy => .inr ((of_mem_occursSplitTargets (P := ShapeTest.noDestructor)
        (argwise := argwise) (irrs := irrs) (x := x) ht).2.2.1 y hy)
  | fresh _ | const _ | func _ _ =>
      cases b with
      | metaVar x =>
          exact fun y hy => .inl ((of_mem_occursSplitTargets (P := ShapeTest.noDestructor)
            (argwise := argwise) (irrs := irrs) (x := x) ht).2.2.1 y hy)
      | fresh _ | const _ | func _ _ => simp [occursTargetsOf] at ht

/-- **A split of an equation by variants has sides with metavariables the context has free**:
they are the sides of a pair of the context's equations (`freeMetas_of_mem_ctxEqPairs`). -/
theorem dataMetas_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ variantEquationMoves registry ctx memo) :
    r.dataMetas Sd (freeIn ctx) = true := by
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals cases h
      rfl
    · obtain ⟨⟨l, r'⟩, hlr, h⟩ := List.mem_flatMap.mp h
      have hg := List.mem_eraseDups.mp (List.mem_filter.mp hlr).1
      have hl : l.metas.all (freeIn ctx) = true :=
        all_freeIn_iff.mpr fun m hm => freeMetas_of_mem_ctxEqPairs hg (.inl hm)
      have hr : r'.metas.all (freeIn ctx) = true :=
        all_freeIn_iff.mpr fun m hm => freeMetas_of_mem_ctxEqPairs hg (.inr hm)
      rcases List.mem_append.mp h with h | h <;>
        (obtain ⟨-, h⟩ := List.mem_ite_nil_right.mp h
         rw [List.mem_singleton.mp h]; simp [Reduction.dataMetas, hl, hr])
  · -- the splits where a closer stops inside a constraint: applications of the sides of an
    -- equation, or of a sort condition's term, after the definitions
    obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp h
    have hres : ∀ p, MetasIn (CtxFree ctx) p → MetasIn (CtxFree ctx)
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p) :=
      fun p hp => MetasIn.resolveN (metasIn_ctxDefs _ _) _ hp
    have htm : MetasIn (CtxFree ctx) t := by
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨⟨l, r'⟩, hlr, ht⟩ := List.mem_flatMap.mp ht
        have hg := List.mem_eraseDups.mp (List.mem_filter.mp hlr).1
        have hl := hres l (fun m hm => freeMetas_of_mem_ctxEqPairs hg (.inl hm))
        have hr := hres r' (fun m hm => freeMetas_of_mem_ctxEqPairs hg (.inr hm))
        rcases List.mem_append.mp ht with ht | ht
        · intro m hm
          rcases metas_of_mem_occursTargetsOf ht m hm with h' | h'
          · exact hl m h'
          · exact hr m h'
        · refine MetasIn.groupTargets ht fun p hp => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hl
          · exact hr
      · obtain ⟨c, hc, ht⟩ := List.mem_flatMap.mp ht
        refine MetasIn.groupTargets ht fun p hp => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]
        exact hres _ (metasIn_condPattern hc)
    repeat' split at h
    all_goals cases h
    simpa [Reduction.dataMetas] using all_freeIn_iff.mpr htm

/-- **The split of a `KU` by variants before its chase has sides with metavariables in `Sv`**
where its term does: both sides are the term. -/
theorem dataMetas_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (ht : t.metas.all Sv = true) (h : kuSplit? registry D ctx memo t = some r) :
    r.dataMetas Sd Sv = true := by
  unfold kuSplit? at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · cases h
      simp [Reduction.dataMetas, ht]
  · cases h

/-- **The premises the search chases have metavariables the context has free**: they are premises
of the context's nodes, whose metavariables the node mentions (`Node.mem_params_of_premise`). -/
theorem freeIn_of_mem_openPremises {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {F : GFactPattern Sig} {s : TimeMetaId} (h : (F, s) ∈ openPremises registry ctx) :
    ∀ m ∈ F.metas, CtxFree ctx m := by
  have hocc : ∀ x ∈ stateFactList ctx, ∀ m ∈ x.1.metas, CtxFree ctx m := by
    intro x hx m hm
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · rename_i n
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
      obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
      obtain ⟨x, hx, hmx⟩ := GFactPattern.mem_metas_subst_of _ F₀ hm
      refine ⟨_, hc, ?_⟩
      simp only [Constraint.freeMetas, Constraint.termMetas]
      exact Node.mem_metas_of_param (Node.mem_params_of_premise hF₀ x hx) hmx
    · cases hx
  have hfacts : ∀ x ∈ dedupFirst (if (solvedOccurrences ctx).isEmpty then stateFactList ctx
      else (stateFactList ctx).filter (!(solvedOccurrences ctx).contains ·)),
      ∀ m ∈ x.1.metas, CtxFree ctx m := fun x hx => by
    have := FormulaMoves.mem_of_mem_dedupFirstAux hx
    split at this
    · exact hocc x this
    · exact hocc x (List.mem_filter.mp this).1
  unfold openPremises at h
  dsimp only at h
  split at h
  · exact hfacts _ h
  · exact hfacts _ (List.mem_filter.mp h).1

/-- **The `KU` goals of the context's loggings have metavariables the context has free**: they
are terms of its formulas' actions. -/
theorem freeIn_of_mem_loggedKUGoals {ctx : Ctx Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : (t, s) ∈ loggedKUGoals ctx (readCtx ctx)) : ∀ m ∈ t.metas, CtxFree ctx m := by
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp h
  split at h
  · split at h
    · cases h
    · cases h
      intro m hm
      refine CtxFree.of_expand ⟨_, hc, ?_⟩
      simp [Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
        TraceFormula.termMetas, GActionPattern.metas, hm]
  · cases h

theorem dataMetas_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {bounded backstops : Bool}
    {r : Reduction Sig} (h : r ∈ rawAttackerMoves registry D ctx memo next bounded backstops) :
    r.dataMetas Sd (freeIn ctx) = true := by
  unfold rawAttackerMoves at h
  rcases List.mem_append.mp h with h | h
  swap
  · exact AttackerMoves.of_mem_rawLogged (fun _ _ => rfl)
      (fun _ _ _ hts hk => dataMetas_of_kuSplit?
        (all_freeIn_iff.mpr (freeIn_of_mem_loggedKUGoals hts)) hk) h
  obtain ⟨⟨F, s⟩, hFs, h⟩ := List.mem_filterMap.mp h
  have hF := freeIn_of_mem_openPremises hFs
  have hraw : ∀ F s r, rawAttackerMove? registry D ctx F s = some r →
      r.dataMetas Sd (freeIn ctx) = true := by
    intro F s r h
    unfold rawAttackerMove? at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  dsimp only at h
  simp only [Option.ite_none_left_eq_some] at h
  obtain ⟨-, -, h⟩ := h
  cases hr : rawAttackerMove? registry D ctx F s with
  | none => rw [hr] at h; cases F <;> cases h
  | some r' =>
      rw [hr] at h
      cases F with
      | KU t =>
          dsimp only at h
          cases hk : kuSplit? registry D ctx memo t with
          | some r₀ =>
              rw [hk] at h; cases h
              exact dataMetas_of_kuSplit? (all_freeIn_iff.mpr hF) hk
          | none =>
              rw [hk] at h
              dsimp only at h
              split at h
              · cases h
              · cases h; exact hraw _ _ _ hr
      | _ => cases h; exact hraw _ _ _ hr

/-- **Every move of the later tiers supplies data with metavariables the context has free**
(`laterTierMoves`). -/
theorem dataMetas_of_mem_laterTierMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ laterTierMoves registry D ctx memo next) :
    r.dataMetas (freeIn ctx) (freeIn ctx) = true :=
  of_mem_laterTierMoves (fun _ hr => dataMetas_of_mem_variantEquationMoves hr)
    (fun _ hr => dataMetas_of_mem_completionMoves hr)
    (fun _ _ _ hr => dataMetas_of_mem_rawAttackerMoves hr)
    (fun _ _ _ hr => dme_of_mem_producerMoves hr) (fun _ hr => dme_of_mem_chainMoves hr)
    (fun _ hr => dme_of_mem_supplyMoves hr)
    (fun _ hr => by obtain ⟨_, _, rfl⟩ := mem_actionMoves hr; rfl)
    (fun _ hr => by rcases mem_explainMoves hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    (fun _ hr => by obtain ⟨_, _, _, -, rfl⟩ := mem_provenanceMoves hr; rfl) h

/-- **A substitution of a round supplies no data of its own** (`RoundMove`). -/
theorem dataMetas_of_roundMove {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : RoundMove registry next ctx m) :
    m.1.dataMetas Sd Sv = true := by
  obtain ⟨x, t, hx⟩ := h
  unfold substitutionFor? at hx
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · cases hx; rfl
  · cases hx

/-- **Every move `rankedMoves` offers supplies data with metavariables the context has free**, on
a context that passes the scope's tests, over a carrier whose normal forms invent no name and that
has the shape law. -/
theorem dataMetas_of_mem_rankedMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (h : m ∈ rankedMoves registry D ctx memo next) :
    m.1.dataMetas (freeIn ctx) (freeIn ctx) = true := by
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact of_simplificationMove?
      (Q := fun m => m.1.dataMetas (freeIn ctx) (freeIn ctx) = true)
      (fun _ hm => dme_of_substitutionMove? hm)
      (fun _ hm => dataMetas_of_groupSolveMove? hK hlaw hd hm)
      (fun _ hm => dataMetas_of_roundMove hm) (fun _ _ hr _ => dme_of_mem_collisionMoves hr)
      (fun _ hm => by obtain ⟨_, _, h1, -⟩ := substituteSlotMove?_spec hm; rw [h1]; rfl)
      (fun _ _ hr hm => by rw [searchAccept_fst hm]; exact dme_of_mem_eagerMoves hr)
      (fun _ _ hr _ => dme_of_mem_equationMoves hr)
      (fun _ _ hr _ => dataMetas_of_saturationStep? hK hlaw hd hr) hm'
  · refine of_mem_acrossTierMoves
      (Q := fun m => m.1.dataMetas (freeIn ctx) (freeIn ctx) = true) ?_
      (fun _ hm => dataMetas_of_nameTermMove? hK hlaw hd hm) (fun _ hm => dme_of_evaluationMove? hm)
      (fun _ _ hr _ => dataMetas_of_saturationStep? hK hlaw hd hr) h
    intro r m hm hr
    rw [searchAccept_fst hm]
    rcases hr with hr | hr | hr | hr
    · exact dme_of_mem_splitAtomsMoves hr
    · exact dme_of_mem_splitEqMoves hr
    · exact dme_of_mem_chaseMoves hr
    · exact dataMetas_of_mem_laterTierMoves hr

/-- **Every move the search takes supplies data with metavariables the context has free**, on a
context that passes the scope's tests, over a carrier whose normal forms invent no name and that
has the shape law: `acceptedMoves` keeps moves of `rankedMoves` (`dataMetas_of_mem_rankedMoves`).
-/
theorem dataMetas_of_mem_acceptedMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (h : m ∈ acceptedMoves registry D ctx memo next) :
    m.1.dataMetas (freeIn ctx) (freeIn ctx) = true :=
  dataMetas_of_mem_rankedMoves hK hlaw hd (List.mem_filter.mp h).1

/-- **A move the search may take at the leaf `l`**: one `acceptedMoves` offers, whether or not
the search would close the leaf at once, or a substitution of a round (`RoundMove`), as
`SearchReachable` steps take them. -/
def SearchMove (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (l : OpenLeaf Sig)
    (m : Reduction Sig × List (Supply × Ctx Sig)) : Prop :=
  m ∈ acceptedMoves registry D l.ctx l.memo l.next ∨ RoundMove registry l.next l.ctx m

/-- **Every move the search's model takes at a leaf supplies data with metavariables the leaf has
free**, where the leaf passes the scope's tests, over a carrier whose normal forms invent no name
and that has the shape law: a move of `acceptedMoves` (`dataMetas_of_mem_acceptedMoves`) or a
substitution of a round (`dataMetas_of_roundMove`).  The data are the bindings of an instance, the
term an equation of a group is solved for, the two atoms of a split of an equation in a group,
the term of a change of variables, the two sides of a root, and the two sides of a split by
variants (`Reduction.dataMetas`). -/
theorem SearchMove.dataMetas {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {l : OpenLeaf Sig} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope l.ctx) (h : SearchMove registry D l m) :
    m.1.dataMetas (freeIn l.ctx) (freeIn l.ctx) = true :=
  h.elim (fun h => dataMetas_of_mem_acceptedMoves hK hlaw hd h) dataMetas_of_roundMove

end Tamalean.Core.Refutation.Search
