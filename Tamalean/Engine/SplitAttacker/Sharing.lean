module

public import Tamalean.Spec.Model
public import Tamalean.Engine.SplitAttacker.Theory
public import Tamalean.Engine.Theory.DestructorLayer

/-!
# Constructor sharing

A model's theories combine by the generic lemmas (`Tamalean/Metatheory/SplitAttacker/Sharing.lean`)
when no theory's defined symbol is a symbol of another (`SharesOnlyConstructors`) and each layer's
equations are rules of the destructor layer on their own (`layerOk`).  A layer defines the heads of
its equations, and its symbols are those its equations apply; a base theory defines and has all its
declarations.  Constructors such as `pk` may be shared.  A model that violates either condition
keeps its meaning; the generic lemmas do not apply to it.
-/

@[expose] public section

namespace Tamalean.Engine.SplitAttacker

open Tamalean.Spec

variable {TSig : GTermSignature}

mutual
/-- The symbols a pattern applies. -/
def symbolsOf : GTermPattern TSig → List TSig.FunSym
  | .func f ps => f :: symbolsOfList ps
  | _ => []

/-- The symbols the patterns apply. -/
def symbolsOfList : List (GTermPattern TSig) → List TSig.FunSym
  | [] => []
  | p :: ps => symbolsOf p ++ symbolsOfList ps
end

/-- An equation `f(args) = r` as the rule `f(args) → r`. -/
def ruleOf? : GTermPattern TSig × GTermPattern TSig → Option (GRewriteRule TSig)
  | (.func f args, r) => some ⟨f, args, r⟩
  | _ => none

/-- A theory's equations as rewrite rules, over its own declarations. -/
def rewriteRulesOf (T : Theory) : List (GRewriteRule (Decl.tsig T.decls)) :=
  T.equations.filterMap ruleOf?

/-- **A theory's defined symbols**: a layer's equations' heads; every declaration of a base
theory. -/
def definedDecls (T : Theory) : List Decl :=
  if inDestructorLayer T then (rewriteRulesOf T).map (·.head.1) else T.decls

/-- **A theory's symbols**, as sharing reads them: those a layer's equations apply; every
declaration of a base theory. -/
def sharingDecls (T : Theory) : List Decl :=
  if inDestructorLayer T then
    T.equations.flatMap fun e => (symbolsOf e.1 ++ symbolsOf e.2).map (·.1)
  else T.decls

/-- No defined symbol of `T` is a symbol of `T'`. -/
def definesNoneOf (T T' : Theory) : Bool :=
  (definedDecls T).all fun d => !(sharingDecls T').contains d

/-- **Constructor sharing**: no theory's defined symbol is a symbol of another theory of the
list. -/
def SharesOnlyConstructors (ts : List Theory) : Prop :=
  ts.Pairwise fun T T' => definesNoneOf T T' = true ∧ definesNoneOf T' T = true

instance (ts : List Theory) : Decidable (SharesOnlyConstructors ts) :=
  inferInstanceAs (Decidable (List.Pairwise _ ts))

/-- **A layer's equations are rules of the destructor layer on their own**: right-hand sides
admitted, one rule per head, no fresh name in an argument, no head in an argument or a right-hand
side, and each symbol applied to its arity. -/
def layerOk (T : Theory) : Bool :=
  let rs := rewriteRulesOf T
  let isHead := fun g => rs.any (·.head == g)
  rs.all (·.rhsAdmitted) && decide (rs.Pairwise fun a b => a.head ≠ b.head) &&
    rs.all (fun r => GTerm.freshFreeList r.args) &&
    rs.all (fun r => patAvoidsList isHead r.args && patAvoids isHead r.rhs) &&
    rs.all (fun r => (GTerm.func r.head r.args : GTermPattern _).wellFormed)

/-- A theory's own check: a layer passes `layerOk`. -/
def LayerOk (T : Theory) : Prop := inDestructorLayer T = true → layerOk T = true

instance (T : Theory) : Decidable (LayerOk T) := inferInstanceAs (Decidable (_ → _))

/-- Every theory of the list passes its own check. -/
def LayersOk (ts : List Theory) : Prop := ∀ T ∈ ts, LayerOk T

theorem LayersOk.nil : LayersOk [] := nofun

theorem LayersOk.cons {T : Theory} {ts : List Theory} (h : LayerOk T) (hs : LayersOk ts) :
    LayersOk (T :: ts) := by
  intro T' hT'
  rcases List.mem_cons.mp hT' with rfl | hT'
  · exact h
  · exact hs T' hT'

/-! ## For the frontend's messages -/

/-- What breaks constructor sharing: `"f i j"` for a defined symbol `f` of the `i`-th theory that
is a symbol of the `j`-th.  Empty exactly when `SharesOnlyConstructors ts` holds. -/
def sharingClashes (ts : List Theory) : List String :=
  ts.zipIdx.flatMap fun (T, i) => ts.zipIdx.flatMap fun (T', j) =>
    if i == j then []
    else ((definedDecls T).filter (sharingDecls T').contains).map fun d => s!"{d.name} {i} {j}"

/-- What breaks the layers' own checks: `"twice f i"` for a head of two equations of the `i`-th
theory, `"below f i"` for a head that one of its equations applies below the root, `"rule i"`
otherwise.  Empty exactly when `LayersOk ts` holds. -/
def layerProblems (ts : List Theory) : List String :=
  ts.zipIdx.flatMap fun (T, i) =>
    if !inDestructorLayer T || layerOk T then [] else
      let rs := rewriteRulesOf T
      let twice := rs.filter fun r => (rs.filter (·.head == r.head)).length > 1
      let below := rs.filter fun r => rs.any fun r' =>
        (symbolsOfList r'.args ++ symbolsOf r'.rhs).contains r.head
      let named := twice.map (s!"twice {·.head.1.name} {i}") ++
        below.map (s!"below {·.head.1.name} {i}")
      if named.isEmpty then [s!"rule {i}"] else named

/-! ## The builtins, checked once

A model's checks take each builtin of its list by its position in `builtins` (`Coded`): two
builtins share only constructors by one decided table (`builtins_compatible`), and each passes its
own check (`builtins_layerOk`).  The kernel evaluates only the pairs and the checks that involve
another theory, such as the model's own. -/

open Tamalean.Spec.Theories in
/-- The builtin theories, implicit pairing first. -/
def builtins : List Theory :=
  [Pairing.theory, Hashing.theory, SymmetricEncryption.theory, AsymmetricEncryption.theory,
    Signing.theory, RevealingSigning.theory, DHGroup.theory, Xor.theory, Multiset.theory,
    DHModule.theory]

/-- Neither theory defines a symbol of the other. -/
def compatible (T T' : Theory) : Bool := definesNoneOf T T' && definesNoneOf T' T

/-- The pairs of builtins, by position, that are not `compatible`: the two Diffie–Hellman
theories. -/
def builtinClashes : List (Nat × Nat) := [(6, 9)]

/-- Two distinct builtins, by position, that `builtinClashes` does not list. -/
def builtinsCompatible (i j : Nat) : Bool :=
  i != j && i < builtins.length && j < builtins.length &&
    !builtinClashes.contains (i, j) && !builtinClashes.contains (j, i)

theorem builtins_compatible : ∀ i (hi : i < builtins.length) j (hj : j < builtins.length),
    builtinsCompatible i j = true → compatible builtins[i] builtins[j] = true := by
  decide +kernel

theorem builtins_layerOk : ∀ T ∈ builtins, LayerOk T := by decide +kernel

/-- **A theory of a model's list, with a code**: `some i` when it is the builtin at position `i`,
`none` otherwise. -/
abbrev Coded := Theory × Option Nat

/-- The theory a code stands for: the builtin at its position, if there is one. -/
def Coded.theory : Coded → Theory
  | (T, some i) => builtins.getD i T
  | (T, none) => T

/-- Two coded theories are `compatible`: two builtins by the table, others by evaluation. -/
def Coded.compatible : Coded → Coded → Bool
  | (_, some i), (_, some j) => builtinsCompatible i j
  | a, b => SplitAttacker.compatible a.theory b.theory

/-- A coded theory passes its own check: a builtin by `builtins_layerOk`, others by evaluation. -/
def Coded.layerOk : Coded → Bool
  | (_, some i) => decide (i < builtins.length)
  | (T, none) => decide (LayerOk T)

theorem Coded.compatible_sound {a b : Coded} (h : a.compatible b = true) :
    definesNoneOf a.theory b.theory = true ∧ definesNoneOf b.theory a.theory = true := by
  have hc : SplitAttacker.compatible a.theory b.theory = true := by
    rcases a with ⟨T, _ | i⟩ <;> rcases b with ⟨T', _ | j⟩ <;> try exact h
    simp only [Coded.compatible, builtinsCompatible, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at h
    simp only [Coded.theory, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1.1.1.2,
      List.getElem?_eq_getElem h.1.1.2, Option.getD_some]
    exact builtins_compatible i h.1.1.1.2 j h.1.1.2 (by
      simp only [builtinsCompatible, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact h)
  simpa only [SplitAttacker.compatible, Bool.and_eq_true] using hc

theorem Coded.layerOk_sound {a : Coded} (h : a.layerOk = true) : LayerOk a.theory := by
  rcases a with ⟨T, _ | i⟩
  · exact of_decide_eq_true h
  · have hi : i < builtins.length := of_decide_eq_true h
    simp only [Coded.theory, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
    exact builtins_layerOk _ (List.getElem_mem hi)

/-- **Constructor sharing from codes**: the theories `ts`, which the codes `cs` stand for, share
only constructors when each pair is `Coded.compatible`. -/
theorem sharesOnlyConstructors_of_coded {ts : List Theory} {cs : List (Option Nat)}
    (hcs : (ts.zip cs).map Coded.theory = ts)
    (h : (ts.zip cs).Pairwise fun a b => Coded.compatible a b = true) :
    SharesOnlyConstructors ts := by
  rw [← hcs]
  exact List.pairwise_map.mpr (h.imp Coded.compatible_sound)

/-- **The layers' checks from codes**: each theory of `ts`, which the codes `cs` stand for, passes
its own check when it passes `Coded.layerOk`. -/
theorem layersOk_of_coded {ts : List Theory} {cs : List (Option Nat)}
    (hcs : (ts.zip cs).map Coded.theory = ts) (h : (ts.zip cs).all Coded.layerOk = true) :
    LayersOk ts := by
  rw [← hcs]
  intro T hT
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hT
  exact Coded.layerOk_sound (List.all_eq_true.mp h a ha)

end Tamalean.Engine.SplitAttacker
