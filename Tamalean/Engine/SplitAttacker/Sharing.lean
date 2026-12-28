module

public import Tamalean.Spec.Model
public import Tamalean.Engine.SplitAttacker.Theory
public import Tamalean.Engine.Theory.DestructorLayer

/-!
# Constructor sharing

A model's theories combine by the generic lemmas (`Tamalean/Metatheory/SplitAttacker/Sharing.lean`)
when no theory's defined symbol is a symbol of another (`ConstructorSharing`) and each layer's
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
  if isLayer T then (rewriteRulesOf T).map (·.head.1) else T.decls

/-- **A theory's symbols**, as sharing reads them: those a layer's equations apply; every
declaration of a base theory. -/
def sharingDecls (T : Theory) : List Decl :=
  if isLayer T then T.equations.flatMap fun e => (symbolsOf e.1 ++ symbolsOf e.2).map (·.1)
  else T.decls

/-- No defined symbol of `T` is a symbol of `T'`. -/
def definesNoneOf (T T' : Theory) : Bool :=
  (definedDecls T).all fun d => !(sharingDecls T').contains d

/-- **Constructor sharing**: no theory's defined symbol is a symbol of another theory of the
list. -/
def ConstructorSharing (ts : List Theory) : Prop :=
  ts.Pairwise fun T T' => definesNoneOf T T' = true ∧ definesNoneOf T' T = true

instance (ts : List Theory) : Decidable (ConstructorSharing ts) :=
  inferInstanceAs (Decidable (List.Pairwise _ ts))

/-- **A layer's equations are rules of the destructor layer on their own**: right-hand sides
admitted, one rule per head, no fresh name in an argument, and no head in an argument or a
right-hand side. -/
def layerOk (T : Theory) : Bool :=
  let rs := rewriteRulesOf T
  let isHead := fun g => rs.any (·.head == g)
  rs.all (·.rhsAdmitted) && decide (rs.Pairwise fun a b => a.head ≠ b.head) &&
    rs.all (fun r => GTerm.freshFreeList r.args) &&
    rs.all (fun r => patAvoidsList isHead r.args && patAvoids isHead r.rhs)

/-- A theory's own check: a layer passes `layerOk`. -/
def LayerOk (T : Theory) : Prop := isLayer T = true → layerOk T = true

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
is a symbol of the `j`-th.  Empty exactly when `ConstructorSharing ts` holds. -/
def sharingClashes (ts : List Theory) : List String :=
  ts.zipIdx.flatMap fun (T, i) => ts.zipIdx.flatMap fun (T', j) =>
    if i == j then []
    else ((definedDecls T).filter (sharingDecls T').contains).map fun d => s!"{d.name} {i} {j}"

/-- What breaks the layers' own checks: `"twice f i"` for a head of two equations of the `i`-th
theory, `"below f i"` for a head that one of its equations applies below the root, `"rule i"`
otherwise.  Empty exactly when `LayersOk ts` holds. -/
def layerProblems (ts : List Theory) : List String :=
  ts.zipIdx.flatMap fun (T, i) =>
    if !isLayer T || layerOk T then [] else
      let rs := rewriteRulesOf T
      let twice := rs.filter fun r => (rs.filter (·.head == r.head)).length > 1
      let below := rs.filter fun r => rs.any fun r' =>
        (symbolsOfList r'.args ++ symbolsOf r'.rhs).contains r.head
      let named := twice.map (s!"twice {·.head.1.name} {i}") ++
        below.map (s!"below {·.head.1.name} {i}")
      if named.isEmpty then [s!"rule {i}"] else named

/-! ## The builtins' own checks, once each -/

namespace Theories
open Tamalean.Spec.Theories

theorem Pairing.layerOk : LayerOk Pairing.theory := by decide
theorem Hashing.layerOk : LayerOk Hashing.theory := by decide
theorem SymmetricEncryption.layerOk : LayerOk SymmetricEncryption.theory := by decide
theorem AsymmetricEncryption.layerOk : LayerOk AsymmetricEncryption.theory := by decide
theorem Signing.layerOk : LayerOk Signing.theory := by decide
theorem RevealingSigning.layerOk : LayerOk RevealingSigning.theory := by decide
theorem DHGroup.layerOk : LayerOk DHGroup.theory := by decide
theorem Xor.layerOk : LayerOk Xor.theory := by decide
theorem Multiset.layerOk : LayerOk Multiset.theory := by decide
theorem DHModule.layerOk : LayerOk DHModule.theory := by decide

end Theories

end Tamalean.Engine.SplitAttacker
