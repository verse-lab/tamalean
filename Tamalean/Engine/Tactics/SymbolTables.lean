module

public import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Engine.Tactics.SearchCompiled
public import Lean.Meta.Transform

/-!
# The search reads per-symbol functions off tables

The compiled search asks the theory, the destructors and the signature about one function symbol
at a time: whether it is opaque, keeps its head or is a destructor, and its arity.  Each answer is
a call of a closure over the theory or the signature, which the search's threads share.  Over a
signature whose function symbols are positions (`Fin n`), as a numbered model's are, each such
function is computed once, before the search, as bit masks, and its closure reads them.

To the kernel each table is the identity (`rtabulate`, `dtabulate`, `stabulate`); compiled code
builds the tables (`@[csimp]`), by the lemmas that reading a table gives the function back
(`readAt_maskOf`, `arity8_maskAt`).  `tabulate` puts them into the search's term, which the
search tactics evaluate (`searchTerm`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.SymbolTables

/-! ## Boolean functions of a symbol -/

/-- The mask of `g`: bit `i` is `g i`. -/
def maskOf : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, g => (if g 0 then 1 else 0) + 2 * maskOf n (fun i => g i.succ)

theorem testBit_maskOf : ∀ (n : Nat) (g : Fin n → Bool) (i : Fin n),
    (maskOf n g).testBit i.val = g i
  | 0, _, i => i.elim0
  | n + 1, g, ⟨0, _⟩ => by
      simp only [maskOf, Nat.testBit_zero]
      cases h : g 0 <;> simp [h] <;> omega
  | n + 1, g, ⟨i + 1, hi⟩ => by
      rw [maskOf, Nat.testBit_succ]
      have : ((if g 0 then 1 else 0) + 2 * maskOf n (fun j => g j.succ)) / 2
          = maskOf n (fun j => g j.succ) := by split <;> omega
      rw [this]
      exact testBit_maskOf n (fun j => g j.succ) ⟨i, by omega⟩

/-- Bit `f` of the mask `m`. -/
@[noinline] def readFin {n : Nat} (m : Nat) (f : Fin n) : Bool := m.testBit f.val

/-- Bit `f` of the mask `m`, for symbols that are positions. -/
def readAt {α : Type} {n : Nat} (h : α = Fin n) (m : Nat) (f : α) : Bool := readFin m (cast h f)

/-- **Reading the mask of `g` gives `g`.** -/
theorem readAt_maskOf {α : Type} {n : Nat} (h : α = Fin n) (g : α → Bool) :
    readAt h (maskOf n (fun i => g (cast h.symm i))) = g := by
  subst h
  funext f
  simp only [readAt, readFin, cast_eq, testBit_maskOf]

/-- `g` read off its mask, computed here, once: a partial application, which holds the mask. -/
def table {α : Type} (n : Nat) (h : α = Fin n) (g : α → Bool) : {g' : α → Bool // g' = g} :=
  ⟨readAt h (maskOf n (fun i => g (cast h.symm i))), readAt_maskOf h g⟩

variable {TSig : GTermSignature}

/-- `R` with its gates replaced by equal ones. -/
def withGates (R : RTheory TSig) (iso : {g // g = R.isOpaque}) (ss : {g // g = R.shapeSafe})
    (tw : {g // g = R.towerHead}) (ka : {g // g = R.keepsArgs}) : RTheory TSig :=
  { R with
    isOpaque := iso.1
    shapeSafe := ss.1
    gated := by rcases iso with ⟨_, rfl⟩; rcases ss with ⟨_, rfl⟩; exact R.gated
    acInTheory := by rcases iso with ⟨_, rfl⟩; exact R.acInTheory
    towerHead := tw.1
    towerHead_sound := by
      rcases iso with ⟨_, rfl⟩; rcases tw with ⟨_, rfl⟩; exact R.towerHead_sound
    keepsArgs := ka.1
    keepsArgs_sound := by rcases ka with ⟨_, rfl⟩; exact R.keepsArgs_sound
    alienHead_sound := by rcases iso with ⟨_, rfl⟩; exact R.alienHead_sound
    variants_sound := by rcases iso with ⟨_, rfl⟩; exact R.variants_sound
    groups_sound := by rcases iso with ⟨_, rfl⟩; exact R.groups_sound
    rings_sound := by rcases iso with ⟨_, rfl⟩; exact R.rings_sound
    unions_sound := by rcases iso with ⟨_, rfl⟩; exact R.unions_sound
    sums_sound := by rcases iso with ⟨_, rfl⟩; exact R.sums_sound }

theorem withGates_eq (R : RTheory TSig) (iso : {g // g = R.isOpaque})
    (ss : {g // g = R.shapeSafe}) (tw : {g // g = R.towerHead}) (ka : {g // g = R.keepsArgs}) :
    withGates R iso ss tw ka = R := by
  rcases iso with ⟨_, rfl⟩; rcases ss with ⟨_, rfl⟩; rcases tw with ⟨_, rfl⟩
  rcases ka with ⟨_, rfl⟩
  rfl

/-- **`R`, whose compiled code reads its gates off tables** (`rtabulateImpl`). -/
def rtabulate (_n : Nat) (_h : TSig.FunSym = Fin _n) (R : RTheory TSig) : RTheory TSig := R

/-- `R` with its gates read off tables. -/
def rtabulateImpl (n : Nat) (h : TSig.FunSym = Fin n) (R : RTheory TSig) : RTheory TSig :=
  withGates R (table n h R.isOpaque) (table n h R.shapeSafe) (table n h R.towerHead)
    (table n h R.keepsArgs)

@[csimp] theorem rtabulate_eq_impl : @rtabulate = @rtabulateImpl := by
  funext TSig n h R
  exact (withGates_eq R _ _ _ _).symm

/-- **The destructors `D`, whose compiled code reads `isDestructor` off a table**
(`dtabulateImpl`). -/
@[instance_reducible] def dtabulate (_n : Nat) (_h : TSig.FunSym = Fin _n) (D : Destructors TSig) :
    Destructors TSig := D

/-- `D` with `isDestructor` read off a table. -/
@[instance_reducible] def dtabulateImpl (n : Nat) (h : TSig.FunSym = Fin n)
    (D : Destructors TSig) : Destructors TSig :=
  ⟨(table n h D.isDestructor).1⟩

@[csimp] theorem dtabulate_eq_impl : @dtabulate = @dtabulateImpl := by
  funext TSig n h D
  cases D with
  | mk d => exact congrArg Destructors.mk (table n h d).2.symm

/-! ## Arities -/

/-- An arity read off eight masks: the first `k` whose mask has bit `f`. -/
@[noinline] def arity8 {n : Nat} (m0 m1 m2 m3 m4 m5 m6 m7 : Nat) (f : Fin n) : Nat :=
  if m0.testBit f.val then 0 else if m1.testBit f.val then 1 else
  if m2.testBit f.val then 2 else if m3.testBit f.val then 3 else
  if m4.testBit f.val then 4 else if m5.testBit f.val then 5 else
  if m6.testBit f.val then 6 else if m7.testBit f.val then 7 else 0

/-- The mask of the positions where `g` is `k`. -/
def maskAt (n : Nat) (g : Fin n → Nat) (k : Nat) : Nat := maskOf n (fun i => g i == k)

/-- **Reading the eight masks of `g` gives `g`**, at an arity below 8. -/
theorem arity8_maskAt (n : Nat) (g : Fin n → Nat) (f : Fin n) (hf : g f < 8) :
    arity8 (maskAt n g 0) (maskAt n g 1) (maskAt n g 2) (maskAt n g 3) (maskAt n g 4)
      (maskAt n g 5) (maskAt n g 6) (maskAt n g 7) f = g f := by
  simp only [arity8, maskAt, testBit_maskOf, beq_iff_eq]
  generalize g f = a at hf ⊢
  match a, hf with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- An arity read off eight masks, for symbols that are positions. -/
def arityAt {α : Type} {n : Nat} (h : α = Fin n) (m0 m1 m2 m3 m4 m5 m6 m7 : Nat) (f : α) : Nat :=
  arity8 m0 m1 m2 m3 m4 m5 m6 m7 (cast h f)

/-- The arities of `S` read off their masks, computed here, once, where every arity is below 8. -/
def arityTable (n : Nat) (S : GProtocolSignature) (h : S.FunSym = Fin n)
    (hb : ∀ i : Fin n, S.funArity (cast h.symm i) < 8) : {g : S.FunSym → Nat // g = S.funArity} :=
  ⟨arityAt h (maskAt n (fun i => S.funArity (cast h.symm i)) 0)
      (maskAt n (fun i => S.funArity (cast h.symm i)) 1)
      (maskAt n (fun i => S.funArity (cast h.symm i)) 2)
      (maskAt n (fun i => S.funArity (cast h.symm i)) 3)
      (maskAt n (fun i => S.funArity (cast h.symm i)) 4)
      (maskAt n (fun i => S.funArity (cast h.symm i)) 5)
      (maskAt n (fun i => S.funArity (cast h.symm i)) 6)
      (maskAt n (fun i => S.funArity (cast h.symm i)) 7),
    by
      funext f
      simp only [arityAt]
      rw [arity8_maskAt n (fun i => S.funArity (cast h.symm i)) (cast h f) (hb _)]
      simp only [cast_cast, cast_eq]⟩

/-- `S` with its arities replaced by equal ones. -/
def withArity (S : GProtocolSignature) (a : {g : S.FunSym → Nat // g = S.funArity}) :
    GProtocolSignature :=
  { S with funArity := a.1 }

theorem withArity_eq (S : GProtocolSignature) (a : {g : S.FunSym → Nat // g = S.funArity}) :
    withArity S a = S := by
  rcases a with ⟨_, rfl⟩
  rfl

/-- **`S`, whose compiled code reads its arities off a table** (`stabulateImpl`). -/
def stabulate (_n : Nat) (S : GProtocolSignature) (_h : S.FunSym = Fin _n) : GProtocolSignature :=
  S

/-- `S` with its arities read off a table, where every arity is below 8; else `S`. -/
def stabulateImpl (n : Nat) (S : GProtocolSignature) (h : S.FunSym = Fin n) :
    GProtocolSignature :=
  if hb : ∀ i : Fin n, S.funArity (cast h.symm i) < 8 then withArity S (arityTable n S h hb)
  else S

@[csimp] theorem stabulate_eq_impl : @stabulate = @stabulateImpl := by
  funext n S h
  unfold stabulate stabulateImpl
  split
  · exact (withArity_eq S _).symm
  · rfl

/-! ## Into the search's term -/

open Lean Meta

/-- The term signature of the protocol signature `sig`. -/
def termSig (sig : Expr) : Expr :=
  mkApp (mkConst ``GActionSignature.toGTermSignature)
    (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)

/-- `n` and the proof of `Fin n = Fin n`, where the function symbols of the term signature `tsig`
are the positions `Fin n`. -/
def finOf? (tsig : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnf (mkApp (mkConst ``GTermSignature.FunSym) tsig)
  unless ty.isAppOfArity ``Fin 1 do return none
  return some (ty.appArg!, ← mkEqRefl (mkApp (mkConst ``Fin) ty.appArg!))

/-- `e` applies a constant that gives an `S` to all its arguments, and is not a table. -/
def fullAppOf? (S : Name) (e : Expr) : MetaM Bool := do
  let .const c _ := e.getAppFn | return false
  if c == ``rtabulate || c == ``dtabulate || c == ``stabulate then return false
  let some ci := (← getEnv).find? c | return false
  let rec arity : Expr → Nat → Option Nat
    | .forallE _ _ b _, k => arity b (k + 1)
    | b, k => if b.isAppOf S then some k else none
  return arity ci.type 0 == some e.getAppNumArgs

/-- **The search's term `e`, its per-symbol functions read off tables**, over every signature
whose function symbols are positions: each application that gives a rewrite theory becomes
`rtabulate` of it, each model's destructors `dtabulate` of them, and each signature `stabulate`
of it, bound once at the root, so that it is not built again under a binder.  The kernel reads
the result as `e`. -/
def tabulate (e : Expr) : MetaM Expr := do
  let e ← Meta.transform e (post := fun sub => do
    if sub.isAppOfArity ``DestructorRules.instDestructors 2 then
      let some (n, h) ← finOf? (sub.getArg! 0) | return .done sub
      return .done (mkAppN (mkConst ``dtabulate) #[sub.getArg! 0, n, h, sub])
    if ← fullAppOf? ``RTheory sub then
      let ty ← whnf (← inferType sub)
      if ty.isAppOfArity ``RTheory 1 then
        if let some (n, h) ← finOf? ty.appArg! then
          return .done (mkAppN (mkConst ``rtabulate) #[ty.appArg!, n, h, sub])
    return .continue)
  let sigs ← IO.mkRef (#[] : Array Expr)
  Meta.forEachExpr e fun sub => do
    unless sub.hasLooseBVars || sub.hasFVar || (← sigs.get).contains sub do
      if ← fullAppOf? ``GProtocolSignature sub then
        if (← finOf? (termSig sub)).isSome then sigs.modify (·.push sub)
  (← sigs.get).foldlM (init := e) fun e sig => do
    let some (n, h) ← finOf? (termSig sig) | return e
    withLetDecl `sig (mkConst ``GProtocolSignature) (mkAppN (mkConst ``stabulate) #[n, sig, h])
      fun x => mkLetFVars #[x] (e.replace fun s => if s == sig then some x else none)

/-- **The term the compiled search runs**: `e` over the copy of its signature
(`SearchCompiled.boxSymbols`), its per-symbol functions read off tables. -/
def searchTerm (e : Expr) : MetaM Expr := do
  tabulate (← SearchCompiled.boxSymbols e)

end Tamalean.Engine.SymbolTables
