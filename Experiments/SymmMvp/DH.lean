import Lean

/-!
# Experiment: identifications of nonces modulo Diffie–Hellman, as statements about the algebra

**How to run it** (from the root of the worktree; the file is in no library and imports only
Lean, about a minute):

    zsh ~/NUS/.tamalean-tools/lakelock.sh lake env lean Experiments/SymmMvp/DH.lean

Each `#symm_dh "name" step` line prints, for one step, how many identifications there are, how
many are kept and dropped, the time to build all their proofs, the kernel's time to check them,
the obligations `grind` does not close, and the identifications on which the free model and
today's checker disagree (none).  `#symm_dh "name" nohint step` withholds the separating name.
The steps at the end are six `splitAtoms` steps of WireGuard's `auth_resp`, printed by
`Leaves.lean`'s `#symm_split` (with today's kernel times for them in
`results/split-auth_resp.txt`).

A `splitAtoms` step of a plan splits an equation between two terms over nonces, such as
WireGuard's chain of keys `kdf1(kdf1(c, (g^y)^x), …) = kdf1(kdf1(c, (g^y')^x'), …)`, into the
identifications of the nonces under which the two sides are one term modulo Diffie–Hellman.
Today the kernel finds them by normalizing both sides under every identification
(`fittingAssignments`).  Here the same facts are statements about the algebra, proved by
reasoning, not by running a normalizer:

* **an identification that is kept** (the sides are one term): an equation, proved by the
  equations of the theory (`exp_exp`) and the commutativity of the exponents (`grind`, whose AC
  module gets the exponents' addition as associative and commutative);
* **an identification that is dropped** (the sides differ whenever distinct classes are distinct
  names): a disequality.  Rewriting cannot prove it, and neither can the equations of the theory:
  it holds only in the free algebra of the theory, so the model has to say that it is free —
  function symbols injective, `g` no power, and the exponents the free abelian group over the
  names (`coeff`: how often a name occurs in an exponent).  With that, a disequality has a
  certificate: the position where the two sides differ and a name whose count differs there.  The
  untrusted search computes it (`norm`, `sep`: a small normalizer of the free model, outside the
  proof); `grind` checks it, given the name as the hypothesis `hsep`.  Without the name `grind`
  proves none of them.

The model is abstract (`Model`), with one instance that shows its laws consistent (`Free`); the
exponents are Lean's own `Lean.Grind.AddCommGroup`, so the file needs no Mathlib.  It is
two-sorted (messages and exponents), which fits WireGuard's equations, whose exponents are
nonces; Tamalean's carrier is one-sorted, and connecting the two is the bridge this experiment
does not build.
-/

namespace SymmMvp.DH

/-- **A model of Diffie–Hellman over the names `N`**: messages `M`, exponents `E` (the group of
exponents, written additively), exponentiation with the theory's law, free function symbols, and
the freeness the disequalities need. -/
class Model (N : Type) (M : outParam Type) (E : outParam Type) [Lean.Grind.AddCommGroup E]
    [DecidableEq N] where
  exp : M → E → M
  exp_exp : ∀ b x y, exp (exp b x) y = exp b (x + y)
  exp_zero : ∀ b, exp b 0 = b
  app : String → List M → M
  app_inj : ∀ {f g as bs}, app f as = app g bs → f = g ∧ as = bs
  pub : String → M
  name : N → M
  /-- A name as an exponent. -/
  gen : N → E
  /-- How often a name occurs in an exponent: the exponents are free over the names. -/
  coeff : N → E → Int
  coeff_add : ∀ n a b, coeff n (a + b) = coeff n a + coeff n b
  coeff_neg : ∀ n a, coeff n (-a) = - coeff n a
  coeff_zero : ∀ n, coeff n 0 = 0
  coeff_gen : ∀ n m, coeff n (gen m) = if n = m then 1 else 0
  /-- A public constant is no power: its powers are its exponents. -/
  exp_pub_inj : ∀ {s x y}, exp (pub s) x = exp (pub s) y → x = y

/-! ## The laws are consistent: the free model -/

/-- The exponents of the free model: integer coefficients of the names. -/
@[ext] structure FE where
  c : Nat → Int

instance : Zero FE := ⟨⟨fun _ => 0⟩⟩
instance : Add FE := ⟨fun a b => ⟨fun n => a.c n + b.c n⟩⟩
instance : Neg FE := ⟨fun a => ⟨fun n => -a.c n⟩⟩
instance : Sub FE := ⟨fun a b => ⟨fun n => a.c n - b.c n⟩⟩

instance : Lean.Grind.AddCommGroup FE where
  add_zero a := by ext n; show a.c n + 0 = a.c n; omega
  add_comm a b := by ext n; show a.c n + b.c n = b.c n + a.c n; omega
  add_assoc a b c := by ext n; show a.c n + b.c n + c.c n = a.c n + (b.c n + c.c n); omega
  neg_add_cancel a := by ext n; show -a.c n + a.c n = 0; omega
  sub_eq_add_neg a b := by ext n; show a.c n - b.c n = a.c n + -b.c n; omega

mutual
/-- The base of a message in the free model. -/
inductive FB where
  | pub : String → FB
  | name : Nat → FB
  | app : String → List FM → FB
/-- A message of the free model: a base and its exponent (`0`: the base itself). -/
inductive FM where
  | mk : FB → FE → FM
end

instance Free : Model Nat FM FE where
  exp m x := match m with | .mk b e => .mk b (e + x)
  exp_exp b x y := by cases b; simp only [Lean.Grind.AddCommMonoid.add_assoc]
  exp_zero b := by cases b; simp only [Lean.Grind.AddCommMonoid.add_zero]
  app f as := .mk (.app f as) 0
  app_inj h := by injection h with h; injection h with h1 h2; exact ⟨h1, h2⟩
  pub s := .mk (.pub s) 0
  name n := .mk (.name n) 0
  gen m := ⟨fun n => if n = m then 1 else 0⟩
  coeff n a := a.c n
  coeff_add _ _ _ := rfl
  coeff_neg _ _ := rfl
  coeff_zero _ := rfl
  coeff_gen _ _ := rfl
  exp_pub_inj {_ x y} h := by
    injection h with _ h
    ext n
    have := congrArg (fun e => FE.c e n) h
    change 0 + x.c n = 0 + y.c n at this
    omega

/-! ## The lemmas `grind` reads -/

open Model

attribute [grind =] Model.exp_exp Model.exp_zero Model.coeff_gen Model.coeff_add Model.coeff_neg
  Model.coeff_zero
attribute [grind →] Model.app_inj Model.exp_pub_inj

/-- The exponents' addition is associative and commutative, for `grind`'s AC module. -/
instance {E : Type} [Lean.Grind.AddCommGroup E] : Std.Associative (α := E) (· + ·) :=
  ⟨Lean.Grind.AddCommMonoid.add_assoc⟩
instance {E : Type} [Lean.Grind.AddCommGroup E] : Std.Commutative (α := E) (· + ·) :=
  ⟨Lean.Grind.AddCommMonoid.add_comm⟩

/-! ## The obligations of one `splitAtoms` step, generated and discharged -/

/-- A term over nonces (`v k`, the metavariable `?k`), the function symbols by name: what
`Leaves.lean`'s `#symm_split` prints for a step's resolved equation. -/
inductive Pat where
  | v (k : Nat)
  | n (k : Nat)
  | c (s : String)
  | f (name : String) (args : List Pat)
  deriving Inhabited, Repr

/-- A step: its two sides, its nonces, and the identifications today's checker keeps. -/
abbrev Step := Pat × Pat × List Nat × List (List (Nat × Nat))

open Lean Meta Elab Term Command

/-- The names Tamalean's Diffie–Hellman signature gives its symbols. -/
def expNames : List String := ["exp"]
def multNames : List String := ["mult", "*"]
def invNames : List String := ["inv"]
def oneNames : List String := ["one", "DH_neutral"]

namespace Pat

partial def subst (σ : Nat → Nat) : Pat → Pat
  | .v k => .v (σ k)
  | .f g as => .f g (as.map (subst σ))
  | p => p

mutual
/-- The source text of a message over the model (`N` the type of names in scope). -/
partial def msg : Pat → Except String String
  | .v k => return s!"(SymmMvp.DH.Model.name (N := N) x{k})"
  | .n k => throw s!"a fresh name ~{k} in the equation"
  | .c s => return s!"(SymmMvp.DH.Model.pub (N := N) \"{s}\")"
  | .f g [b, x] =>
      if expNames.contains g then return s!"(SymmMvp.DH.Model.exp (N := N) {← msg b} {← expo x})"
      else return s!"(SymmMvp.DH.Model.app (N := N) \"{g}\" [{← msg b}, {← msg x}])"
  | .f g as => do
      if multNames.contains g || invNames.contains g || oneNames.contains g then
        throw s!"{g} as a message"
      return s!"(SymmMvp.DH.Model.app (N := N) \"{g}\" [{", ".intercalate (← as.mapM msg)}])"
/-- The source text of an exponent. -/
partial def expo : Pat → Except String String
  | .v k => return s!"(SymmMvp.DH.Model.gen (M := M) x{k})"
  | .f g as =>
      if multNames.contains g then do
        let parts ← as.mapM expo
        return s!"({" + ".intercalate parts})"
      else if invNames.contains g then do
        let [a] := as | throw "inv"
        return s!"(-{← expo a})"
      else if oneNames.contains g then return "(0 : E)"
      else throw s!"{g} in an exponent"
  | p => throw s!"{reprStr p} in an exponent"
end

end Pat

/-! ### The untrusted side: normal forms, and where two sides differ -/

/-- A normal form in the free model: a base and the coefficients of its exponent. -/
inductive NF where
  | pub (s : String)
  | name (k : Nat)
  | app (g : String) (args : List NF)
  | pow (b : NF) (e : List (Nat × Int))
  deriving Inhabited

def addE (a b : List (Nat × Int)) : List (Nat × Int) :=
  let keys := (a.map (·.1) ++ b.map (·.1)).eraseDups.mergeSort (· ≤ ·)
  keys.filterMap fun k =>
    let c := (a.filter (·.1 == k)).foldl (· + ·.2) 0 + (b.filter (·.1 == k)).foldl (· + ·.2) 0
    if c == 0 then none else some (k, c)

partial def normE : Pat → List (Nat × Int)
  | .v k => [(k, 1)]
  | .f g as =>
      if multNames.contains g then as.foldl (fun e a => addE e (normE a)) []
      else if invNames.contains g then (normE (as.headD (.c ""))).map fun (k, c) => (k, -c)
      else []
  | _ => []

partial def norm : Pat → NF
  | .v k => .name k
  | .n k => .name (1000000 + k)
  | .c s => .pub s
  | .f g [b, x] =>
      if expNames.contains g then
        let (b', e) := match norm b with
          | .pow b' e' => (b', addE e' (normE x))
          | b' => (b', normE x)
        if e.isEmpty then b' else .pow b' e
      else .app g [norm b, norm x]
  | .f g as => .app g (as.map norm)

/-- Where two normal forms differ: `none` if they are equal; `some none` at a difference of
heads; `some (some k)` at two powers of one base whose exponents count the name `?k`
differently. -/
partial def sep : NF → NF → Option (Option Nat)
  | .pow b e, .pow b' e' =>
      match sep b b' with
      | none =>
          if e == e' then none
          else
            let all := (e.map (·.1) ++ e'.map (·.1)).eraseDups
            some (all.find? fun k => (e.lookup k) != (e'.lookup k))
      | d => d
  | .app g as, .app h bs =>
      if g != h || as.length != bs.length then some none
      else (as.zip bs).foldl (fun acc (a, b) => acc.orElse fun _ => sep a b) none
  | .pub s, .pub t => if s == t then none else some none
  | .name k, .name l => if k == l then none else some none
  | _, _ => some none

/-- Every identification of `ms`, as Tamalean enumerates them (`assignments`): each nonce, in
order, to itself or to an earlier representative. -/
def assignments : List Nat → List (List (Nat × Nat))
  | ms => go [] ms
where
  go (A : List (Nat × Nat)) : List Nat → List (List (Nat × Nat))
    | [] => [A]
    | m :: rest =>
        let reps := A.filterMap fun p => if p.1 == p.2 then some p.1 else none
        (m :: reps).flatMap fun r => go (A ++ [(m, r)]) rest

/-! ### The trusted side: statements over the model, proved by `grind`, checked by the kernel -/

/-- The kernel's time to check `ty` proved by `val`, in microseconds (not added). -/
def kernelTimed (ty val : Expr) : MetaM (Bool × Nat) := do
  let env ← getEnv
  let nm ← mkFreshUserName `symmDH
  let tv : TheoremVal := { name := nm, levelParams := [], type := ty, value := val, all := [nm] }
  let t₀ ← IO.monoNanosNow
  let r := (env.toKernelEnv).addDeclCore 0 100000 (Declaration.thmDecl tv) none
  let t₁ ← IO.monoNanosNow
  return (match r with | .ok _ => true | .error _ => false, (t₁ - t₀) / 1000)

/-- Elaborate the statement `stmt` (source text, over the model's `N M E` in scope) and prove it
by the tactic `tac` (source text); the time to build the proof, the kernel's time to check it,
and the proof's size. -/
def proveTimed (stmt tac : String) : TermElabM (Bool × Nat × Nat × Nat × String) :=
    withCurrHeartbeats do
  let env ← getEnv
  withLocalDeclD `N (mkSort 1) fun N => withLocalDeclD `M (mkSort 1) fun M =>
  withLocalDeclD `E (mkSort 1) fun E => do
  withLocalDecl `iE .instImplicit (← mkAppM ``Lean.Grind.AddCommGroup #[E]) fun iE => do
  withLocalDecl `iN .instImplicit (← mkAppM ``DecidableEq #[N]) fun iN => do
  withLocalDecl `iM .instImplicit (mkApp5 (mkConst ``Model) N M E iE iN) fun iM => do
    let fvs := #[N, M, E, iE, iN, iM]
    let t₀ ← IO.monoNanosNow
    let .ok stx := Parser.runParserCategory env `term stmt | throwError "parse: {stmt}"
    let ty ← withSynthesize <| elabTerm stx (some (mkSort 0))
    let ty ← instantiateMVars ty
    let .ok tstx := Parser.runParserCategory env `tactic tac | throwError "parse: {tac}"
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let ok ← try
        let gs ← Tactic.run m.mvarId! (Tactic.evalTactic tstx)
        pure gs.isEmpty
      catch _ => pure false
    let t₁ ← IO.monoNanosNow
    unless ok do return (false, (t₁ - t₀) / 1000, 0, 0, "")
    let pf ← instantiateMVars m
    let tyC ← mkForallFVars fvs ty
    let pfC ← mkLambdaFVars fvs pf
    let (kok, us) ← kernelTimed tyC pfC
    return (kok, (t₁ - t₀) / 1000, us, pf.approxDepth.toNat, "")

/-- `#symm_dh name step`: every identification of the step's nonces as an obligation about the
model: kept ones as equations, dropped ones (whose sides differ in the free model) as
disequalities under the distinctness of their classes, each proved by `grind` and checked by the
kernel; the times summed, and what does not close. -/
elab "#symm_dh " nm:str hint:(&" nohint")? t:term : command => liftTermElabM do
  let e ← elabTerm t (some (mkConst ``Step))
  let e ← instantiateMVars e
  let (l, r, ms, kept) ← unsafe evalExpr Step (mkConst ``Step) e
  let keptSet := kept.map fun A => (A.map fun p => s!"{p.1}->{p.2}")
  let mut nKept := 0
  let mut nDrop := 0
  let mut nKd := 0
  let mut build := 0
  let mut kernel := 0
  let mut fails : Array String := #[]
  let mut disagree := 0
  for A in assignments ms do
    let rep := fun (k : Nat) => (A.lookup k).getD k
    let l' := l.subst rep
    let r' := r.subst rep
    let reps := (A.filter fun p => p.1 == p.2).map (·.1)
    let isKept := keptSet.contains (A.map fun p => s!"{p.1}->{p.2}")
    let d := sep (norm l') (norm r')
    let binders := " ".intercalate (reps.map fun k => s!"x{k}")
    let lm ← match l'.msg with | .ok s => pure s | .error e => throwError e
    let rm ← match r'.msg with | .ok s => pure s | .error e => throwError e
    match d, isKept with
    | none, true =>
        nKept := nKept + 1
        let stmt := s!"∀ ({binders} : N), {lm} = {rm}"
        let (ok, b, k, _, _) ← proveTimed stmt "(intros; grind)"
        build := build + b; kernel := kernel + k
        unless ok do fails := fails.push s!"kept {A}"
    | none, false =>
        -- equal in the free model, dropped by the context's distinctness (`knownDistinct`)
        nKd := nKd + 1
    | some c, false =>
        nDrop := nDrop + 1
        let dist := (reps.flatMap fun a => (reps.filter (· > a)).map fun b => s!"x{a} ≠ x{b} → ")
        let stmt := s!"∀ ({binders} : N), {String.join dist}{lm} ≠ {rm}"
        let tac := match (if hint.isSome then none else c) with
          | some k => s!"(intro {binders}; intros; have hsep : ∀ (s : String) (a b : E), SymmMvp.DH.Model.exp (N := N) (SymmMvp.DH.Model.pub (N := N) s) a = SymmMvp.DH.Model.exp (N := N) (SymmMvp.DH.Model.pub (N := N) s) b → SymmMvp.DH.Model.coeff (M := M) x{k} a = SymmMvp.DH.Model.coeff (M := M) x{k} b := fun _ _ _ h => congrArg _ (SymmMvp.DH.Model.exp_pub_inj h); grind)"
          | none => s!"(intro {binders}; intros; grind)"
        let (ok, b, k, _, _) ← proveTimed stmt tac
        build := build + b; kernel := kernel + k
        unless ok do fails := fails.push s!"dropped {A} sep {c}"
    | some _, true => disagree := disagree + 1
  logInfo m!"{nm}: {ms.length} nonces, {(assignments ms).length} identifications: {nKept} kept \
    (equations), {nDrop} dropped by the terms (disequalities), {nKd} dropped by the context; \
    build {build} us, kernel {kernel} us; not closed: {fails}; disagreements with today's \
    checker: {disagree}"

end SymmMvp.DH

open SymmMvp.DH in
/-- A synthetic step: `kdf1(c, (g^?1)^?2) = kdf1(c, (g^?3)^?4)`. -/
def synth1 : SymmMvp.DH.Step :=
  (.f "kdf1" [.c "c", .f "exp" [.f "exp" [.c "g", .v 1], .v 2]],
   .f "kdf1" [.c "c", .f "exp" [.f "exp" [.c "g", .v 3], .v 4]], [1, 2, 3, 4],
   [[(1, 1), (2, 2), (3, 1), (4, 2)], [(1, 1), (2, 2), (3, 2), (4, 1)],
    [(1, 1), (2, 1), (3, 1), (4, 1)]])

#symm_dh "synth1" synth1
#symm_dh "synth1, without the name that separates" nohint synth1

/-! ## Steps of WireGuard's `auth_resp` (from `Leaves.lean`'s `#symm_split`) -/

open SymmMvp.DH

/-- `splitAtoms` step 0 of the plan of `auth_resp` (piece 0, at [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]; its context has 202
constraints; metas=[35, 57, 80, 102], assignments=15, kept=3): `exp(g, mult(?80, ?102)) = exp(g, mult(?35, ?57))`. -/
def wg0 : Step :=
  ((.f "exp" [(.c "g"), (.f "mult" [(.v 80), (.v 102)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 57)])]), [35, 57, 80, 102], [[(35, 35), (57, 57), (80, 35), (102, 57)], [(35, 35), (57, 57), (80, 57), (102, 35)], [(35, 35), (57, 35), (80, 35), (102, 35)]])

/-- `splitAtoms` step 1 of the plan of `auth_resp` (piece 0, at [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]; its context has 205
constraints; metas=[35, 41, 57], assignments=5, kept=0): `exp(g, mult(?35, ?41)) = exp(g, mult(?41, ?57))`. -/
def wg1 : Step :=
  ((.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 41)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 57)])]), [35, 41, 57], [])

/-- `splitAtoms` step 12 of the plan of `auth_resp` (piece 1, at [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0]; its context has 271
constraints; metas=[41, 57, 95], assignments=5, kept=0): `exp(g, ?95) = exp(g, mult(?41, ?57))`. -/
def wg12 : Step :=
  ((.f "exp" [(.c "g"), (.v 95)]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 57)])]), [41, 57, 95], [])

/-- `splitAtoms` step 10 of the plan of `auth_resp` (piece 1, at [0, 0, 0, 0, 0, 0, 2]; its context has 302
constraints; metas=[35, 57, 74, 101, 103, 123], assignments=203, kept=1): `kdf1(kdf1(kdf1(h_(i), exp(g, ?103)), exp(g, mult(?103, ?123))), exp(g, mult(?101, ?123))) = kdf1(kdf1(kdf1(h_(i), exp(g, ?74)), exp(g, mult(?35, ?74))), exp(g, mult(?35, ?57)))`. -/
def wg10 : Step :=
  ((.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "h_" [(.c "i")]), (.f "exp" [(.c "g"), (.v 103)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 103), (.v 123)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 101), (.v 123)])])]), (.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "h_" [(.c "i")]), (.f "exp" [(.c "g"), (.v 74)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 74)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 57)])])]), [35, 57, 74, 101, 103, 123], [[(35, 35), (57, 57), (74, 74), (101, 57), (103, 74), (123, 35)]])

/-- `splitAtoms` step 2 of the plan of `auth_resp` (piece 0, at [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]; its context has 216
constraints; metas=[35, 41, 57, 87, 89], assignments=52, kept=15): `kdf1_(kdf1(kdf1(kdf1(kdf1(kdf1(kdf1(kdf1(h_(i), exp(g, ?89)), exp(g, mult(?35, ?89))), exp(g, mult(?35, ?57))), exp(g, ?41)), exp(g, mult(?41, ?89))), exp(g, mult(?41, ?87))), 00)) = kdf1_(kdf1(kdf1(kdf1(kdf1(kdf1(kdf1(kdf1(h_(i), exp(g, ?89)), exp(g, mult(?35, ?89))), exp(g, mult(?35, ?57))), exp(g, ?41)), exp(g, mult(?41, ?89))), exp(g, mult(?41, ?57))), 00))`. -/
def wg2 : Step :=
  ((.f "kdf1_" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "h_" [(.c "i")]), (.f "exp" [(.c "g"), (.v 89)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 89)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 57)])])]), (.f "exp" [(.c "g"), (.v 41)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 89)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 87)])])]), (.c "00")])]), (.f "kdf1_" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "h_" [(.c "i")]), (.f "exp" [(.c "g"), (.v 89)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 89)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 57)])])]), (.f "exp" [(.c "g"), (.v 41)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 89)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 57)])])]), (.c "00")])]), [35, 41, 57, 87, 89], [[(35, 35), (41, 41), (57, 57), (87, 57), (89, 89)], [(35, 35), (41, 41), (57, 57), (87, 57), (89, 35)], [(35, 35), (41, 41), (57, 57), (87, 57), (89, 41)], [(35, 35), (41, 41), (57, 57), (87, 57), (89, 57)], [(35, 35), (41, 41), (57, 35), (87, 35), (89, 89)], [(35, 35), (41, 41), (57, 35), (87, 35), (89, 35)], [(35, 35), (41, 41), (57, 35), (87, 35), (89, 41)], [(35, 35), (41, 41), (57, 41), (87, 41), (89, 89)], [(35, 35), (41, 41), (57, 41), (87, 41), (89, 35)], [(35, 35), (41, 41), (57, 41), (87, 41), (89, 41)], [(35, 35), (41, 35), (57, 57), (87, 57), (89, 89)], [(35, 35), (41, 35), (57, 57), (87, 57), (89, 35)], [(35, 35), (41, 35), (57, 57), (87, 57), (89, 57)], [(35, 35), (41, 35), (57, 35), (87, 35), (89, 89)], [(35, 35), (41, 35), (57, 35), (87, 35), (89, 35)]])

/-- `splitAtoms` step 5 of the plan of `auth_resp` (piece 0, at [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0, 0]; its context has 229
constraints; metas=[35, 41, 57, 80, 82, 102], assignments=203, kept=15): `kdf1_(kdf1(kdf1(kdf1(kdf1(kdf1(kdf1(kdf1(h_(i), exp(g, ?82)), exp(g, mult(?82, ?102))), exp(g, mult(?80, ?102))), exp(g, ?41)), exp(g, mult(?41, ?82))), exp(g, mult(?41, ?80))), 00)) = kdf1_(kdf1(kdf1(kdf1(kdf1(kdf1(kdf1(kdf1(h_(i), exp(g, ?82)), exp(g, mult(?35, ?82))), exp(g, mult(?35, ?57))), exp(g, ?41)), exp(g, mult(?41, ?82))), exp(g, mult(?41, ?57))), 00))`. -/
def wg5 : Step :=
  ((.f "kdf1_" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "h_" [(.c "i")]), (.f "exp" [(.c "g"), (.v 82)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 82), (.v 102)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 80), (.v 102)])])]), (.f "exp" [(.c "g"), (.v 41)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 82)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 80)])])]), (.c "00")])]), (.f "kdf1_" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "kdf1" [(.f "h_" [(.c "i")]), (.f "exp" [(.c "g"), (.v 82)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 82)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 35), (.v 57)])])]), (.f "exp" [(.c "g"), (.v 41)])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 82)])])]), (.f "exp" [(.c "g"), (.f "mult" [(.v 41), (.v 57)])])]), (.c "00")])]), [35, 41, 57, 80, 82, 102], [[(35, 35), (41, 41), (57, 57), (80, 57), (82, 82), (102, 35)], [(35, 35), (41, 41), (57, 57), (80, 57), (82, 35), (102, 35)], [(35, 35), (41, 41), (57, 57), (80, 57), (82, 41), (102, 35)], [(35, 35), (41, 41), (57, 57), (80, 57), (82, 57), (102, 35)], [(35, 35), (41, 41), (57, 35), (80, 35), (82, 82), (102, 35)], [(35, 35), (41, 41), (57, 35), (80, 35), (82, 35), (102, 35)], [(35, 35), (41, 41), (57, 35), (80, 35), (82, 41), (102, 35)], [(35, 35), (41, 41), (57, 41), (80, 41), (82, 82), (102, 35)], [(35, 35), (41, 41), (57, 41), (80, 41), (82, 35), (102, 35)], [(35, 35), (41, 41), (57, 41), (80, 41), (82, 41), (102, 35)], [(35, 35), (41, 35), (57, 57), (80, 57), (82, 82), (102, 35)], [(35, 35), (41, 35), (57, 57), (80, 57), (82, 35), (102, 35)], [(35, 35), (41, 35), (57, 57), (80, 57), (82, 57), (102, 35)], [(35, 35), (41, 35), (57, 35), (80, 35), (82, 82), (102, 35)], [(35, 35), (41, 35), (57, 35), (80, 35), (82, 35), (102, 35)]])

#symm_dh "auth_resp step 0" wg0
#symm_dh "auth_resp step 1" wg1
#symm_dh "auth_resp step 12" wg12
#symm_dh "auth_resp step 10" wg10
#symm_dh "auth_resp step 2" wg2
#symm_dh "auth_resp step 5" wg5
#symm_dh "auth_resp step 10, without the name that separates" nohint wg10
