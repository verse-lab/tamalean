import TamaleanMinimal.BuiltIn

-- ============================================================================
-- Symbolic Terms
-- ============================================================================

inductive SymTerm where
  | metaVar : Nat → SymTerm
  | fresh : Nat → SymTerm
  | const : String → SymTerm
  | hash : SymTerm → SymTerm
  | senc : SymTerm → SymTerm → SymTerm
  | pair : SymTerm → SymTerm → SymTerm
  deriving DecidableEq, Repr, Hashable, BEq, Ord

-- ============================================================================
-- Conversion between Term and SymTerm
-- ============================================================================

def Term.toSym : Term → SymTerm
  | .Fresh n => .fresh n
  | .Const s => .const s
  | .Hash t => .hash t.toSym
  | .SEnc m k => .senc m.toSym k.toSym
  | .Pair x y => .pair x.toSym y.toSym

def SymTerm.toConcrete : SymTerm → Option Term
  | .metaVar _ => none
  | .fresh n => some (.Fresh n)
  | .const s => some (.Const s)
  | .hash t => t.toConcrete.map .Hash
  | .senc m k => do let m' ← m.toConcrete; let k' ← k.toConcrete; return .SEnc m' k'
  | .pair x y => do let x' ← x.toConcrete; let y' ← y.toConcrete; return .Pair x' y'

-- ============================================================================
-- SymTerm Display
-- ============================================================================

def SymTerm.toString : SymTerm → String
  | .metaVar n => s!"?{n}"
  | .fresh n => s!"~{n}"
  | .const s => s!"${s}"
  | .hash t => s!"h({t.toString})"
  | .senc m k => s!"senc({m.toString}, {k.toString})"
  | .pair x y => s!"<{x.toString}, {y.toString}>"

instance : ToString SymTerm := ⟨SymTerm.toString⟩

-- ============================================================================
-- Substitution
-- ============================================================================

abbrev Substitution := List (Nat × SymTerm)

/-- Apply a substitution to a SymTerm (single-level, no chain following) -/
def SymTerm.applySubst (σ : Substitution) : SymTerm → SymTerm
  | .metaVar n => match σ.lookup n with
    | some t => t
    | none => .metaVar n
  | .fresh n => .fresh n
  | .const s => .const s
  | .hash t => .hash (t.applySubst σ)
  | .senc m k => .senc (m.applySubst σ) (k.applySubst σ)
  | .pair x y => .pair (x.applySubst σ) (y.applySubst σ)

-- ============================================================================
-- Occurs Check
-- ============================================================================

def SymTerm.occursIn (n : Nat) : SymTerm → Bool
  | .metaVar m => n == m
  | .fresh _ => false
  | .const _ => false
  | .hash t => t.occursIn n
  | .senc m k => m.occursIn n || k.occursIn n
  | .pair x y => x.occursIn n || y.occursIn n

-- ============================================================================
-- Unification (with fuel for termination)
-- ============================================================================

/-- Resolve the top-level metaVar using the substitution -/
def SymTerm.resolve (σ : Substitution) : SymTerm → SymTerm
  | .metaVar n => σ.lookup n |>.getD (.metaVar n)
  | t => t

def symUnify (t1 t2 : SymTerm) (σ : Substitution) (fuel : Nat := 100) : Option Substitution :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let t1' := t1.resolve σ
    let t2' := t2.resolve σ
    match t1', t2' with
    | .metaVar n, .metaVar m =>
      if n == m then some σ else some ((n, .metaVar m) :: σ)
    | .metaVar n, t =>
      if t.occursIn n then none else some ((n, t) :: σ)
    | t, .metaVar n =>
      if t.occursIn n then none else some ((n, t) :: σ)
    | .fresh n, .fresh m => if n == m then some σ else none
    | .const s1, .const s2 => if s1 == s2 then some σ else none
    | .hash a, .hash b => symUnify a b σ fuel
    | .senc m1 k1, .senc m2 k2 => do
      let σ' ← symUnify m1 m2 σ fuel
      symUnify k1 k2 σ' fuel
    | .pair x1 y1, .pair x2 y2 => do
      let σ' ← symUnify x1 x2 σ fuel
      symUnify y1 y2 σ' fuel
    | _, _ => none

-- ============================================================================
-- Pattern Matching (metaVars match anything)
-- ============================================================================

def SymTerm.matchesPattern : SymTerm → SymTerm → Bool
  | _, .metaVar _ => true
  | .metaVar _, _ => true
  | .fresh n, .fresh m => n == m
  | .const s1, .const s2 => s1 == s2
  | .hash a, .hash b => a.matchesPattern b
  | .senc m1 k1, .senc m2 k2 => m1.matchesPattern m2 && k1.matchesPattern k2
  | .pair x1 y1, .pair x2 y2 => x1.matchesPattern x2 && y1.matchesPattern y2
  | _, _ => false

-- ============================================================================
-- Term Constraints
-- ============================================================================

inductive TermConstraint where
  | isFresh : Nat → TermConstraint
  | isConst : Nat → TermConstraint
  | isProtocolNonce : Nat → TermConstraint  -- attacker cannot generate this
  deriving DecidableEq, Repr, BEq

-- ============================================================================
-- Constraint System
-- ============================================================================

structure ConstraintSystem where
  subst : Substitution := []
  constraints : List TermConstraint := []
  nextMetaVar : Nat := 0
  claimedFr : List SymTerm := []

def ConstraintSystem.freshMeta (cs : ConstraintSystem) : SymTerm × ConstraintSystem :=
  (.metaVar cs.nextMetaVar, { cs with nextMetaVar := cs.nextMetaVar + 1 })

def ConstraintSystem.freshMetas (cs : ConstraintSystem) : (n : Nat) → List SymTerm × ConstraintSystem
  | 0 => ([], cs)
  | n + 1 =>
    let (t, cs') := cs.freshMeta
    let (ts, cs'') := cs'.freshMetas n
    (t :: ts, cs'')

def ConstraintSystem.unify (cs : ConstraintSystem) (t1 t2 : SymTerm) : Option ConstraintSystem :=
  match symUnify t1 t2 cs.subst with
  | some σ' => some { cs with subst := σ' }
  | none => none

def ConstraintSystem.addConstraint (cs : ConstraintSystem) (c : TermConstraint) : ConstraintSystem :=
  { cs with constraints := c :: cs.constraints }

/-- Claim a Fr fact for linearity tracking. Returns none if already claimed. -/
def ConstraintSystem.claimFr (cs : ConstraintSystem) (t : SymTerm) : Option ConstraintSystem :=
  let t' := t.applySubst cs.subst
  if cs.claimedFr.any (fun f => f.applySubst cs.subst == t') then
    none
  else
    some { cs with claimedFr := t :: cs.claimedFr }

/-- Check if a term constraint is satisfied, violated, or undetermined -/
def checkTermConstraint (σ : Substitution) : TermConstraint → Option Bool
  | .isFresh n =>
    match (SymTerm.metaVar n).resolve σ with
    | .fresh _ => some true
    | .const _ => some false
    | .hash _ => some false
    | .senc _ _ => some false
    | .pair _ _ => some false
    | .metaVar _ => none
  | .isConst n =>
    match (SymTerm.metaVar n).resolve σ with
    | .const _ => some true
    | .fresh _ => some false
    | .hash _ => some false
    | .senc _ _ => some false
    | .pair _ _ => some false
    | .metaVar _ => none
  | .isProtocolNonce _ => some true  -- always satisfied (it's just a marker)

/-- Check if a term (after substitution) is marked as a protocol nonce -/
def ConstraintSystem.isProtocolNonce (cs : ConstraintSystem) (t : SymTerm) : Bool :=
  let t' := t.applySubst cs.subst
  cs.constraints.any fun c =>
    match c with
    | .isProtocolNonce n =>
      let n' := (SymTerm.metaVar n).resolve cs.subst
      t' == n'
    | _ => false

/-- Check all constraints; false if any is definitely violated or if
    the same metavar has both isFresh and isConst. -/
def ConstraintSystem.constraintsOk (cs : ConstraintSystem) : Bool :=
  cs.constraints.all (fun c =>
    match checkTermConstraint cs.subst c with
    | some false => false
    | _ => true)
  &&
  -- Check for isFresh/isConst conflict on related metavars
  cs.constraints.all fun c1 =>
    cs.constraints.all fun c2 =>
      match c1, c2 with
      | .isFresh n1, .isConst n2 =>
        let t1 := (SymTerm.metaVar n1).resolve cs.subst
        let t2 := (SymTerm.metaVar n2).resolve cs.subst
        t1 != t2
      | _, _ => true

-- ============================================================================
-- Ground Terms and Substitutions (for soundness proofs)
-- ============================================================================

/-- A SymTerm is ground if it has no metavariables -/
def SymTerm.isGround : SymTerm → Bool
  | .metaVar _ => false
  | .fresh _ => true
  | .const _ => true
  | .hash t => t.isGround
  | .senc m k => m.isGround && k.isGround
  | .pair x y => x.isGround && y.isGround

/-- A ground SymTerm can be converted to a concrete Term -/
lemma SymTerm.toConcrete_of_isGround {t : SymTerm} (h : t.isGround = true) : t.toConcrete.isSome := by
  induction t with
  | metaVar n => simp [isGround] at h
  | fresh n => simp [toConcrete]
  | const s => simp [toConcrete]
  | hash t ih =>
    simp [isGround] at h
    simp [toConcrete, ih h]
  | senc m k ihm ihk =>
    simp [isGround] at h
    simp only [toConcrete]
    rw [Option.isSome_iff_exists]
    have hm := Option.isSome_iff_exists.mp (ihm h.1)
    have hk := Option.isSome_iff_exists.mp (ihk h.2)
    obtain ⟨m', hm'⟩ := hm
    obtain ⟨k', hk'⟩ := hk
    exact ⟨Term.SEnc m' k', by simp [hm', hk']⟩
  | pair x y ihx ihy =>
    simp [isGround] at h
    simp only [toConcrete]
    rw [Option.isSome_iff_exists]
    have hx := Option.isSome_iff_exists.mp (ihx h.1)
    have hy := Option.isSome_iff_exists.mp (ihy h.2)
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨Term.Pair x' y', by simp [hx', hy']⟩

/-- Extract the concrete term from a ground SymTerm -/
def SymTerm.toConcreteGround (t : SymTerm) (h : t.isGround = true) : Term :=
  t.toConcrete.get (SymTerm.toConcrete_of_isGround h)

/-- Converting a Term to SymTerm and back gives the original -/
lemma Term.toSym_toConcrete (t : Term) : t.toSym.toConcrete = some t := by
  induction t with
  | Fresh n => simp [toSym, SymTerm.toConcrete]
  | Const s => simp [toSym, SymTerm.toConcrete]
  | Hash t ih => simp [toSym, SymTerm.toConcrete, ih]
  | SEnc m k ihm ihk => simp [toSym, SymTerm.toConcrete, ihm, ihk]
  | Pair x y ihx ihy => simp [toSym, SymTerm.toConcrete, ihx, ihy]

/-- A Term converted to SymTerm is always ground -/
lemma Term.toSym_isGround (t : Term) : t.toSym.isGround = true := by
  induction t with
  | Fresh n => simp [toSym, SymTerm.isGround]
  | Const s => simp [toSym, SymTerm.isGround]
  | Hash t ih => simp [toSym, SymTerm.isGround, ih]
  | SEnc m k ihm ihk => simp [toSym, SymTerm.isGround, ihm, ihk]
  | Pair x y ihx ihy => simp [toSym, SymTerm.isGround, ihx, ihy]

/-- Collect all metavar IDs in a SymTerm -/
def SymTerm.metaVars : SymTerm → List Nat
  | .metaVar n => [n]
  | .fresh _ => []
  | .const _ => []
  | .hash t => t.metaVars
  | .senc m k => m.metaVars ++ k.metaVars
  | .pair x y => x.metaVars ++ y.metaVars

/-- A substitution is grounding for a term if applying it produces a ground term -/
def Substitution.groundsTo (σ : Substitution) (t : SymTerm) : Bool :=
  (t.applySubst σ).isGround

/-- If a substitution grounds a term, the result can be converted to concrete -/
lemma Substitution.toConcrete_of_grounds {σ : Substitution} {t : SymTerm}
    (h : σ.groundsTo t = true) : (t.applySubst σ).toConcrete.isSome :=
  SymTerm.toConcrete_of_isGround h
