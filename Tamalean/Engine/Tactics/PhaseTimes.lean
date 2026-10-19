import Lean

/-!
# Phase times of `certify` (leaf-cost study, scratch)

Wall-clock accounting of the phases of `certify`'s proof building, and one record per leaf closed
in Lean's context.  With `set_option tamalean.certifyPhases true`, `certify` logs them at its end
(`PHASE …` and `LEAF …` lines).  Each phase is also a profiler category (`profileitM`), so that
`profiler true` shows it.  Phases nest: a phase's time includes the phases inside it.  Untrusted
tactic code: it changes no proof.
-/

register_option tamalean.certifyPhases : Bool := {
  defValue := false
  descr := "certify logs the wall time of its phases and one line per leaf closed in Lean's \
    context (measurements only)"
}

register_option tamalean.leafCostCache : Bool := {
  defValue := false
  descr := "certify keeps what it evaluates about a registry (symbol tables, the facts every leaf \
    gets, node records, rule names, normal forms) across calls (leaf-cost study)"
}

register_option tamalean.leafDump : Bool := {
  defValue := false
  descr := "certify logs every realized leaf before closing it (leaf-cost study)"
}

register_option tamalean.grindProbe : Bool := {
  defValue := false
  descr := "certify runs each leaf's grind decomposed, timing each hypothesis (leaf-cost study)"
}

register_option tamalean.leafTargeted : Nat := {
  defValue := 0
  descr := "certify closes a leaf on the constraints its closer test needs (1), and a sortedClash \
    leaf by the search's witness with a direct proof (2), falling back to the whole part \
    (leaf-cost study)"
}

namespace Tamalean.LeafCost

open Lean

/-- What one leaf closed in Lean's context cost, and how it closed. -/
structure LeafRecord where
  index : Nat := 0
  reason : String := ""
  group : Bool := false
  /-- Constraints of the leaf, and of the part its proof reads. -/
  size : Nat := 0
  kept : Nat := 0
  /-- Hypotheses of the realized goal. -/
  hyps : Nat := 0
  /-- `omega`, `grind`, `direct`, `fallback`, or `failed`. -/
  closer : String := ""
  direct : String := ""
  times : Array (String × Nat) := #[]
  /-- The hashes of the realized constraints, `h0 …` in order. -/
  consHashes : Array UInt64 := #[]
  /-- The probe's time per hypothesis, by name. -/
  hypTimes : Array (String × Nat) := #[]
  deriving Inhabited

initialize phaseRef : IO.Ref (Array (String × Nat × Nat)) ← IO.mkRef #[]
initialize leafRef : IO.Ref (Array LeafRecord) ← IO.mkRef #[]
initialize curLeaf : IO.Ref LeafRecord ← IO.mkRef {}
initialize counters : IO.Ref (Array (String × Nat)) ← IO.mkRef #[]
/-- The symbol tables, across calls (`tamalean.leafCostCache`): rules expression, table, index. -/
initialize symCache : IO.Ref (Std.HashMap (Expr × Nat × Nat) Expr) ← IO.mkRef {}
/-- The symbol tables, peeled as far as a lookup needed, across calls: rules expression and
table ↦ the entries peeled and the rest of the list. -/
initialize tableCache : IO.Ref (Std.HashMap (Expr × Nat) (Array Expr × Expr)) ← IO.mkRef {}

def reset : BaseIO Unit := do
  phaseRef.set #[]; leafRef.set #[]; curLeaf.set {}; counters.set #[]

def addPhase (name : String) (ns : Nat) : BaseIO Unit :=
  phaseRef.modify fun a =>
    match a.findIdx? (·.1 == name) with
    | some i => a.modify i fun (n, t, c) => (n, t + ns, c + 1)
    | none => a.push (name, ns, 1)

def count (name : String) (k : Nat := 1) : BaseIO Unit :=
  counters.modify fun a =>
    match a.findIdx? (·.1 == name) with
    | some i => a.modify i fun (n, c) => (n, c + k)
    | none => a.push (name, k)

/-- Add `ns` to the field `name` of the current leaf's record. -/
def leafTime (name : String) (ns : Nat) : BaseIO Unit :=
  curLeaf.modify fun r =>
    match r.times.findIdx? (·.1 == name) with
    | some i => { r with times := r.times.modify i fun (n, t) => (n, t + ns) }
    | none => { r with times := r.times.push (name, ns) }

/-- Run `act` as the phase `name`: its wall time is added to the phase's, and to the current
leaf's field `name` when `leaf`; it is a profiler category too. -/
@[inline] def phase {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadFunctorT (EIO Exception) m] [MonadFinally m] [MonadOptions m]
    (name : String) (act : m α) (leaf : Bool := false) : m α := do
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  let opts ← getOptions
  try profileitM Exception name opts act
  finally
    let dt := (← (IO.monoNanosNow : BaseIO Nat)) - t0
    addPhase name dt
    if leaf then leafTime name dt

def ms (ns : Nat) : String :=
  let us := ns / 1000
  s!"{us / 1000}.{toString (us % 1000 + 1000) |>.drop 1}"

/-- The report, as lines. -/
def report : BaseIO (Array String) := do
  let mut out := #[]
  for (n, t, c) in ← phaseRef.get do
    out := out.push s!"PHASE {n} | {ms t} | {c}"
  for (n, c) in ← counters.get do
    out := out.push s!"COUNT {n} | {c}"
  for r in ← leafRef.get do
    let ts := " ".intercalate (r.times.toList.map fun (n, t) => s!"{n}={ms t}")
    out := out.push s!"LEAF {r.index} | {r.reason} | group={r.group} | size={r.size} | \
      kept={r.kept} | hyps={r.hyps} | closer={r.closer} | direct={r.direct} | {ts}"
  for r in ← leafRef.get do
    unless r.hypTimes.isEmpty do
      let hs := " ".intercalate (r.hypTimes.toList.map fun (n, t) =>
        let k? := if n.startsWith "h" then (n.drop 1).toNat? else none
        let h := match k? with
          | some k => s!"@{(r.consHashes[k]?).getD 0}"
          | none => ""
        s!"{n}={ms t}{h}")
      out := out.push s!"LEAFHYPS {r.index} | {hs}"
  return out

end Tamalean.LeafCost
