module

public import Tamalean.Engine.Search.FramePieces
public import Tamalean.Engine.Search.SettleWith

/-!
# The framed answer, guarded

Under `tamalean.settle "slice"` the kernel checks a plan in **pieces**, each with a frame: for a
piece at a position of the plan, an auxiliary theorem
`Supply.Bounds next start ∧ checkFramedFrom registry D next start frame sub = some leaves`, where
`sub` is the plan's sub-plan at that position, `start` the context the piece starts from (the
goal's context at the root), and `leaves` the starts of the pieces cut out of it, in order, each
closed by its own piece's theorem (`checkFramedPiece_sound` and its forms, `FramedSound.lean`).
The frames, the starts and the cuts come from untrusted compiled code (`Framing.lean`,
`FramePieces.lean`, `SliceSettle.lean`), of which nothing is proved.

So the answer the tactic takes is **guarded**: the compiled code proposes a framed answer (a
`FramedCandidate`: the plan, its pieces), and the guard (`framedGuardWhy`) evaluates, once, the
framed checker on every piece from what the tactic will hand the kernel, with the bounds of its
supply and how the pieces fit together.  The framed answer is returned only where the guard
passes (`framedPieces?`, `framedAnswer`); elsewhere `guardedSettling` returns the answer of the
search's own settling (`settledPlan`), whose acceptance is proved
(`Metatheory/Search/CertifyData.lean`).  That the returned answer is accepted is then a theorem
about the guard alone (`Metatheory/Search/FramedAccept.lean`), whatever code proposed the
candidate.  Only the speed of the fallback is not guaranteed.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The sub-plan of a plan at a position**: the indices of the cases taken from the root, as the
tactic takes it off the plan's term. -/
def leafPlanAt (plan : LeafPlan Sig) (path : List Nat) : Option (LeafPlan Sig) :=
  path.foldlM (fun (p : LeafPlan Sig) i => match p with
    | .reduce _ cases => cases[i]?
    | .leaf _ => none) plan

/-- **The context the tactic starts a piece from**: the goal's context `ctx` at the root, the
piece's own start elsewhere. -/
def FramePiece.startIn (ctx : Ctx Sig) (p : FramePiece Sig) : Ctx Sig :=
  match p.path with
  | [] => ctx
  | _ :: _ => p.start

/-- The piece at a position, the first one. -/
def pieceAt? (ps : List (FramePiece Sig)) (q : List Nat) : Option (FramePiece Sig) :=
  ps.find? (·.path == q)

/-- **The leaves the tactic hands a piece's check**: the starts of the pieces cut out of it, in
the order it names them. -/
def pieceLeaves? (ctx : Ctx Sig) (ps : List (FramePiece Sig)) (p : FramePiece Sig) :
    Option (List (Ctx Sig)) :=
  p.subs.mapM fun q => (pieceAt? ps q).map (·.startIn ctx)

/-- **A piece the guard accepts**: its supply bounds its start, each piece cut out of it is deeper
than it, and the framed checker accepts its sub-plan with its frame from its supply and its start,
with the starts of the pieces cut out of it as the leaves.  The one evaluation of the framed
checker on the piece, which the compiled code made before (`framePiecesData`), is this one. -/
def pieceAccepted (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : LeafPlan Sig)
    (ps : List (FramePiece Sig)) (p : FramePiece Sig) : Bool :=
  decide (p.next.Bounds (p.startIn ctx)) &&
    p.subs.all (fun q => p.path.length < q.length) &&
    match pieceLeaves? ctx ps p, leafPlanAt plan p.path with
    | some leaves, some sub =>
        decide (checkFramedFrom registry D p.next (p.startIn ctx) p.frame sub = some leaves)
    | _, _ => false

/-- **The guard of a framed answer**: `none` where it passes, and else why not.  It passes where
some piece is at the root, no two pieces are at one position, and every piece is accepted
(`pieceAccepted`). -/
def framedGuardWhy (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : LeafPlan Sig)
    (ps : List (FramePiece Sig)) : Option String :=
  if !ps.any (·.path.isEmpty) then some "no piece at the root"
  else if !decide (ps.map (·.path)).Nodup then some "two pieces at one position"
  else match ps.find? (!pieceAccepted registry D ctx plan ps ·) with
    | some p => some s!"the framed check of the piece at {p.path} fails"
    | none => none

/-- **A piece as the tactic reads it** (`FramePieceD`): its start encoded. -/
def encodePiece (registry : GRuleRegistry Sig) [RegistryCarrier registry] (p : FramePiece Sig) :
    Option FramePieceD := do
  let start ← encodeCtx registry p.start
  some (p.path, (p.next.term, p.next.slot), start, p.frame, p.subs, p.nodes, [])

/-- **The pieces of a plan, guarded, encoded**: where the guard passes (`framedGuardWhy`), the
pieces as the tactic reads them; else why not. -/
def framedPieces? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : LeafPlan Sig)
    (ps : List (FramePiece Sig)) : Except String (List FramePieceD) :=
  match framedGuardWhy registry D ctx plan ps with
  | some why => .error why
  | none => match ps.mapM (encodePiece registry) with
    | some out => .ok out
    | none => .error "a piece's start does not encode"

/-- **The pieces of a plan with their frames, guarded** (`framePieces`, then `framedPieces?`), of a
plan the search settled.  No tactic runs it now: the framed check takes its pieces from the
settling, and a plan its settling gave without pieces is checked as under "kernel".  `none` where
there are no pieces or the guard fails. -/
def framePiecesGuarded (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (ctx : Ctx Sig)
    (plan : LeafPlan Sig) : Option (List FramePieceD × Array FrameStat) := do
  let (pieces, stats) ← framePieces registry D bound (Supply.ofCtx ctx) ctx plan
  match framedPieces? registry D ctx plan pieces with
  | .ok out => some (out, stats)
  | .error _ => none

/-- **A framed answer proposed for a plan the search found**: untrusted.  The rest of the answer
(`data`: its statistics; its plan and its leaves are set from `plan`), the plan the kernel is to
check, its pieces, the frame's statistics, and a line about them. -/
structure FramedCandidate (Sig : GProtocolSignature) where
  data : LeafPlanData
  plan : LeafPlan Sig
  pieces : List (FramePiece Sig)
  stats : Array FrameStat := #[]
  line : String := ""

/-- **The framed answer, guarded**: where the guard passes on the candidate, the answer with the
candidate's plan, encoded, no leaf in Lean's context, and its pieces as the tactic reads them;
else why not. -/
def framedAnswer (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig) (c : FramedCandidate Sig) :
    Except String (LeafPlanData × SliceHanded) :=
  match framedPieces? registry D ctx c.plan c.pieces with
  | .error why => .error why
  | .ok out => match encodeLeafPlan registry c.plan with
    | none => .error "the plan does not encode"
    | some lpD =>
        let nodes := leafPlanSize c.plan
        let d : LeafPlanData :=
          { c.data with plan := lpD, leaves := [], reasons := [], keep := [], keepWide := [], nodes }
        .ok (d, (out, c.stats, c.line, nodes))

/-- **A way to propose a framed answer for the plan the search found** at a context: untrusted
compiled code (`Search.sliceFramer`, `SliceSettle.lean`). -/
abbrev Framer (Sig : GProtocolSignature) := Ctx Sig → Thunk (FoundPlan Sig) → Option (FramedCandidate Sig)

/-- **The settling with a framed answer, guarded**: the framed answer `propose` gives for the plan
the search found, where the guard passes on it (`framedAnswer`), with its pieces for the framed
check of the goal; else the search's own settling (`settledPlan`), computed only then, and why
(`SettledPlan.fallback`). -/
def guardedSettling (propose : Framer Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (D : CriteriaData Sig) :
    Settling Sig := fun ctx p =>
  let out := Thunk.mk fun _ => match propose ctx p with
    | some c => framedAnswer registry D ctx c
    | none => .error "no framed answer was proposed"
  { nodes := planSize p.get.toPlan
    encode := fun _ => match out.get with
      | .ok (d, _) => .plan d
      | .error _ => (settledPlan registry D ctx p).encode ()
    framed := fun _ => match out.get with
      | .ok (_, h) => some h
      | .error _ => none
    fallback := fun _ => match out.get with
      | .ok _ => none
      | .error why => some why }

/-- **The stages run through, with the pieces for the framed check**: the answer, and the pieces
the settling gave with it. -/
def CertifyStaged.finishFramed : CertifyStaged → CertifyD × Option SliceHanded
  | .answered d => (d, none)
  | .found settle => ((settle ()).encode (), (settle ()).framed ())

end Tamalean.Engine.Refutation.Search
