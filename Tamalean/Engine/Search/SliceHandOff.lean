module

public import Tamalean.Engine.Search.FramePieces

/-!
# The pieces a settling by the read trace hands to the framed check

`Search.sliceSettled` (`SliceSettle.lean`) slices the plan as found while it frames it.  Its
pieces are the settled plan's `framed` (`SettledPlan`, `CertifyStages.lean`), which the tactic
keeps with the search's answer for its goal (`SearchRun`) and gives the framed check of that goal
(`Tactics/FramedCheck.lean`), so that the tactic does not frame the plan again from its term.
-/

public section

namespace Tamalean.Engine.Refutation.Search

/-- What `sliceSettled` hands to the framed check for a plan: its pieces, the frame's statistics,
the slice's counts as a line, and its nodes. -/
abbrev SliceHanded := List FramePieceD × Array FrameStat × String × Nat

end Tamalean.Engine.Refutation.Search
