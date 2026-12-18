import Tamalean.Examples.HEncMonoid.Model

/-! `tally_integrity` of `henc_tally.spthy`, step by step.  Put the cursor after a step to see its
context in the infoview: `tamarin_panel` shows the graph and the applicable steps for every goal. -/

open Tamalean.Spec Tamalean.Metatheory Tamalean.Engine
open Tamalean.Examples.HEncMonoid HEncTally

tamarin_panel

example : Lemmas.tally_integrity := by
  refute_enter
  visualize
  -- #0 Tally(?0, ?1, ?2, ?3), #1 Cast(?0, ?4, ?1), #2 Cast(?0, ?5, ?2);  ?3 ≠ padd(?4, ?5)
  origin Tally
  -- the rule's action as written, tied to the lemma's by equations: hdec(hadd(?1, ?2), ?6) = ?3
  chase          -- substitute hdec(hadd(?1, ?2), ?6) for ?3
  chase          -- substitute pk(?6) for ?0
  origin Cast 2  -- the voter's step that cast ballot ?2
  chase          -- substitute henc(?5, pk(?6)) for ?2
  origin Cast 2  -- the voter's step that cast ballot ?1
  chase          -- substitute henc(?4, pk(?6)) for ?1: hdec(hadd(…), ?6) normalizes to padd(?4, ?5)
