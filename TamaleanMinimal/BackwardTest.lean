import TamaleanMinimal.BackwardSolverExample

namespace MinimalPSK

-- Test: gen_fresh should be blocked for protocol nonces
#eval! do
  IO.println "=== Testing isProtocolNonce blocking ==="

  -- Step 1: Process Secret(?0, ?1, ?2) with b2Send
  let goal1 := BackwardGoal.actionSource (.Secret (.metaVar 0) (.metaVar 1) (.metaVar 2))
  let initCS : ConstraintSystem := { nextMetaVar := 3 }
  let sources1 := enumerateSources goal1 initCS

  match sources1.find? (fun (src : SourceResult) => src.name == "b2Send") with
  | some b2Src =>
    IO.println s!"b2Send constraints count: {b2Src.cs.constraints.length}"
    IO.println s!"isProtocolNonce check for ?7: {b2Src.cs.isProtocolNonce (.metaVar 7)}"

    -- Step 2: Now enumerate KU(?2) with the updated CS
    let s := SymTerm.metaVar 2
    let s' := s.applySubst b2Src.cs.subst
    IO.println s!"\n?2 after subst: {s'}"

    let kuGoal := BackwardGoal.actionSource (.KU s')
    let kuSources := enumerateSources kuGoal b2Src.cs
    IO.println s!"\nSources for KU({s'}) with b2Send's cs: {kuSources.length}"
    for src in kuSources do
      IO.println s!"  - {src.name}"

    -- Check if gen_fresh is among them
    let hasGenFresh := kuSources.any (fun src => src.name == "gen_fresh")
    IO.println s!"\ngen_fresh present: {hasGenFresh} (should be false)"
  | none => IO.println "b2Send not found!"

-- Test: Full nonce_secrecy backward search
#eval! do
  IO.println "\n=== Testing nonce_secrecy backward search ==="
  let initState := setupNonceSecrecyNegation
  IO.println s!"Initial goals: {initState.goals}"

  match backwardSearch initState 500 with
  | some tree =>
    IO.println "✓ All branches closed! Proof tree:"
    printProofTree tree
  | none =>
    IO.println "✗ Search did not complete"

end MinimalPSK

-- Verify the theorem type
#check @nonce_secrecy
