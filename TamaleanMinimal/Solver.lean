import TamaleanMinimal.SolverGeneric

-- ============================================================================
-- Protocol-Specific Rule Enumerators for MinimalProtocol
-- ============================================================================

-- Enumerate revealPsk: for each Psk(A,B,psk) in state
private def enumerateReveal (ss : SearchState MinimalProtocol)
    : List (SearchState MinimalProtocol) :=
  (extractPsk ss.persistentList).filterMap fun ⟨A, B, psk⟩ =>
    let P : Premise := {TamarinFact.Psk A B psk}
    let r := Rule.protocol (@MinimalProtocolRule.revealPsk A B psk)
    if h : premisesSatisfied P ss.state then
      let hp := premisesSatisfied_spec h
      some (ss.applyRule' r
        hp.1 hp.2
        [] [TamarinFact.Out psk] []
        [ActionFact.Reveal A, ActionFact.Reveal B] rfl rfl rfl rfl
        MinimalProtocolRule.revealPskName)
    else none

-- Enumerate registerPsk: for each (A,B) and Fr(psk) or auto-fresh
private def enumerateRegister (ss : SearchState MinimalProtocol) (config : SearchConfig)
    : List (SearchState MinimalProtocol) :=
  config.constants.flatMap fun a =>
    config.constants.flatMap fun b =>
      let A := Term.Const a
      let B := Term.Const b
      let hA : IsConst A := True.intro
      let hB : IsConst B := True.intro
      -- Case 1: use existing Fr(psk) from state
      let fromExisting := (extractFr ss.stateList).filterMap fun psk =>
        if hfr : IsFresh psk then
          let r := Rule.protocol (MinimalProtocolRule.registerPsk hfr hA hB)
          let P : Premise := {TamarinFact.Fr psk}
          if h : premisesSatisfied P ss.state then
            let hp := premisesSatisfied_spec h
            some (ss.applyRule' r
              hp.1 hp.2
              [TamarinFact.Fr psk] [] [TamarinFact.Psk A B psk]
              [ActionFact.Register A B psk] rfl rfl rfl rfl
              MinimalProtocolRule.registerPskName)
          else none
        else none
      -- Case 2: auto-generate fresh, then registerPsk
      let psk := Term.Fresh ss.freshCounter
      let hfr : IsFresh psk := True.intro
      let ss1 := ss.applyFr psk hfr
      let r := Rule.protocol (MinimalProtocolRule.registerPsk hfr hA hB)
      let fromFresh :=
        let P : Premise := {TamarinFact.Fr psk}
        if h : premisesSatisfied P ss1.state then
          let hp := premisesSatisfied_spec h
          [ss1.applyRule' r
            hp.1 hp.2
            [TamarinFact.Fr psk] [] [TamarinFact.Psk A B psk]
            [ActionFact.Register A B psk] rfl rfl rfl rfl
            MinimalProtocolRule.registerPskName]
        else []
      fromExisting ++ fromFresh

-- Enumerate initA: for each Psk(I,R,psk) where I,R are const, auto-generate fresh sid
private def enumerateInitA (ss : SearchState MinimalProtocol)
    : List (SearchState MinimalProtocol) :=
  (extractPsk ss.persistentList).filterMap fun ⟨I, R, psk⟩ =>
    if hI : IsConst I then
      if hR : IsConst R then
        let sid := Term.Fresh ss.freshCounter
        let hid : IsFresh sid := True.intro
        let ss1 := ss.applyFr sid hid
        let r := Rule.protocol (MinimalProtocolRule.initA hid hI hR)
        let P : Premise := {TamarinFact.Fr sid, TamarinFact.Psk I R psk}
        if h : premisesSatisfied P ss1.state then
          let hp := premisesSatisfied_spec h
          some (ss1.applyRule' r
            hp.1 hp.2
            [TamarinFact.Fr sid] [TamarinFact.Setup_I I sid R psk] []
            [] rfl rfl rfl rfl
            MinimalProtocolRule.initAName)
        else none
      else none
    else none

-- Enumerate initB: for each Psk(I,R,psk) where I,R are const, auto-generate fresh sid
private def enumerateInitB (ss : SearchState MinimalProtocol)
    : List (SearchState MinimalProtocol) :=
  (extractPsk ss.persistentList).filterMap fun ⟨I, R, psk⟩ =>
    if hI : IsConst I then
      if hR : IsConst R then
        let sid := Term.Fresh ss.freshCounter
        let hid : IsFresh sid := True.intro
        let ss1 := ss.applyFr sid hid
        let r := Rule.protocol (MinimalProtocolRule.initB hid hI hR)
        let P : Premise := {TamarinFact.Fr sid, TamarinFact.Psk I R psk}
        if h : premisesSatisfied P ss1.state then
          let hp := premisesSatisfied_spec h
          some (ss1.applyRule' r
            hp.1 hp.2
            [TamarinFact.Fr sid] [TamarinFact.Setup_R R sid I psk] []
            [] rfl rfl rfl rfl
            MinimalProtocolRule.initBName)
        else none
      else none
    else none

-- Enumerate i1Send: for each Setup_I(I,sid,R,psk), auto-generate fresh n
private def enumerateI1Send (ss : SearchState MinimalProtocol)
    : List (SearchState MinimalProtocol) :=
  (extractSetupI ss.stateList).filterMap fun ⟨I, sid, R, psk⟩ =>
    let n := Term.Fresh ss.freshCounter
    let hn : IsFresh n := True.intro
    let ss1 := ss.applyFr n hn
    let r := Rule.protocol (MinimalProtocolRule.i1Send hn)
    let P : Premise := {TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n}
    if h : premisesSatisfied P ss1.state then
      let hp := premisesSatisfied_spec h
      some (ss1.applyRule' r
        hp.1 hp.2
        [TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n]
        [TamarinFact.St_I_1 I sid R psk n, TamarinFact.Out (Term.SEnc (Term.Pair (Term.Const "1") n) psk)]
        []
        [ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)]
        rfl rfl rfl rfl
        MinimalProtocolRule.i1SendName)
    else none

-- Enumerate r1Receive: for each Setup_R(R,sid,I,psk), find matching Out message and relay
private def enumerateR1Receive (ss : SearchState MinimalProtocol)
    : List (SearchState MinimalProtocol) :=
  (extractSetupR ss.stateList).flatMap fun ⟨R, sid, I, psk⟩ =>
    (extractOut ss.stateList).filterMap fun outTerm =>
      match outTerm with
      | Term.SEnc (Term.Pair (Term.Const "1") n) psk' =>
        if psk' == psk then
          -- Reconstruct msg using psk (not psk') so types match the rule
          let msg := Term.SEnc (Term.Pair (Term.Const "1") n) psk
          match applyOutToIn ss msg with
          | some ss1 =>
            let r := Rule.protocol (@MinimalProtocolRule.r1Receive R sid I psk n)
            let P : Premise := {TamarinFact.Setup_R R sid I psk, TamarinFact.In msg}
            if h : premisesSatisfied P ss1.state then
              let hp := premisesSatisfied_spec h
              some (ss1.applyRule' r
                hp.1 hp.2
                [TamarinFact.Setup_R R sid I psk, TamarinFact.In msg]
                [TamarinFact.St_R_1 R sid I psk n] []
                [] rfl rfl rfl rfl
                MinimalProtocolRule.r1ReceiveName)
            else none
          | none => none
        else none
      | _ => none

-- Enumerate b2Send: for each St_R_1(R,sid,I,psk,n)
private def enumerateB2Send (ss : SearchState MinimalProtocol)
    : List (SearchState MinimalProtocol) :=
  (extractStR1 ss.stateList).filterMap fun ⟨R, sid, I, psk, n⟩ =>
    let r := Rule.protocol (@MinimalProtocolRule.b2Send R sid I psk n)
    let P : Premise := {TamarinFact.St_R_1 R sid I psk n}
    if h : premisesSatisfied P ss.state then
      let hp := premisesSatisfied_spec h
      some (ss.applyRule' r
        hp.1 hp.2
        [TamarinFact.St_R_1 R sid I psk n]
        [TamarinFact.St_R_2 R sid I psk n, TamarinFact.Out (Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk)]
        []
        [ActionFact.Secret R I n,
         ActionFact.Running (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
         ActionFact.Commit (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n),
         ActionFact.Honest R, ActionFact.Honest I]
        rfl rfl rfl rfl
        MinimalProtocolRule.b2SendName)
    else none

-- Enumerate a2Receive: for each St_I_1(I,sid,R,psk,n), find matching Out response and relay
private def enumerateA2Receive (ss : SearchState MinimalProtocol)
    : List (SearchState MinimalProtocol) :=
  (extractStI1 ss.stateList).filterMap fun ⟨I, sid, R, psk, n⟩ =>
    if hn : IsFresh n then
      let msg := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk
      match applyOutToIn ss msg with
      | some ss1 =>
        let r := Rule.protocol (MinimalProtocolRule.a2Receive hn)
        let P : Premise := {TamarinFact.St_I_1 I sid R psk n, TamarinFact.In msg}
        if h : premisesSatisfied P ss1.state then
          let hp := premisesSatisfied_spec h
          some (ss1.applyRule' r
            hp.1 hp.2
            [TamarinFact.St_I_1 I sid R psk n, TamarinFact.In msg]
            [TamarinFact.St_I_2 I sid R psk n] []
            [ActionFact.Finish, ActionFact.Secret I R n,
             ActionFact.Commit (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
             ActionFact.Honest I, ActionFact.Honest R]
            rfl rfl rfl rfl
            MinimalProtocolRule.a2ReceiveName)
        else none
      | none => none
    else none

-- ============================================================================
-- ProtocolEnumerator instance for MinimalProtocol
-- ============================================================================

instance : ProtocolEnumerator MinimalProtocol where
  protocolRuleEnumerators :=
    [ fun ss _ => enumerateI1Send ss        -- 0: advance initiator
    , fun ss _ => enumerateR1Receive ss     -- 1: advance responder
    , fun ss _ => enumerateB2Send ss        -- 2: advance responder
    , fun ss _ => enumerateA2Receive ss     -- 3: advance initiator
    , fun ss _ => enumerateInitA ss         -- 4: create initiator session
    , fun ss _ => enumerateInitB ss         -- 5: create responder session
    , fun ss _ => enumerateReveal ss        -- 6: reveal psk
    , fun ss config => enumerateRegister ss config  -- 7: register psk
    ]
