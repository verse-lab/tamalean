import Tamalean.Steps

-- [] ---> [ Fr(f) ]
abbrev Fresh_Rule : Rule := rule "Fresh": ∅ `-->` [ "Fr"(Term.Var "f") ]

-- Intruder rules (see tamarin-prover/lib/theory/src/Theory/Tools/IntruderRules.hs)
-- rule coerce: [ KD( x ) ] --[ KU( x ) ]-> [ KU( x ) ]
abbrev Coerce_Rule : Rule := rule "coerce": [ "KD"(Term.Var "x") ] `--` [ "KU"(Term.Var "x") ] `->` [ "KU"(Term.Var "x") ]

-- rule pub: [ ] --[ KU( $x ) ]-> [ KU( $x ) ]
abbrev Pub_Rule : Rule := rule "pub": ∅ `--` [ "KU"(Term.Var "x") ] `->` [ "KU"(Term.Var "x") ]

-- rule gen_fresh: [ Fr( x ) ] --[ KU( x ) ]-> [ KU( x ) ]
abbrev Gen_Fresh_Rule : Rule := rule "gen_fresh": [ "Fr"(Term.Var "x") ] `--` [ "KU"(Term.Var "x") ] `->` [ "KU"(Term.Var "x") ]

-- rule isend: [ KU( x) ] --[ K( x ) ]-> [ In( x ) ]
abbrev ISend_Rule : Rule := rule "isend": [ "KU"(Term.Var "x") ] `--` [ "K"(Term.Var "x") ] `->` [ "In"(Term.Var "x") ]

-- rule irecv: [ Out( x) ] --> [ KD( x ) ]
abbrev IRecv_Rule : Rule := rule "irecv": [ "Out"(Term.Var "x") ] `-->` [ "KD"(Term.Var "x") ]

-- rule iequality: [ KU( x ) , KD( x ) ] --> []
abbrev IEquality_Rule : Rule := rule "iequality": [ "KU"(Term.Var "x"), "KD"(Term.Var "x") ] `-->` ∅

abbrev Intruder_Rules : Set Rule :=
  { Coerce_Rule, Pub_Rule, Gen_Fresh_Rule, ISend_Rule, IRecv_Rule, IEquality_Rule }

abbrev All_BuiltIn_Rules : Set Rule :=
  Intruder_Rules ∪ { Fresh_Rule }
