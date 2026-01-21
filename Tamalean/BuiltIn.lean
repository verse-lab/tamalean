import Tamalean.Steps

abbrev Fresh_Rule : Rule := rule "Fresh": ∅ `--` [ "FrAction"(Term.Var "f") ] `->` [ "Fr"(Term.Var "f") ]
