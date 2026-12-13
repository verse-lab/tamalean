module

public import Tamalean.Spec.Syntax.Equations

/-!
# Facts and actions equal modulo the equations

Two facts, or two actions, are equal modulo `E` when they have the same head and pairwise
`E`-equal arguments (`GFact.EqModE`, `GAction.EqModE`).  Split from `Tamalean/Spec/Traces.lean`:
the proofs that these are equivalences (`Tamalean/Spec/Proofs/Traces.lean`) are about them, and
`Traces.lean` uses them to take facts and actions modulo `E`.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

/-- Two facts are equal modulo `E`: they have the same head (built-in constructor, or the
same protocol fact symbol) and pairwise `E`-equal arguments. -/
inductive GFact.EqModE (E : Equations Sig.toGTermSignature) : GFact Sig → GFact Sig → Prop
  | In {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.In s) (.In t)
  | Out {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.Out s) (.Out t)
  | Fr {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.Fr s) (.Fr t)
  | KD {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.KD s) (.KD t)
  | KU {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.KU s) (.KU t)
  | K {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.K s) (.K t)
  | ProtoFact (f : Sig.FactSym) {as bs : List Sig.GTerm} :
      EquationalEqList E as bs → GFact.EqModE E (.ProtoFact f as) (.ProtoFact f bs)

/-- Two actions are equal modulo `E`: same head, pairwise `E`-equal arguments. -/
inductive GAction.EqModE (E : Equations Sig.toGTermSignature) :
    GAction Sig → GAction Sig → Prop
  | Fresh {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.Fresh s) (.Fresh t)
  | K {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.K s) (.K t)
  | KU {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.KU s) (.KU t)
  | ProtoAction (a : Sig.ActionSym) {as bs : List Sig.GTerm} :
      EquationalEqList E as bs → GAction.EqModE E (.ProtoAction a as) (.ProtoAction a bs)

end Tamalean.Core
