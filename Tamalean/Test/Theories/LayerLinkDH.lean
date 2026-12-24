module

public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.DHModule.Model
public import Tamalean.Metatheory.Theories.PerSymbol.LayerLink

/-!
# The DH example's layer as table entries

The signed Diffie–Hellman model (`Tamalean/Examples/DH/Model.lean`): its rewrite theory is
Diffie–Hellman's with the model's destructor and ground equations as a layer
(`RTheory.withDestructors`).  The table of Diffie–Hellman's entries, the layer's rules at the
root and the kept symbols of their patterns normalizes alike, with the side conditions by
`decide`, and its primitives certify the layer's normalizer.  The same for additive
Diffie–Hellman (`Tamalean/Examples/DHModule/Model.lean`), whose normal forms agree.
-/

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Theories.PerSymbol

namespace Tamalean.Test.Theories.LayerLinkDH

open Tamalean.Examples.DH.Dh

/-- The kept symbols of the layer's patterns and ground right sides. -/
abbrev K : List protocolSig.toGTermSignature.FunSym := [.sign, .format, .pk, .pair, .true]

theorem nodup :
    ((layerEntries (Tamalean.Metatheory.Theories.DHGroup.perSymbol theorySymbols) equationRules K).map
      (·.1)).Nodup := by decide

example : (withLayer (Tamalean.Metatheory.Theories.DHGroup.perSymbol theorySymbols) equationRules K
      nodup).top = destrTop (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols) equationRules :=
  withLayer_top_of_avoids _ (Tamalean.Metatheory.Theories.DHGroup.top_eq theorySymbols) (by decide)


/-- Each layer entry is a `rulesAt` primitive's over `K`, the nonlinear ground rule included. -/
example : equationRules.rules.all (fun r =>
    Tamalean.Metatheory.Theories.PerSymbol.Primitive.rulesAtB r.head
      [((.func r.head r.args : GTermPattern _), r.rhs)] K) = true := by decide


/-- **The layer's certificate, from the table's primitives**: the DH group's, one `rulesAt` per
layer rule, and `K` free. -/
example : Normalization.NormalizerCert rtheory.equations
    (destrTop (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols) equationRules) :=
  destrTop_cert_of_table nodup (by decide) (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols)
    (Tamalean.Metatheory.Theories.DHGroup.top_eq theorySymbols) (by decide)
    (Tamalean.Metatheory.Theories.DHGroup.primitives theorySymbols) rfl
    (by
      simp [Tamalean.Metatheory.Theories.DHGroup.primitives,
        Tamalean.Metatheory.Theories.DHGroup.perSymbol, Primitive.action, Primitive.group,
        Primitive.free, Primitive.ofEntries, Primitive.expsEntry]
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp)
    (rules := (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols).rules)
    (fun _ => Iff.rfl) (by decide) (by decide)

end Tamalean.Test.Theories.LayerLinkDH

namespace Tamalean.Test.Theories.LayerLinkDHModule
open Tamalean.Examples.DHModule.Dh Tamalean.Engine.Normalization

abbrev K : List protocolSig.toGTermSignature.FunSym := [.sign, .format, .pk, .pair, .true]

theorem nodup :
    ((layerEntries (Tamalean.Metatheory.Theories.DHModule.perSymbol theorySymbols) equationRules K).map
      (·.1)).Nodup := by decide

/-- Additive Diffie–Hellman's rewrite theory agrees with its table on normal arguments only; the
two still normalize alike. -/
example (t : GTerm protocolSig.toGTermSignature) :
    norm (destrTop (Tamalean.Metatheory.Theories.DHModule.rtheory theorySymbols) equationRules) t =
      norm (withLayer (Tamalean.Metatheory.Theories.DHModule.perSymbol theorySymbols) equationRules K
        nodup).top t :=
  withLayer_norm _ (Tamalean.Metatheory.Theories.DHModule.rtheory_composable theorySymbols)
    ⟨by decide, by decide, by decide⟩ (Tamalean.Metatheory.Theories.DHModule.top_eq_of_canon theorySymbols)
    (by decide) t

end Tamalean.Test.Theories.LayerLinkDHModule
