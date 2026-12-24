module

public import Tamalean.Test.Probe.TheoryImplModels
public import Tamalean.Metatheory.Theories.PerSymbol.Union

/-!
# Probe: one generic implementation for a model's own equations

A theory written in place (`{ symbols, equations }`, what the frontend emits for a model's own
`equations:`) gets an implementation for every such value: a table with rules at each root and
the other symbols kept, its laws from the kernel's check (`PerSymbol.laws_of_check`), decided at
the model (`ok`).  On the theory-primitives branch the same comes from the `rulesAt` primitive,
with no check per theory.
-/

@[expose] public section

namespace Tamalean.Test.Probe.OwnEquations

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Theories

variable {Sig : GProtocolSignature}

/-- The root of an equation's left side. -/
def root? (e : GTermPattern Sig.toGTermSignature × GTermPattern Sig.toGTermSignature) :
    Option Sig.FunSym :=
  match e.1 with
  | .func f _ => some f
  | _ => none

/-- The roots of the equations, each once. -/
def roots (eqs : Equations Sig.toGTermSignature) : List Sig.FunSym :=
  (eqs.filterMap root?).eraseDups

/-- The table's entries: rules at each root, the theory's other symbols kept. -/
def entries (s : List Sig.FunSym) (eqs : Equations Sig.toGTermSignature) :
    List (Sig.FunSym × SymbolNorm Sig.toGTermSignature) :=
  (roots eqs).map (fun f => (f, .root (.rules (eqs.filter (root? · == some f))))) ++
    ((s.filter (· ∉ roots eqs)).eraseDups.map (·, .kept))

/-- **The table**, when its symbols are distinct. -/
def table (s : List Sig.FunSym) (eqs : Equations Sig.toGTermSignature)
    (h : ((entries s eqs).map (·.1)).Nodup) : PerSymbol Sig.toGTermSignature :=
  ⟨entries s eqs, h⟩

/-- What the table needs, decided: distinct symbols, and the kernel's check of its laws. -/
def okB (s : List Sig.FunSym) (eqs : Equations Sig.toGTermSignature) : Bool :=
  if h : ((entries s eqs).map (·.1)).Nodup then PerSymbol.tableOkB (table s eqs h) eqs else false

theorem nodup_of_ok {s : List Sig.FunSym} {eqs : Equations Sig.toGTermSignature}
    (h : okB s eqs = true) : ((entries s eqs).map (·.1)).Nodup := by
  unfold okB at h; split at h
  · assumption
  · cases h

theorem check_of_ok {s : List Sig.FunSym} {eqs : Equations Sig.toGTermSignature}
    (h : okB s eqs = true) : PerSymbol.tableOkB (table s eqs (nodup_of_ok h)) eqs = true := by
  unfold okB at h; split at h
  · exact h
  · cases h

/-- **The implementation of every theory written in place**, from its table's checked laws. -/
instance impl (s : List Sig.FunSym) (eqs : Equations Sig.toGTermSignature) :
    TheoryImpl (Theory.mk s eqs []) where
  ok := okB s eqs
  rtheory h := PerSymbol.rtheory _ eqs _ (PerSymbol.laws_of_check (check_of_ok h))
  equationalEq_iff h s t := SplitAttacker.equationalEq_iff_of_mem
    (PerSymbol.rtheory_equations (PerSymbol.laws_of_check (check_of_ok h))) s t
  composable h := PerSymbol.composable (PerSymbol.laws_of_check (check_of_ok h))
  layerAtomsClosed h := PerSymbol.layerAtomsClosed (PerSymbol.laws_of_check (check_of_ok h))

open Tamalean.Test.Frontend.Builtins in
/-- Found at a model's own theory (pairing's projections), and its condition holds there. -/
example : (FbXor.model.theories[1]'(by decide)).equations.length = 2 ∧
    TheoryImpl.ok (T := Theory.mk (Sig := FbXor.protocolSig) [.fst, .pair, .snd]
      [(.func .fst [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], .metaVar ⟨0⟩),
        (.func .snd [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], .metaVar ⟨1⟩)] []) = true := by
  decide

end Tamalean.Test.Probe.OwnEquations
