module

public import Tamalean.Engine.Proof.Sources.GraphSources

/-!
# Reading one constraint of a source's case

A case of a graph source at a use, from its data (`GraphSource.caseAtD`), is what the case adds,
each constraint renamed and in normal form, in front of the using context:
`d.kept.map (toNormal ∘ renameAt) ++ ctx` (`GraphSource.caseAtD_snd`).  Where the data are
literals (`SourceEntry.graphSourcesD`), the kernel reaches the case's `k`-th constraint in `k`
list steps, each of which unfolds `List.map` and the append and renames nothing: a constraint is
renamed and normalized only where it is read (`GraphSource.caseAtD_getElem?`, `caseRead`).

So a hint that points into a source's case by position (a frame's gaps, `checkFramedFrom`; a
closer's `keep`) needs the position only, and no new soundness argument: the case is the one the
reduction gives, and what a plan reads of it is read there.  Constraint `k` of the case, for `k`
below the number the case adds, is constraint `k` of what the leaf adds (`CaseData.kept`), renamed
(`GraphSource.caseRead`); from there on it is constraint `k - n` of the using context.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace GraphSource

/-- **Constraint `k` of what a case adds at a use**, from the case's data: the `k`-th constraint
the leaf adds (`CaseData.kept`), renamed at the use and in normal form; `none` past them. -/
def caseRead (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (u : EntryUse Sig)
    (d : CaseData Sig) (k : Nat) : Option (Constraint Sig) :=
  d.kept[k]?.map fun c => (g.renameAt next u c).toNormal T

/-- **A case at a use, from its data, is what it adds, renamed and in normal form, in front of
the using context.** -/
theorem caseAtD_snd (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (d : CaseData Sig) :
    (g.caseAtD T next ctx u d).2 =
      d.kept.map (fun c => (g.renameAt next u c).toNormal T) ++ ctx := by
  simp [caseAtD, Supply.case, List.map_map, Function.comp_def]

/-- **Constraint `k` of a case at a use**: the `k`-th the case adds, renamed (`caseRead`), below
the number it adds; the using context's `k - n`-th from there. -/
theorem caseAtD_getElem? (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (d : CaseData Sig) (k : Nat) :
    (g.caseAtD T next ctx u d).2[k]? =
      if k < d.kept.length then g.caseRead T next u d k else ctx[k - d.kept.length]? := by
  rw [caseAtD_snd]
  split
  · rename_i h
    rw [List.getElem?_append_left (by simpa using h)]
    simp [caseRead]
  · rename_i h
    rw [List.getElem?_append_right (by simp; omega)]
    simp

end GraphSource

end Tamalean.Engine.Refutation.Checker
