module

public import Tamalean.Engine.Theory.DHMonoidNormalize
public import Tamalean.Engine.Theory.ACNormalize

/-!
# A normalizer described per symbol

A theory's normalizer, given symbol by symbol (`PerSymbol`): a map from each symbol of the theory
to how normalization treats it, read by `PerSymbol.lookup`, whose entries may come in any order.
Each symbol of the theory is

* **kept** (`SymbolNorm.kept`): normalization leaves its applications as they are;
* **associative and commutative with a unit** (`SymbolNorm.ac`): the atoms of both arguments,
  sorted, as the DH monoid's `mulN`; with a **merge** (`Merge`), each atom is first merged into the
  first one with its key, into one atom or none (`Merge.sum`);
* **with rules at the root** (`SymbolNorm.root`): a function of the normal arguments that rewrites
  the application, or leaves it (`none`).

`PerSymbol.top` is the normalizing constructor.  The proofs that it is certified and has the laws
`NormalizedEquationalTheory` asks are in `Tamalean/Metatheory/Theories/PerSymbol/`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Sorted Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature}

/-- **A merge of two atoms of an AC symbol**: two atoms with one key become one atom, or none. -/
structure Merge (TSig : GTermSignature) where
  /-- the key of an atom that merges, `none` for one that does not -/
  key : GTerm TSig → Option (GTerm TSig)
  /-- two atoms with one key, merged: one atom, or `none` when they cancel -/
  combine : GTerm TSig → GTerm TSig → Option (GTerm TSig)

namespace Merge

variable (M : Merge TSig)

/-- `g` and `f` have one key. -/
def mergeable (g f : GTerm TSig) : Bool :=
  match M.key g with
  | some k => decide (M.key f = some k)
  | none => false

/-- **Insert an atom** into a list of atoms: merged into the first atom with its key, appended
when there is none. -/
def ins (f : GTerm TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => [f]
  | g :: gs =>
      if M.mergeable g f then
        match M.combine g f with
        | some h => h :: gs
        | none => gs
      else g :: ins f gs

/-- **The sum** at the AC symbol `op` with unit `u`: the atoms of `b` inserted into those of `a`,
sorted and written back. -/
def sum (op u : TSig.FunSym) (a b : GTerm TSig) : GTerm TSig :=
  encode op u (insertAll ((xflat op u b).foldr M.ins (xflat op u a)) [])

end Merge

/-- **How normalization treats a symbol of the theory.** -/
inductive SymbolNorm (TSig : GTermSignature) where
  /-- left as it is -/
  | kept
  /-- associative and commutative with the unit `unit`, with an optional merge -/
  | ac (unit : TSig.FunSym) (merge : Option (Merge TSig))
  /-- rewritten by `rule` on the normal arguments, when it returns a term -/
  | root (rule : List (GTerm TSig) → Option (GTerm TSig))

namespace SymbolNorm

/-- The normal form of `f(args)`, for normal `args`, at a symbol treated as `k`. -/
def apply : SymbolNorm TSig → TSig.FunSym → List (GTerm TSig) → GTerm TSig
  | .kept, f, args => .func f args
  | .ac u none, f, [a, b] => mulN f u a b
  | .ac u (some M), f, [a, b] => M.sum f u a b
  | .ac _ _, f, args => .func f args
  | .root r, f, args => (r args).getD (.func f args)

/-- Whether the symbol is kept. -/
def isKept : SymbolNorm TSig → Bool
  | .kept => true
  | _ => false

/-- The unit, for an AC symbol. -/
def acUnit? : SymbolNorm TSig → Option TSig.FunSym
  | .ac u _ => some u
  | _ => none

end SymbolNorm

/-- **A normalizer described per symbol**: a map from the theory's symbols to how normalization
treats each, by its entries, in any order, of distinct symbols. -/
structure PerSymbol (TSig : GTermSignature) where
  /-- each symbol of the theory, with how normalization treats it -/
  entries : List (TSig.FunSym × SymbolNorm TSig)
  /-- the symbols are distinct -/
  nodup : (entries.map (·.1)).Nodup

namespace PerSymbol

variable (P : PerSymbol TSig)

/-- How normalization treats `f`, `none` for a symbol outside the theory. -/
def lookup (f : TSig.FunSym) : Option (SymbolNorm TSig) :=
  (P.entries.find? fun e => decide (e.1 = f)).map (·.2)

/-- **The normalizing constructor.** -/
@[noinline] def top : NormConstructor TSig := fun f args =>
  match P.lookup f with
  | some k => k.apply f args
  | none => .func f args

/-- Argument-wise heads: every symbol outside the theory. -/
@[noinline] def isOpaque (f : TSig.FunSym) : Bool := !P.entries.any fun e => e.1 == f

/-- Shape-preserving heads: every symbol but those of the theory that are not kept. -/
@[noinline] def shapeSafe (f : TSig.FunSym) : Bool :=
  !P.entries.any fun e => e.1 == f && !e.2.isKept

/-- Heads that keep their arguments: the kept symbols. -/
@[noinline] def keepsArgs (f : TSig.FunSym) : Bool :=
  P.entries.any fun e => e.1 == f && e.2 matches .kept

/-- The AC symbols. -/
def acDecls : List (AC.SpineDecl TSig) :=
  P.entries.filterMap fun e => e.2.acUnit?.map fun _ => ⟨e.1⟩

theorem acDecls_pairwise :
    ∀ (es : List (TSig.FunSym × SymbolNorm TSig)), (es.map (·.1)).Nodup →
      (es.filterMap fun e => e.2.acUnit?.map fun _ => (⟨e.1⟩ : AC.SpineDecl TSig)).Pairwise
        fun a b => a.head ≠ b.head
  | [], _ => .nil
  | e :: es, h => by
      rw [List.map_cons, List.nodup_cons] at h
      have ih := acDecls_pairwise es h.2
      have hne : ∀ d ∈ es.filterMap (fun e => e.2.acUnit?.map fun _ => (⟨e.1⟩ : AC.SpineDecl TSig)),
          e.1 ≠ d.head := by
        intro d hd heq
        obtain ⟨e', he', hd'⟩ := List.mem_filterMap.mp hd
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd'
        exact h.1 (heq ▸ List.mem_map_of_mem he')
      rw [List.filterMap_cons]
      split
      · exact ih
      · next d hd =>
          obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd
          exact List.pairwise_cons.mpr ⟨hne, ih⟩

/-- **AC for the AC symbols**, as the engine's AC declarations. -/
def acSpec : AC.ACSpec TSig where
  decls := P.acDecls
  decls_nodup := acDecls_pairwise P.entries P.nodup

end PerSymbol

end Tamalean.Engine
