module

public import Tamalean.Spec.Model.Pattern

/-!
# Patterns and their instantiation: the proofs

The equation lemmas of `Tamalean/Spec/Model/Pattern.lean`: each companion on lists is the
`List.map`, `List.flatMap` or `List.all` of its function (`evalList_eq`, `metasList_eq`,
`wellFormedList_eq`, `constructorOnlyList_eq`), and the variables and the well-formedness of a
term, and of a fact `K t`, as `simp` rewrites them.  Proofs
only: a reader of the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Spec

namespace GTermPattern

open GTerm

@[simp] theorem evalList_eq {TSig : GTermSignature} {V W : Type} (ps : List (GTerm TSig V))
    (σ : V → GTerm TSig W) : evalList ps σ = ps.map (eval · σ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [evalList, ih]

@[simp] theorem metasList_eq {TSig : GTermSignature} {V : Type} (ps : List (GTerm TSig V)) :
    metasList ps = ps.flatMap metas := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [metasList, ih]

@[simp] theorem metas_metaVar {TSig : GTermSignature} {V : Type} (id : V) :
    (metaVar (TSig := TSig) id).metas = [id] := rfl

@[simp] theorem metas_func {TSig : GTermSignature} {V : Type} (f : TSig.FunSym)
    (args : List (GTerm TSig V)) :
    (func f args).metas = args.flatMap metas := by
  rw [show (func f args).metas = metasList args from rfl, metasList_eq]

@[simp] theorem wellFormedList_eq {TSig : GTermSignature} {V : Type} (ps : List (GTerm TSig V)) :
    wellFormedList ps = ps.all wellFormed := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [wellFormedList, ih]

@[simp] theorem wellFormed_metaVar {TSig : GTermSignature} {V : Type} (id : V) :
    (metaVar (TSig := TSig) id).wellFormed = true := rfl

@[simp] theorem wellFormed_func {TSig : GTermSignature} {V : Type} (f : TSig.FunSym)
    (args : List (GTerm TSig V)) :
    (func f args).wellFormed = (args.length == TSig.funArity f && args.all wellFormed) := by
  rw [show (func f args).wellFormed
        = (args.length == TSig.funArity f && wellFormedList args) from rfl,
      wellFormedList_eq]

@[simp] theorem constructorOnlyList_eq {TSig : GTermSignature} {V : Type}
    (ps : List (GTerm TSig V)) :
    constructorOnlyList ps = ps.all constructorOnly := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [constructorOnlyList, ih]

end GTermPattern

namespace GFactPattern

@[simp] theorem metas_K {Sig : GProtocolSignature} {V : Type} (t : GTerm Sig.toGTermSignature V) :
    (GFact.K (Sig := Sig) t).metas = t.metas := rfl

@[simp] theorem wellFormed_K {Sig : GProtocolSignature} {V : Type}
    (t : GTerm Sig.toGTermSignature V) : (GFact.K (Sig := Sig) t).wellFormed = t.wellFormed := rfl

end GFactPattern

end Tamalean.Spec
