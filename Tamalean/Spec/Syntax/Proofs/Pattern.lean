module

public import Tamalean.Spec.Syntax.Pattern

/-!
# Patterns and their instantiation: the proofs

The equation lemmas of `Tamalean/Spec/Syntax/Pattern.lean`: the variables and the
well-formedness of a term, and of a fact pattern `K t`, as `simp` rewrites them.  Proofs
only: a reader of the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Core

namespace GTermPattern

open GTerm

variable {TSig : GTermSignature} {V : Type}

@[simp] theorem metasList_eq (ps : List (GTerm TSig V)) :
    metasList ps = ps.flatMap metas := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [metasList, ih]

@[simp] theorem metas_metaVar (id : V) :
    (metaVar (TSig := TSig) id).metas = [id] := rfl

@[simp] theorem metas_func (f : TSig.FunSym) (args : List (GTerm TSig V)) :
    (func f args).metas = args.flatMap metas := by
  rw [show (func f args).metas = metasList args from rfl, metasList_eq]

@[simp] theorem wellFormedList_eq (ps : List (GTerm TSig V)) :
    wellFormedList ps = ps.all wellFormed := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [wellFormedList, ih]

@[simp] theorem wellFormed_metaVar (id : V) :
    (metaVar (TSig := TSig) id).wellFormed = true := rfl

@[simp] theorem wellFormed_func (f : TSig.FunSym) (args : List (GTerm TSig V)) :
    (func f args).wellFormed = (args.length == TSig.funArity f && args.all wellFormed) := by
  rw [show (func f args).wellFormed
        = (args.length == TSig.funArity f && wellFormedList args) from rfl,
      wellFormedList_eq]

end GTermPattern

namespace GFactPattern

variable {Sig : GProtocolSignature} {V : Type}

@[simp] theorem metas_K (t : GTerm Sig.toGTermSignature V) :
    (GFact.K (Sig := Sig) t).metas = t.metas := rfl

@[simp] theorem wellFormed_K (t : GTerm Sig.toGTermSignature V) :
    (GFact.K (Sig := Sig) t).wellFormed = t.wellFormed := rfl

end GFactPattern

end Tamalean.Core
