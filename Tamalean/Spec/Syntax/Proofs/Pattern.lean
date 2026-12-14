module

public import Tamalean.Spec.Syntax.Pattern

/-!
# Patterns and their instantiation: the proofs

The equation lemmas of `Tamalean/Spec/Syntax/Pattern.lean`: the metavariables and the
well-formedness of a term pattern, and of a fact pattern `K t`, as `simp` rewrites them.  Proofs
only: a reader of the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Core

namespace GTermPattern

@[simp] theorem metasList_eq {TSig : GTermSignature} (ps : List (GTermPattern TSig)) :
    metasList ps = ps.flatMap metas := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [metasList, ih]

@[simp] theorem metas_metaVar {TSig : GTermSignature} (id : TermMetaId) :
    (metaVar (TSig := TSig) id).metas = [id] := rfl

@[simp] theorem metas_func {TSig : GTermSignature} (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).metas = args.flatMap metas := by
  rw [show (func f args).metas = metasList args from rfl, metasList_eq]

@[simp] theorem wellFormedList_eq {TSig : GTermSignature} (ps : List (GTermPattern TSig)) :
    wellFormedList ps = ps.all wellFormed := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [wellFormedList, ih]

@[simp] theorem wellFormed_metaVar {TSig : GTermSignature} (id : TermMetaId) :
    (metaVar (TSig := TSig) id).wellFormed = true := rfl

@[simp] theorem wellFormed_func {TSig : GTermSignature} (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).wellFormed = (args.length == TSig.funArity f && args.all wellFormed) := by
  rw [show (func f args).wellFormed
        = (args.length == TSig.funArity f && wellFormedList args) from rfl,
      wellFormedList_eq]

end GTermPattern

namespace GFactPattern

@[simp] theorem metas_K {Sig : GProtocolSignature} (t : Sig.GTermPattern) :
    (K t).metas = t.metas := rfl

@[simp] theorem wellFormed_K {Sig : GProtocolSignature} (t : Sig.GTermPattern) :
    (K t).wellFormed = t.wellFormed := rfl

end GFactPattern

end Tamalean.Core
