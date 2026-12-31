module

public import Tamalean.Engine.Proof.Checker.RedundancyShapes
public import Tamalean.Engine.Proof.Constraints.Irreducible

/-!
# Deconstructions that conclude their own application

Tamarin's deconstruction rules at a symbol of an equational theory are the variants of
`[KD x, KU y] --> [KD f(x, y)]` other than the rule itself (`variantsIntruder`, the filter
`ruvariant /= ru`, `lib/theory/src/Theory/Tools/IntruderRules.hs`): a variant whose conclusion is
the application as it stands concludes nothing the attacker could not construct.  Tamalean's
deconstruction rule `d_g_i` (`AttackerRules.kdTheoryRule`) has every instance.  Where a theory's
criteria admit a deconstruction at `g` only where the equations rewrite its application
(`AdmitsRewritesAt`), a node of `d_g_i` whose application every instance has as its normal form
is no step of a trace they keep.  The check reads that off the node with the test the
irreducibility closer uses (`rootNormal`): every case of `g`'s table of variants keeps the
application or does not apply to its arguments.  Here, in the precompiled engine, so that the
search runs it compiled.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The node's application, read after the definitions `defs`**: the symbol `g` of the node's
deconstruction rule applied to the patterns at its parameters. -/
def trivialApplication (defs : List (TermMetaId × Sig.GTermPattern)) (g : Sig.FunSym)
    (n : Node Sig) : Sig.GTermPattern :=
  .func g ((List.range (Sig.funArity g)).map fun k => resolveN defs (defs.length + 1) (n.σ ⟨k⟩))

/-- **A context with a deconstruction that concludes its own application**: a node of the
deconstruction rule of a theory symbol `g` (of `inT`) at which `rewrites` holds, whose
application, read after the context's definitions, is normal at its root in every instance
(`rootNormal`, with the atoms and the irreducible applications of the context).  The context's
definitions are computed once, where a node first needs them. -/
@[noinline] def trivialDeconstructionCheck (T : GTheory Sig) (inT rewrites : Sig.FunSym → Bool)
    (_ : LeafView Sig) (ctx : Ctx Sig) : Bool :=
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) :=
    Thunk.mk fun _ => ctxDefs T ctx.expand
  let atoms : Thunk (List TermMetaId) := Thunk.mk fun _ =>
    closeUnderDefs defs.get (defs.get.length + 1) (atomMetas ctx.expand)
  let rirrs : Thunk (List Sig.GTermPattern) := Thunk.mk fun _ =>
    (irreducibleApps ctx.expand).map (resolveN defs.get (defs.get.length + 1))
  ctx.any fun c => match c with
    | .node _ n => match n.rule.rule.conclusions with
      | [.KD (.func g _)] =>
          inT g && rewrites g && (theoryDeconstruction? inT n.rule.rule).isSome &&
            rootNormal T atoms.get rirrs.get (trivialApplication defs.get g n)
      | _ => false
    | _ => false

end Tamalean.Engine.Refutation.Checker
