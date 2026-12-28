module

public import Tamalean.Spec.Model

/-!
# A theory over a structure of symbols, and the specification's theory it implements

The engine and its proofs name a theory's symbols by a structure with their arities
(`Theories.Xor.Symbols`, …) and read its equations through the class `EquationalTheory`, one
instance per structure.  The structure implements a theory of the specification `T`
(`TheoryImpl T Symbols`) when every signature that interprets `T` has `T`'s symbols as a value of
it (`TheoryImpl.symbolsIn`), at which its equations prove what `T`'s prove there
(`TheoryImpl.equations_symbolsIn`): mostly they are `T`'s, by `rfl`.  Lean finds the
implementation by instance resolution at `T`.

A signature interprets a list of theories when each theory's symbols are symbols of it
(`Interpretation`): a model's signature by its declarations (`Interpretation.embed`), and a
signature renamed from one (`Interpretation.rename`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

/-- **A theory's equations over a structure of symbols**, at each value of the structure. -/
class EquationalTheory (Symbols : GTermSignature → Type) where
  /-- the theory's equations -/
  equations {TSig : GTermSignature} : Symbols TSig → Equations TSig

/-- **The engine's implementation of the specification's theory `T`**: `T`'s symbols in every
signature that interprets `T`, as a value of `Symbols`, at which the equations prove what `T`'s,
renamed into the signature, prove. -/
class TheoryImpl (T : Theory) (Symbols : outParam (GTermSignature → Type))
    [EquationalTheory Symbols] where
  /-- `T`'s symbols in `Sig`, along `ι` -/
  symbolsIn {Sig : GProtocolSignature} (ι : SigMap (Decl.sig T.decls FASig.none) Sig) :
    Symbols Sig.toGTermSignature
  /-- `T`'s equations renamed along `ι` prove what the implementation's prove at them -/
  equations_symbolsIn {Sig : GProtocolSignature} (ι : SigMap (Decl.sig T.decls FASig.none) Sig)
    (s t : Sig.GTerm) :
    EquationalEq (T.equations.rename ι.fn) s t ↔
      EquationalEq (EquationalTheory.equations (symbolsIn ι)) s t

/-- A map of a signature of declarations keeps distinct declarations distinct: it keeps their
names and arities. -/
theorem _root_.Tamalean.Spec.SigMap.nodup_map {ds : List Decl} {FA : FASig}
    {Sig : GProtocolSignature} (m : SigMap (Decl.sig ds FA) Sig)
    {l : List (Decl.sig ds FA).FunSym} (h : (l.map (·.1)).Nodup) : (l.map m.fn).Nodup := by
  have hdecl : ∀ d d' : Decl, d.name = d'.name → d.arity = d'.arity → d = d' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h₁ h₂
    cases h₁; cases h₂; rfl
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map] at h ⊢
  exact h.imp fun {a b} hne heq => hne (hdecl a.1 b.1
    ((m.fn_name a).symm.trans ((congrArg Sig.funName heq).trans (m.fn_name b)))
    ((m.fn_arity a).symm.trans ((congrArg Sig.funArity heq).trans (m.fn_arity b))))

/-- `m₂` after `m₁`. -/
def _root_.Tamalean.Spec.SigMap.comp {Sig₁ Sig₂ Sig₃ : GProtocolSignature} (m₂ : SigMap Sig₂ Sig₃)
    (m₁ : SigMap Sig₁ Sig₂) : SigMap Sig₁ Sig₃ where
  fn f := m₂.fn (m₁.fn f)
  fact s := m₂.fact (m₁.fact s)
  act a := m₂.act (m₁.act a)
  fn_arity f := (m₂.fn_arity _).trans (m₁.fn_arity f)
  fn_name f := (m₂.fn_name _).trans (m₁.fn_name f)
  fact_arity s := (m₂.fact_arity _).trans (m₁.fact_arity s)
  fact_persistent s := (m₂.fact_persistent _).trans (m₁.fact_persistent s)
  act_arity a := (m₂.act_arity _).trans (m₁.act_arity a)

/-- **An interpretation of the theories in `Sig`**: each theory's symbols as symbols of `Sig`. -/
structure Interpretation (theories : List Theory) (Sig : GProtocolSignature) where
  /-- the symbols of `T` in `Sig` -/
  map {T : Theory} : T ∈ theories → SigMap (Decl.sig T.decls FASig.none) Sig

namespace Interpretation

variable {theories : List Theory} {Sig Sig' : GProtocolSignature}

/-- **A model's interpretation**: each theory's symbol is the same declaration in the model. -/
def embed (theories : List Theory) (FA : FASig) :
    Interpretation theories (Model.sig theories FA) :=
  ⟨Theory.embed FA⟩

/-- The interpretation followed by the renaming `m`. -/
def rename (ι : Interpretation theories Sig) (m : SigMap Sig Sig') :
    Interpretation theories Sig' :=
  ⟨fun hT => m.comp (ι.map hT)⟩

/-- **The theories' equations**, in the order of the theory list; a model's are
`Model.equations`. -/
def equations (ι : Interpretation theories Sig) : Equations Sig.toGTermSignature :=
  theories.attach.flatMap fun ⟨T, hT⟩ => T.equations.rename (ι.map hT).fn

/-- **The theories' attacker rules**, in the order of the theory list. -/
def attackerRules (ι : Interpretation theories Sig) : List (GLawfulProtocolRule Sig) :=
  theories.attach.flatMap fun ⟨T, hT⟩ => T.attackerRules.map (.rename (ι.map hT))

end Interpretation

end Tamalean.Engine
