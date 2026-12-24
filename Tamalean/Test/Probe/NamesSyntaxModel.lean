module

public import Tamalean.Test.Probe.NamesSyntax

/-!
# Probe: a model over names, and the engine's model of it

The model over names is what the specification would hold: theories as values, its symbols the
names they declare.  The engine's model is today's, over an enumeration.  The checks are the ones
the frontend would emit: the engine's model renamed is the model over names.
-/

@[expose] public section

namespace Tamalean.Test.Probe.NamesSyntax.Example

open Tamalean.Spec Tamalean.Test.Probe.NamesSyntax
open Tamalean.Metatheory.SymbolRenaming (SigMap)

/-! ## Facts and actions (as today) -/

inductive Fact | Ltk | St deriving DecidableEq, Repr
inductive Act | Secret | Honest deriving DecidableEq, Repr

def FA : FASig where
  FactSym := Fact
  factArity | .Ltk => 1 | .St => 2
  persistent | .Ltk => true | .St => false
  factName | .Ltk => "Ltk" | .St => "St"
  ActionSym := Act
  actionArity _ := 1
  actionName | .Secret => "Secret" | .Honest => "Honest"

/-! ## The model over names -/

def own : Decls := [("f", 2), ("g", 1)]

def ownTheory : NTheory :=
  ConstructorSystem.theory own
    [(.func (⟨("g", 1), by decide⟩ : own.Sym) [.func (⟨("f", 2), by decide⟩ : own.Sym) [.metaVar ⟨0⟩,
      .metaVar ⟨1⟩]], .metaVar ⟨0⟩)]

def theories : List NTheory :=
  [Pairing.theory, SymEnc.theory, Signing.theory, AsymEnc.theory, Hashing.theory,
    Multiset.theory, ownTheory]

abbrev Sig : GProtocolSignature := ModelSig theories FA

/-! The model's symbols, as the frontend would write them. -/
def pair : Sig.FunSym := ⟨("pair", 2), by decide⟩
def senc : Sig.FunSym := ⟨("senc", 2), by decide⟩
def sign : Sig.FunSym := ⟨("sign", 2), by decide⟩
def pk : Sig.FunSym := ⟨("pk", 1), by decide⟩
def aenc : Sig.FunSym := ⟨("aenc", 2), by decide⟩
def adec : Sig.FunSym := ⟨("adec", 2), by decide⟩
def h : Sig.FunSym := ⟨("h", 1), by decide⟩
def mun : Sig.FunSym := ⟨("mun", 2), by decide⟩
def f : Sig.FunSym := ⟨("f", 2), by decide⟩

local notation "v" i => (GTerm.metaVar (TermMetaId.mk i) : Sig.GTermPattern)

def rGen : GLawfulProtocolRule Sig where
  rule := { name := "gen", params := [⟨0⟩], premises := [.Fr (v 0)], actions := [],
            conclusions := [.ProtoFact .Ltk [v 0], .Out (.func pk [v 0])] }

def rInit : GLawfulProtocolRule Sig where
  rule := { name := "init", params := [⟨0⟩, ⟨1⟩], premises := [.ProtoFact .Ltk [v 0], .Fr (v 1)],
            actions := [.ProtoAction .Secret [v 1]],
            conclusions := [.Out (.func aenc [.func pair [v 1, .func h [v 1]], .func pk [v 0]]),
              .ProtoFact .St [v 1, v 0]] }

def rResp : GLawfulProtocolRule Sig where
  rule := { name := "resp", params := [⟨0⟩, ⟨1⟩], premises := [.ProtoFact .Ltk [v 0], .In (v 1)],
            actions := [.ProtoAction .Honest [.func adec [v 1, v 0]]],
            conclusions := [] }

def rSign : GLawfulProtocolRule Sig where
  rule := { name := "sign", params := [⟨0⟩, ⟨1⟩], premises := [.ProtoFact .St [v 1, v 0]],
            actions := [],
            conclusions := [.Out (.func sign [.func senc [v 1, .func h [v 0]], v 0])] }

def rMun : GLawfulProtocolRule Sig where
  rule := { name := "mun", params := [⟨0⟩, ⟨1⟩], premises := [.In (v 0), .In (v 1)],
            actions := [], conclusions := [.Out (.func mun [v 0, v 1])] }

def rOwn : GLawfulProtocolRule Sig where
  rule := { name := "own", params := [⟨0⟩, ⟨1⟩], premises := [.In (v 0), .In (v 1)],
            actions := [], conclusions := [.Out (.func f [v 0, v 1])] }

def model : NModel FA where
  theories := theories
  protocolRules := [rGen, rInit, rResp, rSign, rMun, rOwn]

/-- `∀ n #i. Secret(n)@i ⇒ ¬ ∃ #j. K(n)@j`. -/
def secrecy : TraceFormula Sig :=
  .allM .fresh ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Secret [v 0]) ⟨0⟩)
    (.neg (.exT ⟨1⟩ (.action (.K (v 0)) ⟨1⟩)))))

/-- How a lemma is stated. -/
def secrecyStatement : Prop := model.Holds secrecy

/-! ## The engine's model (today's form, over an enumeration) -/

inductive Fun | pair | fst | snd | senc | sdec | sign | verify | pk | true_ | aenc | adec | h
  | mun | f | g
  deriving DecidableEq, Repr

def eSig : GProtocolSignature where
  FunSym := Fun
  funArity
    | .pair | .senc | .sdec | .sign | .aenc | .adec | .mun | .f => 2
    | .fst | .snd | .pk | .h | .g => 1
    | .verify => 3
    | .true_ => 0
  funName
    | .pair => "pair" | .fst => "fst" | .snd => "snd" | .senc => "senc" | .sdec => "sdec"
    | .sign => "sign" | .verify => "verify" | .pk => "pk" | .true_ => "true" | .aenc => "aenc"
    | .adec => "adec" | .h => "h" | .mun => "mun" | .f => "f" | .g => "g"
  funSymbols := [.pair, .fst, .snd, .senc, .sdec, .sign, .verify, .pk, .true_, .aenc, .adec, .h,
    .mun, .f, .g]
  ActionSym := Act
  actionArity _ := 1
  actionName | .Secret => "Secret" | .Honest => "Honest"
  FactSym := Fact
  factArity | .Ltk => 1 | .St => 2
  persistent | .Ltk => true | .St => false
  factName | .Ltk => "Ltk" | .St => "St"

local notation "w" i => (GTerm.metaVar (TermMetaId.mk i) : eSig.GTermPattern)

def eEquations : Equations eSig.toGTermSignature :=
  [ (.func Fun.fst [.func Fun.pair [w 0, w 1]], w 0), (.func Fun.snd [.func Fun.pair [w 0, w 1]], w 1),
    (.func Fun.sdec [.func Fun.senc [w 0, w 1], w 1], w 0),
    (.func Fun.verify [.func Fun.sign [w 0, w 1], w 0, .func Fun.pk [w 1]], .func Fun.true_ []),
    (.func Fun.adec [.func Fun.aenc [w 0, .func Fun.pk [w 1]], w 1], w 0) ] ++
  Theories.AC.equations (TSig := eSig.toGTermSignature) Fun.mun ++
  [ (.func Fun.g [.func Fun.f [w 0, w 1]], w 0) ]

def eRules : List (GLawfulProtocolRule eSig) :=
  [ { rule := { name := "gen", params := [⟨0⟩], premises := [.Fr (w 0)], actions := [],
                conclusions := [.ProtoFact .Ltk [w 0], .Out (.func Fun.pk [w 0])] } },
    { rule := { name := "init", params := [⟨0⟩, ⟨1⟩],
                premises := [.ProtoFact .Ltk [w 0], .Fr (w 1)],
                actions := [.ProtoAction .Secret [w 1]],
                conclusions := [.Out (.func Fun.aenc [.func Fun.pair [w 1, .func Fun.h [w 1]],
                  .func Fun.pk [w 0]]), .ProtoFact .St [w 1, w 0]] } },
    { rule := { name := "resp", params := [⟨0⟩, ⟨1⟩],
                premises := [.ProtoFact .Ltk [w 0], .In (w 1)],
                actions := [.ProtoAction .Honest [.func Fun.adec [w 1, w 0]]],
                conclusions := [] } },
    { rule := { name := "sign", params := [⟨0⟩, ⟨1⟩], premises := [.ProtoFact .St [w 1, w 0]],
                actions := [],
                conclusions := [.Out (.func Fun.sign [.func Fun.senc [w 1, .func Fun.h [w 0]],
                  w 0])] } },
    { rule := { name := "mun", params := [⟨0⟩, ⟨1⟩], premises := [.In (w 0), .In (w 1)],
                actions := [], conclusions := [.Out (.func Fun.mun [w 0, w 1])] } },
    { rule := { name := "own", params := [⟨0⟩, ⟨1⟩], premises := [.In (w 0), .In (w 1)],
                actions := [], conclusions := [.Out (.func Fun.f [w 0, w 1])] } } ]

def eSecrecy : TraceFormula eSig :=
  .allM .fresh ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Secret [w 0]) ⟨0⟩)
    (.neg (.exT ⟨1⟩ (.action (.K (w 0)) ⟨1⟩)))))

/-! ## The per-model checks: the engine's model, renamed, is the model over names -/

theorem mem_decls (s : Fun) : (eSig.funName s, eSig.funArity s) ∈ decls theories := by
  cases s <;> decide

/-- The engine's symbols to the names. -/
def toNames : SigMap eSig Sig where
  fn s := ⟨(eSig.funName s, eSig.funArity s), mem_decls s⟩
  fact s := s
  act a := a
  fn_arity _ := rfl
  fn_name _ := rfl
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

theorem equations_check :
    eEquations.map (Metatheory.SymbolRenaming.equation toNames) = model.toModel.equations := by
  rfl

theorem rules_check :
    eRules.map (Metatheory.SymbolRenaming.lawfulRule toNames) = model.protocolRules := by
  rfl

theorem formula_check : Metatheory.SymbolRenaming.formula toNames eSecrecy = secrecy := by
  rfl

end Tamalean.Test.Probe.NamesSyntax.Example

/-! ## The transfer: a lemma of the engine's model is the lemma of the model over names -/

namespace Tamalean.Test.Probe.NamesSyntax.Example

open Tamalean.Spec Tamalean.Test.Probe.NamesSyntax
open Tamalean.Metatheory.SymbolRenaming

/-- The engine's take-apart rule, as the frontend emits it today. -/
def eTakeApart : GLawfulProtocolRule eSig where
  rule :=
    { name := "take_apart_mun"
      params := [GTermPattern.x_id, GTermPattern.y_id]
      premises := [.K (.func Fun.mun [GTermPattern.x, GTermPattern.y])]
      actions := []
      conclusions := [.K GTermPattern.x] }
  role := .attacker
  valid := by decide

/-- The engine's model, today's form. -/
def eModel : Model eSig where
  builtins := []
  symbols_nodup := List.nodup_nil
  shared_unowned := by simp
  userEquations := eEquations
  attacker := withRules eSig [eTakeApart]
  protocolRules := eRules

/-- Every declaration is an engine symbol's. -/
theorem decl_found (p : Sig.FunSym) :
    (eSig.funSymbols.find? fun s => (eSig.funName s, eSig.funArity s) == p.val).isSome := by
  obtain ⟨p, hp⟩ := p
  have : ∀ q ∈ decls theories,
      (eSig.funSymbols.find? fun s => (eSig.funName s, eSig.funArity s) == q).isSome := by
    decide
  exact this p hp

/-- The engine symbol of a declaration. -/
def symOf (p : Sig.FunSym) : eSig.FunSym := (eSig.funSymbols.find? _).get (decl_found p)

theorem symOf_decl (p : Sig.FunSym) : (eSig.funName (symOf p), eSig.funArity (symOf p)) = p.val := by
  have h := List.find?_some (Option.eq_some_of_isSome (decl_found p))
  simpa [symOf] using h

/-- The names to the engine's symbols. -/
def ofNames : SigMap Sig eSig where
  fn := symOf
  fact s := s
  act a := a
  fn_arity p := congrArg Prod.snd (symOf_decl p)
  fn_name p := congrArg Prod.fst (symOf_decl p)
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

theorem ofNames_toNames : ofNames.LeftInv toNames where
  fn s := by cases s <;> rfl
  fact _ := rfl
  act _ := rfl

theorem toNames_ofNames : toNames.LeftInv ofNames where
  fn p := Subtype.ext (symOf_decl p)
  fact _ := rfl
  act _ := rfl

theorem iso : ModelIso toNames ofNames eModel model.toModel :=
  modelIso_of toNames ofNames_toNames toNames_ofNames (extra := [eTakeApart])
    equations_check.symm rfl rfl rules_check.symm rfl

/-- **The transfer**: the engine proves `eModel.Holds eSecrecy`; this is the statement over names. -/
theorem holds_transfer : model.Holds secrecy ↔ eModel.Holds eSecrecy := by
  rw [← formula_check]; exact iso.holds_iff eSecrecy

end Tamalean.Test.Probe.NamesSyntax.Example
