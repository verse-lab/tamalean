import Tamalean.Engine.Syntax.Formula
import Tamalean.Engine.Syntax.Rule

/-!
# Public names without a prime

A public name has a prime when its string contains `'`.  No quoted name of Tamarin has one: its
lexer reads `'…'` up to the next prime or newline, and the `.spthy` reader scans the same way.
The construction of a trace from a solved leaf names the public variables the leaf leaves open
`A'`, `B'`, … (`SolvedForm.publicName`), so that these names are none of a leaf and a model whose
names have no prime.

This module has the test on a name (`unprimedName`), and on every syntactic object that holds
names: terms, patterns, facts, actions, side conditions and formulas (`GTerm.unprimed`,
`GTermPattern.unprimed`, …), each a structural recursion, so that the kernel decides it.

# Concrete terms that are names

A closed term can be written as a pattern built from symbols, `h(.concrete 'a')`, or as one
concrete term, `.concrete (h('a'))`.  The frontend writes only names as concrete terms; a model
written by hand in Lean can write a compound one.  The checker compares a concrete term as a
whole: it neither splits `.concrete (h('a')) = h(?x)` nor closes it, and two facts that write one
value as `.concrete (h('a'))` and as `h(.concrete 'a')` are two patterns.  This module also has
the test that every concrete term of a syntactic object is a name (`GTerm.isName`,
`GTermPattern.namesOnly`, …), each a structural recursion, so that the kernel decides it.

# Concrete terms that pass a test

Both tests are about concrete terms only: this module also has the test that every concrete term
of a syntactic object passes a test on ground terms (`GTermPattern.allConcrete`,
`GFactPattern.allConcrete`, …), each a structural recursion, so that the kernel decides it.
-/

namespace Tamalean.Core

section AllConcrete

/-! ## Concrete terms that pass a test -/

namespace GTermPattern

variable {TSig : GTermSignature}

mutual
/-- **Every concrete term of the pattern passes the test**, by structural recursion, so that the
kernel decides it. -/
def allConcrete (test : GTerm TSig → Bool) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => test t
  | .func _ args => allConcreteList test args

/-- `allConcrete` of every pattern of the list. -/
def allConcreteList (test : GTerm TSig → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => allConcrete test p && allConcreteList test ps
end

variable {test : GTerm TSig → Bool}

@[simp] theorem allConcreteList_eq (ps : List (GTermPattern TSig)) :
    allConcreteList test ps = ps.all (allConcrete test) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [allConcreteList, ih]

@[simp] theorem allConcrete_metaVar (id : TermMetaId) :
    (metaVar (TSig := TSig) id).allConcrete test = true := rfl

@[simp] theorem allConcrete_concrete (t : GTerm TSig) : (concrete t).allConcrete test = test t :=
  rfl

@[simp] theorem allConcrete_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).allConcrete test = args.all (allConcrete test) := by
  rw [show (func f args).allConcrete test = allConcreteList test args from rfl,
    allConcreteList_eq]

end GTermPattern

namespace GFactPattern

variable {Sig : GProtocolSignature} {test : Sig.GTerm → Bool}

/-- Every concrete term of an argument passes the test. -/
def allConcrete (test : Sig.GTerm → Bool) : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.allConcrete test
  | .ProtoFact _ args => args.all (GTermPattern.allConcrete test)

@[simp] theorem allConcrete_In (t : Sig.GTermPattern) :
    (In t).allConcrete test = t.allConcrete test := rfl
@[simp] theorem allConcrete_Out (t : Sig.GTermPattern) :
    (Out t).allConcrete test = t.allConcrete test := rfl
@[simp] theorem allConcrete_Fr (t : Sig.GTermPattern) :
    (Fr t).allConcrete test = t.allConcrete test := rfl
@[simp] theorem allConcrete_KD (t : Sig.GTermPattern) :
    (KD t).allConcrete test = t.allConcrete test := rfl
@[simp] theorem allConcrete_KU (t : Sig.GTermPattern) :
    (KU t).allConcrete test = t.allConcrete test := rfl
@[simp] theorem allConcrete_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).allConcrete test = args.all (GTermPattern.allConcrete test) := rfl

end GFactPattern

namespace GActionPattern

variable {Sig : GActionSignature} {test : Sig.GTerm → Bool}

/-- Every concrete term of an argument passes the test. -/
def allConcrete (test : Sig.GTerm → Bool) : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.allConcrete test
  | .ProtoAction _ args => args.all (GTermPattern.allConcrete test)

@[simp] theorem allConcrete_Fresh (t : Sig.GTermPattern) :
    (Fresh t).allConcrete test = t.allConcrete test := rfl
@[simp] theorem allConcrete_K (t : Sig.GTermPattern) :
    (K t).allConcrete test = t.allConcrete test := rfl
@[simp] theorem allConcrete_KU (t : Sig.GTermPattern) :
    (KU t).allConcrete test = t.allConcrete test := rfl
@[simp] theorem allConcrete_ProtoAction (a : Sig.ActionSym) (args : List Sig.GTermPattern) :
    (ProtoAction a args).allConcrete test = args.all (GTermPattern.allConcrete test) := rfl

end GActionPattern

namespace GTermCondition

variable {TSig : GTermSignature}

/-- Every concrete term of the condition's pattern passes the test. -/
def allConcrete (test : GTerm TSig → Bool) : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.allConcrete test

end GTermCondition

variable {Sig : GProtocolSignature}

/-- Every concrete term of a term pattern of the formula passes the test. -/
def TraceFormula.allConcrete (test : Sig.GTerm → Bool) : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.allConcrete test
  | .mEq a b => a.allConcrete test && b.allConcrete test
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.allConcrete test
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.allConcrete test && ψ.allConcrete test

/-- Every concrete term of a term pattern of the formula passes the test. -/
def NNFFormula.allConcrete (test : Sig.GTerm → Bool) : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ a => a.toTrace.allConcrete test
  | .and a b | .or a b => a.allConcrete test && b.allConcrete test
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.allConcrete test

end AllConcrete

/-- **The name has no prime** (`'`), as no quoted name of Tamarin has.  Every name the
construction gives an open public variable has one (`SolvedForm.publicName`). -/
def unprimedName (c : String) : Bool := !c.toList.contains '\''

namespace GTerm

variable {TSig : GTermSignature}

mutual
/-- **No public name of the term has a prime** (`unprimedName`), by structural recursion, so that
the kernel decides it. -/
def unprimed : GTerm TSig → Bool
  | .fresh _ => true
  | .const c => unprimedName c
  | .func _ args => unprimedList args

/-- `unprimed` of every term of the list. -/
def unprimedList : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => unprimed t && unprimedList ts
end

@[simp] theorem unprimedList_eq (ts : List (GTerm TSig)) : unprimedList ts = ts.all unprimed := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [unprimedList, ih]

@[simp] theorem unprimed_fresh (n : Nat) : (fresh (TSig := TSig) n).unprimed = true := rfl

@[simp] theorem unprimed_const (c : String) :
    (const (TSig := TSig) c).unprimed = unprimedName c := rfl

@[simp] theorem unprimed_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (func f args).unprimed = args.all unprimed := by
  rw [show (func f args).unprimed = unprimedList args from rfl, unprimedList_eq]

end GTerm

namespace GTermPattern

variable {TSig : GTermSignature}

mutual
/-- **No public name of the pattern has a prime** (`unprimedName`), in its concrete terms, by
structural recursion, so that the kernel decides it. -/
def unprimed : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => t.unprimed
  | .func _ args => unprimedList args

/-- `unprimed` of every pattern of the list. -/
def unprimedList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => unprimed p && unprimedList ps
end

@[simp] theorem unprimedList_eq (ps : List (GTermPattern TSig)) :
    unprimedList ps = ps.all unprimed := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [unprimedList, ih]

@[simp] theorem unprimed_metaVar (id : TermMetaId) :
    (metaVar (TSig := TSig) id).unprimed = true := rfl

@[simp] theorem unprimed_concrete (t : GTerm TSig) : (concrete t).unprimed = t.unprimed := rfl

@[simp] theorem unprimed_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).unprimed = args.all unprimed := by
  rw [show (func f args).unprimed = unprimedList args from rfl, unprimedList_eq]

end GTermPattern

namespace GFactPattern

variable {Sig : GProtocolSignature}

/-- No public name of an argument has a prime. -/
def unprimed : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.unprimed
  | .ProtoFact _ args => args.all GTermPattern.unprimed

@[simp] theorem unprimed_In (t : Sig.GTermPattern) : (In t).unprimed = t.unprimed := rfl
@[simp] theorem unprimed_Out (t : Sig.GTermPattern) : (Out t).unprimed = t.unprimed := rfl
@[simp] theorem unprimed_Fr (t : Sig.GTermPattern) : (Fr t).unprimed = t.unprimed := rfl
@[simp] theorem unprimed_KD (t : Sig.GTermPattern) : (KD t).unprimed = t.unprimed := rfl
@[simp] theorem unprimed_KU (t : Sig.GTermPattern) : (KU t).unprimed = t.unprimed := rfl
@[simp] theorem unprimed_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).unprimed = args.all GTermPattern.unprimed := rfl

end GFactPattern

namespace GActionPattern

variable {Sig : GActionSignature}

/-- No public name of an argument has a prime. -/
def unprimed : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.unprimed
  | .ProtoAction _ args => args.all GTermPattern.unprimed

@[simp] theorem unprimed_Fresh (t : Sig.GTermPattern) : (Fresh t).unprimed = t.unprimed := rfl
@[simp] theorem unprimed_K (t : Sig.GTermPattern) : (K t).unprimed = t.unprimed := rfl
@[simp] theorem unprimed_KU (t : Sig.GTermPattern) : (KU t).unprimed = t.unprimed := rfl
@[simp] theorem unprimed_ProtoAction (a : Sig.ActionSym) (args : List Sig.GTermPattern) :
    (ProtoAction a args).unprimed = args.all GTermPattern.unprimed := rfl

end GActionPattern

namespace GTermCondition

variable {TSig : GTermSignature}

/-- No public name of the condition's pattern has a prime. -/
def unprimed : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.unprimed

end GTermCondition

variable {Sig : GProtocolSignature}

/-- No public name of a term pattern of the formula has a prime. -/
def TraceFormula.unprimed : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.unprimed
  | .mEq a b => a.unprimed && b.unprimed
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.unprimed
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.unprimed && ψ.unprimed

/-- No public name of a term pattern of the formula has a prime. -/
def NNFFormula.unprimed : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ a => a.toTrace.unprimed
  | .and a b | .or a b => a.unprimed && b.unprimed
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.unprimed

/-! ## Concrete terms that are names -/

/-- **The term is a name**: a fresh name or a public name. -/
def GTerm.isName {TSig : GTermSignature} : GTerm TSig → Bool
  | .fresh _ | .const _ => true
  | .func _ _ => false

namespace GTermPattern

variable {TSig : GTermSignature}

mutual
/-- **Every concrete term of the pattern is a name** (`GTerm.isName`): the pattern writes no
compound ground term as one concrete term, by structural recursion, so that the kernel decides
it. -/
def namesOnly : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => t.isName
  | .func _ args => namesOnlyList args

/-- `namesOnly` of every pattern of the list. -/
def namesOnlyList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => namesOnly p && namesOnlyList ps
end

@[simp] theorem namesOnlyList_eq (ps : List (GTermPattern TSig)) :
    namesOnlyList ps = ps.all namesOnly := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [namesOnlyList, ih]

@[simp] theorem namesOnly_metaVar (id : TermMetaId) :
    (metaVar (TSig := TSig) id).namesOnly = true := rfl

@[simp] theorem namesOnly_concrete (t : GTerm TSig) : (concrete t).namesOnly = t.isName := rfl

@[simp] theorem namesOnly_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).namesOnly = args.all namesOnly := by
  rw [show (func f args).namesOnly = namesOnlyList args from rfl, namesOnlyList_eq]

end GTermPattern

namespace GFactPattern

variable {Sig : GProtocolSignature}

/-- **Every concrete term of the fact is a name** (`GTermPattern.namesOnly`). -/
def namesOnly : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.namesOnly
  | .ProtoFact _ args => args.all GTermPattern.namesOnly

@[simp] theorem namesOnly_In (t : Sig.GTermPattern) : (In t).namesOnly = t.namesOnly := rfl
@[simp] theorem namesOnly_Out (t : Sig.GTermPattern) : (Out t).namesOnly = t.namesOnly := rfl
@[simp] theorem namesOnly_Fr (t : Sig.GTermPattern) : (Fr t).namesOnly = t.namesOnly := rfl
@[simp] theorem namesOnly_KD (t : Sig.GTermPattern) : (KD t).namesOnly = t.namesOnly := rfl
@[simp] theorem namesOnly_KU (t : Sig.GTermPattern) : (KU t).namesOnly = t.namesOnly := rfl
@[simp] theorem namesOnly_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    (ProtoFact s args).namesOnly = args.all GTermPattern.namesOnly := rfl

end GFactPattern

namespace GActionPattern

variable {Sig : GActionSignature}

/-- **Every concrete term of the action is a name** (`GTermPattern.namesOnly`). -/
def namesOnly : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.namesOnly
  | .ProtoAction _ args => args.all GTermPattern.namesOnly

@[simp] theorem namesOnly_Fresh (t : Sig.GTermPattern) : (Fresh t).namesOnly = t.namesOnly := rfl
@[simp] theorem namesOnly_K (t : Sig.GTermPattern) : (K t).namesOnly = t.namesOnly := rfl
@[simp] theorem namesOnly_KU (t : Sig.GTermPattern) : (KU t).namesOnly = t.namesOnly := rfl
@[simp] theorem namesOnly_ProtoAction (a : Sig.ActionSym) (args : List Sig.GTermPattern) :
    (ProtoAction a args).namesOnly = args.all GTermPattern.namesOnly := rfl

end GActionPattern

namespace GTermCondition

variable {TSig : GTermSignature}

/-- **Every concrete term of the condition's pattern is a name.** -/
def namesOnly : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.namesOnly

end GTermCondition

/-- **Every concrete term of a term pattern of the formula is a name.** -/
def TraceFormula.namesOnly : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.namesOnly
  | .mEq a b => a.namesOnly && b.namesOnly
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.namesOnly
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.namesOnly && ψ.namesOnly

/-- **Every concrete term of a term pattern of the formula is a name.** -/
def NNFFormula.namesOnly : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ a => a.toTrace.namesOnly
  | .and a b | .or a b => a.namesOnly && b.namesOnly
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.namesOnly

end Tamalean.Core
