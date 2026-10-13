import Tamalean.Theories.DHGroup.NormalDeduction
import Tamalean.Examples.DH.Model
import Tamalean.Test.Spthy.DHExponent
import Tamalean.Test.Redundancy.NormalConstruction

/-!
# Normal deduction under Diffie–Hellman, end to end

Every valid trace of a model over Diffie–Hellman whose rules do not multiply has a counterpart
whose steps at the theory's symbols are Tamarin's: constructions in normal form, deconstructions
of an exponentiation at the base and of an inverse only, and no exponentiation after another
(`DHGroup.DeductionRequirements.eliminate`, with `eliminate_valid`, `eliminate_criterion`,
`kuFreeLabels_eliminate`).  The criterion is not among a model's criteria yet: what is checked
here is the elimination and its theorems, by the kernel.

* **the tests of the criterion** on terms: which products, inverses and exponentiations are
  normal applications;
* **the requirements**, decided by the kernel, for the models below and for two of the
  repository's (`dh_exponent.spthy`, and the signed Diffie–Hellman example with its ground
  equation);
* **the elimination on traces**, by `decide +kernel`: its steps, that they replay, their labels
  and the criterion, on
  - two exponentiations in a row whose merged exponent cancels to a name (`Names.regress`):
    one construction with the name;
  - two exponentiations in a row on a received exponentiation (`Names.chain`): one
    exponentiation with the product of the two exponents;
  - the rules Tamarin does not have (`Names.extra`: at the exponent, of a product, of a term
    that is no inverse): constructions;
  - constructions that cancel, followed by two exponentiations (`Restricted.cancelling`): the
    inverse of the product of the exponents is built, one exponentiation with it gives the
    inverse of a name, and `d_inv_0` the name;
  - a destruction of a ciphertext that the counterpart has only by construction, for an
    equation whose right-hand side sits two levels down (`Deep.deep`): the deconstruction rule
    one level down the equation, from the part the attacker received;
* **why the rules must not multiply** (`Product`, `ProductBase`): on a model that outputs a
  product the check fails, and the elimination, which is still a function, returns steps that
  are no trace: the merged exponent `~a` is `(~a*~b)*inv(~b)`, which no normal step derives;
* the theorems on a trace, and the proofs' axioms.
-/

namespace Tamalean.Test.Redundancy.NormalDeduction

open Tamalean.Core Tamalean.Core.Frontend Tamalean.Theories.DHGroup

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals {S : GProtocolSignature} (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} (dt : GDetailedTrace S) : List String :=
  dt.map (·.lawfulRule.rule.name)

/-! ## A model whose rule does not multiply -/

tamarin_theory DhNames
builtins: diffie-hellman
rule Leak: [Fr(~a), Fr(~b), Fr(~h)] --[Secret(~a)]-> [Out(~a), Out(~b), Out(~h), Out('g'^~a)]
end

namespace Names

open DhNames

private abbrev S := protocolSig
private abbrev Term := S.GTerm

/-- **The requirements**, each decided by the kernel but for the carrier's laws: normal
construction's (emitted by the frontend), the multiplication restriction, the five symbols, and
the rules that read `KD`. -/
def requirements : DeductionRequirements registry theorySymbols :=
  ⟨registryNormalConstruction, ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

private def nf (t : Term) : Term := registry.theory.normTerm t
private def a : Term := .fresh 0
private def b : Term := .fresh 1
private def h : Term := .fresh 2
private def g : Term := .const "g"
private def ga : Term := nf (.func .exp [g, a])
private def ab : Term := nf (.func .mult [a, b])
private def ib : Term := nf (.func .inv [b])
private def hab : Term := nf (.func .exp [h, ab])
private def ha : Term := nf (.func .exp [h, a])
private def gab : Term := nf (.func .exp [ga, b])
private def gabh : Term := nf (.func .exp [gab, h])

/-! ### The tests -/

/-- A product is a normal application when nothing cancels and at most one factor has a
denominator… -/
example : multNormal theorySymbols a b = true ∧ multNormal theorySymbols ab h = true ∧
    multNormal theorySymbols a ib = true := by decide +kernel

/-- …so not `(~a*~b)*inv(~b)`, which cancels, nor `inv(~a)*inv(~b)`, whose normal form is
`inv(~a*~b)`, nor a product with `one`. -/
example : multNormal theorySymbols ab ib = false ∧
    multNormal theorySymbols (nf (.func .inv [a])) ib = false ∧
    multNormal theorySymbols a (.func .one []) = false := by decide +kernel

/-- An inverse is one of a term without a denominator; an exponentiation has a base that is no
exponentiation and an exponent that is not `one`. -/
example : invNormal theorySymbols ab = true ∧ invNormal theorySymbols ib = false ∧
    expNormal theorySymbols h ab = true ∧ expNormal theorySymbols hab ib = false ∧
    expNormal theorySymbols h (.func .one []) = false := by decide +kernel

/-- The deconstructions Tamarin has a variant for: at the base of `exp`, of an exponentiation;
at `inv`, of an inverse. -/
example : admits theorySymbols .exp 0 ga [b] = true ∧ admits theorySymbols .exp 0 h [b] = false ∧
    admits theorySymbols .exp 1 ga [b] = false ∧ admits theorySymbols .mult 0 a [b] = false ∧
    admits theorySymbols .inv 0 ib [] = true ∧ admits theorySymbols .inv 0 b [] = false := by
  decide +kernel

/-! ### The traces -/

/-- The attacker receives the three names and `'g'^~a`, and coerces `~a` and `~b`. -/
private def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [a]), (AttackerRules.fr S, vals [b]), (AttackerRules.fr S, vals [h]),
   (Leak, vals [a, b, h]),
   (AttackerRules.irecv S, vals [a]), (AttackerRules.irecv S, vals [b]),
   (AttackerRules.irecv S, vals [h]), (AttackerRules.irecv S, vals [ga]),
   (AttackerRules.coerce S, vals [a]), (AttackerRules.coerce S, vals [b])]

/-- **Two exponentiations whose merged exponent cancels to a name**: `d_exp_0(~h, ~a*~b)` and
`d_exp_0(~h^(~a*~b), inv(~b))`, which conclude `~h^~a`. -/
private def regress : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.kuApply S .mult (by decide), vals [a, b]),
   (AttackerRules.kuApply S .inv (by decide), vals [b]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [h, ab]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [hab, ib]),
   (AttackerRules.coerce S, vals [ha])])

/-- **Two exponentiations on a received exponentiation**: `d_exp_0('g'^~a, ~b)` and
`d_exp_0('g'^(~a*~b), ~h)`; the result is sent to the protocol. -/
private def chain : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.coerce S, vals [h]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [ga, b]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [gab, h]),
   (AttackerRules.coerce S, vals [gabh]),
   (AttackerRules.isend S, vals [gabh])])

/-- **The rules Tamarin does not have**: a deconstruction of a product, of a term that is no
inverse, at the exponent, and at the second argument of `mult`. -/
private def extra : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.kdTheory S .mult 0 (by decide), vals [a, b]),
   (AttackerRules.kdTheory S .inv 0 (by decide), vals [b]),
   (AttackerRules.coerce S, vals [h]),
   (AttackerRules.kdTheory S .exp 1 (by decide), vals [h, a]),
   (AttackerRules.kdTheory S .mult 1 (by decide), vals [a, b])])

/-- The three are traces, and none meets the criterion. -/
example : (registry.replayFrom initialState regress).isSome = true ∧
    (registry.replayFrom initialState chain).isSome = true ∧
    (registry.replayFrom initialState extra).isSome = true := by decide +kernel

example : ¬ normalDeduction requirements.tests regress ∧
    ¬ normalDeduction requirements.tests chain ∧ ¬ normalDeduction requirements.tests extra := by
  decide +kernel

/-- **The merged exponent cancels to a name.**  The first exponentiation is on a base that is
no exponentiation: `ku_exp(~h, ~a*~b)`.  The second is on a term known only by construction,
which `ku_exp(~h, ~a*~b)` built: one construction from `~h` with `(~a*~b)*inv(~b) = ~a`, which
is known. -/
example : names (requirements.eliminate regress) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "coerce", "coerce", "ku_mult",
      "ku_inv", "coerce", "ku_exp", "ku_exp"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate regress)).isSome = true ∧
    (requirements.eliminate regress).kuFreeLabels = regress.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate regress) := by decide +kernel

/-- The last step concludes what the two exponentiations concluded, by construction. -/
example : (requirements.eliminate regress).getLast?.map (·.conclusion) =
    some {GFact.KU ha} := by decide +kernel

/-- **One exponentiation with the product of the exponents.**  `d_exp_0('g'^~a, ~b)` stays: it
reads an exponentiation that no exponentiation concluded.  The second reads what it concluded:
`ku_mult(~b, ~h)`, and `d_exp_0('g'^~a, ~b*~h)`. -/
example : names (requirements.eliminate chain) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "coerce", "d_exp_0", "coerce",
      "ku_mult", "d_exp_0", "coerce", "isend"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate chain)).isSome = true ∧
    (requirements.eliminate chain).kuFreeLabels = chain.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate chain) := by decide +kernel

/-- **Constructions for the rules Tamarin does not have**: `ku_mult(~a, ~b)`, `ku_inv(~b)`,
`ku_exp(~h, ~a)`; the second product is known. -/
example : names (requirements.eliminate extra) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "coerce", "coerce", "ku_mult",
      "ku_inv", "coerce", "ku_exp"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate extra)).isSome = true ∧
    (requirements.eliminate extra).kuFreeLabels = extra.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate extra) := by decide +kernel

/-! ### The theorems on a trace -/

theorem chain_valid : registry.ValidTrace chain :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The counterpart is a valid trace that meets the criterion, and normal construction's, with
the labels of the original: the attacker sends `'g'^(~a*~b*~h)` in both. -/
example : registry.ValidTrace (requirements.eliminate chain) ∧
    normalDeduction requirements.tests (requirements.eliminate chain) ∧
    normalConstructionCriterion requirements.normal.inT (requirements.eliminate chain) ∧
    (requirements.eliminate chain).kuFreeLabels = chain.kuFreeLabels :=
  have hv := requirements.eliminate_valid chain_valid
  ⟨hv, requirements.eliminate_criterion chain_valid,
    requirements.normalConstruction_of_normalDeduction hv.1
      (requirements.eliminate_criterion chain_valid),
    requirements.kuFreeLabels_eliminate chain_valid⟩

example : (requirements.eliminate chain).kuFreeLabels.getLast? =
    some ({GAction.K gabh} : ActionLabel S.toGActionSignature) := by decide +kernel

end Names

/-! ## Constructions that cancel, then two exponentiations -/

tamarin_theory DhRestricted
builtins: diffie-hellman
rule Leak: [Fr(~w), Fr(~h), Fr(~e), Fr(~f)] --[Secret(~w)]->
  [Out((inv(~w)^~e)^~f), Out(~h), Out(~e), Out(~f)]
end

namespace Restricted

open DhRestricted

private abbrev S := protocolSig
private abbrev Term := S.GTerm

def requirements : DeductionRequirements registry theorySymbols :=
  ⟨registryNormalConstruction, ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

private def nf (t : Term) : Term := registry.theory.normTerm t
private def w : Term := .fresh 0
private def h : Term := .fresh 1
private def e : Term := .fresh 2
private def f : Term := .fresh 3
private def c : Term := .fresh 4
private def iw : Term := nf (.func .inv [w])
private def B : Term := nf (.func .exp [.func .exp [iw, e], f])
private def ie : Term := nf (.func .inv [e])
private def if' : Term := nf (.func .inv [f])
private def Bf : Term := nf (.func .exp [B, ie])
private def iwc : Term := nf (.func .mult [iw, c])
private def y : Term := nf (.func .inv [iwc])
private def hy : Term := nf (.func .exp [h, y])
private def hw : Term := nf (.func .exp [h, w])

/-- The attacker obtains `inv(~w)` from the output `inv(~w)^(~e*~f)` by two constructions that
cancel, `ku_exp(·, inv(~e))` and `ku_exp(·, inv(~f))`; builds `~w*inv(~c)` from it and a name
`~c` of its own; and takes `d_exp_0(~h, ~w*inv(~c))` and `d_exp_0(·, ~c)`, which conclude
`~h^~w`. -/
private def cancelling : GDetailedTrace S := registry.traceOf
  [(AttackerRules.fr S, vals [w]), (AttackerRules.fr S, vals [h]), (AttackerRules.fr S, vals [e]),
   (AttackerRules.fr S, vals [f]), (AttackerRules.fr S, vals [c]),
   (Leak, vals [w, h, e, f]),
   (AttackerRules.irecv S, vals [B]), (AttackerRules.irecv S, vals [h]),
   (AttackerRules.irecv S, vals [e]), (AttackerRules.irecv S, vals [f]),
   (AttackerRules.coerce S, vals [B]), (AttackerRules.coerce S, vals [e]),
   (AttackerRules.coerce S, vals [f]), (AttackerRules.genFresh S, vals [c]),
   (AttackerRules.kuApply S .inv (by decide), vals [e]),
   (AttackerRules.kuApply S .inv (by decide), vals [f]),
   (AttackerRules.kuApply S .exp (by decide), vals [B, ie]),
   (AttackerRules.kuApply S .exp (by decide), vals [Bf, if']),
   (AttackerRules.kuApply S .mult (by decide), vals [iw, c]),
   (AttackerRules.kuApply S .inv (by decide), vals [iwc]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [h, y]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [hy, c]),
   (AttackerRules.coerce S, vals [hw])]

example : (registry.replayFrom initialState cancelling).isSome = true ∧
    ¬ normalDeduction requirements.tests cancelling := by decide +kernel

/-- **No second round.**  The first cancelling construction becomes `d_exp_0` of the output with
`inv(~e)`; the second reads what that concluded, so `inv(~e*~f)` is built by `ku_mult` and
`ku_inv` and one `d_exp_0` of the output with it concludes `KD(inv(~w))`.  `d_inv_0` and a
`coerce` give `~w`, the products are built from their atoms, and the two exponentiations become
`ku_exp(~h, ~w*inv(~c))` and, with the merged exponent `~w`, `ku_exp(~h, ~w)`. -/
example : names (requirements.eliminate cancelling) =
    ["fr", "fr", "fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "gen_fresh",
      "coerce", "ku_inv", "coerce", "ku_inv", "d_exp_0", "ku_mult", "ku_inv", "d_exp_0", "d_inv_0",
      "coerce", "ku_inv", "ku_mult", "ku_inv", "ku_mult", "coerce", "ku_exp", "ku_exp"] := by
  decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate cancelling)).isSome = true ∧
    (requirements.eliminate cancelling).kuFreeLabels = cancelling.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate cancelling) := by decide +kernel

/-- The two `d_exp_0` steps of the result both read the output. -/
example : ((requirements.eliminate cancelling).filter fun st =>
      decide (st.lawfulRule.rule = AttackerRules.kdTheoryRule S .exp 0)).map
      (fun st => decide (GFact.KD B ∈ st.premise)) = [true, true] := by decide +kernel

end Restricted

/-! ## A destruction of a term the counterpart has only by construction -/

tamarin_theory DhDeep
builtins: diffie-hellman
functions: enc/2, dec/2, g/1
equations: dec(enc(g(x), k), k) = x
rule Leak: [Fr(~s), Fr(~k)] --[Secret(~s)]-> [Out(g(~s)), Out(~k)]
end

namespace Deep

open DhDeep

private abbrev S := protocolSig
private abbrev Term := S.GTerm

/-- The model's destruction rules are Tamarin's two for the equation, `kd_dec` and
`kd_0_0_dec_enc`; the walk down the carrier of the first is closed by the second. -/
def requirements : DeductionRequirements registry theorySymbols :=
  ⟨registryNormalConstruction, ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

private def nf (t : Term) : Term := registry.theory.normTerm t
private def s : Term := .fresh 0
private def k : Term := .fresh 1
private def gs : Term := .func .g [s]
private def ct : Term := .func .enc [gs, k]
private def ik : Term := nf (.func .inv [k])

/-- A rule of the registry, by its name. -/
private def rule (n : String) : GLawfulProtocolRule S :=
  (registry.rules.find? (·.rule.name == n)).getD (AttackerRules.coerce S)

example : (rule "kd_dec").rule.toString = "kd_dec: [KD(enc(g(?0), ?1)), KU(?1)] --[]-> [KD(?0)]" ∧
    (rule "kd_0_0_dec_enc").rule.toString =
      "kd_0_0_dec_enc: [KD(g(?0)), KU(?1), KU(?1)] --[]-> [KD(?0)]" := by decide +kernel

/-- The attacker receives `g(~s)` and `~k`, builds `enc(g(~s), ~k)`, makes it deconstruction
knowledge by two rules Tamarin does not have (`d_mult_0(~k, inv(~k))` concludes `KD(one)`, and
`d_exp_1(enc(g(~s), ~k), one)` concludes `KD` of the ciphertext), and decrypts it. -/
private def deep : GDetailedTrace S := registry.traceOf
  [(AttackerRules.fr S, vals [s]), (AttackerRules.fr S, vals [k]),
   (Leak, vals [s, k]),
   (AttackerRules.irecv S, vals [gs]), (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [gs]), (AttackerRules.coerce S, vals [k]),
   (rule "ku_enc", vals [gs, k]),
   (AttackerRules.kuApply S .inv (by decide), vals [k]),
   (AttackerRules.kdTheory S .mult 0 (by decide), vals [k, ik]),
   (AttackerRules.kdTheory S .exp 1 (by decide), vals [ct, .func .one []]),
   (rule "kd_dec", vals [s, k]),
   (AttackerRules.coerce S, vals [s])]

example : names deep = ["fr", "fr", "Leak", "irecv", "irecv", "coerce", "coerce", "ku_enc",
      "ku_inv", "d_mult_0", "d_exp_1", "kd_dec", "coerce"] ∧
    (registry.replayFrom initialState deep).isSome = true ∧
    ¬ normalDeduction requirements.tests deep := by decide +kernel

/-- **The destruction moves down its equation.**  The counterpart has the ciphertext only as
`KU`: it was built from `g(~s)` and `~k`, and the attacker has `g(~s)` as `KD`, so the rule one
level down, `kd_0_0_dec_enc`, concludes `KD(~s)`. -/
example : names (requirements.eliminate deep) =
    ["fr", "fr", "Leak", "irecv", "irecv", "coerce", "coerce", "ku_enc", "ku_inv", "ku_one",
      "kd_0_0_dec_enc"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate deep)).isSome = true ∧
    (requirements.eliminate deep).kuFreeLabels = deep.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate deep) ∧
    (requirements.eliminate deep).getLast?.map (·.conclusion) = some {GFact.KD s} := by
  decide +kernel

end Deep

/-! ## Why the rules must not multiply -/

tamarin_theory DhProduct
builtins: diffie-hellman
rule Leak: [Fr(~a), Fr(~b), Fr(~h)] --[Secret(~a)]-> [Out(~a * ~b), Out(~b), Out(~h)]
end

namespace Product

open DhProduct

private abbrev S := protocolSig
private abbrev Term := S.GTerm

private def nf (t : Term) : Term := registry.theory.normTerm t
private def a : Term := .fresh 0
private def b : Term := .fresh 1
private def h : Term := .fresh 2
private def ab : Term := nf (.func .mult [a, b])
private def ib : Term := nf (.func .inv [b])
private def hab : Term := nf (.func .exp [h, ab])
private def ha : Term := nf (.func .exp [h, a])

/-- The rule publishes a product: the model fails the multiplication restriction, so it has no
`DeductionRequirements`. -/
example : unrestrictedRules theorySymbols registry = ["Leak"] := by decide +kernel

/-- The attacker receives `~a*~b`, `~b` and `~h`, and takes `d_exp_0(~h, ~a*~b)` and
`d_exp_0(~h^(~a*~b), inv(~b))`, which conclude `~h^~a`. -/
private def regress : GDetailedTrace S := registry.traceOf
  [(AttackerRules.fr S, vals [a]), (AttackerRules.fr S, vals [b]), (AttackerRules.fr S, vals [h]),
   (Leak, vals [a, b, h]),
   (AttackerRules.irecv S, vals [ab]), (AttackerRules.irecv S, vals [b]),
   (AttackerRules.irecv S, vals [h]),
   (AttackerRules.coerce S, vals [ab]), (AttackerRules.coerce S, vals [b]),
   (AttackerRules.kuApply S .inv (by decide), vals [b]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [h, ab]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [hab, ib]),
   (AttackerRules.coerce S, vals [ha])]

private theorem constructors : Constructors theorySymbols :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **The elimination's result is no trace here.**  The merged exponent is `~a`, an atom of the
received product: the attacker knows neither it nor its inverse, and its only derivation is a
deconstruction of the product (`d_mult_0`), which the criterion does not admit.  The last step,
`ku_exp(~h, ~a)`, has no `KU(~a)`. -/
example : (registry.replayFrom initialState regress).isSome = true ∧
    names (eliminateDH registry constructors registryNormalConstruction.inT regress) =
      ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "coerce", "ku_inv", "coerce", "coerce",
        "ku_exp", "ku_exp"] ∧
    (registry.replayFrom initialState
      (eliminateDH registry constructors registryNormalConstruction.inT regress)).isSome = false := by
  decide +kernel

end Product

tamarin_theory DhProductBase
builtins: diffie-hellman
rule Leak: [Fr(~a), Fr(~b), Fr(~h), Fr(~k), Fr(~l)] --[Secret(~a)]->
  [Out((~a * ~b)^(~k * ~l)), Out(~b), Out(~h), Out(~k), Out(~l)]
end

namespace ProductBase

open DhProductBase

private abbrev S := protocolSig
private abbrev Term := S.GTerm

private def nf (t : Term) : Term := registry.theory.normTerm t
private def a : Term := .fresh 0
private def b : Term := .fresh 1
private def h : Term := .fresh 2
private def k : Term := .fresh 3
private def l : Term := .fresh 4
private def ab : Term := nf (.func .mult [a, b])
private def kl : Term := nf (.func .mult [k, l])
private def B : Term := nf (.func .exp [ab, kl])
private def ik : Term := nf (.func .inv [k])
private def il : Term := nf (.func .inv [l])
private def ib : Term := nf (.func .inv [b])
private def Bl : Term := nf (.func .exp [B, ik])
private def hab : Term := nf (.func .exp [h, ab])
private def ha : Term := nf (.func .exp [h, a])

example : unrestrictedRules theorySymbols registry = ["Leak"] := by decide +kernel

/-- The attacker obtains the product `~a*~b` from the output `(~a*~b)^(~k*~l)` by two
constructions that cancel, and takes the two exponentiations of `Product.regress`. -/
private def regress : GDetailedTrace S := registry.traceOf
  [(AttackerRules.fr S, vals [a]), (AttackerRules.fr S, vals [b]), (AttackerRules.fr S, vals [h]),
   (AttackerRules.fr S, vals [k]), (AttackerRules.fr S, vals [l]),
   (Leak, vals [a, b, h, k, l]),
   (AttackerRules.irecv S, vals [B]), (AttackerRules.irecv S, vals [b]),
   (AttackerRules.irecv S, vals [h]), (AttackerRules.irecv S, vals [k]),
   (AttackerRules.irecv S, vals [l]),
   (AttackerRules.coerce S, vals [B]), (AttackerRules.coerce S, vals [b]),
   (AttackerRules.coerce S, vals [k]), (AttackerRules.coerce S, vals [l]),
   (AttackerRules.kuApply S .inv (by decide), vals [k]),
   (AttackerRules.kuApply S .inv (by decide), vals [l]),
   (AttackerRules.kuApply S .inv (by decide), vals [b]),
   (AttackerRules.kuApply S .exp (by decide), vals [B, ik]),
   (AttackerRules.kuApply S .exp (by decide), vals [Bl, il]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [h, ab]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [hab, ib]),
   (AttackerRules.coerce S, vals [ha])]

private theorem constructors : Constructors theorySymbols :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The product is obtained by normal steps (`d_exp_0` of the output with `inv(~k)`, then with
`inv(~k*~l)`), and exponentiated; the merged exponent `~a` has no derivation, as in `Product`. -/
example : (registry.replayFrom initialState regress).isSome = true ∧
    names (eliminateDH registry constructors registryNormalConstruction.inT regress) =
      ["fr", "fr", "fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "irecv", "coerce",
        "ku_inv", "coerce", "ku_inv", "coerce", "ku_inv", "d_exp_0", "ku_mult", "ku_inv",
        "d_exp_0", "coerce", "coerce", "ku_exp", "ku_exp"] ∧
    (registry.replayFrom initialState
      (eliminateDH registry constructors registryNormalConstruction.inT regress)).isSome = false := by
  decide +kernel

end ProductBase

/-! ## The repository's models -/

section Models

open Tamalean.Test.Spthy

/-- **The requirements of `dh_exponent.spthy`**, by the kernel… -/
def dhExponent_requirements :
    DeductionRequirements DHExponent.registry DHExponent.theorySymbols :=
  ⟨DHExponent.registryNormalConstruction,
    ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩, by decide +kernel,
    by decide +kernel⟩

open Tamalean.Examples.DH in
/-- …and of the signed Diffie–Hellman example, whose signature check is a ground equation: its
rule has no `KD` premise. -/
def dh_requirements : DeductionRequirements DH.registry DH.theorySymbols :=
  ⟨DH.registryNormalConstruction, ⟨FactorCarrier.withGround _ _ _ _ _ _ _, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

end Models

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Core.NormalDeduction.eliminate_simulates,
      ``Tamalean.Core.NormalDeduction.eliminate_valid,
      ``Tamalean.Core.NormalDeduction.eliminate_criterion,
      ``Tamalean.Core.NormalDeduction.kuFreeLabels_eliminate,
      ``Tamalean.Core.NormalDeduction.Requirements.normalConstruction_of_normalDeduction,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.closure,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.groupBlock_builds,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.expBlock_extends,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.requirements,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.eliminate_valid,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.eliminate_criterion,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.kuFreeLabels_eliminate,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.normalConstruction_of_normalDeduction,
      ``Tamalean.Core.NormalDeduction.rebaseOnto_spec,
      ``Names.requirements, ``Restricted.requirements, ``Deep.requirements,
      ``dhExponent_requirements,
      ``dh_requirements, ``Names.chain_valid] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Theories.DHGroup.DeductionRequirements.eliminate_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.DHGroup.DeductionRequirements.eliminate_valid

end Tamalean.Test.Redundancy.NormalDeduction
