import TamaleanCore.Registry
import TamaleanCore.Rewrite

/-!
# Default attacker rules

The signature-independent Dolev-Yao rules, provided once by the framework and
prepended by every protocol's registry:

* `fr` — freshness generation;
* `pub` — the attacker knows all public constants;
* `gen_fresh` — the attacker can generate its own fresh values;
* `irecv` / `isend` — the network is the attacker: sent messages enter the
  attacker's knowledge (`Out → KD`), and the attacker produces all received
  messages (`KU → In`, labelled `K`);
* `coerce` — deconstruction knowledge can be used for construction (`KD → KU`);
* `iequality` — the attacker can check equality between constructed and
  deconstructed knowledge.

The function-dependent capabilities are generic as well:

* **construction** (`kuApply`): the attacker can apply any declared
  *constructor* symbol to known values — instantiated over the signature's
  `funSymbols`, this replaces the classic `ku_pair`/`ku_senc`/`ku_hash` rules
  (destructor symbols are excluded: applying them would create stuck terms,
  see `TamaleanCore.Rewrite`);
* **destruction** (`kdApply`): derived from the protocol's declared
  subterm-convergent axioms — for `head(args) → rhs`, the argument
  containing `rhs` is deconstruction knowledge, the remaining arguments
  construction knowledge.  This replaces the classic
  `kd_fst`/`kd_snd`/`kd_sdec` rules; protocol authors state *axioms*, never
  intruder rules.
-/

namespace TamaleanCore

namespace AttackerRules

variable (Sig : GProtocolSignature)

/-- The single shared parameter `?0` of the one-variable attacker rules. -/
abbrev x_id : TermMetaId := ⟨0⟩
abbrev x {Sig : GProtocolSignature} : Sig.GTermPattern := .metaVar x_id

/-- `[] --[Fresh ~x]-> [Fr ~x]` — freshness generation.  Uniqueness of
generated names is enforced by trace validity, not by the rule itself. -/
def fr : GLawfulProtocolRule Sig where
  rule :=
    { name := "fr"
      params := [x_id]
      premises := []
      actions := [.Fresh x]
      conclusions := [.Fr x]
      sideConditions := [.isFresh x] }
  role := .attacker

/-- `[KD x] --[KU x]-> [KU x]` — deconstructed knowledge can be used upwards. -/
def coerce : GLawfulProtocolRule Sig where
  rule :=
    { name := "coerce"
      params := [x_id]
      premises := [.KD x]
      actions := [.KU x]
      conclusions := [.KU x] }
  role := .attacker

/-- `[] --[KU $x]-> [KU $x]` — the attacker knows all public constants. -/
def pub : GLawfulProtocolRule Sig where
  rule :=
    { name := "pub"
      params := [x_id]
      premises := []
      actions := [.KU x]
      conclusions := [.KU x]
      sideConditions := [.isConst x] }
  role := .attacker

/-- `[Fr x] --[KU x]-> [KU x]` — the attacker can generate fresh values. -/
def genFresh : GLawfulProtocolRule Sig where
  rule :=
    { name := "gen_fresh"
      params := [x_id]
      premises := [.Fr x]
      actions := [.KU x]
      conclusions := [.KU x] }
  role := .attacker

/-- `[KU x] --[K x]-> [In x]` — the attacker produces every received message. -/
def isend : GLawfulProtocolRule Sig where
  rule :=
    { name := "isend"
      params := [x_id]
      premises := [.KU x]
      actions := [.K x]
      conclusions := [.In x] }
  role := .attacker

/-- `[Out x] --> [KD x]` — every sent message enters attacker knowledge. -/
def irecv : GLawfulProtocolRule Sig where
  rule :=
    { name := "irecv"
      params := [x_id]
      premises := [.Out x]
      actions := []
      conclusions := [.KD x] }
  role := .attacker

/-- `[KU x, KD x] --> []` — equality check between construction and
deconstruction knowledge. -/
def iequality : GLawfulProtocolRule Sig where
  rule :=
    { name := "iequality"
      params := [x_id]
      premises := [.KU x, .KD x]
      actions := []
      conclusions := [] }
  role := .attacker

/-- Attacker construction for one constructor symbol:
`[KU x₁, …, KU xₙ] --[KU f(x₁,…,xₙ)]-> [KU f(x₁,…,xₙ)]` — the attacker can apply any
function to known values.

The step is labelled with the constructed term, exactly like Tamarin's construction rules
(`c_f`) and like this file's own `coerce`, `pub` and `gen_fresh`.  The label is what a
lemma's `KU(t) @ #j` atom reads.  Without it, `KU(t)` could never hold for a term the
attacker *built*, and a Tamarin `[sources]` lemma of the usual shape
`… ==> (Ex #j. KU(y) @ #j & #j < #i) | …` would be false here while true in Tamarin: an
attacker who constructs its own share `'g'^~a` would leave no `KU` action behind. -/
def kuApplyRule (f : Sig.FunSym) : GProtocolRule Sig :=
  let args : List Sig.GTermPattern :=
    (List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩
  { name := s!"ku_{Sig.funName f}"
    params := (List.range (Sig.funArity f)).map (⟨·⟩)
    premises := args.map .KU
    actions := [.KU (.func f args)]
    conclusions := [.KU (.func f args)]
    sideConditions := [] }

lemma kuApplyRule_valid (f : Sig.FunSym) (hf : Sig.isDestructor f = false) :
    (kuApplyRule Sig f).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- wellScoped: every meta ⟨i⟩ with i < arity f is a declared param
    apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [kuApplyRule, GProtocolRule.metas, GFactPattern.metas_KU,
      GActionPattern.metas_KU, GTermPattern.metas_metaVar, GTermPattern.metas_func, List.flatMap_nil,
      List.append_nil, List.flatMap_cons, List.flatMap_map,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hid ⊢
    grind
  · -- wellFormed: only metaVar args, and the conclusion respects the arity
    simp [kuApplyRule, GProtocolRule.wellFormed, GActionPattern.wellFormed,
      List.all_map, Function.comp_def]
  · -- constructorOnly: f is a constructor and all args are metas
    simp [kuApplyRule, GProtocolRule.constructorOnly, List.all_map,
      Function.comp_def, hf]

/-- The construction rules for every declared constructor symbol. -/
def kuApplyRules : List (GLawfulProtocolRule Sig) :=
  (Sig.funSymbols.filter (fun f => !Sig.isDestructor f)).attach.map fun ⟨f, hf⟩ =>
    { rule := kuApplyRule Sig f
      role := .attacker
      valid := kuApplyRule_valid Sig f (by simpa using (List.mem_filter.mp hf).2) }

/-- Attacker destruction for one rewrite rule `head(args) → rhs`: the
argument containing `rhs` is deconstruction knowledge, the remaining
arguments construction knowledge —
`[KD argᵢ, KU argⱼ (j ≠ i)] --> [KD rhs]`.
Derived from the declared axiom; generalizes `kd_fst`/`kd_snd`/`kd_sdec`.
Note the destructor symbol itself never occurs in the generated step. -/
def kdApplyRule (rule : GRewriteRule Sig.toGTermSignature) : GProtocolRule Sig :=
  { name := s!"kd_{Sig.funName rule.head}"
    params := rule.args.flatMap GTermPattern.metas ++ rule.rhs.metas
    premises := rule.args.map fun a => if rule.rhs.occursIn a then .KD a else .KU a
    actions := []
    conclusions := [.KD rule.rhs]
    sideConditions := [] }

lemma kdApplyRule_valid (rule : GRewriteRule Sig.toGTermSignature)
    (hv : rule.valid = true) :
    (kdApplyRule Sig rule).valid .attacker = true := by
  simp only [GRewriteRule.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨_hdest, _harity⟩, hcons⟩, hwf⟩, hrcons⟩, hrwf⟩, _hsub⟩ := hv
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- wellScoped: params is by construction the list of all used metas
    apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [kdApplyRule, GProtocolRule.metas, List.flatMap_nil, List.append_nil,
      List.flatMap_cons, List.flatMap_map,
      apply_ite GFactPattern.metas, GFactPattern.metas_KD, GFactPattern.metas_KU,
      ite_self, List.mem_append, List.mem_flatMap] at hid ⊢
    grind
  · -- wellFormed: from the rule's well-formedness
    simp [kdApplyRule, GProtocolRule.wellFormed, List.all_map, Function.comp_def,
      apply_ite GFactPattern.wellFormed, ite_self, hwf, hrwf]
  · -- constructorOnly: from the rule's constructor-only arguments and rhs
    simp [kdApplyRule, GProtocolRule.constructorOnly, List.all_map, Function.comp_def,
      apply_ite GFactPattern.constructorOnly, ite_self, hcons, hrcons]

/-- The lawful attacker-destruction step for one declared rewrite rule. -/
def kdApply (lawfulRule : GLawfulRewriteRule Sig.toGTermSignature) :
    GLawfulProtocolRule Sig where
  rule := kdApplyRule Sig lawfulRule.rule
  role := .attacker
  valid := kdApplyRule_valid Sig lawfulRule.rule lawfulRule.valid

/-- The destruction rules for all declared rewrite rules — the destruction
counterpart of `kuApplyRules`.  Note the iteration is over the *axioms*, not
over destructor symbols: a destructor's deduction behaviour is determined
entirely by its axioms (which argument carries the secret, what shape it must
have, what comes out), and one destructor may have several axioms. -/
def kdApplyRules (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  axioms.map (kdApply Sig)

end AttackerRules

/-- The default attacker: the signature-independent Dolev-Yao steps, the
construction rules for every declared constructor symbol, and the destruction
steps derived from the protocol's rewrite rules — every protocol registry
prepends these. -/
def defaultAttackerRules (Sig : GProtocolSignature)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  [AttackerRules.fr Sig, AttackerRules.coerce Sig, AttackerRules.pub Sig,
   AttackerRules.genFresh Sig, AttackerRules.isend Sig, AttackerRules.irecv Sig,
   AttackerRules.iequality Sig]
    ++ AttackerRules.kuApplyRules Sig
    ++ AttackerRules.kdApplyRules Sig axioms

end TamaleanCore
