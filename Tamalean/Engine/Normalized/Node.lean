module

public import Tamalean.Engine.Syntax.Rule

/-!
# Nodes: a step of a context as an instance of its rule

A *node* is a step of a refutation context: a rule of the registry, and a pattern for each of its
parameters, over the context's metavariables (`Node`).  The rule's own metavariables are its
parameters, so a node is a substitution of them (`Node.σ`), and what the step consumes, logs and
produces is read off the rule's lists through it: the premise at a position (`Node.premise?`),
the conclusion at a position (`Node.conclusion?`), the actions (`Node.actions`) and the side
conditions (`Node.sides`).  A rule instance in Tamarin's constraint systems is the same thing
(`RuleACInst`, the rule of a node of `sNodes`).

The constraint that the step at a slot is a node (`Constraint.node`, `ConstraintLanguage.lean`)
means that the step fires the node's rule with a valuation that agrees with the node's patterns
at every parameter, up to the registry's normalizer (`Constraint.holds`).  By one substitution
lemma, every premise, conclusion, action and side condition of the node is then the step's
(`node_fact`, in `NodeSound.lean`), and two nodes at one time point are one instance
(`node_unique`).

A node is the record of a witness step (`Witness.StepD`, a rule index and the values of its
parameters `⟨0⟩, ⟨1⟩, …`) over patterns instead of ground terms: `inst[k]` is the pattern of the
parameter `⟨k⟩`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- **A node**: an instance of a rule, as patterns over the context's metavariables.  `inst[k]`
is the pattern of the rule's parameter `⟨k⟩`; a parameter beyond the list stands for itself. -/
structure Node (Sig : GProtocolSignature) where
  rule : GLawfulProtocolRule Sig
  inst : List Sig.GTermPattern
  deriving DecidableEq

namespace Node

/-- The substitution a node's instance stands for: the parameter `⟨k⟩` is `inst[k]`. -/
def σ (n : Node Sig) : TermMetaId → Sig.GTermPattern :=
  fun m => n.inst.getD m.val (.metaVar m)

/-- One past the largest parameter of a rule: the length of the instance of a node of it. -/
def paramCeil (lr : GLawfulProtocolRule Sig) : Nat :=
  lr.rule.params.foldr (fun m k => max (m.val + 1) k) 0

/-- **The node of an instance of `lr`**, the instance the substitution `θ` gives: the pattern
`θ ⟨k⟩` of each parameter `⟨k⟩` of the rule.  What a reduction that adds a step records. -/
def ofSubst (lr : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern) : Node Sig :=
  ⟨lr, (List.range (paramCeil lr)).map fun k => θ ⟨k⟩⟩

/-- The premise of the node at position `l` of its rule's premises. -/
def premise? (n : Node Sig) (l : Nat) : Option (GFactPattern Sig) :=
  (n.rule.rule.premises[l]?).map (·.subst n.σ)

/-- The conclusion of the node at position `k` of its rule's conclusions. -/
def conclusion? (n : Node Sig) (k : Nat) : Option (GFactPattern Sig) :=
  (n.rule.rule.conclusions[k]?).map (·.subst n.σ)

/-- The premises of the node, in the rule's order. -/
def premises (n : Node Sig) : List (GFactPattern Sig) :=
  n.rule.rule.premises.map (·.subst n.σ)

/-- The conclusions of the node, in the rule's order. -/
def conclusions (n : Node Sig) : List (GFactPattern Sig) :=
  n.rule.rule.conclusions.map (·.subst n.σ)

/-- The actions the node logs. -/
def actions (n : Node Sig) : List (GActionPattern Sig) :=
  n.rule.rule.actions.map (·.subst n.σ)

/-- The node's side conditions. -/
def sides (n : Node Sig) : List (GTermCondition Sig.toGTermSignature) :=
  n.rule.rule.sideConditions.map (·.subst n.σ)

/-- The context's metavariables the node mentions: those of its parameters' patterns, which are
all its meaning reads. -/
def metas (n : Node Sig) : List TermMetaId :=
  n.rule.rule.params.flatMap fun x => (n.σ x).metas

/-- **The node with `θ` applied to its instance**: the pattern of each parameter, substituted.
The rule and the positions stay, so a premise or a conclusion of the node is the same position
of the same rule, under the substituted instance. -/
def subst (θ : TermMetaId → Sig.GTermPattern) (n : Node Sig) : Node Sig :=
  { n with inst := n.inst.map (·.subst θ) }

/-- The equations of two instances of one rule, parameter by parameter: for each parameter of
the first node's rule at which the two patterns differ, the pair of them. -/
def paramEquations (n₁ n₂ : Node Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  n₁.rule.rule.params.filterMap fun x =>
    if n₁.σ x = n₂.σ x then none else some (n₁.σ x, n₂.σ x)

end Node

/-- Two nodes compared, borrowing them. -/
def Node.beqB (a b : @& Node Sig) : Bool :=
  GLawfulProtocolRule.beqB a.rule b.rule && termsBeqB a.inst b.inst

theorem Node.beqB_iff (a b : Node Sig) : Node.beqB a b = true ↔ a = b := by
  cases a; cases b
  simp only [Node.beqB, Bool.and_eq_true, GLawfulProtocolRule.beqB_iff, termsBeqB_iff,
    Node.mk.injEq]

def Node.decEqB (a b : @& Node Sig) : Decidable (a = b) :=
  decidable_of_iff _ (Node.beqB_iff a b)

@[csimp] theorem instDecidableEqNode_eq_decEqB : @instDecidableEqNode = @Node.decEqB := by
  funext Sig a b; exact Subsingleton.elim _ _

end Tamalean.Engine.Refutation.Checker
