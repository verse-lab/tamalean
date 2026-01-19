import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold

inductive Term
  | Const : Term
  | Var : String → Term
  -- | Tuple : Term → Term → Term
  -- | Enc : Term → Term → Term
  | Hash : Term → Term
  deriving DecidableEq

inductive IsGroundTerm : Term → Prop where
  | const : IsGroundTerm Term.Const
  -- | tuple {t1 t2} (h1 : IsGroundTerm t1) (h2 : IsGroundTerm t2) :
  --     IsGroundTerm (Term.Tuple t1 t2)
  -- | enc {t1 t2} (h1 : IsGroundTerm t1) (h2 : IsGroundTerm t2) :
  --     IsGroundTerm (Term.Enc t1 t2)
  | hash (t : Term) (h : IsGroundTerm t) : IsGroundTerm (Term.Hash t)

lemma var_is_not_ground (x : String) : ¬ IsGroundTerm (Term.Var x) :=
  by
    intro h
    cases h

abbrev InstFn := String → {t // IsGroundTerm t}

def instantiateTerm (t : Term) (σ : InstFn) : Term :=
  match t with
  | Term.Const => Term.Const
  | Term.Var x => σ x
  -- | Term.Tuple t1 t2 => Term.Tuple (instantiateTerm t1 σ) (instantiateTerm t2 σ)
  -- | Term.Enc t1 t2 => Term.Enc (instantiateTerm t1 σ) (instantiateTerm t2 σ)
  | Term.Hash t1 => Term.Hash (instantiateTerm t1 σ)

lemma instantiateTerm_ground (t : Term) (σ : InstFn) : IsGroundTerm (instantiateTerm t σ) :=
  by
    induction t with
    | Const => exact IsGroundTerm.const
    | Var x => exact (σ x).2
    | Hash t1 ih => exact IsGroundTerm.hash _ (ih)

/--
inductive TamarinFact
  | In : Term → TamarinFact
  | Out : Term → TamarinFact
  | Fr : Term → TamarinFact
  | UserFact : Term → TamarinFact
  deriving DecidableEq
--/
structure TamarinFact where
  name: String
  term: Term
deriving DecidableEq

/--
inductive IsGroundFact : TamarinFact → Prop where
  | inFact (t : Term) (h : IsGroundTerm t) : IsGroundFact (TamarinFact.In t)
  | outFact (t : Term) (h : IsGroundTerm t) : IsGroundFact (TamarinFact.Out t)
  | frFact (t : Term) (h : IsGroundTerm t) : IsGroundFact (TamarinFact.Fr t)
  | userFact (t : Term) (h : IsGroundTerm t) : IsGroundFact (TamarinFact.UserFact t)
--/
inductive IsGroundFact : TamarinFact → Prop where
  | tamarinFact {n} (t : Term) (h : IsGroundTerm t) : IsGroundFact (TamarinFact.mk n t)

/--
def instantiateFact (f : TamarinFact) (σ : InstFn) : TamarinFact :=
  match f with
  | TamarinFact.In t => TamarinFact.In (instantiateTerm t σ)
  | TamarinFact.Out t => TamarinFact.Out (instantiateTerm t σ)
  | TamarinFact.Fr t => TamarinFact.Fr (instantiateTerm t σ)
  | TamarinFact.UserFact t => TamarinFact.UserFact (instantiateTerm t σ)
--/
def instantiateFact (f : TamarinFact) (σ : InstFn) : TamarinFact :=
  TamarinFact.mk f.name (instantiateTerm f.term σ)

/--
lemma instantiateFact_ground (f : TamarinFact) (σ : InstFn) :
  IsGroundFact (instantiateFact f σ) :=
  by
    cases f with
    | In t => exact IsGroundFact.inFact _ (instantiateTerm_ground t σ)
    | Out t => exact IsGroundFact.outFact _ (instantiateTerm_ground t σ)
    | Fr t => exact IsGroundFact.frFact _ (instantiateTerm_ground t σ)
    | UserFact t => exact IsGroundFact.userFact _ (instantiateTerm_ground t σ)
--/
lemma instantiateFact_ground (f : TamarinFact) (σ : InstFn) :
  IsGroundFact (instantiateFact f σ) :=
  by
    cases f
    apply IsGroundFact.tamarinFact
    apply instantiateTerm_ground

def instantiateMultiFact (m : Multiset TamarinFact) (σ : InstFn) : Multiset TamarinFact :=
  m.map (fun f => instantiateFact f σ)

def IsGroundMultiFact (m : Multiset TamarinFact) : Prop :=
  ∀ f ∈ m, IsGroundFact f

lemma instantiateMultiFact_ground (m : Multiset TamarinFact) (σ : InstFn) :
  IsGroundMultiFact (instantiateMultiFact m σ) :=
  by
    intros f hf
    have h := Multiset.mem_map.1 hf
    apply Exists.elim h
    intro a ha
    rw [←ha.right]
    apply instantiateFact_ground a σ

abbrev Premise := Multiset TamarinFact
abbrev Conclusion := Multiset TamarinFact
abbrev ActionLabel := Multiset TamarinFact
abbrev TamarinState := Multiset TamarinFact
structure Rule where
  name : String
  premise : Premise
  label : ActionLabel
  conclusion : Conclusion

def initialState : TamarinState := ∅

inductive Step : Rule × TamarinState × InstFn → TamarinState → Prop where
  | mk (r : Rule) (σ : InstFn) (s : TamarinState)
      (hcond : (instantiateMultiFact r.premise σ) ⊆ s)
      (hs : IsGroundMultiFact s) :
    Step (r, s, σ) (s - (instantiateMultiFact r.premise σ) + (instantiateMultiFact r.conclusion σ))

lemma step_preserves_groundness (r : Rule) (s : TamarinState) (σ : InstFn) (s' : TamarinState)
  (hstep : Step (r, s, σ) s') :
  IsGroundMultiFact s' :=
  by
    cases hstep with
    | mk r σ s hcond hs =>
      have hq : IsGroundMultiFact (instantiateMultiFact r.conclusion σ) :=
        instantiateMultiFact_ground r.conclusion σ
      intro f hf
      have hf2 : f ∈ s - (instantiateMultiFact r.premise σ) ∨ f ∈ instantiateMultiFact r.conclusion σ :=
        Multiset.mem_add.1 hf
      have hps : s - (instantiateMultiFact r.premise σ) ⊆ s :=
        by
          apply Multiset.Le.subset
          apply Multiset.sub_le_self s (instantiateMultiFact r.premise σ)
      have hf3 : f ∈ s - (instantiateMultiFact r.premise σ) → f ∈ s :=
        by
          intro h
          apply Multiset.mem_of_subset
          exact hps
          exact h
      cases hf2 with
      | inl h_in =>
        unfold IsGroundMultiFact at hs
        apply hs
        apply hf3
        exact h_in
      | inr h_in =>
        unfold IsGroundMultiFact at hq
        apply hq
        exact h_in

inductive Steps : Set Rules × TamarinState → TamarinState → Prop where
  | base (s s' : TamarinState) : (∃ r σ, r ∈ R ∧ Step (r, s, σ) s') → Steps (R, s) s'
  | trans (s s' s'' : TamarinState) : (∃ r r' σ σ', r ∈ R ∧ r' ∈ R ∧ Step (r, s, σ) s' ∧ Step (r', s', σ') s'') → Steps (R, s) s''

notation "rule " n ":" p "`--`" l "`->`" q => Rule.mk (toString n) p l q
notation "rule " n ":" p "`-->`" q => Rule.mk (toString n) p ∅ q
notation n "(" t ")" => TamarinFact.mk (toString n) t

abbrev Fresh_Rule : Rule := rule "Fresh": ∅ `--` [ "FrAction"(Term.Var "f") ] `->` [ "Fr"(Term.Var "f") ]
-- rule Init_A: [ Fr(f) ] --> [ S1(hash(f)) ]
abbrev Init_A_Rule : Rule := rule "Init_A": [ "Fr"(Term.Var "f") ] `-->` [ "S1"(Term.Hash (Term.Var "f")) ]

lemma fresh_rule_example : ∃ σ s', Step (Fresh_Rule, initialState, σ) s' := by
  apply Exists.intro (fun _ => ⟨Term.Const, IsGroundTerm.const⟩)
  apply Exists.intro { "Fr"(Term.Const) }
  apply Step.mk
  {
    unfold instantiateMultiFact
    unfold Fresh_Rule
    simp
  }
  {
    unfold IsGroundMultiFact
    intro f hf
    apply Multiset.notMem_zero at hf
    contradiction
  }

lemma rule_example : ∃ σ s' σ' s'', Step (Fresh_Rule, initialState, σ) s' ∧ Step (Init_A_Rule, s', σ') s'' := by
  apply Exists.intro (fun x => ⟨Term.Const, IsGroundTerm.const⟩)
  apply Exists.intro { "Fr"(Term.Const) }
  apply Exists.intro (fun x => ⟨Term.Const, IsGroundTerm.const⟩)
  apply Exists.intro { "S1"(Term.Hash (Term.Const))}
  apply And.intro
  {
    apply Step.mk
    {
      unfold instantiateMultiFact
      unfold Fresh_Rule
      simp
    }
    {
      unfold IsGroundMultiFact
      intro f hf
      apply Multiset.notMem_zero at hf
      contradiction
    }
  }
  {
    apply Step.mk
    {
      unfold instantiateMultiFact
      unfold Init_A_Rule
      simp
      unfold instantiateFact
      simp
      unfold instantiateTerm
      simp
    }
    {
      unfold IsGroundMultiFact
      intro f hf
      apply Multiset.mem_singleton.1 at hf
      rw [hf]
      apply IsGroundFact.tamarinFact
      apply IsGroundTerm.const
    }
  }

lemma s1_unreachable_with_only_Init_A_Rule : "S1"(t) ∈ s' → ¬ Steps ({ Init_A_Rule }, initialState) s' :=
  by
    intro hs' h
    unfold initialState at h
    cases h with
    | base s s' hstep =>
      simp at hstep
      apply Exists.elim hstep
      intro σ hstep
      cases hstep with
      | mk r σ s hcond hs =>
        unfold instantiateMultiFact at hcond
        simp at hcond
    | trans s s' s'' hsteps =>
      simp at hsteps
      apply And.left at hsteps
      apply Exists.elim hsteps
      intro σ hstep
      cases hstep with
      | mk r σ s hcond hs =>
        unfold instantiateMultiFact at hcond
        simp at hcond
