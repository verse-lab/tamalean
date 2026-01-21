import Tamalean.Term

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

notation n "(" t ")" => TamarinFact.mk n t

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
@[simp] def instantiateFact (f : TamarinFact) (σ : InstFn) : TamarinFact :=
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

@[simp] def instantiateMultiFact (m : Multiset TamarinFact) (σ : InstFn) : Multiset TamarinFact :=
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
