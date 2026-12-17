module

public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Engine.Proof.Uniqueness.LinearCollision

/-!
# The lineage table: the chains of a consumed fact, computed once for each shape

The collisions through a lineage (`chainUniqueMoves`, `consumerCollideMoves`) ask, for a
consumed linear fact, its chains of linear facts down to a fresh name (`lineageChainsFrom`).
The answer depends on the fact's shape alone, not on the names of its metavariables: the fact
is read with its metavariables renamed `?0, ?1, …` in the order they first occur (`lineageKey`),
and the chains found for that key are renamed back (`lineageChains`).  The facts of a search
stay from one step to the next, so the search keeps the chains of each key it met in a table
(`LineageTable`), carried in its state: the keys of the model's rule premises from the start,
and the keys of the facts each case adds (`LineageTable.addCase`).  Each entry is computed the
first time it is read, and then shared by every leaf below.

The table is search data: the checker checks each chain a move proposes.  Every entry of the
table is the chains of its key (`LineageTable.Correct`), which the table starts with and keeps
(`lineageTable_correct`, `LineageTable.addCase_correct`), so a lookup answers what the
computation answers (`LineageTable.first_eq`).

**Which chain.**  For a fact at a supply `off`, the first chain in the order of the depth-first
search whose fresh name is below `off` (`selectChain`), as the chase before the table returned
it.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Rename every metavariable of `F` except `keep` to a fresh one at `off` and above: the
chain top that `consumerCollide` matches consumed facts against. -/
def generalizeExcept (keep : TermMetaId) (off : Nat) (F : GFactPattern Sig) : GFactPattern Sig :=
  let others := (F.metas.filter (· ≠ keep)).eraseDups
  F.subst fun m =>
    if m = keep then .metaVar m
    else match others.findIdx? (· == m) with
      | some i => .metaVar ⟨off + i⟩
      | none => .metaVar m

/-- `F` with every argument that is an application of a function symbol replaced by a new
metavariable, above `off` and above the names a chase gives a rule's unbound parameters
(`chaseLevelF`).  A lineage certificate reads a fact pattern below argument-wise symbols only
(`certFactGate`), and the collision of two consumers asks nothing of the other arguments. -/
def generalizeApplications (registry : GRuleRegistry Sig) [RegistryCarrier registry] (off : Nat) :
    GFactPattern Sig → GFactPattern Sig
  | .ProtoFact f as =>
      let base := off + registry.rules.foldl (fun k lr => max k (Node.paramCeil lr)) 0
      .ProtoFact f (as.zipIdx.map fun (a, i) => match a with
        | .func _ _ => .metaVar ⟨base + i⟩
        | a => a)
  | F => F

/-! ## The chains of a fact, up to the names of its metavariables -/

/-- `F` with each metavariable renamed to its place in `back`. -/
@[expose] def canonOf (F : GFactPattern Sig) (back : List TermMetaId) : GFactPattern Sig :=
  F.subst fun m => .metaVar ⟨(back.findIdx? (· == m)).getD m.val⟩

/-- **The key of a fact**: the fact with its metavariables renamed `?0, ?1, …` in the order they
first occur. -/
@[expose] def lineageKey (F : GFactPattern Sig) : GFactPattern Sig :=
  canonOf F F.metas.eraseDups

/-- The chains, without those after the first with the same fresh name: a choice of chain reads
only the name (`selectChain`). -/
@[expose] def firstPerNonce (cs : List LineageChain) : List LineageChain :=
  (cs.foldl (fun (acc : List Nat × List LineageChain) c =>
    if acc.1.contains c.1 then acc else (c.1 :: acc.1, c :: acc.2)) ([], [])).2.reverse

/-- **The chains of a key**: those of the depth-first search from it (`lineageChainsFrom`), with
the parameters a rule's match leaves unbound named above its metavariables. -/
@[expose] def lineageKeyChains (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (K : GFactPattern Sig) : List LineageChain :=
  firstPerNonce (lineageChainsFrom registry K.metas.eraseDups.length K)

/-- A chain of the key, its fresh name renamed back to the fact's metavariable. -/
@[expose] def LineageChain.renameBack (back : List TermMetaId) (c : LineageChain) :
    LineageChain :=
  ((back.getD c.1 ⟨c.1⟩).val, c.2)

/-- **The chains of a fact**: those of its key, renamed back. -/
@[expose] def lineageChains (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (F : GFactPattern Sig) : List LineageChain :=
  let back := F.metas.eraseDups
  (lineageKeyChains registry (canonOf F back)).map (LineageChain.renameBack back)

/-- **The chain a collision takes** among `chains`: the first whose fresh name is below the supply
`off`. -/
@[expose] def selectChain (chains : List LineageChain) (off : Nat) :
    Option (Nat × List (Nat × Nat)) :=
  chains.find? fun c => decide (c.1 < off)

/-- **What a collision through a lineage reads**: the chain of a fact a collision takes at a
supply, computed (`lineageFirst`) or read off a table (`LineageTable.first`). -/
abbrev LineageFirst (Sig : GProtocolSignature) : Type :=
  GFactPattern Sig → Nat → Option (Nat × List (Nat × Nat))

/-- **The chain of `F` a collision takes** at the supply `off`, computed. -/
@[expose] def lineageFirst (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (F : GFactPattern Sig) (off : Nat) : Option (Nat × List (Nat × Nat)) :=
  selectChain (lineageChains registry F) off

/-! ## The table -/

/-- The name a key is filed under: its symbol, for a protocol fact. -/
@[expose] def _root_.Tamalean.Spec.GFactPattern.protoSym? (F : GFactPattern Sig) : Option Sig.FactSym :=
  match F with
  | .ProtoFact f _ => some f
  | _ => none

/-- **The lineage table**: for each key met, its chains, computed where first read, filed by the
key's name. -/
structure LineageTable (Sig : GProtocolSignature) where
  buckets : List (Option Sig.FactSym × List (GFactPattern Sig × Thunk (List LineageChain)))

namespace LineageTable

/-- The table with no key. -/
@[expose] def empty : LineageTable Sig := { buckets := [] }

/-- **Every entry is the chains of its key.** -/
def Correct (tbl : LineageTable Sig) (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    Prop :=
  ∀ b ∈ tbl.buckets, ∀ e ∈ b.2, e.2.get = lineageKeyChains registry e.1

/-- The entry of the key `K`, if the table has one. -/
@[expose] def lookup (tbl : LineageTable Sig) (K : GFactPattern Sig) :
    Option (Thunk (List LineageChain)) :=
  (tbl.buckets.find? fun b => decide (b.1 = K.protoSym?)).bind fun b =>
    (b.2.find? fun e => decide (e.1 = K)).map (·.2)

theorem lookup_get {tbl : LineageTable Sig} {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] (h : tbl.Correct registry) {K : GFactPattern Sig}
    {t : Thunk (List LineageChain)} (hl : tbl.lookup K = some t) :
    t.get = lineageKeyChains registry K := by
  unfold lookup at hl
  obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨e, he', rfl⟩ := Option.map_eq_some_iff.mp he
  have hk : e.1 = K := by simpa using List.find?_some he'
  rw [← hk]
  exact h b (List.mem_of_find?_eq_some hb) e (List.mem_of_find?_eq_some he')

/-- **The chains of `F`**, its key's entry renamed back, or computed where the table has none. -/
@[expose] def chains (tbl : LineageTable Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (F : GFactPattern Sig) : List LineageChain :=
  let back := F.metas.eraseDups
  let K := canonOf F back
  let cs := match tbl.lookup K with
    | some t => t.get
    | none => lineageKeyChains registry K
  cs.map (LineageChain.renameBack back)

/-- **The chain of `F` a collision takes** at the supply `off`, read off the table. -/
@[expose] def first (tbl : LineageTable Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (F : GFactPattern Sig) (off : Nat) :
    Option (Nat × List (Nat × Nat)) :=
  selectChain (tbl.chains registry F) off

/-- **A correct table answers what the computation answers.** -/
theorem first_eq {tbl : LineageTable Sig} {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] (h : tbl.Correct registry) :
    tbl.first registry = lineageFirst registry := by
  funext F off
  have hc : tbl.chains registry F = lineageChains registry F := by
    unfold chains lineageChains
    dsimp only
    split
    · next t hl => rw [lookup_get h hl]
    · rfl
  unfold first lineageFirst
  rw [hc]

/-- The table with the entry `t` for the key `K` added in front of its name's entries. -/
@[expose] def insert (tbl : LineageTable Sig) (K : GFactPattern Sig)
    (t : Thunk (List LineageChain)) : LineageTable Sig :=
  let s := K.protoSym?
  if tbl.buckets.any fun b => decide (b.1 = s) then
    { tbl with buckets := tbl.buckets.map fun b => if b.1 = s then (b.1, (K, t) :: b.2) else b }
  else
    { tbl with buckets := (s, [(K, t)]) :: tbl.buckets }

/-- **The table with the key `K`**: its chains, computed where first read, where it has none. -/
@[expose] def add (tbl : LineageTable Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (K : GFactPattern Sig) : LineageTable Sig :=
  match tbl.lookup K with
  | some _ => tbl
  | none => tbl.insert K (Thunk.mk fun _ => lineageKeyChains registry K)

theorem add_correct {tbl : LineageTable Sig} {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] (h : tbl.Correct registry) (K : GFactPattern Sig) :
    (tbl.add registry K).Correct registry := by
  unfold add
  split
  · exact h
  · unfold insert
    dsimp only
    split
    · intro b hb e he
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      split at he
      · rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact h b₀ hb₀ e he
      · exact h b₀ hb₀ e he
    · intro b hb e he
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [List.mem_singleton.mp he]
        rfl
      · exact h b hb e he

/-- The table with each of the keys `Ks`. -/
@[expose] def addKeys (tbl : LineageTable Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (Ks : List (GFactPattern Sig)) : LineageTable Sig :=
  Ks.foldl (fun t K => t.add registry K) tbl

theorem addKeys_correct {tbl : LineageTable Sig} {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] (h : tbl.Correct registry) (Ks : List (GFactPattern Sig)) :
    (tbl.addKeys registry Ks).Correct registry := by
  induction Ks generalizing tbl with
  | nil => exact h
  | cons K Ks ih => exact ih (add_correct h K)

theorem empty_correct (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (empty : LineageTable Sig).Correct registry :=
  fun _ hb => nomatch hb

end LineageTable

/-- The fact a collision reads the lineage of, for a consumed linear fact `F` at the supply
`off`: `F`, or with its applications as metavariables in a context with its definitions
substituted (`generalizeApplications`). -/
@[expose] def lineageFact (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (substituted : Bool) (off : Nat) (F : GFactPattern Sig) : GFactPattern Sig :=
  if substituted then generalizeApplications registry off F else F

/-- **The keys of the consumed linear facts of the nodes among `cs`**, at the supply `off`. -/
@[expose] def lineageKeysOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (substituted : Bool) (off : Nat) (cs : Ctx Sig) : List (GFactPattern Sig) :=
  cs.flatMap fun c => match c with
    | .node _ n => n.consumed.filterMap fun F =>
        if F.isLinear then some (lineageKey (lineageFact registry substituted off F)) else none
    | _ => []

/-- **The keys of the model's consumed rule premises**: each linear premise but `Fr`, the facts a
new node consumes up to the names of its metavariables. -/
@[expose] def lineageRuleKeys (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (substituted : Bool) : List (GFactPattern Sig) :=
  registry.rules.flatMap fun lr => lr.rule.premises.filterMap fun P =>
    match P with
    | .Fr _ => none
    | P => if P.isLinear then
        some (lineageKey (lineageFact registry substituted (metaCeil P.metas) P))
      else none

/-- **The lineage table at the root of a search** from `ctx`, whose supply is `next`: the keys of
the model's rule premises and of the context's consumed facts. -/
@[expose] def lineageTable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (substituted : Bool) (next : Supply) (ctx : Ctx Sig) : LineageTable Sig :=
  LineageTable.empty.addKeys registry
    (lineageRuleKeys registry substituted ++ lineageKeysOf registry substituted next.term ctx)

theorem lineageTable_correct (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (substituted : Bool) (next : Supply) (ctx : Ctx Sig) :
    (lineageTable registry substituted next ctx).Correct registry :=
  LineageTable.addKeys_correct (LineageTable.empty_correct registry) _

/-- **The table at the case `c` of the move `r` taken at `old`**: with the keys of the facts the
case adds, the constraints in front of the move's context, or every node of a case that
rewrites it (a substitution). -/
@[expose] def LineageTable.addCase (tbl : LineageTable Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (substituted : Bool) (old : Ctx Sig) (r : Reduction Sig)
    (c : Supply × Ctx Sig) : LineageTable Sig :=
  let new := match r with
    | .substitute .. => c.2
    | _ => c.2.take (c.2.length - old.length)
  tbl.addKeys registry (lineageKeysOf registry substituted c.1.term new)

theorem LineageTable.addCase_correct {tbl : LineageTable Sig} {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] (h : tbl.Correct registry) (substituted : Bool) (old : Ctx Sig)
    (r : Reduction Sig) (c : Supply × Ctx Sig) :
    (tbl.addCase registry substituted old r c).Correct registry :=
  addKeys_correct h _

end Tamalean.Engine.Refutation.Search
