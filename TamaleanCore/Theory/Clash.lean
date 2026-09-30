import TamaleanCore.Syntax.Pattern

/-!
# Sound refutation: when two patterns can never coincide

The refutation primitive of the proof checker.  `clash p q` decides, *soundly*,
that no valuation makes `p` and `q` evaluate to the same term/fact/action — so a
rule whose every emitted action `clash`es with the queried action provably
cannot be the one that emitted it.

Only **soundness** is required (`clash = true → always distinct`); `clash` may
return `false` whenever it cannot be sure (e.g. a meta variable, which could
evaluate to anything).  This one-directional obligation is the easy direction —
unlike matcher *completeness*, which proof-soundness deliberately avoids by
case-splitting over the whole registry.
-/

namespace TamaleanCore

variable {TSig : GTermSignature}

namespace GTermPattern

-- Decidable, sound "these term patterns never evaluate equal".  Conservative on
-- `metaVar` (either side, → `false`) and on a `concrete` *function application*
-- facing a `func` (→ `false`, they might coincide); but a `concrete` constant or
-- fresh name facing a `func` is always distinct (→ `true`).
mutual
/-- Sound non-coincidence of term patterns (see module docstring). -/
def clash : GTermPattern TSig → GTermPattern TSig → Bool
  | .concrete t, .concrete t' => decide (t ≠ t')
  | .func f xs, .func g ys =>
    decide (f ≠ g) || decide (xs.length ≠ ys.length) || clashList xs ys
  | .concrete t, .func _ _ | .func _ _, .concrete t =>
    match t with | .func _ _ => false | _ => true
  | _, _ => false

def clashList : List (GTermPattern TSig) → List (GTermPattern TSig) → Bool
  | x :: xs, y :: ys => clash x y || clashList xs ys
  | _, _ => false
end

-- Soundness is stated across *two* valuations: in a refutation the rule's
-- action is evaluated under the rule's valuation and the query under the query's
-- valuation.  `clash` only returns `true` on concrete/structural positions,
-- which are valuation-independent, so the two-valuation form holds.
mutual
theorem clash_sound : ∀ {p q : GTermPattern TSig}, clash p q = true →
    ∀ tv tv', p.eval tv ≠ q.eval tv'
  | .concrete t, .concrete t', h, tv, tv' => by
    simp only [clash, decide_eq_true_eq] at h
    simpa using h
  | .func f xs, .func g ys, h, tv, tv' => by
    simp only [clash, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [eval_func]
    rcases h with (hfg | hlen) | hargs
    · exact fun he => hfg (by injection he)
    · exact fun he => hlen (by injection he with _ he; simpa using congrArg List.length he)
    · intro he
      injection he with _ he
      exact clashList_sound hargs tv tv' he
  | .metaVar _, _, h, _, _ => by simp [clash] at h
  | .concrete _, .metaVar _, h, _, _ => by simp [clash] at h
  | .func _ _, .metaVar _, h, _, _ => by simp [clash] at h
  | .concrete t, .func g ys, h, tv, tv' => by
    intro he
    simp only [eval_concrete, eval_func] at he
    subst he
    simp [clash] at h
  | .func f xs, .concrete t, h, tv, tv' => by
    intro he
    simp only [eval_func, eval_concrete] at he
    subst he
    simp [clash] at h

theorem clashList_sound : ∀ {xs ys : List (GTermPattern TSig)}, clashList xs ys = true →
    ∀ tv tv', xs.map (eval · tv) ≠ ys.map (eval · tv')
  | x :: xs, y :: ys, h, tv, tv' => by
    simp only [clashList, Bool.or_eq_true] at h
    simp only [List.map_cons]
    rcases h with hxy | hxs
    · exact fun he => clash_sound hxy tv tv' (by injection he)
    · exact fun he => clashList_sound hxs tv tv' (by injection he)
  | [], _, h, _, _ => by simp [clashList] at h
  | _ :: _, [], h, _, _ => by simp [clashList] at h
end

end GTermPattern

-- ============================================================================
-- Action / fact pattern clash
-- ============================================================================

namespace GActionPattern

variable {Sig : GProtocolSignature}

/-- Sound non-coincidence of action patterns: **different constructor**,
different protocol symbol, or a clashing argument.  Different constructors are
always distinct, hence `true`. -/
def clash : GActionPattern Sig → GActionPattern Sig → Bool
  | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => a.clash b
  | .ProtoAction s as, .ProtoAction s' bs =>
    decide (s ≠ s') || decide (as.length ≠ bs.length) || GTermPattern.clashList as bs
  | _, _ => true

theorem clash_sound {a b : GActionPattern Sig} (h : a.clash b = true) :
    ∀ tv tv', a.eval tv ≠ b.eval tv' := by
  intro tv tv' he
  cases a <;> cases b <;> simp only [eval] at he <;>
    first
      -- different constructor: `he` is impossible
      | exact GAction.noConfusion rfl (heq_of_eq he)
      -- same single-argument constructor: the argument clashes
      | (injection he with he'
         exact GTermPattern.clash_sound (by simpa [clash] using h) tv tv' he')
      -- same protocol symbol: different symbol or a clashing argument
      | (simp only [clash, Bool.or_eq_true, decide_eq_true_eq] at h
         injection he with hsym hargs
         rcases h with (hs | hlen) | hcl
         · exact hs hsym
         · exact hlen (by simpa using congrArg List.length hargs)
         · exact GTermPattern.clashList_sound hcl tv tv' hargs)

end GActionPattern

namespace GFactPattern

variable {Sig : GProtocolSignature}

/-- Sound non-coincidence of fact patterns: different constructor, different
protocol symbol, or a clashing argument. -/
def clash : GFactPattern Sig → GFactPattern Sig → Bool
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b => a.clash b
  | .ProtoFact s as, .ProtoFact s' bs =>
    decide (s ≠ s') || decide (as.length ≠ bs.length) || GTermPattern.clashList as bs
  | _, _ => true

theorem clash_sound {a b : GFactPattern Sig} (h : a.clash b = true) :
    ∀ tv tv', a.eval tv ≠ b.eval tv' := by
  intro tv tv' he
  cases a <;> cases b <;> simp only [eval] at he <;>
    first
      | exact GFact.noConfusion rfl (heq_of_eq he)
      | (injection he with he'
         exact GTermPattern.clash_sound (by simpa [clash] using h) tv tv' he')
      | (simp only [clash, Bool.or_eq_true, decide_eq_true_eq] at h
         injection he with hsym hargs
         rcases h with (hs | hlen) | hcl
         · exact hs hsym
         · exact hlen (by simpa using congrArg List.length hargs)
         · exact GTermPattern.clashList_sound hcl tv tv' hargs)

end GFactPattern

end TamaleanCore
