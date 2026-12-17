module

public import Tamalean.Engine.Syntax.Pattern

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

The proofs about these definitions are in `ClashSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Engine
variable {TSig : GTermSignature}

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

-- Decidable, sound "these term patterns never evaluate equal".  Conservative on
-- `metaVar` (either side, → `false`); two distinct names, and a name facing a `func`, are
-- always distinct (→ `true`).
mutual
/-- Sound non-coincidence of term patterns (see module docstring). -/
def clash : GTermPattern TSig → GTermPattern TSig → Bool
  | .fresh n, .fresh m => decide (n ≠ m)
  | .const s, .const s' => decide (s ≠ s')
  | .fresh _, .const _ | .const _, .fresh _ => true
  | .func f xs, .func g ys =>
    decide (f ≠ g) || decide (xs.length ≠ ys.length) || clashList xs ys
  | .fresh _, .func _ _ | .func _ _, .fresh _ | .const _, .func _ _ | .func _ _, .const _ => true
  | _, _ => false

def clashList : List (GTermPattern TSig) → List (GTermPattern TSig) → Bool
  | x :: xs, y :: ys => clash x y || clashList xs ys
  | _, _ => false
end

-- Soundness is stated across *two* valuations: in a refutation the rule's
-- action is evaluated under the rule's valuation and the query under the query's
-- valuation.  `clash` only returns `true` on names and structural positions,
-- which are valuation-independent, so the two-valuation form holds.
mutual
theorem clash_sound : ∀ {p q : GTermPattern TSig}, clash p q = true →
    ∀ (tv tv' : TermValuation TSig), p.eval tv ≠ q.eval tv'
  | .fresh n, .fresh m, h, tv, tv' => by
    simp only [clash, decide_eq_true_eq] at h
    simpa using h
  | .const s, .const s', h, tv, tv' => by
    simp only [clash, decide_eq_true_eq] at h
    simpa using h
  | .fresh _, .const _, _, _, _ | .const _, .fresh _, _, _, _ => by simp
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
  | .fresh _, .metaVar _, h, _, _ | .const _, .metaVar _, h, _, _ => by simp [clash] at h
  | .func _ _, .metaVar _, h, _, _ => by simp [clash] at h
  | .fresh _, .func _ _, _, _, _ | .const _, .func _ _, _, _, _
  | .func _ _, .fresh _, _, _, _ | .func _ _, .const _, _, _, _ => by simp

theorem clashList_sound : ∀ {xs ys : List (GTermPattern TSig)}, clashList xs ys = true →
    ∀ (tv tv' : TermValuation TSig), xs.map (eval · tv) ≠ ys.map (eval · tv')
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

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (clash clashList)
end GTerm

-- ============================================================================
-- Action / fact pattern clash
-- ============================================================================

namespace GActionPattern

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

/-- Sound non-coincidence of action patterns: **different constructor**,
different protocol symbol, or a clashing argument.  Different constructors are
always distinct, hence `true`. -/
def clash : GActionPattern Sig → GActionPattern Sig → Bool
  | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => GTermPattern.clash a b
  | .ProtoAction s as, .ProtoAction s' bs =>
    decide (s ≠ s') || decide (as.length ≠ bs.length) || GTermPattern.clashList as bs
  | _, _ => true

end GActionPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GAction
export Tamalean.Spec.GActionPattern (clash)
end GAction

namespace GFactPattern

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

/-- Sound non-coincidence of fact patterns: different constructor, different
protocol symbol, or a clashing argument. -/
def clash : GFactPattern Sig → GFactPattern Sig → Bool
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b | .K a, .K b => GTermPattern.clash a b
  | .ProtoFact s as, .ProtoFact s' bs =>
    decide (s ≠ s') || decide (as.length ≠ bs.length) || GTermPattern.clashList as bs
  | _, _ => true

end GFactPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GFact
export Tamalean.Spec.GFactPattern (clash)
end GFact

end Tamalean.Spec
