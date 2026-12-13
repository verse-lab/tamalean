module

public import Tamalean.Spec.Syntax.Term

/-!
# Terms over a function signature: the decision of their equality

The decision of the equality of terms (`GTerm`, `Tamalean/Spec/Syntax/Term.lean`), ground terms
and patterns alike.  Any two decisions of a proposition agree, so a reader of the specification
need not read this file.
-/

@[expose] public section

namespace Tamalean.Core

namespace GTerm

variable {TSig : GTermSignature} {V : Type} [DecidableEq V]

-- `deriving DecidableEq` does not support nested inductives; write it manually
-- as mutual recursion with list equality (kernel-reduces, so `decide` works).
mutual

def decEq : (a b : GTerm TSig V) → Decidable (a = b)
  | .metaVar i, .metaVar j =>
    if h : i = j then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .fresh n, .fresh m =>
    if h : n = m then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .const s, .const s' =>
    if h : s = s' then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .func f args, .func g bs =>
    if hf : f = g then
      match decEqList args bs with
      | isTrue hl => isTrue (by rw [hf, hl])
      | isFalse hl => isFalse (fun heq => by injection heq; contradiction)
    else isFalse (fun heq => by injection heq; contradiction)
  | .metaVar _, .fresh _ => isFalse (fun h => nomatch h)
  | .metaVar _, .const _ => isFalse (fun h => nomatch h)
  | .metaVar _, .func _ _ => isFalse (fun h => nomatch h)
  | .fresh _, .metaVar _ => isFalse (fun h => nomatch h)
  | .fresh _, .const _ => isFalse (fun h => nomatch h)
  | .fresh _, .func _ _ => isFalse (fun h => nomatch h)
  | .const _, .metaVar _ => isFalse (fun h => nomatch h)
  | .const _, .fresh _ => isFalse (fun h => nomatch h)
  | .const _, .func _ _ => isFalse (fun h => nomatch h)
  | .func _ _, .metaVar _ => isFalse (fun h => nomatch h)
  | .func _ _, .fresh _ => isFalse (fun h => nomatch h)
  | .func _ _, .const _ => isFalse (fun h => nomatch h)

def decEqList : (as bs : List (GTerm TSig V)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match decEq a b, decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (fun heq => by injection heq; contradiction)
    | _, isFalse h2 => isFalse (fun heq => by injection heq; contradiction)
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)

end

instance : DecidableEq (GTerm TSig V) := decEq

end GTerm

end Tamalean.Core
