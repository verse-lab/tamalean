import TamaleanCore.ValuationsBridge
import TamaleanCore.Clash
import TamaleanCore.Origination

/-!
# A decidable fuel-bounded backward-reachability checker (search specification)

A *structural* (kernel-reducible, hence `decide`-able) Boolean checker for the
property fragment

```
∀ vars #i, A(vars) @ i  ⟹  ∃ #j, C(vars) @ j
```

It walks the **whole registry** (not just matching rules): a rule is either
*refuted* — every relevant action/conclusion `clash`es the query — or a *source*
extended toward the consequent by **emitting** it or **chasing** a premise back
to its producers.  Recursion is structural on the `fuel`, so it `decide`s.

NOTE: this re-derives the search in the kernel at every level, so deciding it is
expensive (and can exhaust resources at depth).  The *production* path uses the
certificate checker `checkActionCert` (`CertCheck`/`CertCheckSound`), which only
re-checks a found certificate.  This file is kept as the decidable
**specification** of the search and to back the fuel-semantics demonstration in
`TamaleanMinimalLoopExample.Properties` (where `fuel = iteration count`).  Its
soundness is *not* proved here — that lives, once, on the certificate checker.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- The checker
-- ============================================================================

/-- One backward-reachability *level*, parameterised by the continuation
`chase` used to recurse into a premise's producers.  Every registry conclusion
either clashes the fact query `F`, or matches it (bindings `σ`) and closes: the
rule *emits* the consequent `C` directly (some action substitutes to `C`, its
metas covered by the matched conclusion), or *chases* a covered premise via
`chase`.  Non-recursive — the recursion lives in `checkFactQuery`, which keeps
this kernel-reducible (`decide`-able). -/
def checkLevel (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (chase : GFactPattern Sig → Bool) (F : GFactPattern Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      fp.clash F ||
      (match matchFactPat fp F [] with
       | none => false
       | some σ =>
         (lr.rule.actions.any fun ap =>
             ap.metas.all (· ∈ fp.metas) && decide (ap.subst σ.toSubst = C))
         || (lr.rule.premises.any fun fpp =>
              fpp.metas.all (· ∈ fp.metas) && chase (fpp.subst σ.toSubst)))

/-- Trace a fact query `F` to its producers, `fuel` levels deep.  **Structural**
recursion on `fuel` (so it kernel-reduces): at `0` the chase continuation is
`fun _ => false` (no further chasing), at `n+1` it is `checkFactQuery … n`. -/
def checkFactQuery (registry : GRuleRegistry Sig) (C : GActionPattern Sig) :
    Nat → GFactPattern Sig → Bool
  | 0, F => checkLevel registry C (fun _ => false) F
  | n + 1, F => checkLevel registry C (checkFactQuery registry C n) F

/-- Top-level checker for `A ⟹ ∃ C`: trace the antecedent action `Q` to its
emitters; every registry action either clashes `Q` or matches it and closes
(emit `C`, or chase a premise of the antecedent rule). -/
def checkActionQuery (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) (Q : GActionPattern Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.actions.all fun ap =>
      ap.clash Q ||
      (match matchActionPat ap Q [] with
       | none => false
       | some σ =>
         (lr.rule.actions.any fun a2 =>
             a2.metas.all (· ∈ ap.metas) && decide (a2.subst σ.toSubst = C))
         || (lr.rule.premises.any fun fpp =>
              fpp.metas.all (· ∈ ap.metas) &&
                checkFactQuery registry C fuel (fpp.subst σ.toSubst)))

end TamaleanCore
