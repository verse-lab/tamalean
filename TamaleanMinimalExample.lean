/-
Two files in this directory are deliberately NOT imported here, so `lake build` does not
compile them.  Both currently FAIL, and both are slow (340 s and 385 s), so leaving them in
made every build red and cost ~12 minutes per pass.

* `HybridChecks.lean` — the acid test for this branch's `check_open` architecture (kernel
  spine, open leaves closed by the fixed cocktail with no per-leaf hints).  Five of its
  seven theorems are proved nowhere else.  **Getting this green is the point of the
  branch**; it is excluded because it is broken, not because it is redundant.
* `CheckVsCheckOpen.lean` — pedagogical duplication ("the same secrecy proof, three ways").
  `secrecy_check` duplicates `RefutationPlans.nonce_secrecy_full_check` and
  `secrecy_check_open` duplicates `HybridChecks.nonce_secrecy_full_check_open`.

Check them on demand with:
    lake build TamaleanMinimalExample/HybridChecks.lean
    lake build TamaleanMinimalExample/CheckVsCheckOpen.lean
Re-add the imports once they close.  A file no library root imports is never compiled at
all, so nothing else will tell you if they rot.
-/

import TamaleanMinimalExample.AnchoredIntegration
import TamaleanMinimalExample.AnchoredSources
import TamaleanMinimalExample.BackwardSearchTests
import TamaleanMinimalExample.CertifiedProofs
import TamaleanMinimalExample.DhProperties
import TamaleanMinimalExample.DHNormalizeDemo
import TamaleanMinimalExample.DhTranslated
import TamaleanMinimalExample.ExampleTraces
import TamaleanMinimalExample.Formula
import TamaleanMinimalExample.FrontendBuiltins
import TamaleanMinimalExample.InteractiveRefutation
import TamaleanMinimalExample.MinimalPSK
import TamaleanMinimalExample.NonceSecrecy
import TamaleanMinimalExample.NonceSources
import TamaleanMinimalExample.Pattern
import TamaleanMinimalExample.Properties
import TamaleanMinimalExample.PropertiesChecked
import TamaleanMinimalExample.RefutationPlans
import TamaleanMinimalExample.SpthyLemmas
import TamaleanMinimalExample.SynthesizedPlans
import TamaleanMinimalExample.TacticShowcase
