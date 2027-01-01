import Tamalean.Metatheory
import Tamalean.Metatheory.Theories
import Tamalean.Engine.Tactics.RefutationInteractive

set_option tamalean.timing "text"
set_option tamalean.timePhases true
set_option tamalean.timingFile "/Users/remote/NUS/.tamalean-tools/work/csf26/runs/SignedDH_PFS_Perfect_Forward_Secrecy_native.timing"
set_option tamalean.check "native"

tamarin_theory_file "../SignedDH_PFS.spthy"

theorem SignedDH_PFS_Perfect_Forward_Secrecy : SignedDH_PFS.Lemmas.Perfect_Forward_Secrecy := by
  certify 1000
