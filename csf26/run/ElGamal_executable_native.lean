import Tamalean.Metatheory
import Tamalean.Metatheory.Theories
import Tamalean.Engine.Tactics.RefutationInteractive

set_option tamalean.timing "text"
set_option tamalean.timePhases true
set_option tamalean.timingFile "/Users/remote/NUS/.tamalean-tools/work/csf26/runs/ElGamal_executable_native.timing"
set_option tamalean.check "native"

tamarin_theory_file "../ElGamal.spthy"

theorem ElGamal_executable : ElGamal.Lemmas.executable := by
  certify 1000
