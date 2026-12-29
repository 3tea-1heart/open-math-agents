import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R3
import Mathlib

-- Credit: @jmillertasirio
/-! The lower endpoint of the interval is strictly positive. -/

theorem OMA.solution : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R3.H1 := by
  intro _ α β pos _ neg
  exact (lt_asymm pos neg).elim
