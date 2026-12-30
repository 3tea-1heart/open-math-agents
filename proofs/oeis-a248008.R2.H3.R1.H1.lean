import OMAReductions.R_oeis_a248008_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a248008_R2_H3_R1.H1 := by
  intro n _ _
  obtain ⟨m, -, h⟩ : ∃ m ∈ Finset.range 19, 0 < m ∧ m + n ∣ ∑ d ∈ (m * n).divisors, d := by
    interval_cases n <;> decide +kernel
  exact ⟨m, h.1, by rw [ArithmeticFunction.sigma_one_apply]; exact h.2⟩
