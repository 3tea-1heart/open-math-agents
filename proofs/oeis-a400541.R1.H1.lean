import OMAReductions.R_oeis_a400541_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a400541_R1.H1 := fun n h h1 => by
  obtain ⟨x, -, a, b, c, d⟩ := ((by decide +kernel : ∀ n ≤ 300, n < 2 ∨ ∃ x < 19, 0 < x ∧ x < 2 * n ∧
    Odd (ArithmeticFunction.cardFactors x) ∧
      Odd (ArithmeticFunction.cardFactors (2 * n - x))) n h).resolve_left (by omega)
  exact ⟨x, _, a, by omega, by omega, c, d⟩
