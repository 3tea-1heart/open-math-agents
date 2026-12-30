import OMAReductions.R_oeis_a275455_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A nonvanishing recurrence denominator propagates the initial zero.
The resulting zero power series satisfies the degree-one equation X = 0. -/

theorem OMA.solution : OMA.R_oeis_a275455_R1_H1_R1.H1 := by
  intro c P Q hzero hQ hrec _ p hp _
  have vanish (n : ℕ) : c n = 0 := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      have h := hrec n
      rw [ih, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (hQ n)
  have series : (PowerSeries.mk fun n => (c n : ZMod p)) = 0 := by
    ext n
    simp [vanish]
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨1, ![0, 1], ⟨1, ?_⟩, ?_⟩
  · change (1 : Polynomial (ZMod p)) ≠ 0
    exact one_ne_zero
  · rw [series]
    simp [Fin.sum_univ_two]
