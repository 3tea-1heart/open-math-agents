import OMAReductions.R_oeis_a077510_R2_H2_R1
import Mathlib

-- Credit: @Alex-Bouchet
-- Source: https://arxiv.org/abs/1002.0442 (P. Dusart, Proposition 6.8, for the bound)

/-!
A direct proof for the finite interval of integer arguments, including 396738.
Four primes cover the interval. The first jump has length 95, so the estimate
on the logarithm needs to be a little sharper than log k ≤ 13.
-/

set_option maxRecDepth 4096 in
private lemma cover (k : ℕ) (lo : 396738 ≤ k) (hi : k ≤ 397038) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + 95 := by
  by_cases a : k < 396833
  · exact ⟨396833, by norm_num, a, by omega⟩
  by_cases b : k < 396919
  · exact ⟨396919, by norm_num, b, by omega⟩
  by_cases c : k < 397013
  · exact ⟨397013, by norm_num, c, by omega⟩
  exact ⟨397099, by norm_num, by omega, by omega⟩

private lemma radius (x : ℝ) (lo : 396738 ≤ x) (hi : x ≤ 397038) :
    x + 95 ≤ x * (1 + 1 / (25 * Real.log x ^ 2)) := by
  have hx : 1 < x := by linarith
  have hp := Real.log_pos hx
  have powBound : x ^ 5 ≤ (2 : ℝ) ^ 93 :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ x) hi 5).trans (by norm_num)
  have hl := Real.log_le_log (by positivity) powBound
  rw [Real.log_pow, Real.log_pow] at hl
  have hu : Real.log x ≤ 1291 / 100 := by
    norm_num at hl
    linarith [Real.log_two_lt_d9]
  have hs := pow_le_pow_left₀ hp.le hu 2
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
  gcongr
  apply (le_div_iff₀ (by positivity)).2
  linarith

theorem OMA.solution : OMA.R_oeis_a077510_R2_H2_R1.H1 := by
  intro k lo hi
  obtain ⟨q, hq, hlt, hle⟩ := cover k lo hi
  refine ⟨q, hq, hlt, ?_⟩
  exact (show (q : ℝ) ≤ k + 95 by exact_mod_cast hle).trans
    (radius k (by exact_mod_cast lo) (by exact_mod_cast hi))
