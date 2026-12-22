import OMAReductions.R_oeis_a179113_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a179113_R1_H1_R1.H1 := by
  intro n hn
  refine ⟨7, 1, hn, by norm_num, by omega, ?_⟩
  have hB : (∑ i ∈ Finset.range 7, ((2 ^ 1 : ℕ) ^ i)) = 127 := by norm_num
  have hpB : Nat.Prime 127 := by norm_num
  dsimp only
  rw [hB, hpB.primeFactors, Finset.sum_singleton, hpB.factorization_self]
  have hmin : min 1 ((2 ^ (127 - 1) - 1 : ℕ).factorization 127) ≤ 1 := Nat.min_le_left _ _
  have hpow : 3 ^ min 1 ((2 ^ (127 - 1) - 1 : ℕ).factorization 127) ≤ 3 ^ 1 :=
    Nat.pow_le_pow_right (by norm_num) hmin
  exact lt_of_le_of_lt hpow (by norm_num)
