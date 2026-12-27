import OMAStatements.S_oeis_a291499
import Mathlib

open PowerSeries OMA.S_oeis_a291499

theorem Q (h d : ℕ) (hh : 0 < h := by omega) (hd : h ≤ d := by omega) : ⌈(h : ℚ) / d⌉ = 1 :=
  Int.ceil_eq_iff.2 ⟨by simp [div_pos_iff]; omega, div_le_one_of_le₀ (by norm_cast) (by positivity)⟩

theorem L (n d : ℕ) (hd : 5 < d) : val n 1 5 d = -3 * d := by
  rw [val, Q 1 d, Q 5 d]
  simp [delta]
  omega

theorem A (n : ℕ) : a n = if n = 0 then 0 else min (-19) (-3 * (n : ℤ)) := by
  by_cases h : n < 7
  · interval_cases n <;> decide +kernel
  rw [if_neg (by omega)]
  unfold a uhat
  refine le_antisymm ((Finset.fold_min_le _).2 (.inr ⟨n, by simp; omega, by rw [L n n (by omega)]; omega⟩)) ((Finset.le_fold_min _).2 ⟨by omega, fun d hd => ?_⟩)
  have := Nat.divisor_le hd
  have := Nat.pos_of_mem_divisors hd
  by_cases h : 5 < d
  · rw [L n d h]; omega
  · interval_cases d <;> norm_num [val, delta]

theorem OMA.solution : type_of% @OMA.S_oeis_a291499.main := by
  refine ⟨fun n hn => by simp [A]; split_ifs <;> omega, ?_⟩
  ring_nf
  ext (_ | n) <;> simp [← map_ofNat (C : ℤ →+* _), -eq_intCast, coeff_mul_X_pow', coeff_X]
  simp [A, min_def]
  split_ifs <;> omega
