import OMAReductions.R_oeis_a049048_R1_H1_R1

-- Step oeis-a049048.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a049048.R1.H1.R1
-- Credit: @J3FaRR
-- H1 := ∀ p i j : ℕ, p ≤ 300 → p.Prime → 251 < p → 2 ≤ i → i + 3 ≤ j → j < p →     (j = i + 4 → p % 8 = 1 ∨ p % 8 = 7) →     p ^ 2 ∣ i.factorial - 1 → ¬ p ^ 2 ∣ (i + 1).ascFactorial (j - i) - 1

-- For the eight primes in (251, 300], no 2 ≤ i < p has p^2 ∣ i! - 1; checked by evaluation.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma a049048_chk : ∀ p : ℕ, p ∈ ([257, 263, 269, 271, 277, 281, 283, 293] : List ℕ) →
    ∀ i : ℕ, i < p → 2 ≤ i → ¬ p ^ 2 ∣ i.factorial - 1 := by
  decide

theorem OMA.solution : OMA.R_oeis_a049048_R1_H1_R1.H1 := by
  intro p i j hp hpr hp251 hi _ hjp _ hdiv
  exfalso
  interval_cases p <;>
    first
    | exact a049048_chk _ (by decide) i (by omega) (by omega) hdiv
    | norm_num at hpr
