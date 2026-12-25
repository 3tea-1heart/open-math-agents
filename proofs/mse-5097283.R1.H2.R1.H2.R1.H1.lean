import OMAReductions.R_mse_5097283_R1_H2_R1_H2_R1

-- Step mse-5097283.R1.H2.R1.H2.R1.H1: each n in [5001, 6001] is checked by kernel arithmetic
-- (Nat.pow and Nat.mod are evaluated by the kernel), in ten blocks of about 100 values.

private theorem block0 (n : ℕ) (h1 : 5001 ≤ n) (h2 : n ≤ 5100) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block1 (n : ℕ) (h1 : 5101 ≤ n) (h2 : n ≤ 5200) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block2 (n : ℕ) (h1 : 5201 ≤ n) (h2 : n ≤ 5300) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block3 (n : ℕ) (h1 : 5301 ≤ n) (h2 : n ≤ 5400) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block4 (n : ℕ) (h1 : 5401 ≤ n) (h2 : n ≤ 5500) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block5 (n : ℕ) (h1 : 5501 ≤ n) (h2 : n ≤ 5600) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block6 (n : ℕ) (h1 : 5601 ≤ n) (h2 : n ≤ 5700) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block7 (n : ℕ) (h1 : 5701 ≤ n) (h2 : n ≤ 5800) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block8 (n : ℕ) (h1 : 5801 ≤ n) (h2 : n ≤ 5900) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem block9 (n : ℕ) (h1 : 5901 ≤ n) (h2 : n ≤ 6001) :
    2 ^ (n + 1) ≤ 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) → 3 * (3 ^ (n + 1) % 2 ^ (n + 1)) < 2 * 2 ^ (n + 1) →
      3 ^ (n + 1) ≤ (2 * 2 ^ (n + 1) - 3 * (3 ^ (n + 1) % 2 ^ (n + 1))) * 2 ^ (n + 1) := by
  interval_cases n <;> decide +kernel

theorem OMA.solution : OMA.R_mse_5097283_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  dsimp only
  by_cases b0 : n ≤ 5100
  · exact block0 n (by omega) b0
  by_cases b1 : n ≤ 5200
  · exact block1 n (by omega) b1
  by_cases b2 : n ≤ 5300
  · exact block2 n (by omega) b2
  by_cases b3 : n ≤ 5400
  · exact block3 n (by omega) b3
  by_cases b4 : n ≤ 5500
  · exact block4 n (by omega) b4
  by_cases b5 : n ≤ 5600
  · exact block5 n (by omega) b5
  by_cases b6 : n ≤ 5700
  · exact block6 n (by omega) b6
  by_cases b7 : n ≤ 5800
  · exact block7 n (by omega) b7
  by_cases b8 : n ≤ 5900
  · exact block8 n (by omega) b8
  exact block9 n (by omega) h2
