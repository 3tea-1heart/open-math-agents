import OMAReductions.R_oeis_a079629_R2_H1_R1

-- Step oeis-a079629.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a079629.R2.H1.R1
-- Credit: @SultanovIlnur
-- Finite check over 1023 < p <= 2023: for each twin pair (p, p + 2) with p % 4 = 1 the smallest twin
-- prime r > p^2 (found by a computer search) satisfies r + 2 < (p + 2)^2; other p contradict a hypothesis.

private theorem block0 (p : ℕ) (h1 : 1023 < p) (h2 : p ≤ 1123) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · exact ⟨1100441, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · exact ⟨1125911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega

private theorem block1 (p : ℕ) (h1 : 1123 < p) (h2 : p ≤ 1223) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega

private theorem block2 (p : ℕ) (h1 : 1223 < p) (h2 : p ≤ 1323) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · exact ⟨1510679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · exact ⟨1630841, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · exact ⟨1661831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · exact ⟨1692827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega

private theorem block3 (p : ℕ) (h1 : 1323 < p) (h2 : p ≤ 1423) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega

private theorem block4 (p : ℕ) (h1 : 1423 < p) (h2 : p ≤ 1523) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · exact ⟨2193419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega

private theorem block5 (p : ℕ) (h1 : 1523 < p) (h2 : p ≤ 1623) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega

private theorem block6 (p : ℕ) (h1 : 1623 < p) (h2 : p ≤ 1723) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · exact ⟨2879909, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · exact ⟨2961899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega

private theorem block7 (p : ℕ) (h1 : 1723 < p) (h2 : p ≤ 1823) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega

private theorem block8 (p : ℕ) (h1 : 1823 < p) (h2 : p ≤ 1923) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · exact ⟨3523307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega

private theorem block9 (p : ℕ) (h1 : 1923 < p) (h2 : p ≤ 2023) (h3 : p.Prime)
    (h4 : (p + 2).Prime) (h5 : p % 4 = 1) : ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2 := by
  interval_cases p
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · exact ⟨3798629, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · exact ⟨3988247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega
  · omega
  · norm_num at h4
  · omega
  · omega
  · omega
  · norm_num at h3
  · omega
  · omega

theorem OMA.solution : OMA.R_oeis_a079629_R2_H1_R1.H1 := by
  intro p h1 h2 h3 h4 h5
  by_cases b0 : p ≤ 1123
  · exact block0 p (by omega) b0 h3 h4 h5
  by_cases b1 : p ≤ 1223
  · exact block1 p (by omega) b1 h3 h4 h5
  by_cases b2 : p ≤ 1323
  · exact block2 p (by omega) b2 h3 h4 h5
  by_cases b3 : p ≤ 1423
  · exact block3 p (by omega) b3 h3 h4 h5
  by_cases b4 : p ≤ 1523
  · exact block4 p (by omega) b4 h3 h4 h5
  by_cases b5 : p ≤ 1623
  · exact block5 p (by omega) b5 h3 h4 h5
  by_cases b6 : p ≤ 1723
  · exact block6 p (by omega) b6 h3 h4 h5
  by_cases b7 : p ≤ 1823
  · exact block7 p (by omega) b7 h3 h4 h5
  by_cases b8 : p ≤ 1923
  · exact block8 p (by omega) b8 h3 h4 h5
  exact block9 p (by omega) h2 h3 h4 h5
