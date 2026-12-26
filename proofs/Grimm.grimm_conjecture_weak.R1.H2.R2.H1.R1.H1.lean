import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1

-- Step Grimm.grimm_conjecture_weak.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H2.R2.H1.R1
-- Credit: @Stewasev
-- H1 := ∀ p q : ℕ, p ≤ 300 → 4111 ≤ p → p.Prime → q.Prime → p < q →     (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →     500 ≤ q - p →     (Nat.log 2 (p + 1)) ^ 2 < q - p - 1 →     q - p ≤ 2 * p.sqrt →     (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1.H1 := by
  intro p q h1 h2
  omega
