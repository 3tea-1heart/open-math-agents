import OMAReductions.R_oeis_a386996_R1

private lemma p1_eq : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (3 : ℕ).Prime)

private lemma p2_eq : Nat.nth Nat.Prime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (5 : ℕ).Prime)

private lemma p3_eq : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (7 : ℕ).Prime)

private lemma p4_eq : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (11 : ℕ).Prime)

private lemma p15_eq : Nat.nth Nat.Prime 15 = 53 := by
  have hc : Nat.count Nat.Prime 53 = 15 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (53 : ℕ).Prime)

private lemma p16_eq : Nat.nth Nat.Prime 16 = 59 := by
  have hc : Nat.count Nat.Prime 59 = 16 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (59 : ℕ).Prime)

theorem OMA.solution : OMA.R_oeis_a386996_R1.H1 := by
  intro n hn1 hn3
  have hc : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · refine ⟨1, le_rfl, ?_⟩
    simp only [Nat.reducePow, Nat.reduceSub, p2_eq, p1_eq]
  · refine ⟨2, by omega, ?_⟩
    simp only [Nat.reducePow, Nat.reduceSub, p4_eq, p3_eq]
  · refine ⟨4, by omega, ?_⟩
    simp only [Nat.reducePow, Nat.reduceSub, p16_eq, p15_eq]
