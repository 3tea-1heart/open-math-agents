import OMAReductions.R_oeis_a323417_R1

open OMA.S_oeis_a323417

private lemma p0_eq : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (2 : ℕ).Prime)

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

private lemma p5_eq : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num : (13 : ℕ).Prime)

theorem OMA.solution : OMA.R_oeis_a323417_R1.H1 := by
  intro n hn5
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨3, by omega, ?_⟩
    simp [traj, p0_eq, p1_eq, p2_eq]
  · refine ⟨2, by omega, ?_⟩
    simp [traj, p0_eq, p1_eq]
  · refine ⟨1, by omega, ?_⟩
    simp [traj, p0_eq]
  · refine ⟨6, by omega, ?_⟩
    simp [traj, p0_eq, p1_eq, p2_eq, p3_eq, p4_eq, p5_eq]
  · refine ⟨3, by omega, ?_⟩
    simp [traj, p0_eq, p1_eq, p2_eq]
  · refine ⟨2, by omega, ?_⟩
    simp [traj, p0_eq, p1_eq]
