import OMAReductions.R_mse_437110_R1

theorem OMA.solution : OMA.R_mse_437110_R1.H1 := by
  intro x hodd hdig
  have hx2_ne : x ^ 2 ≠ 0 := by
    rcases hodd with ⟨k, rfl⟩
    positivity
  have hmem : x ^ 2 % 10 ∈ Nat.digits 10 (x ^ 2) := by
    rw [Nat.digits_eq_cons_digits_div (by norm_num) hx2_ne]
    simp
  have h01 := hdig _ hmem
  have hmod2 : x ^ 2 % 2 = 1 := by
    rcases hodd with ⟨k, rfl⟩
    have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by ring
    omega
  omega
