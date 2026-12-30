import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H1_R1

-- Step Erdos364.erdos_364.variants.strong.R1.H3.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos364.erdos_364.variants.strong.R1.H3.R1.H1.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ¬ ∃ x a b c u w : ℕ, x ≤ 10000 ∧ (1024 < x ∧ x%8 = 2 ∧ ¬ x.Powerful ∧     x-1 = a^2 ∧ x+1 = b^2*u^3 ∧ x^2+1 = c^2*w^3 ∧     1 < u ∧ Squarefree u ∧ u%8 = 3 ∧     1 < w ∧ Squarefree w ∧ w%8 = 5 ∧ u.Coprime w ∧     (∀ p : ℕ, p.Prime → p ∣ w → p%4 = 1))

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨x, a, b, _, u, _, hx, h, -, -, h1, h2, -, -, -, hu, -⟩
  have ht : u < 22 := by
    apply Nat.lt_of_not_ge
    intro e
    have hs := Nat.pow_le_pow_left e 3
    have : u^3 ≤ x+1 := Nat.le_of_dvd (by omega) (by rw [h2]; exact Nat.dvd_mul_left _ _)
    omega
  have hk : b < 20 := by
    apply Nat.lt_of_not_ge
    intro e
    have := Nat.mul_le_mul (Nat.pow_le_pow_left e 2) (Nat.pow_le_pow_left (show 3 ≤ u by omega) 3)
    omega
  have chk : ∀ u < 22, u%8 = 3 → ∀ b < 20, 1025 < b^2*u^3 →
      (Nat.sqrt (b^2*u^3 - 2))^2 ≠ b^2*u^3 - 2 := by decide +kernel
  have z := chk u ht hu b hk (by omega)
  rw [show b^2*u^3 - 2 = a^2 by omega, Nat.sqrt_eq'] at z
  exact z rfl
