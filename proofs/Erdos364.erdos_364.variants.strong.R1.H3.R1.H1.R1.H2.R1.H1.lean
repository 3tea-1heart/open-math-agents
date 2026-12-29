import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H2_R1

-- Step Erdos364.erdos_364.variants.strong.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos364.erdos_364.variants.strong.R1.H3.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ¬ ∃ x a b c u w : ℕ, x ≤ 10000 ∧ (1024 < x ∧ x%8 = 0 ∧ ¬ x.Powerful ∧     x-1 = a^2*u^3 ∧ x+1 = b^2 ∧ x^2+1 = c^2*w^3 ∧     1 < u ∧ Squarefree u ∧ u%8 = 7 ∧     1 < w ∧ Squarefree w ∧ w%8 = 1 ∧ u.Coprime w ∧     (∀ p : ℕ, p.Prime → p ∣ w → p%4 = 1))

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨x, a, b, _, u, _, hx, h, -, -, h1, h2, -, -, -, hu, -⟩
  have ht : u < 22 := by
    apply Nat.lt_of_not_ge
    intro e
    have hs := Nat.pow_le_pow_left e 3
    have : u^3 ≤ x-1 := Nat.le_of_dvd (by omega) (by rw [h1]; exact Nat.dvd_mul_left _ _)
    omega
  have hk : a < 6 := by
    apply Nat.lt_of_not_ge
    intro e
    have := Nat.mul_le_mul (Nat.pow_le_pow_left e 2) (Nat.pow_le_pow_left (show 7 ≤ u by omega) 3)
    omega
  have chk : ∀ u < 22, u%8 = 7 → ∀ a < 6,
      (Nat.sqrt (a^2*u^3 + 2))^2 ≠ a^2*u^3 + 2 := by decide +kernel
  have z := chk u ht hu a hk
  rw [show a^2*u^3 + 2 = b^2 by omega, Nat.sqrt_eq'] at z
  exact z rfl
