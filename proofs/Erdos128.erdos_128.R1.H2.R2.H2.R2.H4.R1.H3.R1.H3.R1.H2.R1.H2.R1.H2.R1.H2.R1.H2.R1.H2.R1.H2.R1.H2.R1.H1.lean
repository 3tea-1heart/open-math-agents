import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Apply Cauchy–Schwarz and the integer tangent bound for squares. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro X P F J bound
  constructor
  · have square : (∑ p ∈ P, F p)^2 ≤ P.card*(∑ p ∈ P, F p^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℕ)) F
    have twice := Nat.mul_le_mul_left 2 square
    have scaled := Nat.mul_le_mul_left P.card bound
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at scaled
    calc
      _ ≤ 2*(P.card*(∑ p ∈ P, F p^2))+P.card^2 := Nat.add_le_add_right twice _
      _ = P.card*(2*(∑ p ∈ P, F p^2)+P.card) := by ring
      _ ≤ _ := scaled
  · intro t
    have point (p : X) :
        2 * (2 * t + 1) * F p + 1 ≤ (2 * F p ^ 2 + 1) + 2 * t * (t + 1) := by
      have intBound :
          2 * (2 * (t : ℤ) + 1) * (F p : ℤ) + 1 ≤
            (2 * (F p : ℤ) ^ 2 + 1) + 2 * t * ((t : ℤ) + 1) := by
        rcases le_or_gt (F p : ℤ) (t : ℤ) with h | h
        · have hh : (F p : ℤ) ≤ (t : ℤ) + 1 := by omega
          nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]
        · have hh : (t : ℤ) + 1 ≤ (F p : ℤ) := by omega
          nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hh)]
      exact_mod_cast intBound
    have summed := sum_le_sum (s := P) (fun p _ => point p)
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at summed
    calc
      _ ≤ 2 * (∑ p ∈ P, F p ^ 2) + P.card + 2 * t * (P.card * t + P.card) := summed
      _ = (∑ p ∈ P, (2 * F p ^ 2 + 1)) + 2 * t * (t + 1) * P.card := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one]
        ring
      _ ≤ _ := Nat.add_le_add_right bound _
