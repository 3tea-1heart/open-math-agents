import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), 0 < E.Δ → 0 < c → a < c → Nat.Coprime a c →
    ∃ (β : ℝ) (b : ℕ → ℂ), 0 < β ∧ b 0 = 0 ∧
      Summable (fun n : ℕ => ‖b n‖ * Real.exp (-(β * (n : ℝ)))) ∧
      ∀ y : ℝ, 0 < y → y < 1 →
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
            (Real.exp (-(2 * Real.pi * n * y)) : ℂ))) =
          (∑' n : ℕ, b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)) / (y : ℂ) ^ 2

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ), E.Δ ≤ 0 → 0 < c → a < c → Nat.Coprime a c →
    ∃ (β : ℝ) (b : ℕ → ℂ), 0 < β ∧ b 0 = 0 ∧
      Summable (fun n : ℕ => ‖b n‖ * Real.exp (-(β * (n : ℝ)))) ∧
      ∀ y : ℝ, 0 < y → y < 1 →
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
            (Real.exp (-(2 * Real.pi * n * y)) : ℂ))) =
          (∑' n : ℕ, b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)) / (y : ℂ) ^ 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 E _ a c
  by_cases h : 0 < E.Δ
  · exact h1 E a c h
  · exact h2 E a c (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
