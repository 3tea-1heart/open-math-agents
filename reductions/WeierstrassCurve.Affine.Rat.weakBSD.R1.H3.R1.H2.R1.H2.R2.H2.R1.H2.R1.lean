import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ, 0 < c → N ∣ c → ∀ a d : ℕ, a < c → d < c → a * d ≡ 1 [MOD c] →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((c : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∃ N : ℕ, 0 < N ∧ ∀ c : ℕ, 0 < c → N ∣ c → ∀ a d : ℕ, a < c → d < c → a * d ≡ 1 [MOD c] →
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
          ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((c : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1
