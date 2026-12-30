import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H3_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R2_H3_R1

open CongruentNumber

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    ∀ L : ℂ → ℂ, Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    ∀ L : ℂ → ℂ, Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R2.H3 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R2_H3_R1
