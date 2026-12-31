import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1_H2_R1

open WeierstrassCurve

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) → ¬ (n.Prime ∧ n % 8 = 3) →
    ∀ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) →
      (∀ s : ℂ, 2 < s.re → L s =
        (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ).LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) → ¬ (n.Prime ∧ n % 8 = 3) →
    ∀ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) →
      (∀ s : ℂ, 2 < s.re → L s =
        (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ).LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1_H2_R1
