import OMAReductions.R_mo_25661_R1

/-!
Split H2 at t = 300.
-/

namespace OMA.R_mo_25661_R1_H2_R1

open OMA.S_mo_25661

def H1 : Prop :=
  ∀ (t m : ℕ), t ≤ 300 → 2 ≤ t → 2 * t < m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = (t : ℝ) * Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → (r : ℝ) < 1 / (t : ℝ) → k / (m : ℝ) ≠ (r : ℝ)

def H2 : Prop :=
  ∀ (t m : ℕ), 300 < t → 2 ≤ t → 2 * t < m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = (t : ℝ) * Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → (r : ℝ) < 1 / (t : ℝ) → k / (m : ℝ) ≠ (r : ℝ)

theorem main : H1 → H2 → OMA.R_mo_25661_R1.H2 := by
  intro h1 h2 t m
  by_cases h : t ≤ 300
  · exact h1 t m h
  · exact h2 t m (Nat.lt_of_not_ge h)

end OMA.R_mo_25661_R1_H2_R1
