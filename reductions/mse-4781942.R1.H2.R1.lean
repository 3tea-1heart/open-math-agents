import OMAReductions.R_mse_4781942_R1

/-!
Split H2 at seed = 0.
-/

namespace OMA.R_mse_4781942_R1_H2_R1

open OMA.S_mse_4781942 Real Filter Topology Finset

def H1 : Prop :=
  ∀ (seed : ℤ), seed ≤ 0 → ∀ (eps : ℝ), 0 < eps → ∀ᶠ cutoff : ℕ in atTop, ∀ᶠ size : ℕ in atTop,
    (∑ index ∈ range size, if 0 < abs (cos (a seed index)) ∧
      abs (cos (a seed index)) < 1 / ((cutoff : ℝ) * (2 * π) + 3 * π / 2)
      then (1 : ℝ) else 0) / size < eps

def H2 : Prop :=
  ∀ (seed : ℤ), 0 < seed → ∀ (eps : ℝ), 0 < eps → ∀ᶠ cutoff : ℕ in atTop, ∀ᶠ size : ℕ in atTop,
    (∑ index ∈ range size, if 0 < abs (cos (a seed index)) ∧
      abs (cos (a seed index)) < 1 / ((cutoff : ℝ) * (2 * π) + 3 * π / 2)
      then (1 : ℝ) else 0) / size < eps

theorem main : H1 → H2 → OMA.R_mse_4781942_R1.H2 := by
  intro h1 h2 seed
  rcases le_or_gt seed 0 with hle | hgt
  · exact h1 seed hle
  · exact h2 seed hgt

end OMA.R_mse_4781942_R1_H2_R1
