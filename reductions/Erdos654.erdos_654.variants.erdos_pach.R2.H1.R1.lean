import OMAReductions.R_Erdos654_erdos_654_variants_erdos_pach_R2

/-!
Split H1 at ε = 1.
-/

namespace OMA.R_Erdos654_erdos_654_variants_erdos_pach_R2_H1_R1

open Filter Finset EuclideanGeometry
open Erdos654

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_variants_erdos_pach_R2.H1 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos654_erdos_654_variants_erdos_pach_R2_H1_R1
