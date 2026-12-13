import OMAReductions.R_Erdos604_erdos_604_variants_average_R1

/-!
# Split of `Erdos604.erdos_604.variants.average.R1.H1` by Bisector Multiplicity Scale `M^4 ≤ n` vs `n < M^4`

Separates planar point configurations with maximum perpendicular-bisector multiplicity `M`
satisfying `√(log n) < M + 1` and `M^2 ≤ n` into moderate multiplicity (`M^4 ≤ n`) and
high multiplicity (`n < M^4`), recombining via `K = max K₁ K₂`.
-/

open Finset Erdos604 Filter
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos604_erdos_604_variants_average_R1_H1_R1

/-- Moderate bisector-multiplicity regime (`M^4 ≤ n`). -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    (Real.log n).sqrt < (M : ℝ) + 1 → M ^ 4 ≤ n →
    (n : ℝ) ≤ K * (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)

/-- High bisector-multiplicity regime (`n < M^4` and `M^2 ≤ n`). -/
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    (Real.log n).sqrt < (M : ℝ) + 1 → n < M ^ 4 → M ^ 2 ≤ n →
    (n : ℝ) ≤ K * (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_average_R1.H1 := by
  dsimp only [H1, H2, OMA.R_Erdos604_erdos_604_variants_average_R1.H1]
  rintro ⟨K₁, hK₁, hev₁⟩ ⟨K₂, hK₂, hev₂⟩
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁ (le_max_left _ _), ?_⟩
  filter_upwards [hev₁, hev₂] with n hn1 hn2 A hcard hlog hsq
  set M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
  have hnonneg : 0 ≤ (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  by_cases h4 : M ^ 4 ≤ n
  · calc (n : ℝ) ≤ K₁ * (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) :=
          hn1 A hcard hlog h4
      _ = K₁ * ((Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)) := by ring
      _ ≤ max K₁ K₂ * ((Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg
      _ = max K₁ K₂ * (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) := by ring
  · calc (n : ℝ) ≤ K₂ * (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) :=
          hn2 A hcard hlog (Nat.lt_of_not_ge h4) hsq
      _ = K₂ * ((Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)) := by ring
      _ ≤ max K₁ K₂ * ((Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg
      _ = max K₁ K₂ * (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) := by ring

end OMA.R_Erdos604_erdos_604_variants_average_R1_H1_R1
