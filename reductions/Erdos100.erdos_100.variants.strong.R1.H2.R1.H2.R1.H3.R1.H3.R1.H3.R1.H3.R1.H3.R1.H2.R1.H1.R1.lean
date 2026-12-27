import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1

/-!
Split H1 at ε = 1.
-/

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1

open Erdos100
open scoped EuclideanGeometry

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ε < 1 / 4 → ∀ M ≥ (1 : ℝ), ∀ η > (0 : ℝ), η ≤ 1 →
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      ∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 2) * n ≤ (S.card : ℝ) →
      (∀ p ∈ S, ∀ q ∈ S, |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| ≤ δ * n) →
      ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ M → η ≤ |(v 0 - u 0) * e 0 + (v 1 - u 1) * e 1| →
      (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ε < 1 / 4 → ∀ M ≥ (1 : ℝ), ∀ η > (0 : ℝ), η ≤ 1 →
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      ∀ e : ℝ², e 0 ^ 2 + e 1 ^ 2 = 1 → ∀ S ⊆ A, (1 - ε / 2) * n ≤ (S.card : ℝ) →
      (∀ p ∈ S, ∀ q ∈ S, |(p 0 - q 0) * e 0 + (p 1 - q 1) * e 1| ≤ δ * n) →
      ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ M → η ≤ |(v 0 - u 0) * e 0 + (v 1 - u 1) * e 1| →
      (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
