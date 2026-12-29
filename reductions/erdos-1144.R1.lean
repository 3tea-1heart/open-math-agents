import OMAStatements.S_erdos_1144

/-!
Reduces the almost-sure divergence over all real bounds `M : ℝ` to a countable family
of integer thresholds `k : ℕ` via `ae_all_iff`, conditioned on the sign of `f(2)`
(`ω 2 = true` vs `ω 2 = false`).
-/

namespace OMA.R_erdos_1144_R1

open Filter MeasureTheory OMA.S_erdos_1144

/-- Countable-threshold almost-sure unboundedness conditioned on `ω 2 = true`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᵐ ω ∂coins, ω 2 = true → ∃ᶠ N : ℕ in atTop,
    (k : ℝ) < ((∑ m ∈ Finset.Icc 1 N, randomCMF ω m : ℤ) : ℝ) / Real.sqrt N

/-- Countable-threshold almost-sure unboundedness conditioned on `ω 2 = false`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ᵐ ω ∂coins, ω 2 = false → ∃ᶠ N : ℕ in atTop,
    (k : ℝ) < ((∑ m ∈ Finset.Icc 1 N, randomCMF ω m : ℤ) : ℝ) / Real.sqrt N

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1144.main := by
  intro h1 h2
  have hall : ∀ᵐ ω ∂coins, ∀ k : ℕ, ∃ᶠ N : ℕ in atTop,
      (k : ℝ) < ((∑ m ∈ Finset.Icc 1 N, randomCMF ω m : ℤ) : ℝ) / Real.sqrt N := by
    rw [ae_all_iff]
    intro k
    filter_upwards [h1 k, h2 k] with ω hω1 hω2
    cases h2w : ω 2
    · exact hω2 h2w
    · exact hω1 h2w
  filter_upwards [hall] with ω hω M
  obtain ⟨k, hk⟩ := exists_nat_gt M
  exact (hω k).mono fun N hN => lt_trans hk hN

end OMA.R_erdos_1144_R1
