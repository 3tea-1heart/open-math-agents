import FormalConjectures.Paper.IrvingLeatherStableMatchings

-- Reduction IrvingLeather.irving_leather_growth_rate.R4 of The Irving–Leather conjecture on stable matchings — irving leather growth rate
-- Credit: @adavidzh

namespace OMA.R_IrvingLeather_irving_leather_growth_rate_R4
open IrvingLeather
open Filter
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ Tendsto (fun n : ℕ ↦ Real.rpow (maxStableMatchings (n + 1) : ℝ)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 c) ∧
      Tendsto (fun k : ℕ ↦ Real.rpow (irvingLeatherCount k : ℝ)
        (1 / (2 : ℝ) ^ k)) atTop (𝓝 c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ Tendsto (fun n : ℕ ↦ Real.rpow (maxStableMatchings (n + 1) : ℝ)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 c) ∧
      Tendsto (fun k : ℕ ↦ Real.rpow (irvingLeatherCount k : ℝ)
        (1 / (2 : ℝ) ^ k)) atTop (𝓝 c)

theorem main : H1 → H2 →
    type_of% @IrvingLeather.irving_leather_growth_rate := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_IrvingLeather_irving_leather_growth_rate_R4
