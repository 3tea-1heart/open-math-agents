import OMAStatements.S_mo_379489

/-!
# Closed-Ball Characterization `kakeyaSet c = Metric.closedBall x₀ 1` on Constant Centers (mo-379489)

Whenever `2 ≤ n` and `c : Direction n → Space n` is constant (`∀ u, c u = x₀`), `kakeyaSet c`
coincides identically with `Metric.closedBall x₀ 1` (and in particular contains `Metric.ball x₀ 1`).
-/

namespace OMA.R_mo_379489_R1

open MeasureTheory OMA.S_mo_379489
open scoped ENNReal

/-- Exact equality `kakeyaSet c = Metric.closedBall x₀ 1` for constant center maps `c u = x₀`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (x₀ : Space n) (c : Direction n → Space n),
    (∀ u : Direction n, c u = x₀) → kakeyaSet c = Metric.closedBall x₀ 1

/-- Full Hausdorff dimension `dimH (kakeyaSet c) = n` for integrable Kakeya choices. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    (∀ (x₀ : Space n) (c₀ : Direction n → Space n),
      (∀ u : Direction n, c₀ u = x₀) → kakeyaSet c₀ = Metric.closedBall x₀ 1) →
    ∀ c : Direction n → Space n,
      Integrable c (volume : Measure (Space n)).toSphere →
      dimH (kakeyaSet c) = (n : ℝ≥0∞)

theorem main : H1 → H2 → type_of% @OMA.S_mo_379489.main := by
  intro h1 h2 n hn c hint
  exact h2 n hn (h1 n hn) c hint

end OMA.R_mo_379489_R1
