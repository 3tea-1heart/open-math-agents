import OMAStatements.S_mo_252570

/-!
# Non-Constant Degree Lower Bound `1 ≤ P.totalDegree` for `cubeSeries` in mo-252570

Evaluating the first three coefficients `(1, 1, 0)` of `cubeSeries = ∑_{n ≥ 0} X^(n^3)` and ruling
out nonzero constant polynomials (`P.totalDegree = 0`) shows that any nonzero differential relation
`P.eval₂ PowerSeries.C (differentialVariable r) = 0` must satisfy `1 ≤ P.totalDegree`.
-/

namespace OMA.R_mo_252570_R1

open scoped PowerSeries
open OMA.S_mo_252570

/-- Exact initial coefficients `(1, 1, 0)` of `cubeSeries` and exclusion of total-degree-zero relations. -/
def H1 : Prop :=
  PowerSeries.coeff 0 cubeSeries = 1 ∧
  PowerSeries.coeff 1 cubeSeries = 1 ∧
  PowerSeries.coeff 2 cubeSeries = 0 ∧
  ∀ (r : ℕ) (P : MvPolynomial (Option (Fin (r + 1))) ℂ),
    P.totalDegree = 0 → P ≠ 0 →
    P.eval₂ PowerSeries.C (differentialVariable r) ≠ 0

/-- Existence of a positive-degree algebraic differential relation for `cubeSeries`. -/
def H2 : Prop :=
  PowerSeries.coeff 0 cubeSeries = 1 →
  PowerSeries.coeff 1 cubeSeries = 1 →
  PowerSeries.coeff 2 cubeSeries = 0 →
  ∃ (r : ℕ) (P : MvPolynomial (Option (Fin (r + 1))) ℂ),
    P ≠ 0 ∧ 1 ≤ P.totalDegree ∧ P.eval₂ PowerSeries.C (differentialVariable r) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_252570.main := by
  rintro ⟨hc0, hc1, hc2, _⟩ h2
  obtain ⟨r, P, hP, _, hev⟩ := h2 hc0 hc1 hc2
  exact ⟨r, P, hP, hev⟩

end OMA.R_mo_252570_R1
