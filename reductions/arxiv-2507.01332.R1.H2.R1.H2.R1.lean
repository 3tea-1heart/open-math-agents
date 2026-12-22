import OMAReductions.R_arxiv_2507_01332_R1_H2_R1

namespace OMA.R_arxiv_2507_01332_R1_H2_R1_H2_R1

open OMA.S_arxiv_2507_01332

/-- Ground sets of size `n ≤ 4`: `rankNat M ≤ n ≤ 4`, vacuously discharging `5 ≤ rankNat M`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 4 → ∀ (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 5 ≤ rankNat M →
    ∀ i : ℕ, 2*(i+1) ≤ rankNat M →
      (inverseZ Q M).coeff i * (inverseZ Q M).coeff (i+2) ≤ ((inverseZ Q M).coeff (i+1))^2

/-- Ground sets of size `5 ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 5 ≤ rankNat M →
    ∀ i : ℕ, 2*(i+1) ≤ rankNat M →
      (inverseZ Q M).coeff i * (inverseZ Q M).coeff (i+2) ≤ ((inverseZ Q M).coeff (i+1))^2

theorem main : H1 → H2 → OMA.R_arxiv_2507_01332_R1_H2_R1.H2 := by
  intro h1 h2 n Q hQ M hloop hrank i hi
  by_cases hle : n ≤ 4
  · exact h1 n hle Q hQ M hloop hrank i hi
  · exact h2 n (by omega) Q hQ M hloop hrank i hi

end OMA.R_arxiv_2507_01332_R1_H2_R1_H2_R1
