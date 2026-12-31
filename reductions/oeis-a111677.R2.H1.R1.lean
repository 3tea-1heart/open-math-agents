import OMAReductions.R_oeis_a111677_R2

namespace OMA.R_oeis_a111677_R2_H1_R1

/-- Initial four-digit suffixes `d = 4 ∧ r ≤ 1025`: explicit prime concatenations `p < 10^7` for all composite `r` coprime to 10. -/
def H1 : Prop :=
  ∀ d r : ℕ, (d = 4 ∧ r ≤ 1025) → let q := 10 ^ d
    1000 < q → r < q → q ≤ 10 * r → r.Coprime 10 → ¬ r.Prime →
    ∃ p : ℕ, p.Prime ∧ p % q = r ∧ 10 * p < q * q

/-- Remaining suffix parameters `¬ (d = 4 ∧ r ≤ 1025)`. -/
def H2 : Prop :=
  ∀ d r : ℕ, ¬ (d = 4 ∧ r ≤ 1025) → let q := 10 ^ d
    1000 < q → r < q → q ≤ 10 * r → r.Coprime 10 → ¬ r.Prime →
    ∃ p : ℕ, p.Prime ∧ p % q = r ∧ 10 * p < q * q

theorem main : H1 → H2 → OMA.R_oeis_a111677_R2.H1 := by
  intro h1 h2 d r
  by_cases hc : d = 4 ∧ r ≤ 1025
  · exact h1 d r hc
  · exact h2 d r hc

end OMA.R_oeis_a111677_R2_H1_R1
