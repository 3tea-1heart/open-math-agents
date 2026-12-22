import OMAReductions.R_oeis_a179113_R1

namespace OMA.R_oeis_a179113_R1_H1_R1

open Finset

/-- Initial thresholds `n < 7`: certified uniformly by `q = 7, d = 1` via Mersenne prime `B = 2^7 - 1 = 127`. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 7 → ∃ q d : ℕ, n < q ∧ q.Prime ∧ 0 < d ∧
    let B := ∑ i ∈ range q, (2^d : ℕ)^i
    3^(∑ p ∈ B.primeFactors, min (B.factorization p) ((2^(p-1)-1 : ℕ).factorization p)) < q

/-- Remaining thresholds `7 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∃ q d : ℕ, n < q ∧ q.Prime ∧ 0 < d ∧
    let B := ∑ i ∈ range q, (2^d : ℕ)^i
    3^(∑ p ∈ B.primeFactors, min (B.factorization p) ((2^(p-1)-1 : ℕ).factorization p)) < q

theorem main : H1 → H2 → OMA.R_oeis_a179113_R1.H1 := by
  intro h1 h2 n
  by_cases hlt : n < 7
  · exact h1 n hlt
  · exact h2 n (by omega)

end OMA.R_oeis_a179113_R1_H1_R1
