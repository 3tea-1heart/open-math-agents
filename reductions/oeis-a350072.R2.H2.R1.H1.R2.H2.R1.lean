import OMAReductions.R_oeis_a350072_R2_H2_R1_H1_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a350072_R2_H2_R1_H1_R2_H2_R1

open Finset OMA.S_oeis_a350072

def H1 : Prop :=
  ∀ p r b : ℕ, p ≤ 300 → p.Prime → 2898242 ≤ p → r.Prime → 5 ≤ r → r - 1 < 2 * b →
    2 * b < 2 * (r - 1) → r ∣ OMA.S_oeis_a350072.nextPrime p - 1 →
    OMA.S_oeis_a350072.nextPrime p ^ 3 ∣ p ^ (OMA.S_oeis_a350072.nextPrime p - 1) - 1 →
    (∑ j ∈ Finset.range r, p ^ j) ≠ OMA.S_oeis_a350072.nextPrime p ^ b

def H2 : Prop :=
  ∀ p r b : ℕ, 300 < p → p.Prime → 2898242 ≤ p → r.Prime → 5 ≤ r → r - 1 < 2 * b →
    2 * b < 2 * (r - 1) → r ∣ OMA.S_oeis_a350072.nextPrime p - 1 →
    OMA.S_oeis_a350072.nextPrime p ^ 3 ∣ p ^ (OMA.S_oeis_a350072.nextPrime p - 1) - 1 →
    (∑ j ∈ Finset.range r, p ^ j) ≠ OMA.S_oeis_a350072.nextPrime p ^ b

theorem main : H1 → H2 → OMA.R_oeis_a350072_R2_H2_R1_H1_R2.H2 := by
  intro h1 h2 p r b
  by_cases h : p ≤ 300
  · exact h1 p r b h
  · exact h2 p r b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a350072_R2_H2_R1_H1_R2_H2_R1
