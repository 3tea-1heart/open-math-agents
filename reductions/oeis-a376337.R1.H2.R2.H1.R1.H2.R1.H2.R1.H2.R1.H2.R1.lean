import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p b : ℕ, 300 < p → p ≤ 600 → p.Prime → p % 48 = 43 → 2 ≤ b →
    4 ∣ 2*b+2 → ¬ 3 ∣ 2*b+2 → 8192 ∣ p^(2*b+1)*(p-1)+2 →
    Squarefree (p^(2*b+2)+1) →
    p^(2*b+1)*(p-1)+2 ≠ 2 * ∏ q ∈ (p^(2*b+2)+1).primeFactors, (q-1)

def H2 : Prop :=
  ∀ p b : ℕ, 600 < p → p.Prime → p % 48 = 43 → 2 ≤ b →
    4 ∣ 2*b+2 → ¬ 3 ∣ 2*b+2 → 8192 ∣ p^(2*b+1)*(p-1)+2 →
    Squarefree (p^(2*b+2)+1) →
    p^(2*b+1)*(p-1)+2 ≠ 2 * ∏ q ∈ (p^(2*b+2)+1).primeFactors, (q-1)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p b hlo
  by_cases h : p ≤ 600
  · exact h1 p b hlo h
  · exact h2 p b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
