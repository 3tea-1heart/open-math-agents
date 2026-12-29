import OMAReductions.R_oeis_a089654_R1_H2_R2_H2_R1

/-!
Split H2 at n = 319.
-/

namespace OMA.R_oeis_a089654_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a089654 (RowAllPrime)
open OMA.R_oeis_a089654_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, 19 ≤ n → n ≤ 319 → RowAllPrime n → (2*n+1)%136744069605 = 0 →
    (2*n+1)%7 = 5 → 2^58+59 < 2*n+1 → False

def H2 : Prop :=
  ∀ n : ℕ, 319 < n → RowAllPrime n → (2*n+1)%136744069605 = 0 →
    (2*n+1)%7 = 5 → 2^58+59 < 2*n+1 → False

theorem main : H1 → H2 → OMA.R_oeis_a089654_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 319
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a089654_R1_H2_R2_H2_R1_H2_R1
