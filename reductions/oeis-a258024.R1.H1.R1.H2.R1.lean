import OMAReductions.R_oeis_a258024_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a258024_R1_H1_R1_H2_R1

open OMA.S_oeis_a258024

def H1 : Prop :=
  ∀ n i : ℕ, 300 < n → n ≤ 600 → g (g^[i] (n : ℤ)) = g^[i] (n : ℤ) →
    g^[i] (n : ℤ) = 0 ∨ g^[i] (n : ℤ) = 1

def H2 : Prop :=
  ∀ n i : ℕ, 600 < n → g (g^[i] (n : ℤ)) = g^[i] (n : ℤ) →
    g^[i] (n : ℤ) = 0 ∨ g^[i] (n : ℤ) = 1

theorem main : H1 → H2 → OMA.R_oeis_a258024_R1_H1_R1.H2 := by
  intro h1 h2 n i hlo
  by_cases h : n ≤ 600
  · exact h1 n i hlo h
  · exact h2 n i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a258024_R1_H1_R1_H2_R1
