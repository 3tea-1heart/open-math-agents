import OMAReductions.R_oeis_a339185_R1_H2_R1

/-!
Bisect H1 band (14, 50] at n = 32.
-/

namespace OMA.R_oeis_a339185_R1_H2_R1_H1_R1

open OMA.S_oeis_a339185

def H1 : Prop :=
  ∀ n : ℕ, 14 < n → n ≤ 32 → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

def H2 : Prop :=
  ∀ n : ℕ, 32 < n → n ≤ 50 → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

theorem main : H1 → H2 → OMA.R_oeis_a339185_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 32
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a339185_R1_H2_R1_H1_R1
