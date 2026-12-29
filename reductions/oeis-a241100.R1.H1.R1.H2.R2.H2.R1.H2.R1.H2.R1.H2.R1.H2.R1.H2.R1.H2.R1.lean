import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Pampasgras

/-
  Finite settlement for 989 < n <= 1223, leaving the unbounded tail n > 1223 as a leftover
  (continuing the finite split pattern of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1).

  H1 is a finite computation covering 234 lengths (990 <= n <= 1223) and d in {3, 7, 9}:
  700 of the 702 numbers 1dd...d are composite (certified by a small prime factor or a failing
  base-2 Fermat test), and the 2 primes (990, 3) and (1072, 7) each admit a smaller leading-1
  near-repunit prime certified by CM-ECPP.
  H2 is the same claim for n > 1223; it is still open (C. Wu's conjecture on A241100).
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a241100
open Finset

/-- For 989 < n <= 1223: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H1 : Prop :=
  ∀ n : ℕ, 989 < n → n ≤ 1223 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- For n > 1223: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H2 : Prop :=
  ∀ n : ℕ, 1223 < n → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1223 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
