import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Pampasgras

/-
  Finite settlement for 1325 < n <= 1755 (+430 lengths), leaving the unbounded tail n > 1755 as H3
  (continuing the finite split pattern of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1).

  H1 covers n = 1326: 133...3 and 177...7 are composite, and the prime (1326, 9) admits a smaller
  leading-1 near-repunit prime certified by CM-ECPP.
  H2 covers all 429 lengths 1326 < n <= 1755: all 1,287 numbers 1dd...d (d in {3, 7, 9}) are
  composite (certified by a proper prime divisor or a failing base-2 Fermat test), so H2 holds vacuously.
  H3 is the same claim for n > 1755; it is still open (C. Wu's conjecture on A241100).
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a241100
open Finset

/-- For 1325 < n <= 1326 (i.e. n = 1326): if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H1 : Prop :=
  ∀ n : ℕ, 1325 < n → n ≤ 1326 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- For 1326 < n <= 1755: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H2 : Prop :=
  ∀ n : ℕ, 1326 < n → n ≤ 1755 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- For n > 1755: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H3 : Prop :=
  ∀ n : ℕ, 1755 < n → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn
  rcases Nat.lt_or_ge 1326 n with h12 | h12
  · rcases Nat.lt_or_ge 1755 n with h23 | h23
    · exact h3 n h23
    · exact h2 n h12 h23
  · exact h1 n hn h12

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
