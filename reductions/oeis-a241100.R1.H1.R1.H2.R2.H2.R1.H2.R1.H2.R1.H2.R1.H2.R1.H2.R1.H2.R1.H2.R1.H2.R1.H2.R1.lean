import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H2 band (1326, 1755] at n = 1540.
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a241100
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 1326 < n → n ≤ 1540 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

def H2 : Prop :=
  ∀ n : ℕ, 1540 < n → n ≤ 1755 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1540
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
