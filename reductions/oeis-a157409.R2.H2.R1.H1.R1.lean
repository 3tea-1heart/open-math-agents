import OMAReductions.R_oeis_a157409_R2_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a157409_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : Nat, m ≤ 300 → 10000 < m →
    (∀ i : Nat, 25 + 4*3^i < m → 2^m / 3^i % 3 ≠ 2) →
    (∃ i : Nat, 2^m / 3^i % 3 = 2) →
    ∃ k : Nat, m ≤ 25 + 4*3^k ∧ 2^m / 3^k % 9 = 5

def H2 : Prop :=
  ∀ m : Nat, 300 < m → 10000 < m →
    (∀ i : Nat, 25 + 4*3^i < m → 2^m / 3^i % 3 ≠ 2) →
    (∃ i : Nat, 2^m / 3^i % 3 = 2) →
    ∃ k : Nat, m ≤ 25 + 4*3^k ∧ 2^m / 3^k % 9 = 5

theorem main : H1 → H2 → OMA.R_oeis_a157409_R2_H2_R1.H1 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a157409_R2_H2_R1_H1_R1
