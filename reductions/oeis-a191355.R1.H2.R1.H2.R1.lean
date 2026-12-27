import OMAReductions.R_oeis_a191355_R1_H2_R1

/-!
Split H2 at k = 310.
-/

namespace OMA.R_oeis_a191355_R1_H2_R1_H2_R1

open OMA.S_oeis_a191355

def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → k ≤ 310 → k % 10 = 7 → IsPal k →
    (k / 10 ^ ((Nat.digits 10 k).length - 3) = 725 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 727 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 729) →
    ¬ IsPal (k ^ 3)

def H2 : Prop :=
  ∀ k : ℕ, 310 < k → k % 10 = 7 → IsPal k →
    (k / 10 ^ ((Nat.digits 10 k).length - 3) = 725 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 727 ∨
      k / 10 ^ ((Nat.digits 10 k).length - 3) = 729) →
    ¬ IsPal (k ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a191355_R1_H2_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 310
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a191355_R1_H2_R1_H2_R1
