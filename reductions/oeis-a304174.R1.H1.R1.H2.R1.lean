import OMAReductions.R_oeis_a304174_R1_H1_R1

/-!
Refine H2 at row = 600.
-/

namespace OMA.R_oeis_a304174_R1_H1_R1_H2_R1

open OMA.S_oeis_a304174

def H1 : Prop :=
  ∀ row tail : ℕ, 300 < row → row ≤ 600 → T^[tail] (18*row+5) = 1 → (∀ step < tail, T^[step] (18*row+5) ≠ 1) →
    (2:ℚ)^(halvings (18*row+5) tail+1) / (3^(tail-halvings (18*row+5) tail+1) * (12*(row:ℚ)+3)) ≤
      2^61 / (3^32*993)

def H2 : Prop :=
  ∀ row tail : ℕ, 600 < row → T^[tail] (18*row+5) = 1 → (∀ step < tail, T^[step] (18*row+5) ≠ 1) →
    (2:ℚ)^(halvings (18*row+5) tail+1) / (3^(tail-halvings (18*row+5) tail+1) * (12*(row:ℚ)+3)) ≤
      2^61 / (3^32*993)

theorem main : H1 → H2 → OMA.R_oeis_a304174_R1_H1_R1.H2 := by
  intro h1 h2 row tail hlo
  by_cases h : row ≤ 600
  · exact h1 row tail hlo h
  · exact h2 row tail (Nat.lt_of_not_ge h)

end OMA.R_oeis_a304174_R1_H1_R1_H2_R1
