import OMAReductions.R_oeis_a275345_R2_H1_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a275345_R2_H1_R1_H2_R1

open OMA.S_oeis_a275345

def H1 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≤ 600 → 0 < m → 0 < n → b m = b n →
    ∀ p : ℕ, p.Prime → ¬p ∣ m → ¬p ∣ n → b (p*m) = b (p*n)

def H2 : Prop :=
  ∀ m n : ℕ, 600 < m → 0 < m → 0 < n → b m = b n →
    ∀ p : ℕ, p.Prime → ¬p ∣ m → ¬p ∣ n → b (p*m) = b (p*n)

theorem main : H1 → H2 → OMA.R_oeis_a275345_R2_H1_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 600
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a275345_R2_H1_R1_H2_R1
