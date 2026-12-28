import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1

/-!
Split H1 at x = 300.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1_H1_R1

open Goormaghtigh Finset

def H1 : Prop :=
  ∀ x y m n : ℕ, x ≤ 300 → 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ repunit x m → (y + 1) ∣ repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    repunit x m = repunit y n →
    False

def H2 : Prop :=
  ∀ x y m n : ℕ, 300 < x → 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ repunit x m → (y + 1) ∣ repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    repunit x m = repunit y n →
    False

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1.H1 := by
  intro h1 h2 x y m n
  by_cases h : x ≤ 300
  · exact h1 x y m n h
  · exact h2 x y m n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R1_H1_R1
