import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H1_R1

/-!
Refine H2 at x = 600.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ x y m n : ℕ, 300 < x → x ≤ 600 → 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ Goormaghtigh.repunit x m → (y + 1) ∣ Goormaghtigh.repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 → y ≠ x + 2 →
    False

def H2 : Prop :=
  ∀ x y m n : ℕ, 600 < x → 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ Goormaghtigh.repunit x m → (y + 1) ∣ Goormaghtigh.repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 → y ≠ x + 2 →
    False

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H1_R1.H2 := by
  intro h1 h2 x y m n hlo
  by_cases h : x ≤ 600
  · exact h1 x y m n hlo h
  · exact h2 x y m n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H1_R1_H2_R1
