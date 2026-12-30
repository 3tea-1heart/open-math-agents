import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H3_R1

/-!
Refine H2 at x = 600.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H3_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ x y m n : ℕ, 300 < x → x ≤ 600 → 3 ≤ x → x < y → 4 ≤ n → n < m →
    (Odd x → Odd m) → (Odd y → Odd n) →
    (Goormaghtigh.repunit x m).Coprime (x * y) →
    x ^ (m - 1) < y ^ n → y ^ (n - 1) < x ^ m →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 →
    ¬ (y = x + 2 ∧ Even m ∧ Even n ∧ Odd x) →
    False

def H2 : Prop :=
  ∀ x y m n : ℕ, 600 < x → 3 ≤ x → x < y → 4 ≤ n → n < m →
    (Odd x → Odd m) → (Odd y → Odd n) →
    (Goormaghtigh.repunit x m).Coprime (x * y) →
    x ^ (m - 1) < y ^ n → y ^ (n - 1) < x ^ m →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 →
    ¬ (y = x + 2 ∧ Even m ∧ Even n ∧ Odd x) →
    False

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H3_R1.H2 := by
  intro h1 h2 x y m n hlo
  by_cases h : x ≤ 600
  · exact h1 x y m n hlo h
  · exact h2 x y m n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H3_R1_H2_R1
