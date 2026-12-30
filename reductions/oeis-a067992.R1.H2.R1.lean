import OMAReductions.R_oeis_a067992_R1

/-!
Split H2 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_oeis_a067992_R1_H2_R1

open OMA.S_oeis_a067992

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 1 ≤ 1 → a 0 = 1 →
    (∀ k, 0 < k → k < n → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, k + 1 < n → Nat.Coprime (a k) (a (k + 1))) →
    ∀ p x y : ℕ, Nat.Prime p → 2 < p → 0 < x → 0 < y → Nat.Coprime x y →
      (∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio y x) →
      ∃ z : ℕ, 0 < z ∧ z < p * y ∧ Nat.Coprime (p * x) z ∧
        ∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio z (p * x)

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), 1 < a 1 → a 0 = 1 →
    (∀ k, 0 < k → k < n → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, k + 1 < n → Nat.Coprime (a k) (a (k + 1))) →
    ∀ p x y : ℕ, Nat.Prime p → 2 < p → 0 < x → 0 < y → Nat.Coprime x y →
      (∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio y x) →
      ∃ z : ℕ, 0 < z ∧ z < p * y ∧ Nat.Coprime (p * x) z ∧
        ∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio z (p * x)

theorem main : H1 → H2 → OMA.R_oeis_a067992_R1.H2 := by
  intro h1 h2 a n
  by_cases h : a 1 ≤ 1
  · exact h1 a n h
  · exact h2 a n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067992_R1_H2_R1
