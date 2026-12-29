import OMAReductions.R_oeis_a067992_R2_H3_R1

/-!
Split H3 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_oeis_a067992_R2_H3_R1_H3_R1

open Finset OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n d u v : ℕ), a 1 ≤ 1 → a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    1 < d → 1 < v → v < u → Nat.Coprime u v →
    (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ p ∣ d) →
    a n = d*u → a (n+1) ≠ d*v

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n d u v : ℕ), 1 < a 1 → a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    1 < d → 1 < v → v < u → Nat.Coprime u v →
    (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ p ∣ d) →
    a n = d*u → a (n+1) ≠ d*v

theorem main : H1 → H2 → OMA.R_oeis_a067992_R2_H3_R1.H3 := by
  intro h1 h2 a n d u v
  by_cases h : a 1 ≤ 1
  · exact h1 a n d u v h
  · exact h2 a n d u v (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067992_R2_H3_R1_H3_R1
