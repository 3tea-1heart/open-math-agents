import OMAReductions.R_oeis_a067992_R2_H3_R1

/-!
Split H2 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_oeis_a067992_R2_H3_R1_H2_R1

open Finset OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n p k v : ℕ), a 1 ≤ 1 → a 0 = 1 →
    (∀ i, 0 < i → 0 < a i ∧ Admissible a i (a i) ∧
      ∀ m, 0 < m → m < a i → ¬ Admissible a i m) →
    (∀ i, 0 < i → i ≤ n → Nat.Coprime (a i) (a (i-1))) →
    (p = 2 ∨ p = 3) → 1 < v → v < p^k → Nat.Coprime (p^k) v →
    a n = p^(k+1) → a (n+1) ≠ p*v

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n p k v : ℕ), 1 < a 1 → a 0 = 1 →
    (∀ i, 0 < i → 0 < a i ∧ Admissible a i (a i) ∧
      ∀ m, 0 < m → m < a i → ¬ Admissible a i m) →
    (∀ i, 0 < i → i ≤ n → Nat.Coprime (a i) (a (i-1))) →
    (p = 2 ∨ p = 3) → 1 < v → v < p^k → Nat.Coprime (p^k) v →
    a n = p^(k+1) → a (n+1) ≠ p*v

theorem main : H1 → H2 → OMA.R_oeis_a067992_R2_H3_R1.H2 := by
  intro h1 h2 a n p k v
  by_cases h : a 1 ≤ 1
  · exact h1 a n p k v h
  · exact h2 a n p k v (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067992_R2_H3_R1_H2_R1
