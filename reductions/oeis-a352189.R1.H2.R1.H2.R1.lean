import OMAReductions.R_oeis_a352189_R1_H2_R1

/-!
Split H2 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_oeis_a352189_R1_H2_R1_H2_R1

open OMA.S_oeis_a352189

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (p q n m : ℕ), a 1 ≤ 1 → p.Prime → 2 < p → p < m → m < 2*p → ¬m.Prime →
    (∀ r, r.Prime → r < m → r ≤ p) →
    (∀ r : ℕ, r.Prime → m ≠ 2*r) →
    n+2 ≤ p*p → q.Prime → q < p → q ∣ a (n+1) → a (n+2) = p*q →
    a 0 = 1 → a 1 = 2 →
    (∀ l ≤ n, IsLeast {u : ℕ | Eligible a l u ∧
      ((∃ v : ℕ, Eligible a l v ∧ v.Coprime (a l)) → u.Coprime (a l))} (a (l+2))) →
    (∀ i < n+2, ∀ r : ℕ, r.Prime → r ∣ a i → r < p) →
    (∀ k : ℕ, 1 ≤ k → k < p → k.Coprime (a n) → ∃ i < n+2, a i = k*q) →
    (∀ b : ℕ, 1 ≤ b → b < m → b ≠ p → ∃ i < n+2, a i = b) →
    ¬m.Coprime (a (n+1)) → ¬m.Coprime (a n) → ¬q ∣ a n →
    ∃ i < n+2, a i = m

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (p q n m : ℕ), 1 < a 1 → p.Prime → 2 < p → p < m → m < 2*p → ¬m.Prime →
    (∀ r, r.Prime → r < m → r ≤ p) →
    (∀ r : ℕ, r.Prime → m ≠ 2*r) →
    n+2 ≤ p*p → q.Prime → q < p → q ∣ a (n+1) → a (n+2) = p*q →
    a 0 = 1 → a 1 = 2 →
    (∀ l ≤ n, IsLeast {u : ℕ | Eligible a l u ∧
      ((∃ v : ℕ, Eligible a l v ∧ v.Coprime (a l)) → u.Coprime (a l))} (a (l+2))) →
    (∀ i < n+2, ∀ r : ℕ, r.Prime → r ∣ a i → r < p) →
    (∀ k : ℕ, 1 ≤ k → k < p → k.Coprime (a n) → ∃ i < n+2, a i = k*q) →
    (∀ b : ℕ, 1 ≤ b → b < m → b ≠ p → ∃ i < n+2, a i = b) →
    ¬m.Coprime (a (n+1)) → ¬m.Coprime (a n) → ¬q ∣ a n →
    ∃ i < n+2, a i = m

theorem main : H1 → H2 → OMA.R_oeis_a352189_R1_H2_R1.H2 := by
  intro h1 h2 a p q n m
  by_cases h : a 1 ≤ 1
  · exact h1 a p q n m h
  · exact h2 a p q n m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352189_R1_H2_R1_H2_R1
