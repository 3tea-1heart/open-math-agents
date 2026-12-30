import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1

/-!
Split H4 at k = 301.
-/

namespace OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≤ 301 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
    (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
    Nat.Coprime (k - 1) (2 ^ k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k →
      Nat.Coprime (k - 1) (2 ^ p - 1) ∧ (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
    ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
    (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
    Nat.Coprime (k - 1) (2 ^ k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k →
      Nat.Coprime (k - 1) (2 ^ p - 1) ∧ (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
    ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 301
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1
