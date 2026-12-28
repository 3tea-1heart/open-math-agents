import OMAReductions.R_oeis_a000166_R1_H3_R4_H3_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a000166_R1_H3_R4_H3_R2_H2_R1

def H1 : Prop :=
  ∀ (n a k : ℕ), n ≤ 300 → 10000 < n → Even n → k.Prime → Odd k → n < 2 ^ k → 1 < a →
    (∀ p : ℕ, p.Prime → p ∣ n - 1 →
      ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) →
    (∀ p : ℕ, p.Prime → p ∣ n - 1 → p = 3 ∨ p = 11 ∨ 262144 < p) →
    numDerangements n ≠ a ^ k

def H2 : Prop :=
  ∀ (n a k : ℕ), 300 < n → 10000 < n → Even n → k.Prime → Odd k → n < 2 ^ k → 1 < a →
    (∀ p : ℕ, p.Prime → p ∣ n - 1 →
      ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) →
    (∀ p : ℕ, p.Prime → p ∣ n - 1 → p = 3 ∨ p = 11 ∨ 262144 < p) →
    numDerangements n ≠ a ^ k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1_H3_R4_H3_R2.H2 := by
  intro h1 h2 n a k
  by_cases h : n ≤ 300
  · exact h1 n a k h
  · exact h2 n a k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000166_R1_H3_R4_H3_R2_H2_R1
