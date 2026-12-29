import OMAReductions.R_oeis_a372128_R2

/-!
Split H1 at f 0 = 300.
-/

namespace OMA.R_oeis_a372128_R2_H1_R1

open OMA.S_oeis_a372128

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → (∀ i, 0 < f i) →
    (∀ i j p q : ℕ, i < j → (f i).testBit p = true → (f j).testBit q = true → p < q) →
    ∃ n u k : ℕ, (∀ p : ℕ, u.testBit p = true → ∃ i < n, (f i).testBit p = true) ∧
      a (k + 1) = (f n ||| u)

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → (∀ i, 0 < f i) →
    (∀ i j p q : ℕ, i < j → (f i).testBit p = true → (f j).testBit q = true → p < q) →
    ∃ n u k : ℕ, (∀ p : ℕ, u.testBit p = true → ∃ i < n, (f i).testBit p = true) ∧
      a (k + 1) = (f n ||| u)

theorem main : H1 → H2 → OMA.R_oeis_a372128_R2.H1 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a372128_R2_H1_R1
