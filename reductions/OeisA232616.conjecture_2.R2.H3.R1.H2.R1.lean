import OMAReductions.R_OeisA232616_conjecture_2_R2_H3_R1

/-!
Split H2 at x = 300.
-/

namespace OMA.R_OeisA232616_conjecture_2_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (x z n p : ℕ), x ≤ 300 → 1 < x → 1 < z → 1 < n → p.Prime → 5 ≤ p → ¬ p ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ z ∧ ¬ q ∣ x) →
    x ^ n - n = z ^ p → False

def H2 : Prop :=
  ∀ (x z n p : ℕ), 300 < x → 1 < x → 1 < z → 1 < n → p.Prime → 5 ≤ p → ¬ p ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = p * z.factorization q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ z ∧ ¬ q ∣ x) →
    x ^ n - n = z ^ p → False

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2_H3_R1.H2 := by
  intro h1 h2 x z n p
  by_cases h : x ≤ 300
  · exact h1 x z n p h
  · exact h2 x z n p (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_2_R2_H3_R1_H2_R1
