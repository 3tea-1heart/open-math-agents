import OMAReductions.R_OeisA232616_conjecture_2_R2

/-!
Split H2 at x = 300.
-/

namespace OMA.R_OeisA232616_conjecture_2_R2_H2_R1

def H1 : Prop :=
  ∀ (x z n : ℕ), x ≤ 300 → 1 < x → 1 < z → 1 < n → ¬ 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = 3 * z.factorization q) →
    x ^ n - n = z ^ 3 → x = 2 ∧ n = 5 ∧ z = 3

def H2 : Prop :=
  ∀ (x z n : ℕ), 300 < x → 1 < x → 1 < z → 1 < n → ¬ 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ x → n.factorization q = 3 * z.factorization q) →
    x ^ n - n = z ^ 3 → x = 2 ∧ n = 5 ∧ z = 3

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R2.H2 := by
  intro h1 h2 x z n
  by_cases h : x ≤ 300
  · exact h1 x z n h
  · exact h2 x z n (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_2_R2_H2_R1
