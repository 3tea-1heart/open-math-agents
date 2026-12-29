import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R1

/-!
Split H3 at n = 1000000000000000300.
-/

namespace OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000000000000000000 < n → n ≤ 1000000000000000300 → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

def H2 : Prop :=
  ∀ n : ℕ, 1000000000000000300 < n → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_1_R2_H1_R1.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000000000000000300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1
