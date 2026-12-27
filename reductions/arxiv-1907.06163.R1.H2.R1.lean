import OMAReductions.R_arxiv_1907_06163_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_arxiv_1907_06163_R1_H2_R1

open OMA.S_arxiv_1907_06163

def H1 : Prop :=
  ∀ a b : ℤ, a ≤ 0 → a ≠ 0 → b ≠ 0 → Int.gcd a b = 1 →
    ∀ r : ℕ, 4 ≤ r → ∀ color : ℕ → Fin r, ∀ B : ℕ,
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
        color x = color y ∧ color y = color z ∧ polynomial a b x y z = 0

def H2 : Prop :=
  ∀ a b : ℤ, 0 < a → a ≠ 0 → b ≠ 0 → Int.gcd a b = 1 →
    ∀ r : ℕ, 4 ≤ r → ∀ color : ℕ → Fin r, ∀ B : ℕ,
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < max x (max y z) ∧
        color x = color y ∧ color y = color z ∧ polynomial a b x y z = 0

theorem main : H1 → H2 → OMA.R_arxiv_1907_06163_R1.H2 := by
  intro h1 h2 a b
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b hle
  · exact h2 a b hgt

end OMA.R_arxiv_1907_06163_R1_H2_R1
