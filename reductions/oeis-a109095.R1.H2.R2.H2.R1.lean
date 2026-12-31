import OMAReductions.R_oeis_a109095_R1_H2_R2

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a109095_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ a b d : ℕ, a ≤ 300 → 6 ≤ a → a ≤ b → 3 ≤ d → d < a →
    (b + 1).ascFactorial d = a.factorial →
    b + d = 10 ∨ ∃ x : ℕ, b + d = x.factorial

def H2 : Prop :=
  ∀ a b d : ℕ, 300 < a → 6 ≤ a → a ≤ b → 3 ≤ d → d < a →
    (b + 1).ascFactorial d = a.factorial →
    b + d = 10 ∨ ∃ x : ℕ, b + d = x.factorial

theorem main : H1 → H2 → OMA.R_oeis_a109095_R1_H2_R2.H2 := by
  intro h1 h2 a b d
  by_cases h : a ≤ 300
  · exact h1 a b d h
  · exact h2 a b d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a109095_R1_H2_R2_H2_R1
