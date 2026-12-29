import OMAReductions.R_oeis_a228431_R2

/-!
Split H3 at n = 2300.
-/

namespace OMA.R_oeis_a228431_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2300 → n % 3 = 2 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x * (x + 1) / 2 + y * (2 * y - 1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2300 < n → n % 3 = 2 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x * (x + 1) / 2 + y * (2 * y - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a228431_R2.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a228431_R2_H3_R1
