import OMAReductions.R_oeis_a276711_R1_H2_R1_H2_R2

/-!
Refine H1 at n = 10400.
-/

namespace OMA.R_oeis_a276711_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 5200 < n → n ≤ 10400 → n ≠ 11 ^ 6 → (∀ b : ℕ, n ≠ (b+1)^2) →
    (∀ y : ℕ, ¬ Nat.Prime (n - y^2)) →
    ∃ x r : ℕ, 2 ≤ x ∧ r.Prime ∧ 3 ≤ r ∧ x^3 ≤ n-2 ∧ 2^r ≤ n-2 ∧
      Nat.Prime (n - x^r)

def H2 : Prop :=
  ∀ n : ℕ, 10400 < n → n ≠ 11 ^ 6 → (∀ b : ℕ, n ≠ (b+1)^2) →
    (∀ y : ℕ, ¬ Nat.Prime (n - y^2)) →
    ∃ x r : ℕ, 2 ≤ x ∧ r.Prime ∧ 3 ≤ r ∧ x^3 ≤ n-2 ∧ 2^r ≤ n-2 ∧
      Nat.Prime (n - x^r)

theorem main : H1 → H2 → OMA.R_oeis_a276711_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10400
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a276711_R1_H2_R1_H2_R2_H1_R1
