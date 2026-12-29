import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1_H2_R1_H2_R1

open scoped nonZeroDivisors

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → ∃ f : MvPolynomial (Fin n) ℝ,
    (∀ x : Fin n → ℝ, 0 ≤ f.eval x) ∧
    ∀ d : MvPolynomial (Fin n) ℝ, d ≠ 0 → ¬ IsSumSqOfLength (2 ^ n - 1) (d ^ 2 * f)

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → ∃ f : MvPolynomial (Fin n) ℝ,
    (∀ x : Fin n → ℝ, 0 ≤ f.eval x) ∧
    ∀ d : MvPolynomial (Fin n) ℝ, d ≠ 0 → ¬ IsSumSqOfLength (2 ^ n - 1) (d ^ 2 * f)

theorem main : H1 → H2 → OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1_H4_R1_H2_R1_H2_R1
