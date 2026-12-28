import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1_H2_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ t r : ℕ, 300000 < t + r → 5 ≤ r → 5 * r ≤ 3 * t + 18 →
      a t % 9 = 0 →
      t + r = 3 * ((Ico 0 t).filter fun i ↦ Even (a i)).card + 1 →
      ¬ 2 ^ r ∣ (a t - 1)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ t r : ℕ, 300000 < t + r → 5 ≤ r → 5 * r ≤ 3 * t + 18 →
      a t % 9 = 0 →
      t + r = 3 * ((Ico 0 t).filter fun i ↦ Even (a i)).card + 1 →
      ¬ 2 ^ r ∣ (a t - 1)

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1_H2_R1_H2_R1
