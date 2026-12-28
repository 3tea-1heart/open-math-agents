import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R1_H1_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ n, 1048576 < n → a (n - 4) % 32 = 17 → a (n - 5) % 2 ≠ 0 →
      5 * n ≤ 16 * ((List.range n).countP (fun i => a i % 4 == 2) +
        (List.range n).countP (fun i => a i % 8 == 6))

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ n, 1048576 < n → a (n - 4) % 32 = 17 → a (n - 5) % 2 ≠ 0 →
      5 * n ≤ 16 * ((List.range n).countP (fun i => a i % 4 == 2) +
        (List.range n).countP (fun i => a i % 8 == 6))

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R1_H1_R1_H2_R1
