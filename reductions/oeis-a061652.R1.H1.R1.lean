import OMAReductions.R_oeis_a061652_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a061652_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Odd k → Odd (ArithmeticFunction.sigma 1 k) → 3 ∣ k →
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) ≠ 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Odd k → Odd (ArithmeticFunction.sigma 1 k) → 3 ∣ k →
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) ≠ 2 * k

theorem main : H1 → H2 → OMA.R_oeis_a061652_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a061652_R1_H1_R1
