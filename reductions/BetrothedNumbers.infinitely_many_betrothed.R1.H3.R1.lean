import OMAReductions.R_BetrothedNumbers_infinitely_many_betrothed_R1

namespace OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1_H3_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 89446860 → ∃ A B p q : ℕ,
    1 ≤ A ∧ 1 ≤ B ∧ N ≤ A * p ∧ N ≤ B * q ∧
    p.Prime ∧ q.Prime ∧ ¬ p ∣ A ∧ ¬ q ∣ B ∧
    (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B) < A * B ∧
    (A * B - (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B)) * p =
      (ArithmeticFunction.sigma 1 B - B) * ArithmeticFunction.sigma 1 A +
        (B - 1) * ArithmeticFunction.sigma 1 B ∧
    (A * B - (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B)) * q =
      (ArithmeticFunction.sigma 1 A - A) * ArithmeticFunction.sigma 1 B +
        (A - 1) * ArithmeticFunction.sigma 1 A

def H2 : Prop :=
  ∀ N : ℕ, 89446860 < N → ∃ A B p q : ℕ,
    1 ≤ A ∧ 1 ≤ B ∧ N ≤ A * p ∧ N ≤ B * q ∧
    p.Prime ∧ q.Prime ∧ ¬ p ∣ A ∧ ¬ q ∣ B ∧
    (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B) < A * B ∧
    (A * B - (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B)) * p =
      (ArithmeticFunction.sigma 1 B - B) * ArithmeticFunction.sigma 1 A +
        (B - 1) * ArithmeticFunction.sigma 1 B ∧
    (A * B - (ArithmeticFunction.sigma 1 A - A) * (ArithmeticFunction.sigma 1 B - B)) * q =
      (ArithmeticFunction.sigma 1 A - A) * ArithmeticFunction.sigma 1 B +
        (A - 1) * ArithmeticFunction.sigma 1 A

theorem main :
    H1 → H2 → OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1.H3 := by
  intro h1 h2 N
  by_cases hN : N ≤ 89446860
  · exact h1 N hN
  · exact h2 N (by omega)

end OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1_H3_R1
