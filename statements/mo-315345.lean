import Mathlib

namespace OMA.S_mo_315345

/-- 判别式为 -D 的二次数域所给出的正整数 D，按绝对判别式上界 X 截断。 -/
def negativeQuadraticDiscriminants (X : ℕ) : Set ℕ :=
  {D | 0 < D ∧ D ≤ X ∧ ∃ (K : Type) (_f : Field K) (_k : NumberField K),
    Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(D : ℤ)}

/-- 仅计不同的负二次域判别式就有线性增长，因而也给出所有数域同构类数的下界。 -/
theorem main : ∀ X : ℕ,
    X / 12 ≤ (negativeQuadraticDiscriminants X).ncard ∧
    (negativeQuadraticDiscriminants X).ncard ≤ X := by sorry

end OMA.S_mo_315345
