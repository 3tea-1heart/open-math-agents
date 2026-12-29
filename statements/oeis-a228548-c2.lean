-- corrects: oeis-a228548
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- OEIS A228548, https://oeis.org/A228548
   Adds the growth assertion omitted from the first edition by @JeremyDevs. -/

namespace OMA.S_oeis_a228548_c2

noncomputable def a (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => ArithmeticFunction.moebius (i.val + j.val + 1)).det

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ≠ 0) ∧
    Filter.Tendsto (fun n : ℕ => |(a n : ℝ)| ^ ((1 : ℝ) / n)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a228548_c2
