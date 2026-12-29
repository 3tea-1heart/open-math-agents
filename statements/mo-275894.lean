import Mathlib

namespace OMA.S_mo_275894

open MvPolynomial

noncomputable section

/-- 射影空间的 Landau–Ginzburg 镜像。在乘积等于 q 的超曲面上取坐标和。 -/
def potential (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i, X i

/-- 乘积约束及沿纤维切向量场 xᵢ∂ᵢ − x₀∂₀ 的导数组成的临界理想。 -/
def jacobiIdeal (n : ℕ) (q : ℂ) : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
  Ideal.span (insert ((∏ i, X i) - C q)
    (Set.range fun i : Fin (n + 1) =>
      X i * pderiv i (potential n) - X 0 * pderiv 0 (potential n)))

/-- 对非零参数，Jacobi 环同构于小量子上同调的多项式表示。
势函数对应 (n+1)H，临界值恰为该元素的谱，且有 n+1 个不同的值。 -/
theorem main :
    ∀ (n : ℕ) (q : ℂ), q ≠ 0 →
      let J := jacobiIdeal n q
      let P := Polynomial.X ^ (n + 1) - Polynomial.C q
      let H := AdjoinRoot.root P
      let d : ℂ := ↑(n + 1 : ℕ)
      (∃ e : (MvPolynomial (Fin (n + 1)) ℂ ⧸ J) ≃ₐ[ℂ] AdjoinRoot P,
        (∀ i, e (Ideal.Quotient.mk J (X i)) = H) ∧
        e (Ideal.Quotient.mk J (potential n)) = d • H) ∧
      (fun x => aeval x (potential n)) '' zeroLocus ℂ J = spectrum ℂ (d • H) ∧
      spectrum ℂ (d • H) = (fun z : ℂ => d * z) '' {z | z ^ (n + 1) = q} ∧
      (spectrum ℂ (d • H)).ncard = n + 1 := by sorry

end

end OMA.S_mo_275894
