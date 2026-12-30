import Mathlib

namespace OMA.S_generalized_monodromy_conjecture_ideals

open Polynomial

/-- 主化公式中的局部拓扑 ζ 函数。χ J 为开层与原点纤维之交的 Euler 特征。 -/
noncomputable def topologicalZeta {r : ℕ} (N ν : Fin r → ℕ)
    (χ : Finset (Fin r) → ℤ) : ℂ → ℂ :=
  ∑ J : Finset (Fin r), (fun _ : ℂ => (χ J : ℂ)) *
    ∏ j ∈ J, (fun s : ℂ => (ν j : ℂ) + (N j : ℂ) * s)⁻¹

/-- 将 A'Campo 公式改写为首一多项式等式时，正、负指数分别给出这样的乘积。 -/
noncomputable def factorProduct {r : ℕ} (N a : Fin r → ℕ) : ℂ[X] :=
  ∏ j, (X ^ N j - 1 : ℂ[X]) ^ a j

/-- 极点的层与阶数限制，以及逐点的单值特征值判据。
在爆破上的任一点，b 是各开除子与该点纤维之交的 Euler 特征，
A、B 分别表示偶次与奇次上同调上的单值算子。假设 Van Proeyen–Veys
定理 3.2 的特征多项式等式，计算重数之差，并由符号确定出现特征值的奇偶性。 -/
theorem main :
    ∀ (r : ℕ) (N ν : Fin r → ℕ) (χ : Finset (Fin r) → ℤ),
    (∀ j, 0 < N j) →
    ∀ s : ℂ, meromorphicOrderAt (topologicalZeta N ν χ) s < 0 →
    ∃ (J : Finset (Fin r)) (i : Fin r), χ J ≠ 0 ∧ i ∈ J ∧
      s = -(ν i : ℂ) / (N i : ℂ) ∧
      (↑(-((J.filter fun j => s = -(ν j : ℂ) / (N j : ℂ)).card : ℤ)) : WithTop ℤ) ≤
        meromorphicOrderAt (topologicalZeta N ν χ) s ∧
      ∀ (b : Fin r → ℤ) (p q : ℕ)
        (A : Module.End ℂ (Fin p → ℂ)) (B : Module.End ℂ (Fin q → ℂ)),
        A.charpoly * factorProduct N (fun j => (-b j).toNat) =
          B.charpoly * factorProduct N (fun j => (b j).toNat) →
        let z := Complex.exp (2 * Real.pi * Complex.I * s)
        let c := ∑ j, if N i ∣ ν i * N j then b j else 0
        (rootMultiplicity z A.charpoly : ℤ) - (rootMultiplicity z B.charpoly : ℤ) = c ∧
        (0 < c → A.HasEigenvalue z) ∧ (c < 0 → B.HasEigenvalue z) := by sorry

end OMA.S_generalized_monodromy_conjecture_ideals
