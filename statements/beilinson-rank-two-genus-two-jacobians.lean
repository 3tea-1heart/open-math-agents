import Mathlib

/-!
# 秩二 Beilinson 猜想的行列式判据

原题 https://lefttosolve.com/p/beilinson-rank-two-genus-two-jacobians

取 Néron–Severi 群有理化后为一维的情形，选定生成元，写全空间为 H × ℚ。
H 表示整动机上同调的有理向量空间，D 表示实 Deligne 空间，θ 是行列式线上的
周期同构所给的交替形式。这里只证明这些数据的判据，不假设 H 有限维。
-/

namespace OMA.S_beilinson_rank_two_genus_two_jacobians

open Filter Module Submodule
open scoped Topology

/-- 对一个三元组及其在生成集上的单列替换检验周期公式，配合有理单射性，
等价于维数、实秩、独立的代数方向及对所有有理基的行列式公式。 -/
theorem main :
    ∀ L : ℂ → ℂ, analyticOrderAt L 1 = 2 →
    ∃ c : ℂ, Tendsto (fun s : ℂ => L s / (s - 1)^2) (𝓝[≠] 1) (𝓝 c) ∧ c ≠ 0 ∧
    ∀ (H : Type) [AddCommGroup H] [Module ℚ H]
      (D : Type) [AddCommGroup D] [Module ℝ D] [Module ℚ D] [IsScalarTower ℚ ℝ D],
      finrank ℝ D = 3 →
    ∀ (r : (H × ℚ) →ₗ[ℚ] D) (θ : AlternatingMap ℝ D ℝ (Fin 3)),
      θ ≠ 0 →
    ∀ S : Set (H × ℚ), span ℚ S = ⊤ →
      let P := fun v : Fin 3 → H × ℚ => (θ (r ∘ v) : ℂ)
      let W := span ℝ (Set.range fun x : H => r (x, 0))
      (Function.Injective r ∧
        ∃ v : Fin 3 → H × ℚ, (∃ q : ℚ, q ≠ 0 ∧ P v = (q : ℂ) * c) ∧
          ∀ i : Fin 3, ∀ z ∈ S, ∃ a : ℚ, P (Function.update v i z) = (a : ℂ) * c) ↔
      (finrank ℚ H = 2 ∧ span ℝ (Set.range r) = ⊤ ∧ finrank ℝ W = 2 ∧
        r (0, 1) ∉ W ∧
        ∀ b : Basis (Fin 3) ℚ (H × ℚ), ∃ q : ℚ, q ≠ 0 ∧ P b = (q : ℂ) * c) := by sorry

end OMA.S_beilinson_rank_two_genus_two_jacobians
