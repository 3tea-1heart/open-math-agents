import Mathlib

namespace OMA.S_mo_147224

noncomputable section

/-- 实乘法群的指数映射。 -/
def expUnit (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_pos t).ne'

/-- 无穷处特征与代数权 m 的对偶张量积。 -/
def twist (χ : ℝˣ →* ℂ) (m : ℤ) : ℝˣ →* ℂ where
  toFun x := χ x / ((x : ℝ) : ℂ) ^ m
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, Units.val_mul, Complex.ofReal_mul, mul_zpow, div_mul_div_comm]

/-- 对 GL₁(ℝ) 的有限 K，伴随作用平凡，故相对 Lie 代数的零次和一次
上链均可由系数的 K 不变向量表示。一次上链在 Lie 代数的基元 1 处取值。 -/
def cochains (τ : ℝˣ →* ℂ) (K : Subgroup ℝˣ) : Submodule ℂ ℂ :=
  Representation.invariants
    ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (τ.comp K.subtype) :
      Representation ℂ K ℂ)

/-- 该两项复形的唯一微分，由指数曲线在零点的导数给出。 -/
def differential (τ : ℝˣ →* ℂ) (K : Subgroup ℝˣ) :
    Module.End ℂ (cochains τ K) :=
  deriv (fun t => τ (expUnit t)) 0 • LinearMap.id

open Classical in
/-- GL₁ 的实无穷处分量的上同调判据。取 K ≤ O(1)，分别用核与余核
计算 H⁰ 和 H¹。取整个 O(1) 时特征必须等于代数特征 x ↦ x^m，
取单位连通分支时仅需在正实数上一致。 -/
theorem main :
    ∀ (χ : ℝˣ →* ℂ), DifferentiableAt ℝ (fun t => χ (expUnit t)) 0 →
    ∀ (m : ℤ) (K : Subgroup ℝˣ), (∀ k ∈ K, k = 1 ∨ k = -1) →
    let τ := twist χ m
    let d := differential τ K
    let b : ℕ := if ∀ x : ℝˣ, 0 < (x : ℝ) ∨ (-1 : ℝˣ) ∈ K →
        χ x = ((x : ℝ) : ℂ) ^ m then 1 else 0
    Module.finrank ℂ (LinearMap.ker d) = b ∧
      Module.finrank ℂ ((cochains τ K) ⧸ LinearMap.range d) = b := by sorry

end

end OMA.S_mo_147224
