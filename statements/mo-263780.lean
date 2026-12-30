import Mathlib

namespace OMA.S_mo_263780

open NumberField

/-- 数域整数环上权一单位调节映射的实线性像。每个无穷位只取一个坐标，
重数留到计算算术次数时计入。 -/
noncomputable def unitRegulator (K : Type) [Field K] [NumberField K] :
    Submodule ℝ (InfinitePlace K → ℝ) :=
  Submodule.span ℝ (Set.range fun u : (𝓞 K)ˣ =>
    fun v : InfinitePlace K => Real.log (v (u : K)))

/-- 实混合 Tate 扩张 0 → ℝ(1) → E → ℝ(0) → 0 的带标架同构。
在 ℂ² 上取实形式 ℝ × iℝ，权 −2 的子空间为第二轴。
参数 z 指定 F⁰ = ℂ(1,z)，其中 (1,z) 是 F⁰ 中唯一投到 1 的向量。 -/
def SameTateExtension (z w : ℂ) : Prop :=
  ∃ e : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ),
    (∀ b : ℂ, e (0, b) = (0, b)) ∧
    (∀ p, (e p).1 = p.1) ∧
    (∀ p, ((e p).1.im = 0 ∧ (e p).2.re = 0) ↔ (p.1.im = 0 ∧ p.2.re = 0)) ∧
    e (1, z) = (1, w)

/-- Spec 𝓞_K 上实系数 Arakelov 长正合列在 (2,1) 次的调节映射余核。
算术次数将此余核同构到 ℝ。两族混合 Tate 扩张的次数相同，当且仅当
加上单位对数的一个实线性组合后，逐处得到同构的扩张。 -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      (∃ deg : ((InfinitePlace K → ℝ) ⧸ unitRegulator K) ≃ₗ[ℝ] ℝ,
        ∀ x : InfinitePlace K → ℝ,
          deg ((unitRegulator K).mkQ x) = ∑ v : InfinitePlace K, (v.mult : ℝ) * x v) ∧
      ∀ z w : InfinitePlace K → ℂ,
        (∑ v : InfinitePlace K, (v.mult : ℝ) * (z v).re) =
          (∑ v : InfinitePlace K, (v.mult : ℝ) * (w v).re) ↔
          ∃ r ∈ unitRegulator K, ∀ v, SameTateExtension (z v) (w v + (r v : ℂ)) := by sorry

end OMA.S_mo_263780
