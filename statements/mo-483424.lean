import Mathlib

namespace OMA.S_mo_483424

open scoped UpperHalfPlane MatrixGroups Topology
open Laplacian

/-- 覆盖投影的甲板变换由给定的表示实现。 -/
def Uniformizes {Γ X : Type} [Group Γ] [TopologicalSpace X]
    (σ : Γ →* SL(2, ℝ)) (p : ℍ → X) : Prop :=
  letI := MulAction.compHom ℍ σ
  IsQuotientCoveringMap p Γ

/-- 两个标记下的对角作用，轨道空间是以 ℍ 为纤维的关联丛。 -/
noncomputable abbrev diagonal {Γ : Type} [Group Γ] (σ ρ : Γ →* SL(2, ℝ)) :
    MulAction Γ (ℍ × ℍ) where
  smul g a := (σ g • a.1, ρ g • a.2)
  one_smul a := by
    change (σ 1 • a.1, ρ 1 • a.2) = a
    simp
  mul_smul g h a := by
    change (σ (g * h) • a.1, ρ (g * h) • a.2) =
      (σ g • σ h • a.1, ρ g • ρ h • a.2)
    simp [mul_smul]

noncomputable abbrev bundleRel {Γ : Type} [Group Γ] (σ ρ : Γ →* SL(2, ℝ)) : Setoid (ℍ × ℍ) :=
  letI := diagonal σ ρ
  MulAction.orbitRel Γ (ℍ × ℍ)

/-- 在源的共形坐标中，靶度量为 |dw|² / (Im w)² 的调和映射方程。
    两个实方向导数的平方均按复数乘法计算。 -/
def HyperbolicHarmonicAt (u : ℍ → ℍ) (z : ℍ) : Prop :=
  let w : ℂ → ℂ := fun t => (u (UpperHalfPlane.ofComplex t) : ℂ)
  let D := fderiv ℝ w (z : ℂ)
  ContDiffAt ℝ 2 w (z : ℂ) ∧
    ((w z).im : ℂ) * (Δ w) z + Complex.I * ((D 1)^2 + (D Complex.I)^2) = 0

/-- 截面唯一确定等变提升及其下降映射。截面的局部纤维坐标、提升和下降映射
    在相应覆盖坐标中满足同一个调和映射方程。 -/
theorem main :
    ∀ (Γ X Y : Type) [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
      (σ ρ : Γ →* SL(2, ℝ)) (p : ℍ → X) (q : ℍ → Y),
      Uniformizes σ p → Uniformizes ρ q →
      ∀ s : C(X, Quotient (bundleRel σ ρ)),
      (∀ (x : X) (z w : ℍ), s x = Quotient.mk (bundleRel σ ρ) (z, w) → p z = x) →
      ∃! F : C(ℍ, ℍ) × C(X, Y),
        (∀ z, s (p z) = Quotient.mk (bundleRel σ ρ) (z, F.1 z)) ∧
        (∀ (g : Γ) z, F.1 (σ g • z) = ρ g • F.1 z) ∧
        (∀ z, F.2 (p z) = q (F.1 z)) ∧
        (∀ z, (∃ v : ℍ → ℍ, HyperbolicHarmonicAt v z ∧
          ∀ᶠ t in 𝓝 z, s (p t) = Quotient.mk (bundleRel σ ρ) (t, v t)) ↔
          HyperbolicHarmonicAt F.1 z) ∧
        ∀ z, ∃ e : OpenPartialHomeomorph ℍ Y, F.1 z ∈ e.source ∧ q = e ∧
          (HyperbolicHarmonicAt F.1 z ↔ HyperbolicHarmonicAt (e.symm ∘ F.2 ∘ p) z) := by sorry

end OMA.S_mo_483424
