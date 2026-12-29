import Mathlib

namespace OMA.S_mo_220235

open scoped TensorProduct

/-- 将有理张量的两个因子分别复化，泛函按标量扩张延拓。 -/
noncomputable def complexify {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    (Module.Dual ℚ V ⊗[ℚ] W) →ₗ[ℚ]
      (Module.Dual ℂ (ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) :=
  (TensorProduct.mapOfCompatibleSMul ℂ ℚ ℚ _ _).comp
    (TensorProduct.map (Module.Dual.baseChange ℂ) (TensorProduct.mk ℚ ℂ W 1))

/-- 对偶分量的双次数取负，故 (0,0) 分量由同型的对偶因子和目标因子张成。 -/
def typeZero {U T : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]
    (P : ℤ × ℤ → Submodule ℂ U) (Q : ℤ × ℤ → Submodule ℂ T) :
    Submodule ℂ (Module.Dual ℂ U ⊗[ℂ] T) :=
  Submodule.span ℂ {t | ∃ (a : ℤ × ℤ) (φ : Module.Dual ℂ U) (y : T),
    (∀ b, b ≠ a → ∀ x ∈ P b, φ x = 0) ∧ y ∈ Q a ∧ t = φ ⊗ₜ[ℂ] y}

/-- 有理线性映射在复化后保持每个 Hodge 分量。 -/
def preserves {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (P : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (Q : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] W))
    (f : V →ₗ[ℚ] W) : Prop :=
  ∀ a, ∀ x ∈ P a, f.baseChange ℂ x ∈ Q a

/-- Hodge 猜想与对应的线性代数环节。经对偶及 Tate 扭转后，在 Vᵛ ⊗ W 中，
有理 (0,0) 类恰好对应保持双次数的映射。对任意有理循环类映射 cl，
其像恰为这些类，等价于每个这样的映射由唯一的模同调等价的对应给出。 -/
theorem main :
    ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
      [FiniteDimensional ℚ V]
      (P : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (Q : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] W)),
    DirectSum.IsInternal P →
    (∀ t : Module.Dual ℚ V ⊗[ℚ] W,
      complexify t ∈ typeZero P Q ↔ preserves P Q (dualTensorHom ℚ V W t)) ∧
    (∀ (Z : Type) [AddCommGroup Z] [Module ℚ Z]
      (cl : Z →ₗ[ℚ] (Module.Dual ℚ V ⊗[ℚ] W)),
      (∀ t, complexify t ∈ typeZero P Q ↔ t ∈ LinearMap.range cl) ↔
      (∀ f : V →ₗ[ℚ] W, preserves P Q f ↔
        ∃! z : Z ⧸ LinearMap.ker cl, dualTensorHom ℚ V W (cl.quotKerEquivRange z).val = f)) := by sorry

end OMA.S_mo_220235
