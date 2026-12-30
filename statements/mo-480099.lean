import Mathlib

namespace OMA.S_mo_480099

open AlgebraicGeometry ProfiniteGrp.ProfiniteCompletion

/-- 零循环的类映射为 `cl`。给定类群的 profinite 完备化与基本群的
拓扑交换化之间的互反同构，连续秩一复表示对应于类群上的归一化有限值
共同特征函数。闭点平移的特征值是该闭点对应的任一提升上的特征标值。 -/
theorem main :
    ∀ (X : Scheme.{0}) (A : Type) [AddCommGroup A]
      (cl : (closedPoints X →₀ ℤ) →+ A), Function.Surjective cl →
    ∀ (Γ : ProfiniteGrp.{0})
      (recip : completion (GrpCat.of (Multiplicative A)) ≃ₜ* TopologicalAbelianization Γ),
    ∃ E : (Γ →ₜ* ℂˣ) ≃
        {f : A → ℂ // f 0 = 1 ∧ (Set.range f).Finite ∧
          ∀ x : closedPoints X, ∃ c : ℂ, ∀ D : A,
            f (cl (Finsupp.single x 1) + D) = c * f D},
      ∀ (χ : Γ →ₜ* ℂˣ) (x : closedPoints X) (g : Γ),
        (QuotientGroup.mk g : TopologicalAbelianization Γ) =
          recip (etaFn (GrpCat.of (Multiplicative A))
            (Multiplicative.ofAdd (cl (Finsupp.single x 1)))) →
        ∀ D : A, (E χ).val (cl (Finsupp.single x 1) + D) = (χ g : ℂ) * (E χ).val D := by sorry

end OMA.S_mo_480099
