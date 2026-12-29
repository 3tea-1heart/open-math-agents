import Mathlib

namespace OMA.S_mo_59994

open AlgebraicGeometry CategoryTheory

/-- 闭点的系数按剩余域次数加权，允许负系数。 -/
noncomputable def divisorDegree {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (.of K)) : (closedPoints X →₀ ℤ) →+ ℤ :=
  Finsupp.weight fun x : closedPoints X => (q.residueDegree x.val : ℤ)

/-- 在删去 S 后，用支集避开 S 的除子计算最小正次数。 -/
noncomputable def divisorIndex {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (.of K)) (S : Finset (closedPoints X)) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ D : closedPoints X →₀ ℤ,
    (∀ x : S, D x.val = 0) ∧ divisorDegree q D = (n : ℤ)}

/-- 可在同一仿射开集内有限个 DVR 闭点上同时指定有理函数的阶。
若主除子具有有限支集且次数为零，则删去这些点不改变曲线的指数。 -/
theorem main :
    ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
      (S : Finset (closedPoints X)) (U : X.Opens), IsAffineOpen U →
      (∀ x : S, x.val.val ∈ U) →
      (∀ x : S, IsDiscreteValuationRing (X.presheaf.stalk x.val.val)) →
      (∀ m : S → ℤ, ∃ f : X.functionField, f ≠ 0 ∧
        ∀ x : S, Scheme.ord f x.val.val = m x) ∧
      (∀ {K : Type} [Field K] (q : X ⟶ Spec (.of K)),
        (∀ f : X.functionField, f ≠ 0 → ∃ P : closedPoints X →₀ ℤ,
          (∀ x, P x = Scheme.ord f x.val) ∧ divisorDegree q P = 0) →
        divisorIndex q S = divisorIndex q ∅) := by sorry

end OMA.S_mo_59994
