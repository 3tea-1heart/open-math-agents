import Mathlib

namespace OMA.S_mo_114830

open Module
open scoped WithZero

/-- 非零有理函数的消失阶，采用乘法赋值的负对数。 -/
noncomputable def ord {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (a : K) : ℤ :=
  -WithZero.log (v a)

/-- 将有理标架的外积写在各点的局部标架中，对其消失阶求和。 -/
noncomputable def degree {K X V : Type} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (v : X → Valuation K ℤᵐ⁰) (b : Basis (Fin n) K V)
    (e : X → Basis (Fin n) K V) : ℤ :=
  ∑ᶠ x, ord (v x) ((e x).det b)

/-- 正特征下相对对偶层零次直像的一个次数判据，采用顶次 Čech 上同调的对偶模型。
对于 d+2 个仿射开集，A 是全交上的函数环，U 是各个少交一项的限制像。
于是 D 是余边界空间。R x 给出在基曲线点 x 处正则的代表元，
z x 代表局部标架 e x。假设一般点的 Hasse–Witt 行列式非零，
则对偶丛的次数非负，且其 p−1 倍等于局部 Hasse–Witt 行列式的零点总阶数。
次数为零当且仅当各处行列式都是单位。 -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (X : Type) (v : X → Valuation K ℤᵐ⁰),
    (∀ t : K, t ≠ 0 → Function.HasFiniteSupport (fun x => ord (v x) t) ∧
      (∑ᶠ x, ord (v x) t) = 0) →
    ∀ (A : Type) [CommRing A] [Algebra K A] [CharP A p]
      (d n : ℕ) (U : Fin (d + 2) → Subalgebra K A),
    let D : Submodule K A := ⨆ j, (U j).toSubmodule
    ∀ (b : Basis (Fin n) K (A ⧸ D)) (a : Fin n → A)
      (e : X → Basis (Fin n) K (A ⧸ D)) (R : X → Subring A) (z : X → Fin n → A),
    (∀ i, D.mkQ (a i) = b i) →
    b.det (fun i => D.mkQ (a i ^ p)) ≠ 0 →
    {x | e x ≠ b}.Finite →
    (∀ x i, z x i ∈ R x ∧ D.mkQ (z x i) = e x i) →
    (∀ x t, t ∈ R x → ∀ i, v x ((e x).repr (D.mkQ t) i) ≤ 1) →
    let H := fun x => (e x).det (fun i => D.mkQ (z x i ^ p))
    let deg := degree v b.dualBasis (fun x => (e x).dualBasis)
    0 ≤ deg ∧
    ((p : ℤ) - 1) * deg = ∑ᶠ x, ord (v x) (H x) ∧
    (deg = 0 ↔ ∀ x, v x (H x) = 1) := by sorry

end OMA.S_mo_114830
