import Mathlib

namespace OMA.S_mo_478003

open Module
open scoped TensorProduct

/-- 奇偶符号，true 表示奇。 -/
def signed {V : Type} [AddCommGroup V] (p : Bool) (x : V) : V :=
  if p then -x else x

/-- 以普通张量配对在对偶空间上读取二元余运算。 -/
noncomputable def dualOp {K C : Type} [Field K] [AddCommGroup C] [Module K C]
    (Δ : C →ₗ[K] C ⊗[K] C) : Dual K C →ₗ[K] Dual K C →ₗ[K] Dual K C :=
  (TensorProduct.mk K (Dual K C) (Dual K C)).compr₂
    (Δ.dualMap.comp (TensorProduct.dualDistrib K C C))

/-- 带移位符号的 BV 余括号。P 是奇偶算子，D 是奇算子。 -/
noncomputable def cobracket {K C : Type} [Field K] [AddCommGroup C] [Module K C]
    (Δ : C →ₗ[K] C ⊗[K] C) (P D : C →ₗ[K] C) : C →ₗ[K] C ⊗[K] C :=
  (TensorProduct.map P LinearMap.id).comp (Δ.comp D) -
  (TensorProduct.map (P.comp D) LinearMap.id).comp Δ -
  (TensorProduct.map LinearMap.id D).comp Δ

/-- 第（2）问的奇偶分次情形。设余乘法余结合且分次余交换，奇算子平方为零。
在对偶上，七项二阶恒等式等价于上述余括号给出 Gerstenhaber 余代数结构。
余反对称、余 Leibniz 和余 Jacobi 恒等式均以对偶配对表示。 -/
theorem main :
    ∀ (K C : Type) [Field K] [CharZero K] [AddCommGroup C] [Module K C]
      (Δ : C →ₗ[K] C ⊗[K] C) (P D : C →ₗ[K] C),
      let m := dualOp Δ
      let s := P.dualMap
      let d := D.dualMap
      let b := dualOp (cobracket Δ P D)
      (∀ x, s (s x) = x) →
      (∀ x, d (d x) = 0) →
      (∀ x, s (d x) = -d (s x)) →
      (∀ x y, s (m x y) = m (s x) (s y)) →
      (∀ x y z, m (m x y) z = m x (m y z)) →
      (∀ (p q : Bool) x y, s x = signed p x → s y = signed q y →
        m x y = signed (p && q) (m y x)) →
      ((∀ (p q : Bool) x y z, s x = signed p x → s y = signed q y →
        d (m x (m y z)) =
          m (d (m x y)) z + signed p (m x (d (m y z))) +
          signed (!p && q) (m y (d (m x z))) -
          m (m (d x) y) z - signed p (m (m x (d y)) z) -
          signed (p != q) (m (m x y) (d z))) ↔
       ((∀ x y, b x y = d (m (s x) y) - m (d (s x)) y - m x (d y)) ∧
        (∀ x y, s (b x y) = -b (s x) (s y)) ∧
        (∀ (p q : Bool) x y z, s x = signed p x → s y = signed q y →
          b x y = -signed (!p && !q) (b y x) ∧
          b x (m y z) = m (b x y) z + signed (!p && q) (m y (b x z)) ∧
          b x (b y z) = b (b x y) z + signed (!p && !q) (b y (b x z))))) := by sorry

end OMA.S_mo_478003
