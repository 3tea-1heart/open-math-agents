import Mathlib

namespace OMA.S_mo_179622

open Matrix ComplexConjugate

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- 四维欧氏空间 ℂ² 上从正半旋量到负半旋量的 Clifford 乘法。 -/
noncomputable def cliff (v : Fin 2 → ℂ) : Mat₂ :=
  !![v 0, -conj (v 1); v 1, conj (v 0)]

/-- 采用 Spinᶜ(4) = {(A,B) ∈ U(2)² | det A = det B} 的矩阵模型。
两半旋量上的过渡矩阵须与 Clifford 乘法相容。公共行列式 d 恒为 1
时，这正是向 Spin(4) = SU(2) × SU(2) 的提升。 -/
def HasSpinCLift {X : Type} [TopologicalSpace X] (g : X → Mat₂) (d : X → ℂ) : Prop :=
  ∃ A B : X → Mat₂, Continuous A ∧ Continuous B ∧ ∀ x,
    A x ∈ unitaryGroup (Fin 2) ℂ ∧ B x ∈ unitaryGroup (Fin 2) ℂ ∧
    (A x).det = d x ∧ (B x).det = d x ∧
    ∀ v : Fin 2 → ℂ, cliff (g x *ᵥ v) * A x = B x * cliff v

/-- U(2) 过渡函数总能以 det g 为公共行列式提升，其他可行的行列式
恰好相差一个连续相位的平方。对球面赤道上的两个旋转，提升条件
等价于次数的奇偶性条件。例如 (m,n) = (2,1) 时 k = 3 可行，k = 0 不可行。 -/
theorem main :
    (∀ (X : Type) [TopologicalSpace X] (g : X → Mat₂), Continuous g →
      (∀ x, g x ∈ unitaryGroup (Fin 2) ℂ) → ∀ d : X → ℂ,
      HasSpinCLift g d ↔
        ∃ u : X → ℂ, Continuous u ∧ ∀ x, u x ∈ unitary ℂ ∧ d x = u x ^ 2 * (g x).det) ∧
    (∀ m n k : ℤ,
      HasSpinCLift (fun z : Circle => !![(z : ℂ) ^ m, 0; 0, (z : ℂ) ^ n])
        (fun z => (z : ℂ) ^ k) ↔ Even (k - (m + n))) := by sorry

end OMA.S_mo_179622
