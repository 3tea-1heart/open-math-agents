import Mathlib

namespace OMA.S_mo_295036

open Matrix

/-- 按收缩指数的顺序排列基，双曲 Hermitian 型配对首尾两个坐标及中间两个坐标。 -/
def J (R : Type) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Fin.revPerm.permMatrix R

/-- 整对角矩阵，其初等因子为四个指定的 p 幂。 -/
def pDiag (R : Type) [CommRing R] (p : ℕ) (a : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) R :=
  diagonal fun i => (p : R) ^ a i

/-- GU(2,2) 的局部相似条件。分裂时共轭交换两个分量，可独立选择第二个整矩阵 H。
惰性时取 R 为二次非分歧扩张的整数环，σ 为共轭。即使允许左右任意可逆整基变换，
指数仍须成对互补。后一个判据对任意有限忠实的整域扩张和代数自同构都成立。 -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R]
      [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [FaithfulSMul ℤ_[p] R]
      (σ : R ≃ₐ[ℤ_[p]] R) (a : Fin 4 → ℕ), Monotone a →
      ∀ (m : ℕ) (u : ℤ_[p]ˣ),
      let μ := (p : ℤ_[p]) ^ m * (u : ℤ_[p])
      ((∃ H : Matrix (Fin 4) (Fin 4) ℤ_[p],
          Hᵀ * J ℤ_[p] * pDiag ℤ_[p] p a = μ • J ℤ_[p]) ↔ a 3 ≤ m) ∧
      ((∃ L V : Matrix (Fin 4) (Fin 4) R, IsUnit L ∧ IsUnit V ∧
          let g := L * pDiag R p a * V
          (σ.mapMatrix g)ᵀ * J R * g = algebraMap ℤ_[p] R μ • J R) ↔
        a 0 + a 3 = m ∧ a 1 + a 2 = m) := by sorry

end OMA.S_mo_295036
