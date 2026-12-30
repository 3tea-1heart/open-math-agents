import Mathlib

namespace OMA.S_mo_95242

open scoped Topology

/-- 在热带环面 ℝⁿ 上，指数向量 m 对应的 Laurent 单项式。 -/
noncomputable def monomial {n : ℕ} (c : (Fin n → ℤ) → ℝ) (m : Fin n → ℤ)
    (x : Fin n → ℝ) : ℝ :=
  c m + ∑ i, (m i : ℝ) * x i

/-- 采用 max-plus 约定，s 是非空有限支集。 -/
noncomputable def polynomial {n : ℕ} (s : Finset (Fin n → ℤ)) (hs : s.Nonempty)
    (c : (Fin n → ℤ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  s.sup' hs (fun m => monomial c m x)

/-- 热带超曲面的补集，即最大项唯一的点集。 -/
def regular {n : ℕ} (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∃ m ∈ s, ∀ k ∈ s, k ≠ m → monomial c k x < monomial c m x}

/-- 开热带修改的支集。沿热带超曲面给函数图像添上向下的竖直射线。 -/
def modification {n : ℕ} (s : Finset (Fin n → ℤ)) (hs : s.Nonempty)
    (c : (Fin n → ℤ) → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.2 = polynomial s hs c p.1 ∨
    p.2 < polynomial s hs c p.1 ∧ p.1 ∉ regular s c}

/-- 在底空间的稠密开集上，投影局部有整斜率仿射逆。
投影能在修改后空间的稠密开集上单射，当且仅当支集为单点。 -/
theorem main :
    ∀ (n : ℕ) (s : Finset (Fin n → ℤ)) (hs : s.Nonempty) (c : (Fin n → ℤ) → ℝ),
      IsOpen (regular s c) ∧ Dense (regular s c) ∧
      (∀ x ∈ regular s c, ∃ m ∈ s, ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
        (y, t) ∈ modification s hs c ↔ t = monomial c m y) ∧
      ((∃ V : Set (modification s hs c), IsOpen V ∧ Dense V ∧
        Set.InjOn (fun p => p.val.1) V) ↔ s.card = 1) := by sorry

end OMA.S_mo_95242
