import Mathlib

namespace OMA.S_mo_237707

open scoped unitInterval

/-- FitzHugh–Nagumo 相位初始化的拓扑障碍。F 是三维空间中的场对 (u,v)，
m(t,·) 是随时间移动的闭路。初始相位沿这条闭路的总增量非零。
若闭路上的场连续演化且始终避开中心值，则在任意时刻 t，
每张以该闭路为边界且场在其上连续的圆盘都在内部取到中心值。
D(r,s) 将边界 r = 0 收缩到 r = 1 的一点，s 是周向参数。 -/
theorem main :
    ∀ (F : I → (Fin 3 → ℝ) → ℝ × ℝ) (m : C(I × I, Fin 3 → ℝ)) (φ : C(I, ℝ)),
      (∀ t : I, m (t, 0) = m (t, 1)) →
      (∀ s : I, F 0 (m (0, s)) =
        (2 * Real.cos (φ s) - 2 / 5, Real.sin (φ s) - 2 / 5)) →
      φ 1 ≠ φ 0 →
      Continuous (fun q : I × I => F q.1 (m q)) →
      (∀ t s : I, F t (m (t, s)) ≠ (-2 / 5, -2 / 5)) →
      ∀ (t : I) (D : C(I × I, Fin 3 → ℝ)),
        (∀ s : I, D (0, s) = m (t, s)) →
        (∀ r : I, D (r, 0) = D (r, 1)) →
        (∀ s : I, D (1, s) = D (1, 0)) →
        Continuous (F t ∘ D) →
        ∃ r s : I, 0 < r ∧ F t (D (r, s)) = (-2 / 5, -2 / 5) := by sorry

end OMA.S_mo_237707
