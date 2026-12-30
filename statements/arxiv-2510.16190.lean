import Mathlib

namespace OMA.S_arxiv_2510_16190

/-- 八字结标准四交叉投影的带长障碍。以 0 为起始编号，
沿中心线依次访问 0,3,2,0,1,2,3,1,0（末项闭合）。
只要求连接 3 与 2 的两条弧的内部互不相交，无需规定上下穿信息。
若各交叉点处半径为半带宽的开圆盘互不相交，则带长比严格超过
7 + √3。带长比至多为 8 时，必有两个交叉点满足下述更强的距离限制。 -/
theorem main :
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : Fin 9 → ℝ)
      (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) (w : ℝ),
      0 < w →
      StrictMono t →
      ContinuousOn γ (Set.Icc (t 0) (t 8)) →
      BoundedVariationOn γ (Set.Icc (t 0) (t 8)) →
      (∀ i : Fin 9, γ (t i) = p (![0, 3, 2, 0, 1, 2, 3, 1, 0] i)) →
      Disjoint (γ '' Set.Ioo (t 1) (t 2)) (γ '' Set.Ioo (t 5) (t 6)) →
      let rib := (eVariationOn γ (Set.Icc (t 0) (t 8))).toReal / w
      ((∀ i j : Fin 4, i ≠ j →
        Disjoint (Metric.ball (p i) (w / 2)) (Metric.ball (p j) (w / 2))) →
        7 + Real.sqrt 3 < rib) ∧
      (rib ≤ 8 → ∃ i j : Fin 4, i ≠ j ∧ dist (p i) (p j) < 8 * w / (7 + Real.sqrt 3)) := by sorry

end OMA.S_arxiv_2510_16190
