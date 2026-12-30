import Mathlib

/-!
# 平面凸包的直线相交查询

取仿射坐标系 F，使查询线为第一坐标等于零的直线。第二坐标给出沿线的次序。
以下结论处理一次查询的几何正确性，不涉及动态维护的时间界。

来源 https://lefttosolve.com/p/topp-12-dynamic-planar-hull-line-stabbing
-/

namespace OMA.S_topp_12_dynamic_planar_hull_line_stabbing

abbrev Point := ℝ × ℝ
abbrev Frame := Point ≃ᵃ[ℝ] Point

/-- 所有严格跨线的有向点对，负侧端点在前。 -/
def crossings (S : Set Point) (F : Frame) : Set (Point × Point) :=
  {e | e.1 ∈ S ∧ e.2 ∈ S ∧ (F e.1).1 < 0 ∧ 0 < (F e.2).1}

/-- 点对在法向坐标上的跨度。 -/
noncomputable def width (F : Frame) (e : Point × Point) : ℝ :=
  (F e.2).1 - (F e.1).1

/-- 跨线线段与查询线交点的第二坐标。 -/
noncomputable def height (F : Frame) (e : Point × Point) : ℝ :=
  ((F e.2).1 * (F e.1).2 - (F e.1).1 * (F e.2).2) / width F e

/-- 按第一坐标递增报告相交边。边的两个端点是顶点，整条线段是凸包的面。 -/
def stabbedEdges (K : Set Point) (F : Frame) : Set (Point × Point) :=
  {e | e.1 ∈ K.extremePoints ℝ ∧ e.2 ∈ K.extremePoints ℝ ∧
    (F e.1).1 < (F e.2).1 ∧ IsExtreme ℝ K (segment ℝ e.1 e.2) ∧
    ∃ z ∈ segment ℝ e.1 e.2, (F z).1 = 0}

/-- 在所有输入点对中取交点的两个极值，同高时取跨度最大的点对。
这唯一确定所求的两条边，也给出凸包在线上的整个截面。 -/
theorem main :
    ∀ (S : Set Point) (F : Frame), S.Finite →
    let K := convexHull ℝ S
    (interior K).Nonempty → (∀ v ∈ K.extremePoints ℝ, (F v).1 ≠ 0) →
    let C := crossings S F
    (C = ∅ ∧ stabbedEdges K F = ∅ ∧ ∀ z ∈ K, (F z).1 ≠ 0) ∨
    ∃ lo ∈ C, ∃ hi ∈ C,
      height F lo < height F hi ∧
      (∀ e ∈ C,
        (e ≠ lo → height F lo < height F e ∨
          (height F lo = height F e ∧ width F e < width F lo)) ∧
        (e ≠ hi → height F e < height F hi ∨
          (height F e = height F hi ∧ width F e < width F hi))) ∧
      stabbedEdges K F = {lo, hi} ∧
      ∀ t : ℝ, F.symm (0, t) ∈ K ↔ t ∈ Set.Icc (height F lo) (height F hi) := by
  sorry

end OMA.S_topp_12_dynamic_planar_hull_line_stabbing
