import Mathlib

namespace OMA.S_planar_3_tree_maximum_track_number

/-- 在一个三角面内的有限叠加过程。每次插入一个新顶点，再分别处理三个新面。 -/
inductive Stacking where
  | empty
  | split (left middle right : Stacking)

/-- 插入的顶点数，不计外三角形。 -/
def Stacking.count : Stacking → ℕ
  | .empty => 0
  | .split l m r => 1 + l.count + m.count + r.count

/-- 在面 (a,b,c) 内添加的无向边。新顶点从 n 起按前序遍历连续编号，
三个子面分别替换 a、b、c，故不同子树使用互不相交的新编号。 -/
def Stacking.inside : Stacking → ℕ → ℕ → ℕ → ℕ → List (Sym2 ℕ)
  | .empty, _, _, _, _ => []
  | .split l m r, a, b, c, n =>
    [s(n, a), s(n, b), s(n, c)] ++
    l.inside n b c (n+1) ++ m.inside a n c (n+1+l.count) ++
    r.inside a b n (n+1+l.count+m.count)

/-- 从外三角形开始，按三角面细分得到的平面 3-tree。 -/
def Stacking.edges (t : Stacking) : List (Sym2 ℕ) :=
  [s(0, 1), s(1, 2), s(2, 0)] ++ t.inside 0 1 2 3

/-- 轨道是独立集，任意两条轨道之间的边不能反序。
只使用边表中的顶点。有限条轨道的线序可串接成一个全序，
故可用互异整数表示位置，未用编号可任意延拓到剩余整数。 -/
structure TrackLayout (E : List (Sym2 ℕ)) (k : ℕ) where
  col : ℕ → Fin k
  pos : ℕ → ℤ
  inj : Function.Injective pos
  proper : ∀ {u v}, s(u, v) ∈ E → col u ≠ col v
  mono : ∀ {u v x y}, s(u, v) ∈ E → s(x, y) ∈ E →
    col u = col x → col v = col y → pos u < pos x → pos v ≤ pos y

/-- 下界部分：存在一棵平面 3-tree，其轨道数至少为 8。 -/
theorem main : ∃ t : Stacking, ¬ Nonempty (TrackLayout t.edges 7) := by sorry

end OMA.S_planar_3_tree_maximum_track_number
