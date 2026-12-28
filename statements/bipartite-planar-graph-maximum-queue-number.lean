import Mathlib

namespace OMA.S_bipartite_planar_graph_maximum_queue_number

/-- 顶点按互异的自然数位置排列。仅对实际存在的无向边限制队列编号。 -/
def HasQueueLayout {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (p : V → ℕ) (q : Sym2 V → ℕ), Function.Injective p ∧
    (∀ a b, G.Adj a b → q s(a, b) < k) ∧
    ∀ a b c d, G.Adj a d → G.Adj b c →
      p a < p b → p b < p c → p c < p d → q s(a, d) ≠ q s(b, c)

/-- 平面直线绘图。边的内部不含顶点，不同边的内部互不相交。 -/
def HasPlaneDrawing {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, Function.Injective p ∧
    (∀ a b, G.Adj a b → ∀ v, p v ∉ openSegment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → ∀ z,
      z ∈ openSegment ℝ (p a) (p b) → z ∈ openSegment ℝ (p c) (p d) →
      s(a, b) = s(c, d)

/-- 将三角形的每条边换成 n 条内部顶点互异的二步路。
右侧顶点 (j,t) 与除 j 外的两个左侧顶点相邻。 -/
def triangleBundle (n : ℕ) : SimpleGraph (Fin 3 ⊕ (Fin 3 × Fin n)) where
  Adj
    | .inl i, .inr u => i ≠ u.1
    | .inr u, .inl i => i ≠ u.1
    | _, _ => False
  symm := by
    constructor
    intro a b
    cases a <;> cases b <;> exact id
  loopless := by
    constructor
    intro a
    cases a <;> exact id

/-- 二分图的一侧至多有 2k 个顶点时，k 条队列足够。
当 k = 2 时，即使限于一侧仅有三个顶点的平面图，该界也可以达到。 -/
theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S T : Set V) (k : ℕ),
      G.IsBipartiteWith S T → S.ncard ≤ 2 * k → HasQueueLayout G k) ∧
    (∀ n : ℕ, 3 ≤ n →
      (triangleBundle n).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      HasPlaneDrawing (triangleBundle n) ∧
      ∀ k : ℕ, HasQueueLayout (triangleBundle n) k ↔ 2 ≤ k) := by sorry

end OMA.S_bipartite_planar_graph_maximum_queue_number
