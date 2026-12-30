import Mathlib

/-!
# 平面图的队列数上界所用的分层划分引理

原题 https://lefttosolve.com/p/planar-graph-maximum-queue-number
部分结果对应 Dujmović 等人的《Planar Graphs Have Bounded Queue-Number》引理 8。
-/

namespace OMA.S_planar_graph_maximum_queue_number

/-- 顶点按互异的自然数位置排序。每条无向边只取从左到右的方向，
其队列编号小于 q，且严格嵌套的两条边必须分属不同的队列。 -/
def HasQueueLayout {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ pos : V → ℕ, Function.Injective pos ∧
  ∃ color : V → V → ℕ,
    (∀ a b, G.Adj a b → pos a < pos b → color a b < q) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d →
      pos a < pos c → pos c < pos d → pos d < pos b → color a b ≠ color c d)

/-- 若 G 有分层宽度至多为 ℓ 的 H-划分，且 H 可用 q 个队列布局，
则 G 至多需要 3ℓq + ⌊3ℓ/2⌋ 个队列。邻接关系对称，故层差至多为一。 -/
theorem main :
    ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      (q ℓ : ℕ) (layer : V → ℕ) (bag : V → W),
      HasQueueLayout H q →
      (∀ a b, G.Adj a b → layer a ≤ layer b + 1) →
      (∀ a b, G.Adj a b → bag a = bag b ∨ H.Adj (bag a) (bag b)) →
      (∀ i w, Nat.card {v : V // layer v = i ∧ bag v = w} ≤ ℓ) →
      HasQueueLayout G (3 * ℓ * q + 3 * ℓ / 2) := by sorry

end OMA.S_planar_graph_maximum_queue_number
