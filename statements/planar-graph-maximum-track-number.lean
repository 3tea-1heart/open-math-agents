import Mathlib

/-!
# 平面图最大轨道数的下界

原题 https://lefttosolve.com/p/planar-graph-maximum-track-number

用双页嵌入给出平面性证书。下界构造来自 Dujmović–Pór–Wood
(arXiv:cs/0407033, Lemma 24) 和 Pupyrev (arXiv:1910.14153, Theorem 3)。
-/

namespace OMA.S_planar_graph_maximum_track_number

/-- 顶点依次放在书脊上，每条边画在两个半平面之一。
只对按书脊顺序写出的边取页码，同页两条边的端点不得交替。 -/
def HasTwoPageEmbedding {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℕ) (page : V → V → Bool), Function.Injective pos ∧
    ∀ a b c d, G.Adj a b → G.Adj c d →
      pos a < pos c → pos c < pos b → pos b < pos d → page a b ≠ page c d

/-- 至多 k 条轨道。轨道是独立集，轨内位置互异，两条边不能反序。 -/
def HasTrackLayout {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (track : V → Fin k) (pos : V → ℕ),
    (∀ a b, G.Adj a b → track a ≠ track b) ∧
    (∀ a b, track a = track b → pos a = pos b → a = b) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d →
      track a = track c → track b = track d → pos a < pos c → pos b ≤ pos d

/-- 一个有双页嵌入的有限简单图，其轨道数恰为 8。 -/
theorem main :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ HasTwoPageEmbedding G ∧
      IsLeast {k : ℕ | HasTrackLayout G k} 8 := by sorry

end OMA.S_planar_graph_maximum_track_number
