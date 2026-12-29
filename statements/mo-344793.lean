import Mathlib

namespace OMA.S_mo_344793

/-- 无标记的亏格 3 稳定对偶图，至少有一条边且无桥，对应 Δ₀ ∖ Δ₁ 的图类型。
每条边的两个半边由 Bool 标号。顶点权为 2g(v) - 2 + val(v)，故总权为 4。
对任意顶点子集，其权与割边数同奇偶（内部边计两次）。反过来对单点应用
此条件，配合度数上界，即可恢复非负整数亏格。 -/
structure StableGraph where
  V : Type
  E : Type
  [vertices : Fintype V]
  [edges : Fintype E]
  [decV : DecidableEq V]
  hasEdge : Nonempty E
  tip : E → Bool → V
  weight : V → ℕ
  stable : ∀ v, 0 < weight v
  genus : ∑ v, weight v = 4
  degree : ∀ v, (Finset.univ.filter fun h : E × Bool => tip h.1 h.2 = v).card ≤ weight v + 2
  parity : ∀ s : V → Bool,
    (∑ v, if s v then weight v else 0) % 2 =
      (Finset.univ.filter fun e => s (tip e false) ≠ s (tip e true)).card % 2
  noBridge : ∀ (e : E) (s : V → Bool),
    (∀ i, i ≠ e → s (tip i false) = s (tip i true)) → ∀ v w, s v = s w

instance (X : StableGraph) : Fintype X.V := X.vertices
instance (X : StableGraph) : Fintype X.E := X.edges
instance (X : StableGraph) : DecidableEq X.V := X.decV

/-- 收缩保留的边反向嵌入，可交换两个半边。被收缩边的连通分支恰为顶点映射
的纤维，用在被收缩边上取常值的二着色刻画。纤维上的权相加。 -/
structure Contraction (X Y : StableGraph) where
  vertex : X.V → Y.V
  keep : Y.E → X.E
  injective : Function.Injective keep
  flip : Y.E → Bool
  incidence : ∀ i b, vertex (X.tip (keep i) (b ^^ flip i)) = Y.tip i b
  collapse : ∀ e, (∀ i, keep i ≠ e) → vertex (X.tip e false) = vertex (X.tip e true)
  connected : ∀ s : X.V → Bool,
    (∀ e, (∀ i, keep i ≠ e) → s (X.tip e false) = s (X.tip e true)) →
    ∀ v w, vertex v = vertex w → s v = s w
  volume : ∀ w, (∑ v, if vertex v = w then X.weight v else 0) = Y.weight w

/-- 稳定图收缩范畴上的群值 1-余循环都是余边界。这里直接写出复合的三个
坐标，以包含自同构和不同收缩次序之间的关系。结论只涉及对偶图的闭路。 -/
theorem main :
    ∀ (G : Type) [Group G] (c : ∀ {X Y : StableGraph}, Contraction X Y → G),
      (∀ {X Y Z : StableGraph} (f : Contraction X Y) (g : Contraction Y Z)
        (h : Contraction X Z), h.vertex = g.vertex ∘ f.vertex →
        h.keep = f.keep ∘ g.keep → (∀ i, h.flip i = (g.flip i ^^ f.flip (g.keep i))) →
        c h = c f * c g) →
      ∃ p : StableGraph → G, ∀ {X Y : StableGraph} (f : Contraction X Y),
        c f = p X * (p Y)⁻¹ := by sorry

end OMA.S_mo_344793
