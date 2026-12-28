-- corrects: arxiv-2012.13070
import Mathlib

/-!
# Do all locally finite connected graphs admit an extensive tree-decomposition?

Source: Bowler, Elbracht, Erde, Gollin, Heuer, Pitz, Teegen, *Ubiquity in graphs III: Ubiquity of
locally finite graphs with extensive tree-decompositions*, https://arxiv.org/abs/2012.13070 (v2),
Question 5.15: "Do all locally finite connected graphs admit an extensive tree-decomposition?"
(also §1: "It remains an open question whether every locally finite graph has an extensive
tree-decomposition"). By Theorem 4.6 a positive answer proves Andreae's Ubiquity Conjecture.

Correction (second reading): the previous version stated Conjecture 9.1 (locally finite connected
graphs whose blocks are all finite are ubiquitous), a different question; no tree-decomposition
appeared. This version states Question 5.15, in the direction of a positive answer (a locally
finite connected graph with no extensive tree-decomposition disproves it). The definitions of the
previous version (blocks, disjoint minor models) are no longer used and are dropped.
Third reading: the paper writes the separator-deleted graph with an overline, `\overline{G[B]}`
(Def. 3.21, p. 14-15; Def. 4.1, p. 16), and Def. 4.3 asks for a witness
"W ⊆ G[B(e')] which is an inflated copy of \overline{G[B(e)]}": only the copied graph has its
separator edges deleted; `W` lies in the plain induced subgraph `G[B(e')]`, so it may use edges
inside `S(e')`. The previous draft put `W` inside the separator-deleted graph of `e'`; now
`W ≤ G` with all its vertices in `B(e')`. Nothing else changed.

Definitions, following §3 and §4 of the paper.
* Rays (Def. 3.1) are injective maps `R : ℕ → V` along edges; `R 0` is the initial vertex.
* Ends (Def. 3.4): two rays are equivalent when there are infinitely many disjoint paths between
  them. We use the standard equivalent form (Diestel, *Graph Theory*, §8.2): for every finite `X`
  some tails of both rays are joined by a walk avoiding `X`. "Disjoint `ω`-rays towards some end"
  is written as: all the rays are equivalent to one reference ray `ρ`.
* Tree-decompositions (Def. 3.23) over a rooted tree `T` with root `r` and parts `P t`. A node `t2`
  lies on the path `t1 T t3` iff `dist t1 t3 = dist t1 t2 + dist t2 t3` (a tree is connected, so
  `T.dist` is the path length). Def. 3.22: an edge `e` is the pair `(e⁻, e⁺)` with `e⁻` on the
  path from `r` to `e⁺`; `T_{e⁺}` is the set of nodes `t` with `e⁺` on the path from `r` to `t`.
* Def. 4.1: `A(e) = ⋃_{t ∉ T_{e⁺}} P t`, `B(e) = ⋃_{t ∈ T_{e⁺}} P t`, `S(e) = A(e) ∩ B(e)`.
  Def. 3.21: `\overline{G[B]}` is the induced graph on `B` with the edges inside the separator
  deleted (`boughGraph`); plain `G[B]` is the induced subgraph.
* Def. 3.5: an inflated copy of `\overline{G[B(e)]}` inside `G[B(e')]` is a subgraph `W` of `G`
  with vertex set
  `VW ⊆ B(e')` and a map `φ` onto the branch sets `W(v) = φ⁻¹(v) ∩ VW` (`v ∈ B(e)`), each nonempty
  and connected in `W`, with an edge of `W` between `W(v)` and `W(w)` (`v ≠ w`) iff `vw` is an edge
  of `G[B(e)]`, and that edge unique.
* Def. 4.3 (self-similar bough) and Def. 4.4 (extensive) are transcribed as written; `E(T_{e⁺})`
  is the set of edges `e'` with `e'⁻ ∈ T_{e⁺}`, and `dist(e⁻, e'⁻)` is `T.dist`.
-/

namespace OMA.S_arxiv_2012_13070_c2

variable {V τ : Type}

/-- A ray: a one-way infinite path `R 0, R 1, …` (Def. 3.1). -/
def IsRay (G : SimpleGraph V) (R : ℕ → V) : Prop :=
  Function.Injective R ∧ ∀ n, G.Adj (R n) (R (n + 1))

/-- Two rays belong to the same end: no finite set separates their tails. -/
def RaysEquiv (G : SimpleGraph V) (R S : ℕ → V) : Prop :=
  ∀ X : Finset V, ∃ i j : ℕ, (∀ k, i ≤ k → R k ∉ X) ∧ (∀ k, j ≤ k → S k ∉ X) ∧
    ∃ p : G.Walk (R i) (S j), ∀ v ∈ p.support, v ∉ X

/-- `t2` lies on the path between `t1` and `t3` in the tree `T`. -/
def OnPath (T : SimpleGraph τ) (t1 t2 t3 : τ) : Prop :=
  T.dist t1 t3 = T.dist t1 t2 + T.dist t2 t3

/-- `(a, b)` is an edge of `T` with lower vertex `a` and higher vertex `b` (Def. 3.22). -/
def IsEdge (T : SimpleGraph τ) (r : τ) (e : τ × τ) : Prop :=
  T.Adj e.1 e.2 ∧ OnPath T r e.1 e.2

/-- The node `t` lies in `T_{e⁺}`. -/
def Above (T : SimpleGraph τ) (r : τ) (e : τ × τ) (t : τ) : Prop :=
  OnPath T r e.2 t

/-- A tree-decomposition of `G` over the tree `T` (Def. 3.23). -/
def IsTreeDecomposition (G : SimpleGraph V) (T : SimpleGraph τ) (P : τ → Set V) : Prop :=
  T.IsTree ∧ (∀ v, ∃ t, v ∈ P t) ∧ (∀ x y, G.Adj x y → ∃ t, x ∈ P t ∧ y ∈ P t) ∧
    ∀ t1 t2 t3, OnPath T t1 t2 t3 → P t1 ∩ P t3 ⊆ P t2

/-- `A(e)`. -/
def sideA (T : SimpleGraph τ) (r : τ) (P : τ → Set V) (e : τ × τ) : Set V :=
  {v | ∃ t, ¬ Above T r e t ∧ v ∈ P t}

/-- The bough `B(e)`. -/
def bough (T : SimpleGraph τ) (r : τ) (P : τ → Set V) (e : τ × τ) : Set V :=
  {v | ∃ t, Above T r e t ∧ v ∈ P t}

/-- The separator `S(e) = A(e) ∩ B(e)`. -/
def sep (T : SimpleGraph τ) (r : τ) (P : τ → Set V) (e : τ × τ) : Set V :=
  sideA T r P e ∩ bough T r P e

/-- `\overline{G[B(e)]}`: edges of `G` inside `B(e)`, except those with both ends in `S(e)`. -/
def boughGraph (G : SimpleGraph V) (T : SimpleGraph τ) (r : τ) (P : τ → Set V)
    (e : τ × τ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => G.Adj x y ∧ x ∈ bough T r P e ∧ y ∈ bough T r P e ∧
    ¬ (x ∈ sep T r P e ∧ y ∈ sep T r P e)

/-- `W` (vertex set `VW`, branch map `φ`) is an inflated copy of `\overline{G[B(e)]}` inside the
plain induced subgraph `G[B(e')]` (Def. 4.3). -/
def IsWitness (G : SimpleGraph V) (T : SimpleGraph τ) (r : τ) (P : τ → Set V) (e e' : τ × τ)
    (W : SimpleGraph V) (VW : Set V) (φ : V → V) : Prop :=
  W ≤ G ∧ VW ⊆ bough T r P e' ∧
    (∀ x y, W.Adj x y → x ∈ VW ∧ y ∈ VW) ∧ (∀ x ∈ VW, φ x ∈ bough T r P e) ∧
    (∀ v ∈ bough T r P e, (W.induce {x | x ∈ VW ∧ φ x = v}).Connected) ∧
    (∀ v ∈ bough T r P e, ∀ w ∈ bough T r P e, v ≠ w →
      ((boughGraph G T r P e).Adj v w ↔
        ∃ x y, x ∈ VW ∧ y ∈ VW ∧ φ x = v ∧ φ y = w ∧ W.Adj x y)) ∧
    ∀ x y x' y', x ∈ VW → y ∈ VW → x' ∈ VW → y' ∈ VW → φ x ≠ φ y →
      W.Adj x y → W.Adj x' y' → φ x' = φ x → φ y' = φ y → x' = x ∧ y' = y

/-- The bough `B(e)` is self-similar towards some end of `G` (Def. 4.3). -/
def SelfSimilar (G : SimpleGraph V) (T : SimpleGraph τ) (r : τ) (P : τ → Set V)
    (e : τ × τ) : Prop :=
  ∃ ρ : ℕ → V, IsRay G ρ ∧ ∃ R : V → ℕ → V,
    (∀ s ∈ sep T r P e, IsRay G (R s) ∧ RaysEquiv G (R s) ρ ∧ R s 0 = s) ∧
    (∀ s ∈ sep T r P e, ∀ s' ∈ sep T r P e, s ≠ s' → ∀ i j, R s i ≠ R s' j) ∧
    ∀ n : ℕ, ∃ e' : τ × τ, IsEdge T r e' ∧ Above T r e e'.1 ∧ n ≤ T.dist e.1 e'.1 ∧
      (∀ s ∈ sep T r P e, ∃ k, R s k ∈ sep T r P e') ∧
      ∃ (W : SimpleGraph V) (VW : Set V) (φ : V → V), IsWitness G T r P e e' W VW φ ∧
        ∀ s ∈ sep T r P e, ∀ k, R s k ∈ sep T r P e' → R s k ∈ VW ∧ φ (R s k) = s

/-- An extensive tree-decomposition (Def. 4.4). -/
def IsExtensive (G : SimpleGraph V) (T : SimpleGraph τ) (r : τ) (P : τ → Set V) : Prop :=
  IsTreeDecomposition G T P ∧ (∀ t, (T.neighborSet t).Finite) ∧ (∀ t, (P t).Finite) ∧
    (∀ v, {t | v ∈ P t}.Finite) ∧ ∀ e, IsEdge T r e → SelfSimilar G T r P e

/-- Question 5.15 of arXiv:2012.13070, positive form. -/
theorem main :
    ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
      ∃ (τ : Type) (T : SimpleGraph τ) (r : τ) (P : τ → Set V), IsExtensive G T r P := by
  sorry

end OMA.S_arxiv_2012_13070_c2
