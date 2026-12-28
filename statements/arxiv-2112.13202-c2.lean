-- corrects: arxiv-2112.13202
import Mathlib

/-!
# Shift-monotone graphs and the extremal graph for a forbidden linear forest

Source: https://arxiv.org/abs/2112.13202 (Huang and Qian), Problem 3.3
Credit: @yhay81

Problem 3.3: let `J` be a graph such that the number of `J`'s in any graph `G` does not decrease by a
shifting operation on `G`. Is the extremal graph for `ex(n, J, F)` isomorphic to `G_F(n)` for any linear
forest `F`? The theorem below states the affirmative answer: for large `n`, every `F`-free graph on `n`
vertices with the most copies of `J` is isomorphic to `G_F(n)`.

The former edition admitted graphs `J` of which `G_F(n)` contains no copy at all, and its answer rested on
such a pair (`J` a triangle, `F` two disjoint edges). Here `G_F(n)` is required to contain a copy of `J`, as
the reviews of that edition suggested, and `J` is required to have an edge (without an edge, all graphs on
`n` vertices contain equally many copies). These two hypotheses are not in the source. They only weaken the
statement, so a refutation of it also refutes the affirmative answer without them.

Conventions. The copies of `J` in `G` are the subgraphs of `G` isomorphic to `J` (`SimpleGraph.copyCount`).
`P_k` is the path on `k` vertices and `F` is the disjoint union of `P_{k_1}, ..., P_{k_t}` with `t ≥ 1`. As in
Theorem 1.1 of the source, `n` is sufficiently large and all `k_i ≥ 2`, so `F` has no isolated vertices. With
`h = ∑ ⌊k_i / 2⌋ - 1`, the graph `G_F(n)` is the join of `K_h` and a graph `R` on the other `n - h` vertices: if
all `k_i = 3`, `R` is a matching that misses at most one vertex; otherwise `R` is a single edge with isolated
vertices if all `k_i` are odd, and has no edge if some `k_i` is even.

The statement is false. The refutation takes `J = K_4` and `F = 2 P_5`. Then `G_F(n)` is the join of `K_3`
with the union of one edge and `n - 5` isolated vertices, and it has `n` copies of `K_4`. For `n = 4 m + 1`
the join of one vertex with `m` disjoint copies of `K_4` contains no `2 P_5`, since each `P_5` in it uses the
central vertex, and it has `5 m` copies of `K_4`.
-/

namespace OMA.S_arxiv_2112_13202_c2

open SimpleGraph

/-- The image `S_ij(e)` of an edge `e` of `G`: replace `j` by `i` if `j ∈ e`, `i ∉ e` and the resulting
pair is not yet an edge of `G`; otherwise keep `e`. -/
noncomputable def shiftEdge {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) (e : Sym2 (Fin n)) :
    Sym2 (Fin n) :=
  open Classical in
  if j ∈ e ∧ i ∉ e ∧ e.map (Equiv.swap i j) ∉ G.edgeSet then e.map (Equiv.swap i j) else e

/-- The shifted graph `S_ij(G)`, with edge set `{S_ij(e) : e ∈ E(G)}`. -/
noncomputable def shift {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (shiftEdge G i j '' G.edgeSet)

/-- No shifting operation on any graph decreases the number of copies of `J`. -/
def ShiftMonotone {m : ℕ} (J : SimpleGraph (Fin m)) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i j : Fin n), i < j →
    G.copyCount J ≤ (shift G i j).copyCount J

/-- The disjoint union of the paths on `k a` vertices, `a : Fin t`. -/
def linearForest {t : ℕ} (k : Fin t → ℕ) : SimpleGraph (Σ a, Fin (k a)) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∧ x.2.val + 1 = y.2.val

/-- The graph `G_F(n)` for the linear forest `F` with path orders `k`; the vertices below `h` form `K_h`. -/
def extremalCandidate {t : ℕ} (k : Fin t → ℕ) (n : ℕ) : SimpleGraph (Fin n) :=
  let h := (∑ a, k a / 2) - 1
  SimpleGraph.fromRel fun x y =>
    x.val < h ∨
    ((∀ a, k a = 3) ∧ h ≤ x.val ∧ Even (x.val - h) ∧ y.val = x.val + 1) ∨
    ((¬ ∀ a, k a = 3) ∧ (∀ a, Odd (k a)) ∧ x.val = h ∧ y.val = h + 1)

/-- `G` attains `ex(n, J, F)`: it is `F`-free and has the most copies of `J` among such graphs. -/
def AttainsEx {m n : ℕ} {V : Type} (J : SimpleGraph (Fin m)) (F : SimpleGraph V)
    (G : SimpleGraph (Fin n)) : Prop :=
  F.Free G ∧ ∀ G' : SimpleGraph (Fin n), F.Free G' → G'.copyCount J ≤ G.copyCount J

theorem main : ∀ (m : ℕ) (J : SimpleGraph (Fin m)), J ≠ ⊥ → ShiftMonotone J →
    ∀ (t : ℕ) (k : Fin t → ℕ), 0 < t → (∀ a, 2 ≤ k a) →
    ∃ N : ℕ, ∀ n ≥ N, J.IsContained (extremalCandidate k n) →
      ∀ G : SimpleGraph (Fin n), AttainsEx J (linearForest k) G →
        Nonempty (G ≃g extremalCandidate k n) := by
  sorry

end OMA.S_arxiv_2112_13202_c2
