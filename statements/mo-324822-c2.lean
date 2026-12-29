-- corrects: mo-324822
import Mathlib

/-!
# Subgraph counts from powers of the adjacency matrix

Source: https://mathoverflow.net/questions/324822
Credit: @yhay81

The question: let `S` be a connected graph on `k` vertices and let `s` be the number of subgraphs `S`
in a graph `G` with `d` vertices and adjacency matrix `A`. Are there real `d × d` matrices
`Θ⁽¹⁾, …, Θ⁽ᵏ⁾`, depending only on `S`, such that `s = ∑_{i=1}^k ⟨Θ⁽ⁱ⁾, A^i⟩` for every `G`?
The statement below is this claim. The accompanying proof refutes it.

What is corrected: the former edition allowed the pattern with one vertex and no edge, and its
refutation used only that pattern. Here `2 ≤ k`, so a connected `S` has an edge.

Conventions. Graphs are simple. The `Θ⁽ⁱ⁾` are chosen before `G`; they may depend on `d`, since
they are `d × d` matrices. `⟨·, ·⟩` is the entrywise inner product. `G.copyCount S` is the number of
subgraphs of `G` isomorphic to `S`, not necessarily induced. The size `k` is the number of vertices of
`S`, as in the phrase `the k = 4 vertices 1, 2, 3, 4` of the source.

The refutation takes `S` to be the complete graph on 4 vertices, for which induced and not necessarily
induced copies agree, and works for every `d ≥ 4`: the alternating sum over all subgraphs of one `K₄`
kills the entries of `A, A², A³, A⁴` but not the count. Joshua Grochow's answer
expects the claim to be false and suggests a different pattern, the path on 5 vertices.
-/

namespace OMA.S_mo_324822_c2

theorem main : ∀ k : ℕ, 2 ≤ k → ∀ S : SimpleGraph (Fin k), S.Connected → ∀ d : ℕ,
    ∃ Θ : ℕ → Matrix (Fin d) (Fin d) ℝ,
      ∀ (G : SimpleGraph (Fin d)) [DecidableRel G.Adj],
        (G.copyCount S : ℝ) =
          ∑ i ∈ Finset.Icc 1 k, ∑ u : Fin d, ∑ v : Fin d, Θ i u v * (G.adjMatrix ℝ ^ i) u v := by
  sorry

end OMA.S_mo_324822_c2
