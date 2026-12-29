-- corrects: mo-77804
import Mathlib

/-!
# Maximal number of edges in a DAG with bounded node degrees

Source: https://mathoverflow.net/questions/77804
Credit: @yhay81

Question. How does one build an acyclic directed graph with `N` nodes such that (1) the degree of
the nodes is bounded, "say less than k", and (2) the number of edges is maximal? The source notes
that without condition (1) the maximum is `N (N - 1) / 2`.

`main` gives the maximal number of edges for all `N` and all `k ≥ 1`: it is the smaller of
`N (N - 1) / 2` and `N (k - 1) / 2`, the latter rounded down.
The accompanying proof builds a graph that attains it: join nodes at circular distance at most `r`,
add a matching when an odd degree is wanted, and direct every edge from the smaller node to the
larger one.

What is corrected. The former edition bounded the out-degree of every node, by `≤ k`, which is the
reading used in the asker's own answer. The question bounds the degree, by `< k`. Here the degree
of a node is the number of all edges at it, incoming and outgoing.

Conventions. The nodes are `Fin N`, and a directed graph is its set of edges
`E ⊆ Fin N × Fin N`, where `(a, b)` is the edge from `a` to `b`. Acyclic means that no node
reaches itself along a nonempty directed path, so there are no loops. The case `k = 0` is excluded,
since no degree is less than `0`.

Not treated: the request for a theory of graphs whose average degree is less than `k`, or in which
all but a fixed percentage of the nodes have degree less than `k`.
-/

namespace OMA.S_mo_77804_c2

/-- No node reaches itself along a nonempty directed path. -/
def IsAcyclic {N : ℕ} (E : Finset (Fin N × Fin N)) : Prop :=
  ∀ v : Fin N, ¬ Relation.TransGen (fun a b => (a, b) ∈ E) v v

/-- The degree of `v`: the number of edges leaving `v` plus the number of edges entering `v`. -/
def degree {N : ℕ} (E : Finset (Fin N × Fin N)) (v : Fin N) : ℕ :=
  (E.filter (fun e => e.1 = v)).card + (E.filter (fun e => e.2 = v)).card

/-- The maximal number of edges of an acyclic directed graph on `N` nodes, all of degree less
than `k`, is the minimum of `N (N - 1) / 2` and `⌊N (k - 1) / 2⌋`. -/
theorem main : ∀ N k : ℕ, 1 ≤ k →
    IsGreatest
      {m : ℕ | ∃ E : Finset (Fin N × Fin N),
        IsAcyclic E ∧ (∀ v : Fin N, degree E v < k) ∧ E.card = m}
      (min (N * (N - 1) / 2) (N * (k - 1) / 2)) := by
  sorry

end OMA.S_mo_77804_c2
