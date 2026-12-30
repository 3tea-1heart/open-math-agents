import FormalConjectures.ErdosProblems.«902»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75bd84314b597e6617a438cfe53f1d9016529a01/proofs/Erdos902.erdos_902.variants.f_two.lean
-- Credit: @jaredwilder; original merged proof @luciusacarr
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a241ebef2205374e1c70fe3f4da5e0043b174fdd/proofs/Erdos902.erdos_902.variants.f_two.lean

/-!
# The smallest tournament with Schütte's property S₂

P. Erdős, *On a problem in graph theory* (1963), pp. 220–222, §§1–2.

The cyclic tournament on seven vertices gives the upper bound. For the lower
bound, count each edge once at its head and once at its tail. Some vertex has
outdegree at least its indegree. Pair domination forces at least three distinct
predecessors at this vertex, so there are at least seven vertices in all.
-/

open Finset

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.f_two := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · exact ⟨by decide, ⟨fun a b => b - a ∈ ({1, 2, 4} : Finset (Fin 7))⟩,
      ⟨by decide, by decide⟩, by unfold Erdos902.HasPropertyS; decide +kernel⟩
  rintro m ⟨hm, G, h, s⟩
  classical
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  -- Choose a vertex with at least as many successors as predecessors.
  obtain ⟨v, -, hv⟩ := exists_le_of_sum_le univ_nonempty
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ) G.Adj).ge
  -- Each predecessor has a predecessor in the same set. Two cannot form a cycle.
  have hi : 2 < #(univ.bipartiteBelow G.Adj v) := by
    have p (u) (hu : u ≠ v) := s {u, v} (card_pair hu)
    simp at p
    obtain ⟨a, ⟨_, ha⟩, _, ea⟩ := p _ (exists_ne v).choose_spec
    obtain ⟨b, ⟨ba, hb⟩, eba, eb⟩ := p a ha
    obtain ⟨c, ⟨cb, _⟩, ecb, ec⟩ := p b hb
    have := h.2 b a ba
    exact two_lt_card_iff.2 ⟨a, b, c, by simp; grind⟩
  have size := card_le_univ (insert v (univ.bipartiteBelow G.Adj v ∪ univ.bipartiteAbove G.Adj v))
  rw [card_insert_of_notMem (by simp [h.1]), card_union_of_disjoint
    (by simp [disjoint_left]; grind [Digraph.IsTournament]), Fintype.card_fin] at size
  omega
