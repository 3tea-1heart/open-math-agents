import Mathlib

/-!
# Does a model neuron that no other neuron excites always fall silent?

Source: https://arxiv.org/abs/2301.12638
Credit: @Qwert-ly

Problem: proper sources die in combinatorial threshold-linear networks (CTLNs).
Source: C. Curto and K. Morrison, Graph rules for recurrent neural network dynamics: extended version,
arXiv:2301.12638 (v1, 30 January 2023), Section 7.1, Open Question 13.

Conventions:
* weights are `-1 + ε` on directed edges, `-1 - δ` off edges, and `0` on the diagonal;
* legal parameters satisfy `θ > 0`, `δ > 0` and `0 < ε < δ / (δ + 1)`;
* a proper source has no incoming edge and at least one outgoing edge;
* a trajectory is differentiable on `[0, ∞)` with the stated right-hand derivative there;
* the initial state has nonnegative coordinates.
-/

open Filter Topology

namespace OMA.S_ctln_proper_sources_die

/-- The weights of the network of a directed graph on `n` neurons. `G i j` reads "there is an edge from `i` to `j`".
`W i j = -1 + ε` when the graph has the edge `j → i`, `-1 - δ` when it has not, and `0` when `i = j`. -/
noncomputable def weight {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (ε δ : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else if G j i then -1 + ε else -1 - δ

/-- The right-hand side of the network: `dx_i/dt = -x_i + max 0 (∑ j, W i j * x_j + θ)`. -/
noncomputable def field {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (ε δ θ : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -x i + max 0 ((∑ j, weight G ε δ i j * x j) + θ)

/-- A proper source: a neuron with no incoming edge and at least one outgoing edge. -/
def ProperSource {n : ℕ} (G : Fin n → Fin n → Prop) (s : Fin n) : Prop :=
  (∀ i, ¬ G i s) ∧ ∃ i, i ≠ s ∧ G s i

/-- For every graph, all legal parameters (`θ > 0`, `δ > 0`, `0 < ε < δ / (δ + 1)`) and every start with nonnegative
coordinates, the activity of a proper source tends to 0. -/
theorem main :
    ∀ {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (ε δ θ : ℝ),
      0 < δ → 0 < ε → ε < δ / (δ + 1) → 0 < θ →
      ∀ (s : Fin n), ProperSource G s →
      ∀ (x : ℝ → Fin n → ℝ), (∀ i, 0 ≤ x 0 i) →
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (field G ε δ θ (x t)) (Set.Ici 0) t) →
      Tendsto (fun t => x t s) atTop (𝓝 0) := by
  sorry

end OMA.S_ctln_proper_sources_die
