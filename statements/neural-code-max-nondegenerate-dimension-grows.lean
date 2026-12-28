import Mathlib

/-!
# Does one more neuron always allow a code of larger non-degenerate embedding dimension?

Source: https://arxiv.org/abs/2111.01010
Credit: @Qwert-ly

R. Amzi Jeffs, "Open, Closed, and Non-Degenerate Embedding Dimensions of Neural Codes",
arXiv:2111.01010v2 (last revised 2023-06-12), Conjecture 6.2, non-degenerate case.

Conventions:
* a code on `n` neurons is a set of subsets of `Fin n` containing the empty set;
* sets `U i` in `ℝ^d` have code `C` when `σ ∈ C` exactly when some point lies in `U i` for all `i ∈ σ`
  and in no other `U j`;
* `RealizableIn C d` asks for convex open sets in `ℝ^d` whose closures realize the same code `C`;
* "strictly larger at `n + 1`" is written as: every code on `n ≥ 2` neurons with finite non-degenerate
  embedding dimension `d` is beaten by a code on `n + 1` neurons with finite dimension `e > d`.
-/

namespace OMA.S_neural_code_max_nondegenerate_dimension_grows

/-- The sets `U 0, ..., U (n-1)` of `ℝ^d` have the code `C`: a set `σ` of neurons is a codeword exactly when some point lies in
`U i` for every `i ∈ σ` and in no other `U j`. -/
def Codes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The code has a non-degenerate convex realization in `ℝ^d`: convex open sets that realize it and whose closures realize it too. -/
def RealizableIn {n : ℕ} (C : Set (Finset (Fin n))) (d : ℕ) : Prop :=
  ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)),
    Codes C U ∧ Codes C (fun i => closure (U i)) ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)

/-- Every code on `n ≥ 2` neurons with finite non-degenerate embedding dimension `d` is beaten by a code on `n + 1` neurons. -/
theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (C : Set (Finset (Fin n))) (hC : ∅ ∈ C) (d : ℕ),
      IsLeast {k | RealizableIn C k} d →
      ∃ (D : Set (Finset (Fin (n + 1)))) (e : ℕ), ∅ ∈ D ∧ d < e ∧ IsLeast {k | RealizableIn D k} e := by
  sorry

end OMA.S_neural_code_max_nondegenerate_dimension_grows
