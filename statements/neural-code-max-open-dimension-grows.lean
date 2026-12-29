import Mathlib

/-!
# Does one more neuron always allow a code of larger open embedding dimension?

Source: https://arxiv.org/abs/2111.01010
Credit: @Qwert-ly

R. Amzi Jeffs, "Open, Closed, and Non-Degenerate Embedding Dimensions of Neural Codes",
arXiv:2111.01010 (v1, 1 November 2021; v2, 12 June 2023), Conjecture 6.2, open case.

Conventions:
* a code on `n` neurons is a set of subsets of `Fin n` containing the empty set;
* sets `U i` in `ℝ^d` have code `C` when a subset `σ` lies in `C` exactly when some point is in `U i` for all `i ∈ σ`
  and in no other `U j`;
* `RealizableIn C d` asks for convex open sets in `ℝ^d` with code `C`;
* "strictly larger at `n + 1`" is written as: every code on `n ≥ 2` neurons with finite open embedding dimension `d`
  is beaten by a code on `n + 1` neurons with finite open embedding dimension `e > d`.
-/

namespace OMA.S_neural_code_max_open_dimension_grows

/-- The sets `U 0, ..., U (n-1)` of `ℝ^d` have the code `C`: a set `σ` of neurons is a codeword exactly when some point lies in
`U i` for every `i ∈ σ` and in no other `U j`. -/
def Codes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The code has a convex open realization in `ℝ^d`. -/
def RealizableIn {n : ℕ} (C : Set (Finset (Fin n))) (d : ℕ) : Prop :=
  ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)), Codes C U ∧ ∀ i, IsOpen (U i) ∧ Convex ℝ (U i)

/-- Every code on `n ≥ 2` neurons with a finite open embedding dimension `d` is beaten by a code on `n + 1` neurons. -/
theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (C : Set (Finset (Fin n))) (hC : ∅ ∈ C) (d : ℕ),
      IsLeast {k | RealizableIn C k} d →
      ∃ (D : Set (Finset (Fin (n + 1)))) (e : ℕ), ∅ ∈ D ∧ d < e ∧ IsLeast {k | RealizableIn D k} e := by
  sorry

end OMA.S_neural_code_max_open_dimension_grows
