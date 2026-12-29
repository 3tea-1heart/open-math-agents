import OMAStatements.S_neural_code_max_closed_dimension_grows

/-!
# Reduction of the closed embedding dimension growth conjecture

The target statement asks whether every finite closed-realizable neural code on
`n` neurons with the empty word is beaten by a code on `n + 1` neurons.
The reduction separates the two remaining quantitative assertions for the
scale function `L(m) = max (m - 1) ((m - 2).choose ((m - 2) / 2))`.

* `H1` is the universal neighbour upper bound: every closed-realizable code on
  `n` neurons has least closed dimension strictly below `L (n + 1)`.
* `H2` supplies a matching lower-bound family on `n + 1` neurons whose least
  closed dimension is at least `L (n + 1)`.

Together they imply the target by taking the code supplied by `H2` for `n + 1`.
-/

namespace OMA.R_neural_code_max_closed_dimension_grows_R1

open OMA.S_neural_code_max_closed_dimension_grows

/-- Universal strict upper bound below the lower-bound scale on the next neuron. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (C : Set (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∈ C → ∀ d : ℕ,
      IsLeast {k | RealizableIn C k} d →
      d < max n ((n - 1).choose ((n - 1) / 2))

/-- Existence of an `(n + 1)`-neuron code attaining at least the scale bound. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ (D : Set (Finset (Fin (n + 1)))) (e : ℕ),
      (∅ : Finset (Fin (n + 1))) ∈ D ∧
      max n ((n - 1).choose ((n - 1) / 2)) ≤ e ∧
      IsLeast {k | RealizableIn D k} e

theorem main : H1 → H2 → type_of% @OMA.S_neural_code_max_closed_dimension_grows.main := by
  intro h1 h2 n hn C hC d hd
  obtain ⟨D, e, hD, hle, hleast⟩ := h2 n hn
  exact ⟨D, e, hD, lt_of_lt_of_le (h1 n hn C hC d hd) hle, hleast⟩

end OMA.R_neural_code_max_closed_dimension_grows_R1
