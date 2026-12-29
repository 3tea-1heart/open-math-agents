-- corrects: mo-406611
import Mathlib

/-!
# When is the Hadamard product of (I - X)^(-T) and X equal to zero?

Source: https://mathoverflow.net/questions/406611
Question author: Bee
Credit: @yhay81

Let X be a real square matrix with nonnegative entries and zero diagonal such that I - X is invertible.
The source asks for which X the Hadamard product of the inverse transpose of I - X with X is zero. Its author
expects that X must be triangular, agrees in the comments that this means triangular up to permutations, and
writes there that the claim to be proved is: the equation holds if and only if X is the weight matrix of a
directed acyclic graph. The theorem below states this equivalence, for all sizes and all such X.

The former edition asked for X itself to be upper or lower triangular, without a permutation of the indices.

Conventions. The graph of X has an edge from i to j when X i j is positive, and `IsDAGWeight X` says that no
vertex is reached from itself along one or more edges. Invertibility of I - X, implicit in the source, is a
hypothesis. The open-ended part of the question, a description of all solutions X in case the equivalence fails,
is not treated.

The accompanying proof refutes the equivalence with the undirected 6-cycle on the vertices 0, ..., 5, every edge
taken in both directions: X i j = 1 if i is even and j is one of its two neighbours, X i j = 1/2 if i is odd and
j is one of its two neighbours, and X i j = 0 otherwise. An answer by loup blanc treats the case of spectral
radius below 1, where the equation does force acyclicity; the counterexample has spectral radius above 1.
-/

namespace OMA.S_mo_406611_c2

open Matrix

/-- `X` is the weight matrix of a directed acyclic graph: there is no closed walk of positive length along the
edges `i → j` given by the positive entries `X i j`. -/
def IsDAGWeight {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i, ¬ Relation.TransGen (fun a b => 0 < X a b) i i

theorem main :
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ X i j) →
      (∀ i, X i i = 0) →
      IsUnit (1 - X) →
      (Matrix.hadamard ((1 - X)⁻¹)ᵀ X = 0 ↔ IsDAGWeight X) := by
  sorry

end OMA.S_mo_406611_c2
