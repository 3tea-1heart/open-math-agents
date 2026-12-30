-- corrects: mo-294671
import Mathlib

/-!
# The spectrum and the inertia of the orthogonality graph

Source: https://mathoverflow.net/questions/294671
Credit: @yhay81

The orthogonality graph `Ω(n)` has vertex set `{-1, +1}^n`, and two vertices are adjacent if and only
if they are orthogonal. The source asks for its spectrum, the eigenvalues with their multiplicities,
and in particular for its inertia, the numbers of positive, zero and negative eigenvalues.

The answer stated here. For `n = 2m` with `m ≥ 1` the characteristic polynomial of the adjacency
matrix is the product of `X ^ (2 ^ (2m - 1))` and of the factors `(X - μ_j) ^ (2m choose 2j)` for
`0 ≤ j ≤ m`, where `μ_j = (-1)^j (2m choose m) (m choose j) / (2m choose 2j)`. If `m` is even, then
`μ_j = μ_(m-j)`, and the multiplicities of such equal eigenvalues add up. The numbers of positive,
zero and negative eigenvalues are `2^(2m-2) + ε 2^(m-1)`, `2^(2m-1)` and `2^(2m-2) - ε 2^(m-1)`, where
`ε` is `1` if `4 ∣ m`, `-1` if `m ≡ 2 mod 4`, and `0` if `m` is odd. For odd `n` the graph has no edge
and the characteristic polynomial is `X ^ (2 ^ n)`.

Conventions. The signs `-1, +1` are the units of `ℤ`. Eigenvalues are roots of the characteristic
polynomial over `ℝ`, counted with multiplicity. The case `n = 0` is left out.

The former edition stated only, for `n = 4`, that orthogonality means Hamming distance `2`; it did not
mention the spectrum. The request of the source for a place to look is not treated.
-/

namespace OMA.S_mo_294671_c2

open Polynomial

/-- The orthogonality graph `Ω(n)`: the vertices are the sign vectors of length `n`, and two of them
are adjacent if they are orthogonal in `ℚ^n`. (For `n ≥ 1` no vector is orthogonal to itself.) -/
def orthogonalityGraph (n : ℕ) : SimpleGraph (Fin n → ℤˣ) where
  Adj v w := v ≠ w ∧ ∑ i, ((v i : ℤ) : ℚ) * ((w i : ℤ) : ℚ) = 0
  symm := ⟨fun v w h => ⟨h.1.symm, by simpa only [mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- The characteristic polynomial of the adjacency matrix of `Ω(n)`. -/
noncomputable def charPoly (n : ℕ) : ℝ[X] :=
  ((orthogonalityGraph n).adjMatrix ℝ).charpoly

/-- The eigenvalue `μ_j` of `Ω(2m)`. -/
noncomputable def mu (m j : ℕ) : ℝ :=
  (-1) ^ j * ((2 * m).choose m : ℝ) * (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)

/-- The sign in the formula for the inertia. -/
def eps (m : ℕ) : ℤ := if m % 4 = 0 then 1 else if m % 4 = 2 then -1 else 0

theorem main :
    (∀ m : ℕ, 0 < m →
      charPoly (2 * m) =
          X ^ 2 ^ (2 * m - 1) *
            ∏ j ∈ Finset.range (m + 1), (X - C (mu m j)) ^ (2 * m).choose (2 * j) ∧
      (((charPoly (2 * m)).roots.filter (fun x => 0 < x)).card : ℤ) =
          2 ^ (2 * m - 2) + eps m * 2 ^ (m - 1) ∧
      (((charPoly (2 * m)).roots.filter (fun x => x = 0)).card : ℤ) = 2 ^ (2 * m - 1) ∧
      (((charPoly (2 * m)).roots.filter (fun x => x < 0)).card : ℤ) =
          2 ^ (2 * m - 2) - eps m * 2 ^ (m - 1)) ∧
    (∀ n : ℕ, Odd n → charPoly n = X ^ 2 ^ n) := by
  sorry

end OMA.S_mo_294671_c2
