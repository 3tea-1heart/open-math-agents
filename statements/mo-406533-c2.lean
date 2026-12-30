-- corrects: mo-406533
import Mathlib

/-!
# Smallest eigenvalue of the Laplacian of a periodic lattice after removing a vertex

Source: https://mathoverflow.net/questions/406533
Credit: @yhay81

The source takes the `N × N` lattice with periodic boundary conditions, `L = 4 I - A`, and adds a
regulator `s` to the diagonal entry at one vertex `a`. It asks for an expression for the smallest
eigenvalue at large `s`, or at least how it scales with `N`. The Edit reduces this to the smallest
eigenvalue of the matrix obtained from `L` by deleting the row and the column of `a`.

The statement: for `N ≥ 3` this smallest eigenvalue `μ N` does not depend on `a`; it is the limit
for `s → ∞` of the smallest eigenvalue of the regulated matrix; and `μ N` is asymptotic to
`2 π / (N ^ 2 log N)`, that is, `μ N * (N ^ 2 * log N)` tends to `2 π` as `N → ∞`.
No closed formula for `μ N` at a fixed `N` is given.

The theorem of the former edition is only a determinant criterion for the eigenvalues of the
regulated matrix; it asserts nothing about the smallest eigenvalue, the limit in `s` or the
dependence on `N`.

Conventions: the lattice is the box product of two cycle graphs, which is 4-regular for `N ≥ 3`.
The reduced matrix has size `(N ^ 2 - 1) × (N ^ 2 - 1)`; the source writes `(N - 1) × (N - 1)`.
The limit `s → ∞` is taken first, for fixed `N`, as in the Edit; a joint limit in `s` and `N`
(raised in a comment by Denis Serre) is not treated.
The answer by Mateusz Kwaśnicki compares with the Laplacian on a torus of fixed size and arrives
heuristically at `1 / log N`; the matrix `4 I - A` itself has the additional factor `1 / N ^ 2`.
-/

namespace OMA.S_mo_406533_c2

open Filter Topology
open scoped Classical

/-- The `N × N` lattice with periodic boundary conditions. -/
def torus (N : ℕ) : SimpleGraph (Fin N × Fin N) :=
  (SimpleGraph.cycleGraph N).boxProd (SimpleGraph.cycleGraph N)

/-- The matrix `L = 4 I - A`. -/
noncomputable def lap (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  (4 : ℝ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) - (torus N).adjMatrix ℝ

/-- `L` with the regulator `s` added to the diagonal entry at `a`. -/
noncomputable def regulated (N : ℕ) (a : Fin N × Fin N) (s : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  lap N + Matrix.single a a s

/-- `L` with the row and the column of `a` removed. -/
noncomputable def reduced (N : ℕ) (a : Fin N × Fin N) :
    Matrix {v : Fin N × Fin N // v ≠ a} {v : Fin N × Fin N // v ≠ a} ℝ :=
  (lap N).submatrix Subtype.val Subtype.val

theorem main : ∃ μ : ℕ → ℝ,
    (∀ N : ℕ, 3 ≤ N → ∀ a : Fin N × Fin N,
      IsLeast (spectrum ℝ (reduced N a)) (μ N) ∧
      ∃ lam : ℝ → ℝ, (∀ s : ℝ, 0 < s → IsLeast (spectrum ℝ (regulated N a s)) (lam s)) ∧
        Tendsto lam atTop (𝓝 (μ N))) ∧
    Tendsto (fun N : ℕ => μ N * ((N : ℝ) ^ 2 * Real.log N)) atTop (𝓝 (2 * Real.pi)) := by
  sorry

end OMA.S_mo_406533_c2
