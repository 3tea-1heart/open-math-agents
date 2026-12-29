-- corrects: mo-290898
import Mathlib

/-!
# On a random matrix construction: rank and top eigenvalue of sign-block layers

Source: https://mathoverflow.net/questions/290898
Credit: @yhay81

The source takes a symmetric integer `n × n` matrix `M` of rank `r`, with entries of absolute value at
most `2^(b^2-1) - 1` and largest eigenvalue at most `lam`. An injection `σ` from the integers of that
range into the `b × b` matrices with entries `1` and `-1` turns `M` into a `bn × bn` sign matrix
`σ(M)`. For each of the `b^2` positions `(u, v)` in a block, the `(u, v)` entries of all the blocks form
an `n × n` submatrix of `σ(M)`. The source asks: is there at least one `σ` for which one of these
submatrices has rank at most `r` and largest eigenvalue at most `lam`?

The theorem answers this one question in the negative. For every `b ≥ 2` and every `n ≥ 2^(b^2)` there
is an admissible `M` of rank `r = 2` for which no `σ` and no position work, whatever upper bound `lam`
for the eigenvalues of `M` is given. Here `σ` may even depend on `M`.
The theorem says nothing about `n < 2^(b^2)`. For `b = 1` the only allowed entry is `0`, so `M = 0`;
this case is left out.

The former edition stated the question for all `n, b ≥ 1` and all `r ≥ 0`, so it was refuted by the
`1 × 1` zero matrix with `b = 1` and `r = 0`. Here the failure is stated for every `b ≥ 2`, with `r = 2`.

Conventions: rank and eigenvalues are those of the matrices over the real numbers. The matrices
concerned are symmetric, so the bound on the largest eigenvalue is a bound on the real spectrum.
-/

namespace OMA.S_mo_290898_c2

/-- The allowed entries: the integers of absolute value at most `2^(b^2-1) - 1`. -/
abbrev Entry (b : ℕ) := Set.Icc (-(2 ^ (b ^ 2 - 1) - 1) : ℤ) (2 ^ (b ^ 2 - 1) - 1)

/-- The `b × b` matrices with all entries `1` or `-1`. -/
abbrev SignMatrix (b : ℕ) :=
  {A : Matrix (Fin b) (Fin b) ℝ // ∀ i j, A i j = 1 ∨ A i j = -1}

/-- `M` as a real matrix. -/
def toReal {n b : ℕ} (M : Matrix (Fin n) (Fin n) (Entry b)) : Matrix (Fin n) (Fin n) ℝ :=
  M.map fun z => ((z : ℤ) : ℝ)

/-- The `bn × bn` matrix `σ(M)`: every entry of `M` is replaced by its `b × b` block. -/
def blockMatrix {n b : ℕ} (σ : Entry b → SignMatrix b) (M : Matrix (Fin n) (Fin n) (Entry b)) :
    Matrix (Fin n × Fin b) (Fin n × Fin b) ℝ :=
  fun p q => (σ (M p.1 q.1)).val p.2 q.2

/-- The `n × n` submatrix of `σ(M)` formed by the `(u, v)` entries of all the blocks. -/
def layer {n b : ℕ} (σ : Entry b → SignMatrix b) (M : Matrix (Fin n) (Fin n) (Entry b))
    (u v : Fin b) : Matrix (Fin n) (Fin n) ℝ :=
  (blockMatrix σ M).submatrix (fun i => (i, u)) (fun j => (j, v))

/-- Every real eigenvalue of `A` is at most `lam`. -/
def MaxEigenvalueLE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : Prop :=
  ∀ μ ∈ spectrum ℝ A, μ ≤ lam

theorem main : ∀ b n : ℕ, 2 ≤ b → 2 ^ (b ^ 2) ≤ n →
    ∃ (M : Matrix (Fin n) (Fin n) (Entry b)) (r : ℕ),
      M.IsSymm ∧ (toReal M).rank = r ∧ r = 2 ∧
      ∀ lam : ℝ, MaxEigenvalueLE (toReal M) lam →
        ¬ ∃ σ : Entry b → SignMatrix b, Function.Injective σ ∧
          ∃ u v : Fin b, (layer σ M u v).rank ≤ r ∧ MaxEigenvalueLE (layer σ M u v) lam := by
  sorry

end OMA.S_mo_290898_c2
