-- corrects: mo-371175
import Mathlib

/-!
# Separating the variables of a bilinear matrix-valued function

Source: https://mathoverflow.net/questions/371175
Credit: @yhay81

The source takes a bilinear matrix-valued function `F(u, v) = ∑ i, ∑ j, u_i v_j C_ij` with known
matrices `C_ij` and asks whether there is a relatively easy way to find matrices `A_i`, `B_j` with
`F(u, v) = (∑ i, u_i A_i) (∑ j, v_j B_j)`.

The source does not say which sizes the factors may have. The former edition let the inner size
(columns of `A_i`, rows of `B_j`) be chosen freely, and the review objected that a large inner size
makes the factorization trivial. Here the inner size `k` is prescribed. Let `[C_ij]` be the block
matrix with `C_ij` as its block in position `(i, j)`. The statement says, for every `k`:

1. How to find the factors: `A_i`, `B_j` separate the variables of `F` exactly when `[C_ij]` is the
   product of the `mp × k` matrix with the blocks `A_i` stacked on top of each other and the
   `k × nq` matrix with the blocks `B_j` side by side. So the factorizations of `F` with inner size
   `k` are the factorizations of `[C_ij]` into an `mp × k` and a `k × nq` matrix, cut into blocks.
2. When they exist: exactly when `[C_ij]` has rank at most `k`.

For `p × p` matrices `C_ij`, the case `k = p` is the one with square factors.

Conventions: the source writes `u_i v_i`, read here as `u_i v_j`. The entries lie in an arbitrary
field, since the source names none. The identity is required for all vectors `u`, `v`.
The words `relatively easy` are not formalized: the statement reduces the task to factoring one
known matrix and makes no claim about the cost of doing that.
-/

namespace OMA.S_mo_371175_c2

universe w

/-- The bilinear matrix-valued function `F(u, v) = ∑ i, ∑ j, u_i v_j C_ij`. -/
def F {K : Type*} [Field K] {m n p q : ℕ} (C : Fin m → Fin n → Matrix (Fin p) (Fin q) K)
    (u : Fin m → K) (v : Fin n → K) : Matrix (Fin p) (Fin q) K :=
  ∑ i, ∑ j, (u i * v j) • C i j

/-- The block matrix `[C_ij]`: row `(i, a)`, column `(j, b)` holds the `(a, b)` entry of `C_ij`. -/
def blockMatrix {K : Type*} [Field K] {m n p q : ℕ}
    (C : Fin m → Fin n → Matrix (Fin p) (Fin q) K) :
    Matrix (Fin m × Fin p) (Fin n × Fin q) K :=
  Matrix.of fun r c => C r.1 c.1 r.2 c.2

/-- The `mp × k` matrix with the blocks `A_i` stacked: row `(i, a)` is row `a` of `A_i`. -/
def stack {K : Type*} {m p k : ℕ} (A : Fin m → Matrix (Fin p) (Fin k) K) :
    Matrix (Fin m × Fin p) (Fin k) K :=
  Matrix.of fun r s => A r.1 r.2 s

/-- The `k × nq` matrix with the blocks `B_j` side by side: column `(j, b)` is column `b` of
`B_j`. -/
def sideBySide {K : Type*} {n q k : ℕ} (B : Fin n → Matrix (Fin k) (Fin q) K) :
    Matrix (Fin k) (Fin n × Fin q) K :=
  Matrix.of fun s c => B c.1 s c.2

theorem main : ∀ (K : Type w) [Field K] (m n p q k : ℕ)
    (C : Fin m → Fin n → Matrix (Fin p) (Fin q) K),
    (∀ (A : Fin m → Matrix (Fin p) (Fin k) K) (B : Fin n → Matrix (Fin k) (Fin q) K),
      (∀ (u : Fin m → K) (v : Fin n → K), F C u v = (∑ i, u i • A i) * (∑ j, v j • B j)) ↔
        blockMatrix C = stack A * sideBySide B) ∧
    ((∃ (A : Fin m → Matrix (Fin p) (Fin k) K) (B : Fin n → Matrix (Fin k) (Fin q) K),
      ∀ (u : Fin m → K) (v : Fin n → K), F C u v = (∑ i, u i • A i) * (∑ j, v j • B j)) ↔
    (blockMatrix C).rank ≤ k) := by
  sorry

end OMA.S_mo_371175_c2
