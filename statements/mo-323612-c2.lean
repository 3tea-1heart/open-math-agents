-- corrects: mo-323612
import Mathlib

/-!
# Real part of eigenvalues and Laplacian

Source: https://mathoverflow.net/questions/323612
Credit: @yhay81

The source looks at `A = [[A₁₁, -id], [A₂₁, 0]]`, with `A₁₁ = diag(1, 0, 1)` and `A₂₁` a graph
Laplacian, or that Laplacian plus the identity. It asks how the spectrum of `A₂₁` being bounded away
from zero is related to all eigenvalues of `A` lying in the open right half plane, and how
`λ_min(A₂₁)` relates to `min Re σ(A)`.

The former edition states only the asker's observations about the two given 6 x 6 matrices. This
edition states a relation for the block shape in general: `D = A₁₁` is any real symmetric positive
semidefinite matrix and `L = A₂₁` any real symmetric matrix, of any size `n ≥ 1` (the source gives
only its two examples; this class, which contains them, is a reading choice). Write `lam` for the smallest eigenvalue
of `L` and `m` for the smallest real part of a complex eigenvalue of `A` (the first two clauses say
that both minima are attained). Then:
* `m < 0` exactly when `lam < 0`, and `lam = 0` implies `m = 0`;
* `m > 0` exactly when `lam > 0` and no eigenvector of `L` lies in the kernel of `D`. So `lam > 0`
  alone gives only `m ≥ 0`;
* `2 n m ≤ tr D`, however large `lam` is;
* if `lam ≥ 0`, `v` is a unit eigenvector of `L` for `lam`, `d = v ⬝ D v` and `4 lam ≤ d ^ 2`, then
  `m d ≤ 2 lam`;
* if `lam ≥ 0` and `a ≤ D ≤ b` as quadratic forms with `a > 0`, then `m ≥ min (a / 2) (lam / b)`;
* for the matrices of the source, with the Laplacian plus `c` times the identity as lower left block
  (`c = 0` and `c = 1` in the source), `lam = c`, and `m = 0` exactly when `c = 0`, and `m > 0`
  exactly when `c > 0`.

The source does not say which form the relation should take; this is one precise form, not a formula
for `m` (by the second item `m` is not a function of `lam` alone). The lower bound in the fifth item
does not apply to the singular `D` of the source. The remark in the EDIT on block matrix identities
is not a separate question and is not treated.

Argument: an eigenvector `(x, y)` of `A` for `μ` satisfies `μ² x - μ D x + L x = 0`; pair this with
`x`, and for the existence of real eigenvalues use the intermediate value theorem for the smallest
value of the quadratic form of `t² - t D + L` on the unit sphere.
-/

namespace OMA.S_mo_323612_c2

open Matrix

/-- The block matrix `[[D, -id], [L, 0]]`, regarded as a complex matrix. -/
def blockA {n : Type} [Fintype n] [DecidableEq n] (D L : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  (Matrix.fromBlocks D (-1) L 0).map (fun r : ℝ => (r : ℂ))

/-- The smallest eigenvalue of a real symmetric matrix. -/
noncomputable def lamMin {n : Type} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) : ℝ :=
  sInf (spectrum ℝ L)

/-- The smallest real part of a complex eigenvalue of `[[D, -id], [L, 0]]`. -/
noncomputable def minRe {n : Type} [Fintype n] [DecidableEq n] (D L : Matrix n n ℝ) : ℝ :=
  sInf (Complex.re '' spectrum ℂ (blockA D L))

/-- The upper left block of the source. -/
def D₀ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 1]

/-- The graph Laplacian of the source. -/
def L₀ : Matrix (Fin 3) (Fin 3) ℝ := !![2, -2, 0; -2, 4, -2; 0, -2, 2]

theorem main :
    (∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (D L : Matrix n n ℝ),
      D.PosSemidef → L.IsSymm →
        IsLeast (spectrum ℝ L) (lamMin L) ∧
        IsLeast (Complex.re '' spectrum ℂ (blockA D L)) (minRe D L) ∧
        (minRe D L < 0 ↔ lamMin L < 0) ∧
        (lamMin L = 0 → minRe D L = 0) ∧
        (0 < minRe D L ↔
          0 < lamMin L ∧ ¬ ∃ (v : n → ℝ) (κ : ℝ), v ≠ 0 ∧ L *ᵥ v = κ • v ∧ D *ᵥ v = 0) ∧
        2 * (Fintype.card n : ℝ) * minRe D L ≤ D.trace ∧
        (∀ v : n → ℝ, v ⬝ᵥ v = 1 → L *ᵥ v = lamMin L • v → 0 ≤ lamMin L →
          4 * lamMin L ≤ (v ⬝ᵥ D *ᵥ v) ^ 2 →
            minRe D L * (v ⬝ᵥ D *ᵥ v) ≤ 2 * lamMin L) ∧
        (∀ a b : ℝ, 0 < a →
          (∀ x : n → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ D *ᵥ x ∧ x ⬝ᵥ D *ᵥ x ≤ b * (x ⬝ᵥ x)) →
          0 ≤ lamMin L → min (a / 2) (lamMin L / b) ≤ minRe D L)) ∧
    (∀ c : ℝ,
        lamMin (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = c ∧
        (minRe D₀ (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ↔ c = 0) ∧
        (0 < minRe D₀ (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔ 0 < c)) := by
  sorry

end OMA.S_mo_323612_c2
