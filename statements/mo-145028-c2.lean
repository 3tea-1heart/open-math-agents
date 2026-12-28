-- corrects: mo-145028
import Mathlib

/-!
# Leading eigenvector restricted to nonnegative entries

Source: https://mathoverflow.net/questions/145028
Credit: @yhay81

For a real positive semidefinite matrix X the source looks for the solution of
(P2): maximise lambda over v >= 0 with Euclidean norm 1 and (X v)_+ = lambda v,
where (.)_+ replaces negative entries by 0. It asks whether there is an analogue
of the leading eigenvector for nonnegative v, and whether the fixed point
iteration gives the solution. Entries of X may be negative.

The former edition only checked facts about the matrix [[1,-1],[-1,1]].

Statement.
(1) For every n >= 1 and every positive semidefinite X, (P2) has a solution, and
its solutions are exactly the maximisers of the quadratic form v^T X v over the
nonnegative unit vectors; the optimal lambda is the maximum of that form.
(2) The fixed point iteration, read as v -> (X v)_+ / |(X v)_+|, does not give
the solution in general: for some positive semidefinite 3 x 3 matrix there is an
open set of starting points, containing the unit vector with equal entries, such
that from every nonnegative start in this set the iteration converges to a vector
that satisfies the constraints of (P2) but is not a solution of (P2).

Conventions: the condition |v| = 1 is written as v ⬝ᵥ v = 1. The case n = 0, where
there is no unit vector, is excluded. The source's remark on matrices with
nonnegative entries is not part of the statement. The two papers linked in the
comments were not used.
-/

namespace OMA.S_mo_145028_c2

open Matrix Filter Topology

/-- The entrywise positive part `(v)_+ = max(v, 0)`. -/
def pos {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i => max (v i) 0

/-- The constraints of (P2): `v ≥ 0`, `‖v‖₂ = 1` and `(X v)_+ = lam v`. -/
def IsFeasible {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (lam : ℝ) : Prop :=
  0 ≤ v ∧ v ⬝ᵥ v = 1 ∧ pos (X *ᵥ v) = lam • v

/-- `v` solves (P2), with optimal value `lam`. -/
def IsSolution {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (lam : ℝ) : Prop :=
  IsFeasible X v lam ∧ ∀ w mu, IsFeasible X w mu → mu ≤ lam

/-- One step of the fixed point iteration: `(X v)_+` divided by its Euclidean norm. -/
noncomputable def step {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  (√(pos (X *ᵥ v) ⬝ᵥ pos (X *ᵥ v)))⁻¹ • pos (X *ᵥ v)

theorem main :
    (∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ), 0 < n → X.PosSemidef →
      (∃ v lam, IsSolution X v lam) ∧
      ∀ v lam, IsSolution X v lam ↔
        (0 ≤ v ∧ v ⬝ᵥ v = 1 ∧ lam = v ⬝ᵥ X *ᵥ v ∧
          ∀ w : Fin n → ℝ, 0 ≤ w → w ⬝ᵥ w = 1 → w ⬝ᵥ X *ᵥ w ≤ v ⬝ᵥ X *ᵥ v)) ∧
    (∃ X : Matrix (Fin 3) (Fin 3) ℝ, X.PosSemidef ∧
      ∃ (U : Set (Fin 3 → ℝ)) (w : Fin 3 → ℝ),
        IsOpen U ∧ (fun _ => (√3)⁻¹) ∈ U ∧
        (∀ v ∈ U, 0 ≤ v → Tendsto (fun k : ℕ => (step X)^[k] v) atTop (𝓝 w)) ∧
        (∃ mu, IsFeasible X w mu) ∧ ∀ mu, ¬ IsSolution X w mu) := by
  sorry

end OMA.S_mo_145028_c2
