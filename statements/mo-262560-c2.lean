-- corrects: mo-262560
import Mathlib

/-!
# Interpolating between two nearby unitary matrices

Source: https://mathoverflow.net/questions/262560
Credit: @yhay81

The source asks for functions `C = f(A, B, t)` such that `C` is unitary, `f(A, B, 0) = A`,
`f(A, B, 1) = B`, and `‖A - C‖ < ε` and `‖B - C‖ < ε` for `0 < t < 1`, where `A` and `B` are
unitary matrices with `‖A - B‖ < ε` for some norm. The former edition treated only the 1×1 case
and left out the two distance bounds.

This edition states that two explicit functions `f` have all these properties, for complex
matrices of every size `n`:
* `geodesic A B t = A exp(t log(A⁻¹ B))`, for all unitary `A` and `B`;
* `polarPath A B t`, the unitary polar factor of `(1 - t) A + t B`, for all unitary `A` and `B`
  whose distance in the operator norm is less than `2`.
Both functions are proposed in a comment by user35593. A comment by David Handelman describes the
related path `exp(2πi t D) B`, where `A B⁻¹ = exp(2πi D)`.

Conventions:
* The source leaves the norm open. The two bounds are stated for every unitarily invariant norm
  (in fact seminorm) `N`, that is, `N (U * X * V) = N X` for unitary `U` and `V`. The operator norm
  and the Frobenius norm are of this kind.
* The source does not write down continuity, but an interpolation that jumps is clearly not meant.
  Here each path is continuous in `t`, and `f` is jointly continuous in `(A, B, t)` for unitary
  `A` and `B` at operator norm distance less than `2`.
* `log` is the principal logarithm, applied by the functional calculus. `‖·‖` is the operator norm.

The source asks in general for `some sensible ways` to interpolate. This edition does not list or
compare all of them; in particular it does not treat the variant with the QR decomposition that
user35593 also mentions.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace OMA.S_mo_262560_c2

/-- Complex `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The path `A exp(t log(A⁻¹ B))`. -/
noncomputable def geodesic {n : ℕ} (A B : Mat n) (t : ℝ) : Mat n :=
  A * NormedSpace.exp ((t : ℂ) • cfc Complex.log (A⁻¹ * B))

/-- The unitary factor `M (M* M)^(-1/2)` of the polar decomposition of an invertible `M`. -/
noncomputable def polarUnitary {n : ℕ} (M : Mat n) : Mat n :=
  M * (CFC.sqrt (star M * M))⁻¹

/-- The unitary polar factor of the point `(1 - t) A + t B` of the segment from `A` to `B`. -/
noncomputable def polarPath {n : ℕ} (A B : Mat n) (t : ℝ) : Mat n :=
  polarUnitary ((1 - (t : ℂ)) • A + (t : ℂ) • B)

/-- `N (U X V) = N X` for all unitary `U` and `V`. -/
def IsUnitarilyInvariant {n : ℕ} (N : Seminorm ℂ (Mat n)) : Prop :=
  ∀ U ∈ unitary (Mat n), ∀ V ∈ unitary (Mat n), ∀ X : Mat n, N (U * X * V) = N X

/-- What the source asks of `C t = f(A, B, t)` for fixed `A` and `B`, with continuity in `t`. -/
def Interpolates {n : ℕ} (A B : Mat n) (C : ℝ → Mat n) : Prop :=
  C 0 = A ∧ C 1 = B ∧ ContinuousOn C (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, C t ∈ unitary (Mat n)) ∧
    ∀ N : Seminorm ℂ (Mat n), IsUnitarilyInvariant N → ∀ ε : ℝ, N (A - B) < ε →
      ∀ t : ℝ, 0 < t → t < 1 → N (A - C t) < ε ∧ N (B - C t) < ε

/-- Triples `(A, B, t)` with `A` and `B` unitary, `‖A - B‖ < 2` and `0 ≤ t ≤ 1`. -/
def nearTriples (n : ℕ) : Set (Mat n × Mat n × ℝ) :=
  {p | p.1 ∈ unitary (Mat n) ∧ p.2.1 ∈ unitary (Mat n) ∧ ‖p.1 - p.2.1‖ < 2 ∧
    p.2.2 ∈ Set.Icc (0 : ℝ) 1}

theorem main : ∀ n : ℕ,
    (∀ A ∈ unitary (Mat n), ∀ B ∈ unitary (Mat n), Interpolates A B (geodesic A B)) ∧
    (∀ A ∈ unitary (Mat n), ∀ B ∈ unitary (Mat n), ‖A - B‖ < 2 →
      Interpolates A B (polarPath A B)) ∧
    ContinuousOn (fun p : Mat n × Mat n × ℝ => geodesic p.1 p.2.1 p.2.2) (nearTriples n) ∧
    ContinuousOn (fun p : Mat n × Mat n × ℝ => polarPath p.1 p.2.1 p.2.2) (nearTriples n) := by
  sorry

end OMA.S_mo_262560_c2
