-- corrects: mo-131984
import Mathlib

/-!
# Bounding the expected trace of `(Aᴴ D A)⁻¹ Aᴴ A` when only `E[D] = b I` is known

Source: https://mathoverflow.net/questions/131984
Credit: @yhay81

Question. `A` is an `N × K` matrix of full rank, `K < N`, and `D` is a random diagonal matrix with
`E[D] = b I`, where `b > 0` is known. How can one compute, or bound,
`E[trace((Aᴴ D A)⁻¹ Aᴴ A)]`?

Answer stated here, for every such `A` and `b`: the set of all finite values which the expectation
takes when `D` runs over the random real diagonal matrices with `E[D] = b I`.
* If `D` has positive diagonal entries almost surely, this set is `[K / b, ∞)`. It is the same set if
  one only asks that `Aᴴ D A` is positive definite almost surely.
* If one only asks that `Aᴴ D A` is invertible almost surely, this set is all of `ℝ`.

So `b` and `A` do not determine the expectation. For positive `D` the best lower bound is `K / b` and
there is no upper bound; without positivity there is no bound at all.

The former edition only says that `Aᴴ D A` may be singular with positive probability (the point of
the answer by john stark); it says nothing on the value of the expectation.

Conventions. The source puts no condition on `D` besides `E[D] = b I`. The conditions above are added
so that the inverse exists almost surely. `D` has real entries and is given by the law `P` of its
diagonal. The degenerate case `K = 0` is excluded.
-/

namespace OMA.S_mo_131984_c2

open Matrix MeasureTheory
open scoped ComplexOrder

/-- The matrix `Aᴴ D A`, where `D` is the diagonal matrix with diagonal `d`. -/
noncomputable def wgram {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (d : Fin N → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Aᴴ * diagonal (fun i => (d i : ℂ)) * A

/-- The random quantity `trace((Aᴴ D A)⁻¹ Aᴴ A)` as a function of the diagonal `d` of `D`. -/
noncomputable def tr {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (d : Fin N → ℝ) : ℂ :=
  trace ((wgram A d)⁻¹ * (Aᴴ * A))

/-- The real numbers `v` that are the (finite) expectation of `trace((Aᴴ D A)⁻¹ Aᴴ A)` for some
random real diagonal matrix `D` with `E[D] = b I` that satisfies `good` almost surely. -/
def values {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (b : ℝ) (good : (Fin N → ℝ) → Prop) : Set ℝ :=
  {v | ∃ P : Measure (Fin N → ℝ), IsProbabilityMeasure P ∧
    (∀ i, Integrable (fun d => d i) P ∧ ∫ d, d i ∂P = b) ∧
    (∀ᵐ d ∂P, good d) ∧
    Integrable (tr A) P ∧ ∫ d, tr A d ∂P = (v : ℂ)}

theorem main : ∀ (N K : ℕ), 0 < K → K < N → ∀ A : Matrix (Fin N) (Fin K) ℂ, A.rank = K →
    ∀ b : ℝ, 0 < b →
      values A b (fun d => ∀ i, 0 < d i) = Set.Ici ((K : ℝ) / b) ∧
      values A b (fun d => (wgram A d).PosDef) = Set.Ici ((K : ℝ) / b) ∧
      values A b (fun d => IsUnit (wgram A d)) = Set.univ := by
  sorry

end OMA.S_mo_131984_c2
