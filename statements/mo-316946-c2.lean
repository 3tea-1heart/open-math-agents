-- corrects: mo-316946
import Mathlib

/-!
# The k-rank numerical range of T + T*: equality holds for all T exactly when k = 1

Source: https://mathoverflow.net/questions/316946
Credit: @yhay81

Let `H` be an infinite-dimensional separable complex Hilbert space, `T` a bounded operator on `H` and
`k` a natural number or `∞`. The source defines `Λ_k(T)` as the set of `λ` with `P T P = λ P` for some
orthogonal projection `P` of rank `k`, or equivalently as the set of `λ` for which there is an
orthonormal family `(f_j)`, `1 ≤ j ≤ k`, with `⟨T f_j, f_r⟩ = λ δ_{j,r}`. It asks whether
`Λ_k(T + T*) = {λ + conj λ : λ ∈ Λ_k(T)}`.

The theorem answers this for every `k ≥ 1`, including `k = ∞`: on every such `H`, the equality holds
for all bounded `T` if and only if `k = 1`. The source asks no other question.

The former edition states only the inclusion `{λ + conj λ : λ ∈ Λ_k(T)} ⊆ Λ_k(T + T*)`, for finite `k`;
the source calls that inclusion easy to see and asks about the equality.

Conventions: `Λ_k` is defined by the orthonormal families of the source, indexed by the natural numbers
`n < k` (all natural numbers when `k = ∞`). Mathlib's inner product is linear in the second variable, so
`⟪f r, T (f j)⟫` is the source's `⟨T f_j, f_r⟩`. The degenerate value `k = 0` is excluded.

Under the question, Narutaka Ozawa gave the counterexample `T = diag(0, √-1)` for `k = 2`, which is
a 2 by 2 matrix. The statement here is about infinite-dimensional spaces, as in the source.
-/

namespace OMA.S_mo_316946_c2

open scoped InnerProductSpace ComplexConjugate

/-- The `k`-rank numerical range `Λ_k(T)`, for `k` a natural number or `∞`. -/
def Lambda {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (k : ℕ∞)
    (T : H →L[ℂ] H) : Set ℂ :=
  {lam | ∃ f : {n : ℕ // (n : ℕ∞) < k} → H, Orthonormal ℂ f ∧
    ∀ j r, ⟪f r, T (f j)⟫_ℂ = if j = r then lam else 0}

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ k : ℕ∞, 1 ≤ k →
      ((∀ T : H →L[ℂ] H, Lambda k (T + ContinuousLinearMap.adjoint T) =
        {z : ℂ | ∃ lam ∈ Lambda k T, z = lam + conj lam}) ↔ k = 1) := by
  sorry

end OMA.S_mo_316946_c2
