-- corrects: mo-344237
import Mathlib

/-!
# An ODE argument of Hitchin

Source: https://mathoverflow.net/questions/344237
Credit: @yhay81

The question asks why the following statement is true. It is the summary of an argument in N. J. Hitchin,
On the construction of monopoles. Let `A` be a skew-Hermitian `n × n` matrix with distinct
eigenvalues and let `S : (-ε, ε) → 𝔲(n)` be real analytic. Then the equation
`dx/dt = (iA/t) x + i S(t) x` on `(0, ε)` has a basis of solutions `x_1, ..., x_n` such that
`t^(-λ_j) x_j → v_j` as `t → 0`, where `v_1, ..., v_n` is a basis of eigenvectors.

Convention for the `λ_j`. The source calls `λ_j` the eigenvalues of `A`. The coefficient of `1/t` is
`iA`, so the exponents in `t^(-λ_j)` have to be the eigenvalues of `iA`: for `n = 1` and `S = 0` the
solutions are the multiples of `t^λ` with `λ = iA`. The former edition used the eigenvalues of
`A` itself, which makes the claim false already for `n = 1`, `A = (i)`, `S = 0`. Here `λ_j` is the
eigenvalue of `iA` for `v_j`. It is a real number, because `iA` is Hermitian. The `v_j` are the same
vectors in both readings, since `A` and `iA` have the same eigenvectors, and the eigenvalues of `A` are
distinct exactly when those of `iA` are.

Other conventions. `S` is a function on `ℝ` of which only the values on `(-ε, ε)` matter, and it is
real analytic there when each entry is. `Basis of solutions` means that every solution on `(0, ε)` is
a linear combination of the `x_j` on `(0, ε)`, with unique complex coefficients. The statement is
made for every basis `v` of eigenvectors. The source adds that its `A` comes from an irreducible
representation of `𝔰𝔲(2)`; as in the displayed claim of the source, this is not assumed.
-/

namespace OMA.S_mo_344237_c2

open Set Filter Topology Matrix

/-- `x` solves `dx/dt = (iA/t) x + i S(t) x` on the interval `(0, ε)`. -/
def IsSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : ℝ → Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (x : ℝ → Fin n → ℂ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) ε,
    HasDerivAt x (((Complex.I / (t : ℂ)) • A) *ᵥ x t + (Complex.I • S t) *ᵥ x t) t

theorem main : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    ∀ (A : Matrix (Fin n) (Fin n) ℂ) (S : ℝ → Matrix (Fin n) (Fin n) ℂ),
    A ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) →
    (∀ t ∈ Ioo (-ε) ε, S t ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) →
    (∀ i j, AnalyticOnNhd ℝ (fun t => S t i j) (Ioo (-ε) ε)) →
    ∀ (lam : Fin n → ℝ) (v : Module.Basis (Fin n) ℂ (Fin n → ℂ)),
    Function.Injective lam →
    (∀ j, (Complex.I • A) *ᵥ v j = (lam j : ℂ) • v j) →
    ∃ x : Fin n → ℝ → Fin n → ℂ,
      (∀ j, IsSolution A S ε (x j)) ∧
      (∀ y : ℝ → Fin n → ℂ, IsSolution A S ε y →
        ∃! c : Fin n → ℂ, ∀ t ∈ Ioo (0 : ℝ) ε, y t = ∑ j, c j • x j t) ∧
      ∀ j, Tendsto (fun t : ℝ => t ^ (-lam j) • x j t) (𝓝[>] 0) (𝓝 (v j)) := by
  sorry

end OMA.S_mo_344237_c2
