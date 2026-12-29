-- corrects: mo-496235
import Mathlib

/-!
# Inverse of a fourth order tensor, and the derivative of C with respect to the Hencky strain

Source: https://mathoverflow.net/questions/496235
Credit: @yhay81

The source ends with two questions about a deformation gradient `F` (3 by 3), the right Cauchy-Green tensor
`C = Fᵀ F = ∑ λ_k² N_k ⊗ N_k` and the Hencky strain `H = ∑ ln(λ_k) N_k ⊗ N_k`.

1. How to calculate the inverse of the fourth order tensor `K_{impq} = δ_{pm} F_{iq} + F_{ip} δ_{qm}`?
2. How to calculate `∂C_{pq} / ∂H_{kl}` from the spectral representations?

Both are answered below. The source wants them for the spatial tangent `c_{ijkl}`, which is not assembled here.

1. `K` has no inverse as a fourth order tensor. With `G = F⁻¹`, the tensor
   `L_{impq} = (G_{pi} δ_{qm} + G_{qi} δ_{pm}) / 4` satisfies
   `∑_{i,m} K_{imrs} L_{impq} = (δ_{rp} δ_{sq} + δ_{rq} δ_{sp}) / 2`,
   the identity on symmetric tensors. It is a one-sided inverse on symmetric tensors, and not the only one.
2. The function is `C(H) = exp (2 H)`, which takes the given `H` to `Fᵀ F`. Its derivative at `H` is
   `∂C_{pq} / ∂H_{kl} = ∑_{a,b} θ_{ab} N_a(p) N_b(q) N_a(k) N_b(l)`, where
   `θ_{ab} = (λ_a² - λ_b²) / (ln λ_a - ln λ_b)` if `λ_a ≠ λ_b`, and `θ_{ab} = 2 λ_a²` if `λ_a = λ_b`.
   This treats the nine entries of `H` as independent. For symmetric increments of `H` the version
   symmetrised in `k, l` gives the same result; this is the last clause.

Conventions. A fourth order tensor is a matrix indexed by pairs of indices, so that contraction over a pair is
the matrix product. `N k` is the `k`-th eigenvector and `N k p` its `p`-th component. The norm on matrices chosen
below only serves to speak of derivatives. In the comments, Carlo Beenakker reads the inverse in question 1 as the
reciprocal of each entry; here it is the inverse of the fourth order tensor, as the question says.

The former edition assumed a linear map that is already diagonal in a given orthonormal basis, with nonzero
eigenvalues, and inverted it. The tensor `K` of question 1 and a formula for `∂C / ∂H` in terms of `λ_k` and `N_k`
did not occur in it.
-/

namespace OMA.S_mo_496235_c2

open scoped Matrix.Norms.Operator

/-- Second order tensors in dimension three. -/
abbrev Tensor2 := Matrix (Fin 3) (Fin 3) ℝ

/-- Fourth order tensors in dimension three; the entry `T_{ijkl}` is `T (i, j) (k, l)`. -/
abbrev Tensor4 := Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ

/-- The Kronecker delta. -/
def δ (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- The tensor of question 1, `K_{impq} = δ_{pm} F_{iq} + F_{ip} δ_{qm}`. -/
def K (F : Tensor2) : Tensor4 :=
  Matrix.of fun im pq => δ pq.1 im.2 * F im.1 pq.2 + F im.1 pq.1 * δ pq.2 im.2

/-- `L_{impq} = (G_{pi} δ_{qm} + G_{qi} δ_{pm}) / 4` with `G = F⁻¹`. -/
noncomputable def L (F : Tensor2) : Tensor4 :=
  Matrix.of fun im pq => (F⁻¹ pq.1 im.1 * δ pq.2 im.2 + F⁻¹ pq.2 im.1 * δ pq.1 im.2) / 4

/-- The identity on symmetric tensors, `(δ_{rp} δ_{sq} + δ_{rq} δ_{sp}) / 2`. -/
noncomputable def symId : Tensor4 :=
  Matrix.of fun rs pq => (δ rs.1 pq.1 * δ rs.2 pq.2 + δ rs.1 pq.2 * δ rs.2 pq.1) / 2

/-- The tensor `∑ c_k N_k ⊗ N_k`. -/
def spectral (N : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) : Tensor2 :=
  Matrix.of fun p q => ∑ k, c k * (N k p * N k q)

/-- The right Cauchy-Green tensor as a function of the Hencky strain, `C(H) = exp (2 H)`. -/
noncomputable def cauchyGreen (H : Tensor2) : Tensor2 := NormedSpace.exp ((2 : ℝ) • H)

/-- `θ_{ab}`, the divided difference of `λ²` with respect to `ln λ`. -/
noncomputable def θ (lam : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  if lam a = lam b then 2 * lam a ^ 2
  else (lam a ^ 2 - lam b ^ 2) / (Real.log (lam a) - Real.log (lam b))

/-- `∂C_{pq} / ∂H_{kl}`, all nine entries of `H` being independent. -/
noncomputable def dCdH (N : Fin 3 → Fin 3 → ℝ) (lam : Fin 3 → ℝ) : Tensor4 :=
  Matrix.of fun pq kl =>
    ∑ a, ∑ b, θ lam a b * (N a pq.1 * N b pq.2) * (N a kl.1 * N b kl.2)

/-- The same tensor symmetrised in `k, l`. -/
noncomputable def dCdHsym (N : Fin 3 → Fin 3 → ℝ) (lam : Fin 3 → ℝ) : Tensor4 :=
  Matrix.of fun pq kl =>
    ∑ a, ∑ b, θ lam a b * (N a pq.1 * N b pq.2) * ((N a kl.1 * N b kl.2 + N a kl.2 * N b kl.1) / 2)

theorem main : ∀ (F : Tensor2) (N : Fin 3 → Fin 3 → ℝ) (lam : Fin 3 → ℝ),
    F.det ≠ 0 → (∀ a b, ∑ p, N a p * N b p = δ a b) → (∀ k, 0 < lam k) →
    F.transpose * F = spectral N (fun k => lam k ^ 2) →
    -- question 1
    (¬ IsUnit (K F) ∧ (K F).transpose * L F = symId) ∧
    -- question 2, at the Hencky strain `H`
    (∀ H : Tensor2, H = spectral N (fun k => Real.log (lam k)) →
      cauchyGreen H = F.transpose * F ∧
      DifferentiableAt ℝ cauchyGreen H ∧
      (∀ (X : Tensor2) (p q : Fin 3),
        fderiv ℝ cauchyGreen H X p q = ∑ k, ∑ l, dCdH N lam (p, q) (k, l) * X k l) ∧
      (∀ X : Tensor2, X.IsSymm → ∀ p q : Fin 3,
        fderiv ℝ cauchyGreen H X p q = ∑ k, ∑ l, dCdHsym N lam (p, q) (k, l) * X k l)) := by
  sorry

end OMA.S_mo_496235_c2
