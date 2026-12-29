-- corrects: mo-427457
import Mathlib

/-!
# From time-dependent Hamiltonians to time-dependent Poisson brackets

Source: https://mathoverflow.net/questions/427457
Credit: @yhay81

Question (Bedovlat): let `(M, {.,.})` be a smooth Poisson manifold and `H ∈ C^∞(M × ℝ, ℝ)`. Are there
`H₀ ∈ C^∞(M, ℝ)` and a smooth parameter-dependent Poisson bracket `{.,.}_t` on `M` such that
`{H(.,t), f} = {H₀, f}_t` for all `t ∈ ℝ` and all `f ∈ C^∞(M, ℝ)`? The Addendum expects a negative answer in
dimension 2 and points out that in higher dimensions there are plenty of symplectic forms.

The former edition states the affirmative claim for all manifolds at once, so a two-dimensional example,
the case which the Addendum already sets aside, is enough to refute it. Such an example says nothing on higher dimensions.

This edition states the negative answer on every nonempty symplectic manifold `M` of positive dimension:
it is not true that every `H` admits such `H₀` and `{.,.}_t`. The brackets `{.,.}_t` may be arbitrary Poisson
brackets, degenerate ones included. The symplectic forms `ω_t` of the second formulation in the source give
nondegenerate brackets, so that formulation has a negative answer too.

Conventions: `M` is a Hausdorff, second countable `C^∞` manifold without boundary, of dimension `n`. A Poisson
bracket is an `ℝ`-bilinear antisymmetric map on `C^∞(M, ℝ)` with the Leibniz rule and the Jacobi identity.
A symplectic manifold is given by its Poisson bracket, which is nondegenerate: `df_x ≠ 0` implies
`{f, g}(x) ≠ 0` for some `g`. The family `{.,.}_t` is smooth if `(x, t) ↦ {f, g}_t(x)` is smooth for all smooth
`f, g`. The case `n = 0`, where every bracket is zero, is excluded.

Argument: take `H(., t) = ∑ i, t ^ i f_i` with `f_i` equal to centred local coordinates near a point `x`. Antisymmetry
gives `{H(., t), H₀} = {H₀, H₀}_t = 0` for all `t`, so `H₀` commutes with every `f_i` and `dH₀ = 0` at `x`. Then
`{H(., t), .} = {H₀, .}_t` vanishes at `x`, although `dH(., 0) ≠ 0` there. The answer by Peter Plex gives another
obstruction, for symplectic forms `ω_t`: it compares the supports of `dH₀` and `dH(., t)`.

Not treated: for which `H`, or on which Poisson manifolds with a degenerate bracket, the answer is positive
(the source also asks for sufficient conditions and for a reference).
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_427457_c2

/-- The algebra `C^∞(M, ℝ)`. -/
abbrev Smooth (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type :=
  ContMDiffMap (𝓡 n) 𝓘(ℝ, ℝ) M ℝ ∞

/-- The space `C^∞(M × ℝ, ℝ)` of time-dependent Hamiltonians. -/
abbrev TimeSmooth (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type :=
  ContMDiffMap ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (M × ℝ) ℝ ∞

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The function `H(., t)` on `M`. -/
noncomputable def slice (H : TimeSmooth n M) (t : ℝ) : Smooth n M :=
  ⟨fun x => H (x, t), H.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩

/-- `B` is a Poisson bracket on `M`. -/
structure IsPoisson (B : Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] Smooth n M) : Prop where
  antisymm : ∀ f g, B f g = -B g f
  leibniz : ∀ f g h, B f (g * h) = B f g * h + g * B f h
  jacobi : ∀ f g h, B f (B g h) + B g (B h f) + B h (B f g) = 0

/-- The bracket `B` is nondegenerate, that is, it comes from a symplectic form:
a function whose differential at `x` is not zero has a nonzero bracket at `x` with some function. -/
def IsNondegenerate (B : Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] Smooth n M) : Prop :=
  ∀ (f : Smooth n M) (x : M), mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 → ∃ g : Smooth n M, B f g x ≠ 0

/-- The family `B t` of brackets depends smoothly on the parameter `t`. -/
def IsSmoothFamily (B : ℝ → Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] Smooth n M) : Prop :=
  ∀ f g : Smooth n M,
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => B p.2 f g p.1)

theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [Nonempty M]
    (B₀ : Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] Smooth n M),
    0 < n → IsPoisson B₀ → IsNondegenerate B₀ →
    ¬ ∀ H : TimeSmooth n M,
      ∃ (H₀ : Smooth n M) (B : ℝ → Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] Smooth n M),
        (∀ t, IsPoisson (B t)) ∧ IsSmoothFamily B ∧
        ∀ (t : ℝ) (f : Smooth n M), B₀ (slice H t) f = B t H₀ f := by
  sorry

end OMA.S_mo_427457_c2
