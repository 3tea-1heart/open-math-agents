-- corrects: mo-431986
import Mathlib

/-!
# Critical points of `‖f‖²` for generic polynomial systems are not local minima

Source: https://mathoverflow.net/questions/431986
Credit: @yhay81

The source asks for a detailed proof of Lemma 2 of Shub and Smale, *On the Existence of Generally
Convergent Algorithms* (1986): let `f : ℂⁿ → ℂⁿ` be a generic polynomial system and `g = ‖f‖²`
(Hermitian norm); if `f θ ≠ 0` and `∇g(θ) = 0`, then `θ` is not a local minimum of `g`.

The former edition states the maximum modulus principle for vector-valued holomorphic maps, which is
not this lemma. This edition states the lemma itself.

`Coeff n d` is the space of all systems of `n` polynomials of degree at most `d` in `n` variables,
given by their coefficients, and `sys c` is the map with coefficients `c`. The asker
comments that the paper lists the conditions on the generic system. They are (a), (b), (c), where (c)
says that `g` is a Morse function; by Theorem 1 of the paper the systems satisfying them form an open
set of full measure. Accordingly `main` has two parts, for every `n` and every `d ≥ 1`:

* the conclusion holds for every system for which `g` is a Morse function;
* the conclusion holds for Lebesgue-almost every system, with no further hypothesis.

Conditions (a) and (b) are not needed for the first part, and `d ≥ 1` excludes systems of constants.
Some genericity is needed: in a comment, Alexandre Eremenko gives the system `(z, ε (z - 1))` on
`ℂ²` with small `ε`, for which the conclusion fails (`ε ≠ 0`). The condition `∇g(θ) = 0` is written
as the vanishing of the real derivative of `g`.

The source also asks how the lemma follows from the maximum principle, and whether it helps that `g`
is a Morse function. The proof given for this edition does not use the maximum principle; it uses
the second derivative of `g` along a kernel vector of `Df(θ)`, and Sard's theorem for the second part.
-/

namespace OMA.S_mo_431986_c2

/-- Exponents of the monomials of total degree at most `d` in `n` variables. -/
abbrev Mon (n d : ℕ) : Type := {m : Fin n → Fin (d + 1) // ∑ j, (m j : ℕ) ≤ d}

/-- Coefficients of the systems of `n` polynomials of degree at most `d` in `n` variables. -/
abbrev Coeff (n d : ℕ) : Type := Fin n → Mon n d → ℂ

/-- The polynomial map `ℂⁿ → ℂⁿ` with coefficients `c`. -/
noncomputable def sys {n d : ℕ} (c : Coeff n d) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => ∑ m : Mon n d, c i m * ∏ j, z j ^ (m.1 j : ℕ))

/-- The function `g = ‖f‖²`, with the Hermitian norm of `ℂⁿ`. -/
noncomputable def normSqSys {n d : ℕ} (c : Coeff n d) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖sys c z‖ ^ 2

/-- A (smooth) real function on `ℂⁿ` is Morse: at each critical point the real second derivative
is a nondegenerate bilinear form. -/
def IsMorse {n : ℕ} (g : EuclideanSpace ℂ (Fin n) → ℝ) : Prop :=
  ∀ z, fderiv ℝ g z = 0 → ∀ v, (∀ w, fderiv ℝ (fderiv ℝ g) z v w = 0) → v = 0

theorem main : ∀ n d : ℕ, 1 ≤ d →
    (∀ c : Coeff n d, IsMorse (normSqSys c) →
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ) ∧
    (∀ᵐ c : Coeff n d ∂MeasureTheory.volume,
      ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ) := by
  sorry

end OMA.S_mo_431986_c2
