-- corrects: mse-2066932
import Mathlib

/-!
# Four hypergeometric identities with algebraic values

Source: https://math.stackexchange.com/questions/2066932

The source conjectures four identities, for real `N > 1`, between
`₂F₁(a, b; 1/2; (1 - 2w)^2)` with `a + b = 1/2` and `(N + 1)/2` times a constant times
`π ₂F₁(·, ·; 1; w) / K(k_m)`, where `w` is given by an eta quotient (by `j(τ)` in (4)), and adds
that for every integer `N > 1` both the argument `(1 - 2w)^2` and the value of the left-hand side
are algebraic numbers. It asks for rigorous proofs.

The statement on main only checks polynomial equations satisfied by the radicals appearing in the
four numerical examples.

Stated here: the four identities for all real `N > 1`, and, for every integer `N > 1`, the
algebraicity over `ℚ` of the argument and of the left-hand side in each of the four cases.

Non-vacuity. Each singular modulus `k_m` is asserted to exist, and so is the root `w` of (4) for
every real `N > 1`. Each identity is stated both for every `k` (resp. `w`) satisfying the defining
property and, explicitly, for some such `k` (resp. `w`), so no clause can hold only because its
hypothesis is never met. The domain conditions `0 < w < 1` and `(1 - 2w)^2 < 1` are asserted for
each `w`.

Conventions, checked against the Mathlib definitions of this toolchain:
* `₂F₁` is `ordinaryHypergeometric`, the sum of the hypergeometric series, which takes the junk
  value `0` outside its radius of convergence (radius `1` for these parameters). The asserted
  domain conditions keep every argument strictly inside that radius.
* `K(k) = ∫_0^{π/2} (1 - k^2 sin^2 θ)^{-1/2} dθ`, the complete elliptic integral with modulus `k`.
* `k_m` is the elliptic integral singular value: `0 < k_m < 1` and
  `K(√(1 - k_m^2)) / K(k_m) = √m`.
* `ModularForm.eta z = q^(1/24) ∏ (1 - q^(n+1))`, `q = exp(2 π i z)`, the usual Dedekind eta.
  On the imaginary axis its values are real and positive, so `Complex.re` loses nothing.
* `ModularForm.discriminant z = η(z)^24` and `E₄` is the Eisenstein series normalized to constant
  term `1`, so `j = 1728 E₄^3 / Δ` is the usual `j`, with `j(i) = 1728`.
* `j(N i)` is real for real `N > 0`, so equating it with a real number coerced to `ℂ` is exact.
  In (4), `w` is the smaller root, `0 < w < 1/2`.
The parameters `1/4`, `1/2`, ... are written as real divisions.
-/

namespace OMA.S_mse_2066932_c2

open Complex UpperHalfPlane ModularForm

/-- The complete elliptic integral of the first kind, with modulus `k`. -/
noncomputable def K (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- `k` is the elliptic integral singular value `k_m`. -/
def IsSingular (m : ℕ) (k : ℝ) : Prop :=
  0 < k ∧ k < 1 ∧ K (Real.sqrt (1 - k ^ 2)) / K k = Real.sqrt m

/-- The point `y i` of the upper half-plane, for `y > 0`. -/
noncomputable def pt (y : ℝ) (hy : 0 < y) : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy⟩

/-- The modular `j`-function, as a complex number. -/
noncomputable def jC (z : ℍ) : ℂ := 1728 * (E₄ z) ^ 3 / ModularForm.discriminant z

/-- `j(y i)` for real `y`, and `0` for `y ≤ 0` (never used there). This avoids carrying a
positivity proof as an argument. -/
noncomputable def jIm (y : ℝ) : ℂ :=
  if hy : 0 < y then jC (pt y hy) else 0

/-- `w` of (1), with `τ = N √(-4)`. -/
noncomputable def w1 (N : ℝ) : ℝ :=
  16 / (16 + ((ModularForm.eta (((N / 2 : ℝ) : ℂ) * Complex.I)) / (ModularForm.eta (((2 * N : ℝ) : ℂ) * Complex.I))) ^ 8).re

/-- `w` of (2), with `τ = N √(-3)`. -/
noncomputable def w2 (N : ℝ) : ℝ :=
  27 / (27 + ((ModularForm.eta (((N / Real.sqrt 3 : ℝ) : ℂ) * Complex.I)) /
    (ModularForm.eta (((N * Real.sqrt 3 : ℝ) : ℂ) * Complex.I))) ^ 12).re

/-- `w` of (3), with `τ = N √(-2)`. -/
noncomputable def w3 (N : ℝ) : ℝ :=
  64 / (64 + ((ModularForm.eta (((N / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) /
    (ModularForm.eta (((N * Real.sqrt 2 : ℝ) : ℂ) * Complex.I))) ^ 24).re

/-- `w` of (4): the smaller root of `12^3 / (4 w (1 - w)) = j(N i)`. -/
def IsW4 (N : ℝ) (w : ℝ) : Prop :=
  0 < w ∧ w < 1 / 2 ∧ ((12 ^ 3 / (4 * w * (1 - w)) : ℝ) : ℂ) = jIm N

/-- `w` lies in the open interval where both hypergeometric arguments, `w` and `(1 - 2w)^2`,
are strictly inside the radius of convergence `1`. -/
def InDomain (w : ℝ) : Prop :=
  0 < w ∧ w < 1 ∧ (1 - 2 * w) ^ 2 < 1

noncomputable def lhs1 (N : ℝ) : ℝ := ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 4) (1 / 4) (1 / 2) ((1 - 2 * w1 N) ^ 2))
noncomputable def lhs2 (N : ℝ) : ℝ := ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 6) (1 / 3) (1 / 2) ((1 - 2 * w2 N) ^ 2))
noncomputable def lhs3 (N : ℝ) : ℝ := ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 8) (3 / 8) (1 / 2) ((1 - 2 * w3 N) ^ 2))
noncomputable def lhs4 (w : ℝ) : ℝ := ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 12) (5 / 12) (1 / 2) ((1 - 2 * w) ^ 2))

theorem main :
    -- (1)
    (∃ k : ℝ, IsSingular 4 k) ∧
    (∀ N : ℝ, 1 < N → InDomain (w1 N) ∧
      (∀ k : ℝ, IsSingular 4 k →
        lhs1 N = (N + 1) / 2 * ((1 + Real.sqrt 2) / (4 * Real.sqrt 2)) *
          (Real.pi * ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 2) (1 / 2) 1 (w1 N) / K k))) ∧
      (∃ k : ℝ, IsSingular 4 k ∧
        lhs1 N = (N + 1) / 2 * ((1 + Real.sqrt 2) / (4 * Real.sqrt 2)) *
          (Real.pi * ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 2) (1 / 2) 1 (w1 N) / K k)))) ∧
    -- (2)
    (∃ k : ℝ, IsSingular 3 k) ∧
    (∀ N : ℝ, 1 < N → InDomain (w2 N) ∧
      (∀ k : ℝ, IsSingular 3 k →
        lhs2 N = (N + 1) / 2 * (1 / (27 : ℝ) ^ ((1 : ℝ) / 4)) *
          (Real.pi * ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 3) (2 / 3) 1 (w2 N) / K k))) ∧
      (∃ k : ℝ, IsSingular 3 k ∧
        lhs2 N = (N + 1) / 2 * (1 / (27 : ℝ) ^ ((1 : ℝ) / 4)) *
          (Real.pi * ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 3) (2 / 3) 1 (w2 N) / K k)))) ∧
    -- (3)
    (∃ k : ℝ, IsSingular 2 k) ∧
    (∀ N : ℝ, 1 < N → InDomain (w3 N) ∧
      (∀ k : ℝ, IsSingular 2 k →
        lhs3 N = (N + 1) / 2 * (Real.sqrt (1 + Real.sqrt 2) / (128 : ℝ) ^ ((1 : ℝ) / 4)) *
          (Real.pi * ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 4) (3 / 4) 1 (w3 N) / K k))) ∧
      (∃ k : ℝ, IsSingular 2 k ∧
        lhs3 N = (N + 1) / 2 * (Real.sqrt (1 + Real.sqrt 2) / (128 : ℝ) ^ ((1 : ℝ) / 4)) *
          (Real.pi * ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 4) (3 / 4) 1 (w3 N) / K k)))) ∧
    -- (4)
    (∃ k : ℝ, IsSingular 1 k) ∧
    (∀ N : ℝ, 1 < N →
      (∃ w : ℝ, IsW4 N w) ∧
      (∀ w : ℝ, IsW4 N w → InDomain w ∧
        (∀ k : ℝ, IsSingular 1 k →
          lhs4 w = (N + 1) / 2 * (1 / (12 : ℝ) ^ ((1 : ℝ) / 4)) *
            (Real.pi * ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 6) (5 / 6) 1 w / K k))) ∧
        (∃ k : ℝ, IsSingular 1 k ∧
          lhs4 w = (N + 1) / 2 * (1 / (12 : ℝ) ^ ((1 : ℝ) / 4)) *
            (Real.pi * ((₂F₁ : ℝ → ℝ → ℝ → ℝ → ℝ) (1 / 6) (5 / 6) 1 w / K k))))) ∧
    -- algebraicity for integer N > 1
    (∀ N : ℕ, 1 < N →
      InDomain (w1 N) ∧ InDomain (w2 N) ∧ InDomain (w3 N) ∧
      IsAlgebraic ℚ ((1 - 2 * w1 N) ^ 2) ∧ IsAlgebraic ℚ (lhs1 N) ∧
      IsAlgebraic ℚ ((1 - 2 * w2 N) ^ 2) ∧ IsAlgebraic ℚ (lhs2 N) ∧
      IsAlgebraic ℚ ((1 - 2 * w3 N) ^ 2) ∧ IsAlgebraic ℚ (lhs3 N) ∧
      (∃ w : ℝ, IsW4 N w) ∧
      ∀ w : ℝ, IsW4 N w →
        InDomain w ∧ IsAlgebraic ℚ ((1 - 2 * w) ^ 2) ∧ IsAlgebraic ℚ (lhs4 w)) := by
  sorry

end OMA.S_mse_2066932_c2
