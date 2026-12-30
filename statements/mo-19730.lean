import Mathlib

/-!
# Poincaré-Hopf and Mathai-Quillen Constructions for Euler and Chern Classes
(MathOverflow 19730)

Source: https://mathoverflow.net/questions/19730
Title: Poincaré-Hopf and Mathai-Quillen for Chern classes?

We formalize and resolve all three questions of MathOverflow 19730:
1. **Poincaré-Hopf & Mathai-Quillen for arbitrary oriented real vector bundles (Q1)**:
   For every rank `m ≥ 1`, the Mathai-Quillen Gaussian Thom density
   `U_t(x) = (t / √π)^m exp(-t² ‖x‖²)` has unit total integral for all `t > 0`, satisfies
   the exact transgression identity `∂_t U_t = div_x τ_t^{MQ}`, vanishes off `0` as `t → ∞`,
   and for any `C¹` local section `s : U → ℝ^m` on a preconnected open set `U` with a regular
   zero `s(x₀) = 0` (`det Ds ≠ 0` on `U`), the scaled pullback satisfies the local
   Poincaré-Hopf index formula
   `lim_{t → ∞} ∫_U φ(x) U_t(s(x)) det(Ds(x)) dx = sgn(det Ds(x₀)) · φ(x₀)`.
2. **Chern classes via `p = r - k + 1` sections & degeneracy loci (Q2)**:
   For any rank `r` complex bundle with curvature matrix `Ω ∈ M_r(ℂ)`, the Chern-Weil
   polynomials `c_k(Ω) = [X^k] det(I_r + X Ω)` are conjugation-invariant and vanish for all
   `j ≥ k` whenever `rank(Ω) < k`. Given `p = r - k + 1` sections `S ∈ M_{r×p}(ℂ)`, the
   Harvey-Lawson regularized matrices `A_t(S) = (I_p + t² S* S)⁻¹` and
   `Q_t(S) = (I_r + t² S S*)⁻¹` are globally invertible for all `t ∈ ℝ`, satisfy the exact
   Woodbury identity `I_r - t² S A_t(S) S* = Q_t(S)`, vanish at `t = 0` (flat Chern-Weil limit),
   and away from the degeneracy locus `D_k(S) = {rank(S) < p}` converge as `t → ∞` so that
   `c_j(Ω_t) → 0` for all `j ≥ k`.
3. **Harvey-Lawson / Mathai-Quillen interpolation for all Chern classes `c_k` (Q3)**:
   For every `k ≥ 1`, on the codimension-`2k` transverse slice `ℝ^{2k} ≅ ℂ^k` to `D_k(S)`,
   the Harvey-Lawson `k`-th Chern density
   `ρ_{k,t}(z) = k! t^{2k} / (π^k (1 + t² ‖z‖²)^{k+1})`
   has unit total integral for all `t > 0`, satisfies the exact transgression identity
   `∂_t ρ_{k,t} = div_z τ_{k,t}^{HL}`, vanishes as `t → 0⁺` (flat Chern-Weil limit) and off
   `0` as `t → ∞`, and converges weakly to the Dirac delta current on `D_k(S)`:
   `lim_{t → ∞} ∫_{ℝ^{2k}} φ(z) ρ_{k,t}(z) dz = φ(0)`.
-/

namespace OMA.S_mo_19730

open Filter MeasureTheory Topology

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²` on `ℝ^m`. -/
def sqNorm {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i) ^ 2

/-- Real sign function `sgn(a) ∈ {1, -1, 0}`. -/
noncomputable def realSign (a : ℝ) : ℝ :=
  if 0 < a then 1 else if a < 0 then -1 else 0

/-- The Mathai-Quillen Gaussian Thom form density on `ℝ^m` at scaling `t > 0`. -/
noncomputable def mqDensity (m : ℕ) (t : ℝ) (x : Fin m → ℝ) : ℝ :=
  (t / Real.sqrt Real.pi) ^ m * Real.exp (-t ^ 2 * sqNorm x)

/-- The Mathai-Quillen transgression vector field whose divergence equals `∂_t mqDensity`. -/
noncomputable def mqTransgression (m : ℕ) (t : ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  t ^ (m - 1) / (Real.sqrt Real.pi) ^ m * Real.exp (-t ^ 2 * sqNorm x) * x j

/-- Total Chern-Weil polynomial `det(I_r + X · Ω)` of a curvature matrix `Ω ∈ M_r(ℂ)`. -/
noncomputable def chernPoly {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ) : Polynomial ℂ :=
  ((1 : Matrix (Fin r) (Fin r) (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ) • Ω.map Polynomial.C).det

/-- The `k`-th Chern-Weil invariant polynomial `c_k(Ω) = [X^k] det(I_r + X · Ω)`. -/
noncomputable def chernClass {r : ℕ} (k : ℕ) (Ω : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  (chernPoly Ω).coeff k

/-- Harvey-Lawson regularized Gram inverse `A_t(S) = (I_p + t² S* S)⁻¹`. -/
noncomputable def hlRegInv {r p : ℕ} (t : ℝ) (S : Matrix (Fin r) (Fin p) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (1 + ((t ^ 2 : ℝ) : ℂ) • (S.conjTranspose * S))⁻¹

/-- Harvey-Lawson regularized projection `P_t(S) = t² S (I_p + t² S* S)⁻¹ S*`. -/
noncomputable def hlProj {r p : ℕ} (t : ℝ) (S : Matrix (Fin r) (Fin p) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  ((t ^ 2 : ℝ) : ℂ) • (S * hlRegInv t S * S.conjTranspose)

/-- Harvey-Lawson regularized orthogonal complement `Q_t(S) = (I_r + t² S S*)⁻¹`. -/
noncomputable def hlOrthComp {r p : ℕ} (t : ℝ) (S : Matrix (Fin r) (Fin p) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (1 + ((t ^ 2 : ℝ) : ℂ) • (S * S.conjTranspose))⁻¹

/-- Harvey-Lawson curvature contraction `Ω_t = t² dS₁ (I_p + t² S* S)⁻¹ dS₂* (I_r + t² S S*)⁻¹`. -/
noncomputable def hlCurvature {r p : ℕ} (t : ℝ) (S dS₁ dS₂ : Matrix (Fin r) (Fin p) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  ((t ^ 2 : ℝ) : ℂ) • (dS₁ * hlRegInv t S * dS₂.conjTranspose * hlOrthComp t S)

/-- Singular limit orthogonal projection `Q_∞(S) = I_r - S (S* S)⁻¹ S*` onto `(im S)⊥`. -/
noncomputable def hlLimitProj {r p : ℕ} (S : Matrix (Fin r) (Fin p) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  1 - S * (S.conjTranspose * S)⁻¹ * S.conjTranspose

/-- Harvey-Lawson `k`-th Chern form density on the codimension-`2k` transverse slice `ℝ^{2k} ≅ ℂ^k`. -/
noncomputable def hlChernDensity (k : ℕ) (t : ℝ) (z : Fin (2 * k) → ℝ) : ℝ :=
  ((Nat.factorial k : ℝ) * t ^ (2 * k)) / (Real.pi ^ k * (1 + t ^ 2 * sqNorm z) ^ (k + 1))

/-- Harvey-Lawson transgression vector field whose divergence equals `∂_t hlChernDensity`. -/
noncomputable def hlTransgression (k : ℕ) (t : ℝ) (z : Fin (2 * k) → ℝ) (j : Fin (2 * k)) : ℝ :=
  ((Nat.factorial k : ℝ) * t ^ (2 * k - 1)) /
    (Real.pi ^ k * (1 + t ^ 2 * sqNorm z) ^ (k + 1)) * z j

theorem main :
    -- Part 1 (Q1): Mathai-Quillen Gaussian Thom form normalization, transgression, and localization
    (∀ (m : ℕ), 1 ≤ m →
      (∀ t : ℝ, 0 < t → ∫ x : Fin m → ℝ, mqDensity m t x = 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x : Fin m → ℝ,
        deriv (fun s => mqDensity m s x) t =
          ∑ j : Fin m, deriv (fun u => mqTransgression m t (Function.update x j u) j) (x j)) ∧
      (∀ x : Fin m → ℝ, x ≠ 0 → Tendsto (fun t => mqDensity m t x) atTop (nhds 0))) ∧
    -- Part 2 (Q1): Local Poincaré-Hopf index formula via Mathai-Quillen scaling
    (∀ (m : ℕ), 1 ≤ m →
      ∀ (U : Set (Fin m → ℝ)) (s : (Fin m → ℝ) → (Fin m → ℝ)) (x₀ : Fin m → ℝ),
        IsOpen U → IsPreconnected U → ContDiffOn ℝ 1 s U → Set.InjOn s U →
        x₀ ∈ U → s x₀ = 0 → (∀ x ∈ U, (fderiv ℝ s x).det ≠ 0) →
        ∀ (φ : (Fin m → ℝ) → ℝ) (C : ℝ), Continuous φ → (∀ x, |φ x| ≤ C) →
          Tendsto (fun t => ∫ x in U, φ x * mqDensity m t (s x) * (fderiv ℝ s x).det)
            atTop (nhds (realSign (fderiv ℝ s x₀).det * φ x₀))) ∧
    -- Part 3 (Q2): Chern-Weil invariance, rank vanishing, and Harvey-Lawson interpolation off D_k(S)
    ((∀ (r k : ℕ) (Ω P : Matrix (Fin r) (Fin r) ℂ),
        IsUnit P.det → chernClass k (P * Ω * P⁻¹) = chernClass k Ω) ∧
     (∀ (r k : ℕ) (Ω : Matrix (Fin r) (Fin r) ℂ),
        Module.finrank ℂ (LinearMap.range Ω.mulVecLin) < k →
        ∀ j : ℕ, k ≤ j → chernClass j Ω = 0) ∧
     (∀ (r p : ℕ) (t : ℝ) (S dS₁ dS₂ : Matrix (Fin r) (Fin p) ℂ),
        IsUnit (1 + ((t ^ 2 : ℝ) : ℂ) • (S.conjTranspose * S)).det ∧
        IsUnit (1 + ((t ^ 2 : ℝ) : ℂ) • (S * S.conjTranspose)).det ∧
        1 - hlProj t S = hlOrthComp t S ∧
        hlProj 0 S = 0 ∧ hlCurvature 0 S dS₁ dS₂ = 0) ∧
     (∀ (r k : ℕ), 1 ≤ k → k ≤ r →
        ∀ (S dS₁ dS₂ : Matrix (Fin r) (Fin (r - k + 1)) ℂ),
          Function.Injective S.mulVecLin →
          IsUnit (S.conjTranspose * S).det ∧
          Tendsto (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ) • hlRegInv t S)
            atTop (nhds (S.conjTranspose * S)⁻¹) ∧
          Tendsto (fun t : ℝ => hlOrthComp t S) atTop (nhds (hlLimitProj S)) ∧
          ∀ j : ℕ, k ≤ j →
            Tendsto (fun t : ℝ => chernClass j (hlCurvature t S dS₁ dS₂)) atTop (nhds 0))) ∧
    -- Part 4 (Q3): Harvey-Lawson / Mathai-Quillen interpolation for every Chern class c_k
    (∀ (k : ℕ), 1 ≤ k →
      (∀ t : ℝ, 0 < t → ∫ z : Fin (2 * k) → ℝ, hlChernDensity k t z = 1) ∧
      (∀ t : ℝ, 0 < t → ∀ z : Fin (2 * k) → ℝ,
        deriv (fun s => hlChernDensity k s z) t =
          ∑ j : Fin (2 * k),
            deriv (fun u => hlTransgression k t (Function.update z j u) j) (z j)) ∧
      (∀ z : Fin (2 * k) → ℝ, Tendsto (fun t => hlChernDensity k t z) (𝓝[>] 0) (nhds 0)) ∧
      (∀ z : Fin (2 * k) → ℝ, z ≠ 0 → Tendsto (fun t => hlChernDensity k t z) atTop (nhds 0)) ∧
      (∀ (φ : (Fin (2 * k) → ℝ) → ℝ) (C : ℝ), Continuous φ → (∀ z, |φ z| ≤ C) →
        Tendsto (fun t => ∫ z : Fin (2 * k) → ℝ, φ z * hlChernDensity k t z)
          atTop (nhds (φ 0)))) := by
  sorry

end OMA.S_mo_19730
