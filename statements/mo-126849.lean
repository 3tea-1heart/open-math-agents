import Mathlib

/-!
# Twists of CM modular forms

Source: https://mathoverflow.net/questions/126849
Credit: @SirMacke

(Written from the Left to Solve transcription of the question, which includes its definitions.)

`K` is an imaginary quadratic field of class number one, `E/ℚ` an elliptic curve with CM by `𝓞 K`,
`ψ` its Grössencharacter, of conductor `𝔣`, and `𝔟` an ideal coprime to `𝔣` and to the discriminant.
Put `N = |Δ_K| N(𝔣) N(𝔟)` and let `L = K(𝔟)` be the ray class field. The question is whether there is
a morphism `π : X₁(N) → E` defined over `L` such that the conjugates of `π^* ω_E` under `Gal(L/K)`
span the same space as the forms `g_{ψη}`, for `η` running over the characters of the ray class
group modulo `𝔟`. `main` is the affirmative answer, for all such data.

## Conventions

*The curve.* `E` is given by a Weierstrass equation `W` over `ℤ`, and `ω_E = dx / (2y + a₁x + a₃)`.
Changing the equation multiplies `ω_E` by a nonzero rational number, which is harmless: compose `π`
with multiplication by an integer. The period lattice `Λ` of `(E, ω_E)` is the lattice with
`g₂(Λ) = c₄/12` and `g₃(Λ) = c₆/216`; then `E(ℂ) = ℂ/Λ` and `ω_E = du`. The endomorphism ring of
`E` is `{a ∈ ℂ | a Λ ⊆ Λ}`, so CM by the maximal order `𝓞 K` means `𝓞 K · Λ ⊆ Λ`.

*The Grössencharacter.* Characters are functions on all integral ideals, extended by zero to the
ideals which are not prime to the modulus. `ψ` satisfies `ψ((α)) = α` for `α ≡ 1 mod 𝔣`, `𝔣` is the
smallest modulus with this property, and `ψ` is attached to `E`: for each prime `p` not dividing the
discriminant of `W`, the `p`-th coefficient of `g_ψ` is `a_p(E) = p + 1 - #E(𝔽_p)`.

*The twists.* A character `η` of the ray class group is a function on the ideals prime to `𝔟`, and
`g_{ψη} = ∑ ψ(𝔞) η(𝔞) q^{N𝔞}` over the ideals `𝔞` prime to `𝔣𝔟`.

*The ray class field.* `K` has no real place, so `K(𝔟)` is the finite Galois extension of `K` in
which a prime `𝔭 ∤ 𝔟` splits completely exactly when `𝔭 = (α)` with `α ≡ 1 mod 𝔟`. By Bauer's
theorem this determines the field.

*The morphism.* `X₁(N)` is the model over `ℚ` in which rationality is read off `q`-expansions at the
cusp `∞`, and this cusp is rational. A morphism `π : X₁(N) → E = ℂ/Λ` lifts to a holomorphic function
`F` on the upper half plane with `F(γz) - F(z) ∈ Λ` for `γ ∈ Γ₁(N)`, and `π^* ω_E = dF = 2πi f(z) dz`
with `f` a cusp form of weight two; conversely such an `F` defines a morphism. If `π` is defined over
`L`, so is its translate by `π(∞) ∈ E(L)`, with the same `π^* ω_E`; hence we may take `π(∞) = 0`,
that is `F → 0` at `i∞`. For such `π`, being defined over `L` means that `f` has coefficients in `L`:
if `σ` fixes `L`, then `π^σ` and `π` have the same pullback of `ω_E` and the same value at `∞`.
The conjugate of `π^* ω_E` by `σ` has the coefficients `σ (c n)`. The constant `2πi` does not affect
the spans, which are compared through `q`-expansions.
-/

namespace OMA.S_mo_126849

open NumberField UpperHalfPlane Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup

noncomputable section

section Characters

variable {K : Type} [Field K] [NumberField K]

/-- `χ` is supported exactly on the ideals prime to `𝔪`. -/
def HasSupport (χ : Ideal (𝓞 K) →* ℂ) (𝔪 : Ideal (𝓞 K)) : Prop :=
  ∀ 𝔞 : Ideal (𝓞 K), χ 𝔞 ≠ 0 ↔ IsCoprime 𝔞 𝔪

/-- `ψ` is a Grössencharacter of `K` with `ψ((α)) = α` for `α ≡ 1 mod 𝔣`, of conductor `𝔣`. -/
def IsGrossencharacter [Algebra K ℂ] (ψ : Ideal (𝓞 K) →* ℂ) (𝔣 : Ideal (𝓞 K)) : Prop :=
  𝔣 ≠ ⊥ ∧ HasSupport ψ 𝔣 ∧
    (∀ α : 𝓞 K, α - 1 ∈ 𝔣 → ψ (Ideal.span {α}) = algebraMap K ℂ α) ∧
    ∀ 𝔪 : Ideal (𝓞 K),
      (∀ α : 𝓞 K, IsCoprime (Ideal.span {α}) 𝔣 → α - 1 ∈ 𝔪 →
        ψ (Ideal.span {α}) = algebraMap K ℂ α) → 𝔪 ≤ 𝔣

/-- `η` is a character of the ray class group of `K` modulo `𝔟` (`K` has no real places). -/
def IsRayClassCharacter (η : Ideal (𝓞 K) →* ℂ) (𝔟 : Ideal (𝓞 K)) : Prop :=
  HasSupport η 𝔟 ∧ ∀ α : 𝓞 K, α - 1 ∈ 𝔟 → η (Ideal.span {α}) = 1

/-- The `n`-th coefficient of `g_χ = ∑ χ(𝔞) q^{N𝔞}`. -/
def thetaCoeff (χ : Ideal (𝓞 K) →* ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ 𝔞 ∈ {𝔞 : Ideal (𝓞 K) | Ideal.absNorm 𝔞 = n}, χ 𝔞

/-- `L` is the ray class field of `K` modulo `𝔟` (`K` has no real places). -/
def IsRayClassField [Algebra K ℂ] (L : IntermediateField K ℂ) (𝔟 : Ideal (𝓞 K)) : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧
    ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → IsCoprime 𝔭 𝔟 →
      ((∀ 𝔓 : Ideal (𝓞 L), 𝔓.IsPrime → 𝔓.LiesOver 𝔭 →
          𝔓.ramificationIdx (𝓞 K) = 1 ∧ 𝔓.inertiaDeg (𝓞 K) = 1) ↔
        ∃ α : 𝓞 K, 𝔭 = Ideal.span {α} ∧ α - 1 ∈ 𝔟)

end Characters

/-- `Λ` is the period lattice of the curve `W` with respect to `dx / (2y + a₁x + a₃)`. -/
def IsPeriodLattice (W : WeierstrassCurve ℤ) (Λ : PeriodPair) : Prop :=
  Λ.g₂ = (W.c₄ : ℂ) / 12 ∧ Λ.g₃ = (W.c₆ : ℂ) / 216

/-- `p + 1 - #E(𝔽_p)`, where `#E(𝔽_p)` is the number of affine solutions plus one. -/
def frobeniusTrace (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  p - Nat.card {P : ZMod p × ZMod p //
    (W.map (Int.castRingHom (ZMod p))).toAffine.Equation P.1 P.2}

/-- `ψ` is attached to `W`: `g_ψ` has the coefficients `a_p` of `W` at the primes `p ∤ Δ(W)`. -/
def IsAttachedTo {K : Type} [Field K] [NumberField K] (ψ : Ideal (𝓞 K) →* ℂ)
    (W : WeierstrassCurve ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W.Δ → thetaCoeff ψ p = (frobeniusTrace W p : ℂ)

/-- A morphism `π : X₁(N) → E = ℂ/Λ` with `π(∞) = 0`, given by its lift `F` to the upper half
plane, with `π^* ω_E = 2πi f(z) dz`. -/
structure IsMorphism (N : ℕ) (Λ : PeriodPair) (F : ℍ → ℂ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) : Prop where
  deriv : ∀ z : ℍ, HasDerivAt (fun w : ℂ => F (ofComplex w)) (2 * Real.pi * Complex.I * f z) z
  periods : ∀ γ ∈ Gamma1 N, ∀ z : ℍ, F (γ • z) - F z ∈ Λ.lattice
  infty : Tendsto F atImInfty (𝓝 0)

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ],
      Module.finrank ℚ K = 2 → IsTotallyComplex K → classNumber K = 1 →
    ∀ (W : WeierstrassCurve ℤ) (Λ : PeriodPair), W.Δ ≠ 0 → IsPeriodLattice W Λ →
      (∀ a : 𝓞 K, ∀ l ∈ Λ.lattice, algebraMap K ℂ a * l ∈ Λ.lattice) →
    ∀ (𝔣 : Ideal (𝓞 K)) (ψ : Ideal (𝓞 K) →* ℂ), IsGrossencharacter ψ 𝔣 → IsAttachedTo ψ W →
    ∀ 𝔟 : Ideal (𝓞 K), 𝔟 ≠ ⊥ → IsCoprime 𝔟 𝔣 →
      IsCoprime 𝔟 (Ideal.span {((discr K : ℤ) : 𝓞 K)}) →
    ∀ L : IntermediateField K ℂ, IsRayClassField L 𝔟 →
    ∃ (F : ℍ → ℂ)
      (f : CuspForm ((Gamma1 ((discr K).natAbs * Ideal.absNorm 𝔣 * Ideal.absNorm 𝔟)).map
        (mapGL ℝ)) 2)
      (c : ℕ → L),
      IsMorphism _ Λ F f ∧
      (∀ n, (qExpansion 1 f).coeff n = (c n : ℂ)) ∧
      Submodule.span ℂ (Set.range fun (σ : L ≃ₐ[K] L) (n : ℕ) => ((σ (c n) : L) : ℂ)) =
        Submodule.span ℂ {g : ℕ → ℂ | ∃ η : Ideal (𝓞 K) →* ℂ, IsRayClassCharacter η 𝔟 ∧
          g = thetaCoeff (ψ * η)} := by
  sorry

end

end OMA.S_mo_126849
