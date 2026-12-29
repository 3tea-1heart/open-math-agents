import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1_H1_R1

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain NumberField
open scoped nonZeroDivisors

/-
Pass to a twist over the original field. Completing the square with
X = 4x and Y = 8y + 4a₁x + 4a₃ gives the model with coefficients
b₂, 8b₄, 16b₆. Twist these by d, d², d³ respectively.

The first input is formal and concerns integer coefficients only.
The second is a central nonvanishing problem over K, with local
conditions directly on a square class. Neither input assumes the
existence of a continuation over a larger field.
-/

/-- Quadratic Artin formalism for the formal Dirichlet series.
The product on the right is Dirichlet convolution. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra.IsQuadraticExtension K F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : K),
    ¬ IsSquare d → IsSquare (algebraMap K F d) →
    let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
    T.IsElliptic → (E⁄F).LFunction = E.LFunction * T.LFunction

/-- A locally prescribed nontrivial twist over K whose continuation is
regular and nonzero at the center. No extension field occurs here. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 1) →
    ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite →
    ∃ d : K, ¬ IsSquare d ∧ (∀ v : K →+* ℝ, 0 < v d) ∧
      (∀ p ∈ S, IsSquare (algebraMap K (p.adicCompletion K) d)) ∧
      let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
      ∃ D : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation T D ∧ AnalyticAt ℂ D 1 ∧ D 1 ≠ 0

/-- The discriminant of the chosen integral model scales by 2¹² d⁶. -/
lemma ellipticTwist {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K)
    [E.IsElliptic] (d : K) (hd : ¬ IsSquare d) :
    (⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩ : WeierstrassCurve K).IsElliptic := by
  have h : d ≠ 0 := fun he => hd ⟨0, by simp [he]⟩
  let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
  have hΔ : T.Δ = 2 ^ 12 * d ^ 6 * E.Δ := by
    simp only [T, Δ, b₂, b₄, b₆, b₈]
    ring
  have hscale : (2 : K) ^ 12 * d ^ 6 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ h)
  refine ⟨show IsUnit T.Δ from ?_⟩
  rw [hΔ]
  exact (isUnit_iff_ne_zero.mpr hscale).mul E.isUnit_Δ

/-- A square in an extension gives an evaluation map for the quadratic algebra. -/
lemma specializeRoot {K A : Type} [Field K] [Field A] [Algebra K A] {d : K}
    (h : IsSquare (algebraMap K A d)) :
    Nonempty (QuadraticAlgebra K d 0 →ₐ[K] A) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨QuadraticAlgebra.lift ⟨r, by simp [Algebra.smul_def, hr]⟩⟩

/-- Real specialization is stated over the given embedding of the base. -/
lemma realRoot {K : Type} [Field K] {d : K} (v : K →+* ℝ) (h : 0 < v d) :
    ∃ w : QuadraticAlgebra K d 0 →+* ℝ, w.comp (algebraMap K _) = v := by
  let : Algebra K ℝ := v.toAlgebra
  obtain ⟨w⟩ := specializeRoot (K := K) (A := ℝ) (d := d)
    ⟨Real.sqrt (v d), (Real.mul_self_sqrt h.le).symm⟩
  exact ⟨w.toRingHom, RingHom.ext fun a => w.commutes a⟩

lemma makeField {K : Type} [Field K] [NumberField K] {d : K} (hd : ¬ IsSquare d)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hr : ∀ v : K →+* ℝ, 0 < v d)
    (hs : ∀ p ∈ S, IsSquare (algebraMap K (p.adicCompletion K) d)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F),
      Algebra.IsQuadraticExtension K F ∧ IsSquare (algebraMap K F d) ∧
      (∀ v : K →+* ℝ, ∃ w : F →+* ℝ, w.comp (algebraMap K F) = v) ∧
      (∀ p ∈ S, Nonempty (F →ₐ[K] p.adicCompletion K)) := by
  let : Fact (∀ r : K, r ^ 2 ≠ d + 0 * r) :=
    ⟨fun r h => hd ⟨r, by simpa [pow_two] using h.symm⟩⟩
  let F := QuadraticAlgebra K d 0
  let : NumberField F := NumberField.of_module_finite K F
  refine ⟨F, inferInstance, inferInstance, inferInstance, ?_, ?_, fun v => realRoot v (hr v),
    fun p hp => specializeRoot (hs p hp)⟩
  · exact ⟨QuadraticAlgebra.finrank_eq_two d 0⟩
  · exact ⟨QuadraticAlgebra.omega, by
      rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]⟩

/-- If the Dirichlet series diverged at s, its Lean value would be zero
on the whole open strip between the cutoff and re(s). Meromorphicity
then forces a zero germ everywhere, contradicting the one at x. -/
lemma convergence_of_germ {a : ℕ → ℂ} {L : ℂ → ℂ} {x : ℂ} {b : ℝ}
    (hL : Meromorphic L) (ha : ∀ z : ℂ, b < z.re → L z = LSeries a z)
    (hx : ∀ᶠ z in 𝓝[≠] x, L z ≠ 0) {s : ℂ} (hs : b < s.re) :
    LSeriesSummable a s := by
  by_contra hn
  obtain ⟨r, hr, hr'⟩ := exists_between hs
  have hz : meromorphicOrderAt L (r : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hlo : ∀ᶠ z : ℂ in 𝓝 (r : ℂ), b < z.re :=
      (Complex.isOpen_re_gt b).mem_nhds hr
    have hhi : ∀ᶠ z : ℂ in 𝓝 (r : ℂ), z.re < s.re :=
      (Complex.isOpen_re_lt s.re).mem_nhds hr'
    filter_upwards [hlo.filter_mono nhdsWithin_le_nhds,
      hhi.filter_mono nhdsWithin_le_nhds] with z hz hz'
    rw [ha z hz]
    exact LSeries.eq_zero_of_not_LSeriesSummable _ _ fun h =>
      hn (h.of_re_le_re hz'.le)
  have hx' : meromorphicOrderAt L x ≠ ⊤ := by
    intro h
    obtain ⟨z, hu, hv⟩ := (hx.and (meromorphicOrderAt_eq_top_iff.mp h)).exists
    exact hu hv
  exact hL.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x, hx'⟩ r hz

/-- Positive reflection sign gives the necessary nonzero germ directly. -/
lemma reflected_germ {L : ℂ → ℂ}
    (h : Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 1)) :
    ∀ᶠ z in 𝓝[≠] (1 : ℂ), L z ≠ 0 := by
  filter_upwards [h.eventually_ne one_ne_zero] with z hz he
  exact hz (by simp [he])

lemma cast_convolution (a b : ArithmeticFunction ℤ) :
    ((↑) ∘ (a * b) : ℕ → ℂ) =
      LSeries.convolution ((↑) ∘ a) ((↑) ∘ b) := by
  ext n : 1
  simp [LSeries.convolution_def, ArithmeticFunction.mul_apply]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1.H1 := by
  intro hf ht K _ _ E _ L hL hr S hS
  obtain ⟨d, hd, hreal, hfin, D, hD, ha, hn⟩ := ht K E L hL hr S hS
  obtain ⟨F, fF, nF, aF, qF, hs, hre, hp⟩ := makeField hd S hreal hfin
  let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
  have he : (E⁄F).LFunction = E.LFunction * T.LFunction :=
    hf K F E d hd hs (ellipticTwist E d hd)
  have h₀ := reflected_germ hr
  have h₁ : Tendsto D (𝓝[≠] 1) (𝓝 (D 1)) :=
    ha.continuousAt.continuousWithinAt
  refine ⟨F, fF, nF, aF, qF, hre, hp, L * D, ⟨hL.1.mul hD.1, ?_⟩, D 1, hn, ?_⟩
  · intro z hz
    have hu := convergence_of_germ hL.1 hL.2 h₀ hz
    have hv := convergence_of_germ hD.1 hD.2 (h₁.eventually_ne hn) hz
    rw [Pi.mul_apply, hL.2 z hz, hD.2 z hz]
    change E.LSeries z * T.LSeries z = LSeries ((↑) ∘ (E⁄F).LFunction) z
    rw [he, cast_convolution, LSeries_convolution' hu hv]
    rfl
  · apply h₁.congr'
    filter_upwards [h₀] with z hz
    rw [Pi.div_apply, Pi.mul_apply, mul_div_cancel_left₀ _ hz]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H1_R1_H1_R1
