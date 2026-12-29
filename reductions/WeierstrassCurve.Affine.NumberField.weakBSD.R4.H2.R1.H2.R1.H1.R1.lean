import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1_H1_R1

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain NumberField
open scoped nonZeroDivisors

open ArithmeticFunction

/-
For the odd sign, separate a local coefficient comparison, continuation
and sign for twists, and a lower bound involving only finite sums.

The two cutoffs in the lower bound are independent. For arbitrarily
large Taylor degrees N one needs arbitrarily long coefficient sums M,
with a common positive lower bound. No uniform error in N is required.
The sums converge first as M tends to infinity, using the logarithmic
derivatives at 2, and then as N tends to infinity, by the entire Taylor
expansion of the derivative. The resulting value is minus the derivative
at 1. The order computation at 1 allows the original L to have a pole.

The quadratic algebra, discriminant calculation, convergence argument
and convolution cast adapt my even-sign reduction PR #386412.
-/

/-- Local quadratic base change, only at positive powers of one rational
prime at a time. Here the product denotes Dirichlet convolution. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra.IsQuadraticExtension K F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (d : K),
    ¬ IsSquare d → IsSquare (algebraMap K F d) →
    let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
    T.IsElliptic → ∀ p n : ℕ, Nat.Prime p → 0 < n →
      (E⁄F).LFunction (p ^ n) = (E.LFunction * T.LFunction) (p ^ n)

/-- Entire continuation and stability of the odd sign on an open family
of square classes. No nonvanishing hypothesis is imposed. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 (-1)) →
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
    ∀ d : K, ¬ IsSquare d → (∀ v : K →+* ℝ, 0 < v d) →
      (∀ p ∈ S, IsSquare (algebraMap K (p.adicCompletion K) d)) →
      let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
      ∃ D : ℂ → ℂ, HasseWeil.HasAnalyticContinuation T D ∧
        Tendsto (fun z : ℂ => D (2 - z) / D z) (𝓝[≠] 1) (𝓝 (-1))

/-- Finite logarithmic moment test. On the twist side, this concerns
only integer Dirichlet coefficients and elementary weights at 2. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 (-1)) →
    ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite →
    ∃ d : K, ¬ IsSquare d ∧ (∀ v : K →+* ℝ, 0 < v d) ∧
      (∀ p ∈ S, IsSquare (algebraMap K (p.adicCompletion K) d)) ∧
      let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
      let a := fun k : ℕ => (T.LFunction k : ℂ)
      ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ N : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
        ε ≤ ‖∑ n ∈ Finset.range N, (Nat.factorial n : ℂ)⁻¹ *
          ∑ m ∈ Finset.range M, LSeries.term (LSeries.logMul^[n + 1] a) 2 m‖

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
      rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, _root_.map_zero, zero_mul, add_zero]⟩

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

/-- Negative reflection sign gives the necessary nonzero germ directly. -/
lemma reflected_germ {L : ℂ → ℂ}
    (h : Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 (-1))) :
    ∀ᶠ z in 𝓝[≠] (1 : ℂ), L z ≠ 0 := by
  filter_upwards [h.eventually_ne (neg_ne_zero.mpr one_ne_zero)] with z hz he
  exact hz (by simp [he])

lemma cast_convolution (a b : ArithmeticFunction ℤ) :
    ((↑) ∘ (a * b) : ℕ → ℂ) =
      LSeries.convolution ((↑) ∘ a) ((↑) ∘ b) := by
  ext n : 1
  simp [LSeries.convolution_def, ArithmeticFunction.mul_apply]

/-- A local power series with constant term one yields a multiplicative
arithmetic function. The proof also covers the default Nat.card value
so it needs no instance identifying the residue field. -/
lemma one_factor (k : Type) [Field k] (f : PowerSeries ℤ)
    (h : f.constantCoeff = 1) : (ofPowerSeries (Nat.card k) f).IsMultiplicative := by
  classical
  cases finite_or_infinite k with
  | inl hk =>
    let _ := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact isMultiplicative_ofPowerSeries_of_isPrimePow _ (FiniteField.isPrimePow_card k) f h
  | inr hk =>
    rw [Nat.card_eq_zero_of_infinite]
    have he : ofPowerSeries 0 f = 1 := by simp [ofPowerSeries, h]
    rw [he]
    exact isMultiplicative_one

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9721a68742694927283d787ea7ebeca99bfae42/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2.R1.H2.lean#L185-L188 (via LTS Wiki)
lemma mult {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) :
    E.LFunction.IsMultiplicative := by
  apply isMultiplicative_eulerProduct
  intro v
  apply one_factor
  simp [localPowerSeries]

lemma assemble {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    (E T : WeierstrassCurve K) (B : WeierstrassCurve F)
    (h : ∀ p n : ℕ, Nat.Prime p → 0 < n →
      B.LFunction (p ^ n) = (E.LFunction * T.LFunction) (p ^ n)) :
    B.LFunction = E.LFunction * T.LFunction := by
  have hm := (mult E).mul (mult T)
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (mult B) _ hm).mpr
  intro p n hp
  rcases n with _ | n
  · rw [pow_zero, (mult B).map_one, hm.map_one]
  · exact h p _ hp (Nat.succ_pos n)

lemma simple {D : ℂ → ℂ} (ha : AnalyticAt ℂ D 1)
    (hs : Tendsto (fun z : ℂ => D (2 - z) / D z) (𝓝[≠] 1) (𝓝 (-1)))
    (hd : deriv D 1 ≠ 0) : meromorphicOrderAt D 1 = 1 := by
  have h₀ : D 1 = 0 := by
    by_contra hn
    have h : ContinuousAt (fun z : ℂ => D (2 - z) / D z) 1 :=
      (ha.continuousAt.comp_of_eq (continuousAt_const.sub continuousAt_id)
        (by norm_num : (2 : ℂ) - 1 = 1)).div ha.continuousAt hn
    have hh := tendsto_nhds_unique hs (h.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num [show (2 : ℂ) - 1 = 1 by norm_num, div_self hn] at hh
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₀ hd]
  rfl

/-- A nonuniform two-stage lower bound suffices. The inner cutoff may
depend arbitrarily on the outer cutoff. -/
lemma two_limits {w : ℕ → ℕ → ℂ} {v : ℕ → ℂ} {c : ℂ}
    (hw : ∀ n, Tendsto (w n) atTop (𝓝 (v n))) (hv : Tendsto v atTop (𝓝 c))
    (h : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ∃ᶠ m in atTop, ε ≤ ‖w n m‖) :
    c ≠ 0 := by
  rintro rfl
  obtain ⟨ε, he, hf⟩ := h
  have hv' := hv.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε by simpa using he))
  obtain ⟨n, hn, hlt⟩ := (hf.and_eventually hv').exists
  obtain ⟨m, hm, hm'⟩ := (hn.and_eventually ((hw n).norm.eventually (gt_mem_nhds hlt))).exists
  exact (not_lt.mpr hm) hm'

/-- Recover the derivative at 1 from finite logarithmic moments at 2.
The 2-parameter limit is iterated. No derivative at the boundary of
convergence is taken term by term. -/
lemma moments {a : ℕ → ℂ} {D : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ D z)
    (he : D =ᶠ[𝓝 (2 : ℂ)] LSeries a)
    (hb : LSeries.abscissaOfAbsConv a < (2 : ℂ).re)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ N : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
      ε ≤ ‖∑ n ∈ Finset.range N, (Nat.factorial n : ℂ)⁻¹ *
        ∑ m ∈ Finset.range M, LSeries.term (LSeries.logMul^[n + 1] a) 2 m‖) :
    deriv D 1 ≠ 0 := by
  let w (N M : ℕ) := ∑ n ∈ Finset.range N, (Nat.factorial n : ℂ)⁻¹ *
      ∑ m ∈ Finset.range M, LSeries.term (LSeries.logMul^[n + 1] a) 2 m
  let b (n : ℕ) := (Nat.factorial n : ℂ)⁻¹ * LSeries (LSeries.logMul^[n + 1] a) 2
  have hw (N : ℕ) : Tendsto (w N) atTop (𝓝 (∑ n ∈ Finset.range N, b n)) := by
    apply tendsto_finsetSum
    intro n _
    have hn : LSeriesSummable (LSeries.logMul^[n + 1] a) 2 :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hb)
    exact tendsto_const_nhds.mul hn.hasSum.tendsto_sum_nat
  have ht := Complex.hasSum_taylorSeries_of_entire
    (show Differentiable ℂ (deriv D) from fun z => (ha z).deriv.differentiableAt) 2 1
  have hs : HasSum b (-deriv D 1) := by
    apply ht.neg.congr_fun
    intro n
    dsimp [b]
    rw [← iteratedDeriv_succ', he.iteratedDeriv_eq, LSeries_iteratedDeriv _ hb]
    simp only [Function.iterate_succ_apply, show (1 : ℂ) - 2 = -1 by norm_num, pow_succ]
    have hn : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination -((Nat.factorial n : ℂ)⁻¹ * LSeries (LSeries.logMul^[n] (LSeries.logMul a)) 2) * hn
  exact neg_ne_zero.mp (two_limits hw hs.tendsto_sum_nat h)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1.H1 := by
  intro hf ht hm K _ _ E _ L hL hr S hS
  obtain ⟨B, hB, hfamily⟩ := ht K E L hL hr
  obtain ⟨d, hd, hreal, hfin, hsum⟩ := hm K E L hL hr (S ∪ B) (hS.union hB)
  obtain ⟨D, hD, hsign⟩ := hfamily d hd hreal (fun p hp => hfin p (Or.inr hp))
  obtain ⟨F, fF, nF, aF, qF, hs, hre, hp⟩ :=
    makeField hd S hreal (fun p h => hfin p (Or.inl h))
  let T : WeierstrassCurve K := ⟨0, E.b₂ * d, 0, 8 * E.b₄ * d ^ 2, 16 * E.b₆ * d ^ 3⟩
  have he : (E⁄F).LFunction = E.LFunction * T.LFunction :=
    assemble E T (E⁄F) (hf K F E d hd hs (ellipticTwist E d hd))
  have hmd : Meromorphic D := fun z => (hD.1 z).meromorphicAt
  have hc {z : ℂ} (hz : 3 / 2 < z.re) : LSeriesSummable ((↑) ∘ T.LFunction) z :=
    convergence_of_germ hmd hD.2 (reflected_germ hsign) hz
  refine ⟨F, fF, nF, aF, qF, hre, hp, L * D, ⟨hL.1.mul hmd, ?_⟩, ?_⟩
  · intro z hz
    have hu := convergence_of_germ hL.1 hL.2 (reflected_germ hr) hz
    rw [Pi.mul_apply, hL.2 z hz, hD.2 z hz]
    change E.LSeries z * T.LSeries z = LSeries ((↑) ∘ (E⁄F).LFunction) z
    rw [he, cast_convolution, LSeries_convolution' hu (hc hz)]
    rfl
  · have hg : D =ᶠ[𝓝 (2 : ℂ)] T.LSeries :=
      eventually_of_mem ((Complex.isOpen_re_gt (3 / 2)).mem_nhds (by norm_num)) hD.2
    have hb : LSeries.abscissaOfAbsConv ((↑) ∘ T.LFunction : ℕ → ℂ) < (2 : ℂ).re := by
      have h := (hc (z := (7 / 4 : ℂ)) (by norm_num)).abscissaOfAbsConv_le
      exact h.trans_lt (by norm_num)
    have hn := moments (a := fun k : ℕ => (T.LFunction k : ℂ)) hD.1 hg hb hsum
    rw [meromorphicOrderAt_mul (hL.1 1) (hmd 1), simple (hD.1 1) hsign hn]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1_H1_R1
