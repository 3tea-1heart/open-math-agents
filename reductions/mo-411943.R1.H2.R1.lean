import OMAReductions.R_mo_411943_R1

-- Reduction mo-411943.R1.H2.R1 of step mo-411943.R1.H2
-- Credit: @GTXFerrari
-- Source: https://mathoverflow.net/questions/411943

/-!
# A two-zero criterion from the first absolute circle mean

For a pair of distinct zeros a,b inside a disk centered at a, divide
out both zeros. The quotient at a equals the derivative at a divided
by a−b. Its mean on the boundary controls this value. This uses one
absolute circle average, with no bound on a second derivative.

H1 asks for close pairs at every large height cutoff. H2 concerns
the zeta function on small circles centered on the critical line.
Neither input involves reciprocal derivatives. Both are left open.
-/

namespace OMA.R_mo_411943_R1_H2_R1

open Filter Metric OMA.S_mo_411943

/-- A close pair below each sufficiently large height. -/
def H1 : Prop :=
  RiemannHypothesis →
    (∀ ρ : ℂ, IsZeroUpTo ρ.im ρ → deriv riemannZeta ρ ≠ 0) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
      ∃ a b : ℂ, IsZeroUpTo T a ∧ IsZeroUpTo T b ∧ a ≠ b ∧
        dist a b ≤ T ^ (-(1/3) + δ)

/-- A uniform bound for first absolute moments on shrinking circles. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
    ∀ a : ℂ, a.re = 1/2 → 0 < a.im → a.im ≤ T →
      Real.circleAverage (fun z => ‖riemannZeta z‖) a ((T ^ δ)⁻¹) ≤ T ^ δ

lemma line (hRH : RiemannHypothesis) (T : ℝ) (ρ : ℂ) (hz : IsZeroUpTo T ρ) :
    ρ.re = 1/2 := by
  apply hRH ρ hz.2.2.2.2
  · rintro ⟨n, hn⟩
    have hi := hz.2.2.1
    rw [hn] at hi
    simp at hi
  · intro hn
    have hi := hz.2.2.1
    simp [hn] at hi

lemma avg_norm (F : ℂ → ℂ) (a : ℂ) (r : ℝ) :
    ‖Real.circleAverage F a r‖ ≤ Real.circleAverage (fun z => ‖F z‖) a r := by
  rw [Real.circleAverage, Real.circleAverage, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
    (inv_pos.mpr Real.two_pi_pos).le

lemma mean_bound {G f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ G (closedBall a r))
    (hf : DifferentiableOn ℂ f (closedBall a r))
    (h : ∀ z ∈ sphere a r, r^2 * ‖G z‖ ≤ 2 * ‖f z‖) :
    r^2 * ‖G a‖ ≤ 2 * Real.circleAverage (fun z => ‖f z‖) a r := by
  have hdc : DiffContOnCl ℂ G (ball a |r|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_of_pos hr]
    exact hg.mono closure_ball_subset_closedBall
  have h₁ : CircleIntegrable (fun z => r^2 • ‖G z‖) a r :=
    ContinuousOn.circleIntegrable hr.le
      ((hg.continuousOn.norm.mono sphere_subset_closedBall).const_smul (r^2))
  have h₂ : CircleIntegrable (fun z => (2:ℝ) • ‖f z‖) a r :=
    ContinuousOn.circleIntegrable hr.le
      ((hf.continuousOn.norm.mono sphere_subset_closedBall).const_smul (2:ℝ))
  have hm := Real.circleAverage_mono h₁ h₂ (by rw [abs_of_pos hr]; exact h)
  rw [Real.circleAverage_fun_smul, Real.circleAverage_fun_smul, smul_eq_mul, smul_eq_mul] at hm
  have hn := avg_norm G a r
  rw [hdc.circleAverage] at hn
  exact (mul_le_mul_of_nonneg_left hn (sq_nonneg r)).trans hm

/-- Dividing out a pair of zeros compares the first derivative to boundary data. -/
lemma two_zeros {f : ℂ → ℂ} {a b : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall a r)) (ha : f a = 0) (hb : f b = 0)
    (hab : a ≠ b) (hd : 2 * dist a b ≤ r) :
    r^2 * ‖deriv f a‖ ≤ 2 * Real.circleAverage (fun z => ‖f z‖) a r * dist a b := by
  let g := dslope f a
  let G := dslope g b
  have hb' : b ∈ ball a r := by
    rw [mem_ball, dist_comm]
    linarith
  have hg : DifferentiableOn ℂ g (closedBall a r) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds a hr)).mpr hf
  have hG : DifferentiableOn ℂ G (closedBall a r) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem hb')).mpr hg
  have hgb : g b = 0 := by
    simp only [g, dslope_of_ne _ hab.symm, slope_def_field, hb, ha, sub_zero, zero_div]
  have hpoint : ∀ z ∈ sphere a r, r^2 * ‖G z‖ ≤ 2 * ‖f z‖ := by
    intro z hz
    have hza : dist z a = r := mem_sphere.mp hz
    have hzb : r ≤ 2 * dist z b := by linarith [dist_triangle_right z a b]
    have hne : z ≠ a := dist_pos.mp (by linarith)
    have hne' : z ≠ b := dist_pos.mp (by linarith)
    have hgval : g z = f z / (z-a) := by
      rw [show g = dslope f a from rfl, dslope_of_ne _ hne, slope_def_field, ha, sub_zero]
    have hGval : G z = (f z / (z-a)) / (z-b) := by
      rw [show G = dslope g b from rfl, dslope_of_ne _ hne', slope_def_field, hgb, sub_zero, hgval]
    rw [hGval, norm_div, norm_div, ← dist_eq_norm_sub, ← dist_eq_norm_sub, hza]
    have hpos := dist_pos.mpr hne'
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hzb (norm_nonneg (f z))]
  have he := mean_bound hr hG hf hpoint
  have hGa : G a = deriv f a / (a-b) := by
    rw [show G = dslope g b from rfl, dslope_of_ne _ hab, slope_def_field, hgb, sub_zero]
    exact congrArg (fun w => w / (a-b)) (dslope_same f a)
  rw [hGa, norm_div, ← dist_eq_norm_sub, ← mul_div_assoc] at he
  exact (div_le_iff₀ (dist_pos.mpr hab)).mp he

lemma shrink {T δ : ℝ} (hT : 1 ≤ T) (hδ : δ ≤ 1/12) (hA : 4 ≤ T^δ) :
    (T^δ)⁻¹ ≤ 1/4 ∧ 2 * T^(-(1/3)+δ) ≤ (T^δ)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have hA0 : 0 < T^δ := by positivity
  constructor
  · rw [one_div]
    exact (inv_le_inv₀ hA0 (by norm_num : (0:ℝ) < 4)).mpr hA
  · calc
      _ ≤ 2 * T^(-(δ+δ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) (by norm_num)
      _ = 2 * (T^δ * T^δ)⁻¹ := by rw [Real.rpow_neg hT0.le, Real.rpow_add hT0]
      _ ≤ _ := by field_simp; linarith

lemma absorb {T δ ε D B d : ℝ} (hT : 1 ≤ T) (hδ : 5 * δ ≤ ε) (hA : 4 ≤ T^δ)
    (hd : 0 ≤ d) (hd' : d ≤ T^(-(1/3)+δ)) (hB : B ≤ T^δ)
    (h : ((T^δ)⁻¹)^2 * D ≤ 2 * B * d) :
    D ≤ T^(-(1/3-ε)) := by
  have hT0 : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < ((T^δ)⁻¹)^2 by positivity)
  calc
    _ ≤ 2 * B * d := h
    _ ≤ 2 * T^δ * d := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (by norm_num)) hd
    _ ≤ T^δ * T^δ * T^(-(1/3)+δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        hd' hd (by positivity)
    _ = ((T^δ)⁻¹)^2 * T^((δ+δ)+(δ+δ)+(-(1/3)+δ)) := by
      rw [Real.rpow_add hT0 ((δ+δ)+(δ+δ)) (-(1/3)+δ),
        Real.rpow_add hT0 (δ+δ) (δ+δ), Real.rpow_add hT0 δ δ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) (sq_nonneg _)

lemma zeta_disk {a : ℂ} {r : ℝ} (ha : a.re = 1/2) (hr : r ≤ 1/4) :
    DifferentiableOn ℂ riemannZeta (closedBall a r) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_riemannZeta
  rintro rfl
  have hh := mem_closedBall.mp hz
  rw [dist_eq_norm_sub] at hh
  have ht := (Complex.abs_re_le_norm (1-a)).trans hh
  rw [Complex.sub_re, Complex.one_re, ha] at ht
  linarith [le_abs_self ((1:ℝ)-1/2)]

theorem main : H1 → H2 → OMA.R_mo_411943_R1.H2 := by
  intro gaps means hRH simple ε hε
  let δ := min (ε/5) (1/12)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1/12 := min_le_right _ _
  have hδ₂ : 5 * δ ≤ ε := by linarith [show δ ≤ ε/5 from min_le_left _ _]
  have ht : ∀ᶠ T : ℝ in atTop, 4 ≤ T^δ :=
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 4)
  have hall : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧
      ∃ a : ℂ, IsZeroUpTo T a ∧ T^(1/3-ε) ≤ inverseDerivative a := by
    filter_upwards [eventually_ge_atTop 1, ht, gaps hRH simple δ hδ,
      means hRH δ hδ] with T hT hA hp hm
    obtain ⟨a,b,ha,hb,hab,hd⟩ := hp
    have hT0 : 0 < T := by linarith
    have har := line hRH T a ha
    obtain ⟨hr,hr'⟩ := shrink hT hδ₁ hA
    have hshort := (mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 2 by norm_num)).trans hr'
    have hbd := two_zeros (by positivity) (zeta_disk har hr) ha.2.2.2.2 hb.2.2.2.2 hab hshort
    have hnorm := absorb hT hδ₂ hA dist_nonneg hd (hm a har ha.2.2.1 ha.2.2.2.1) hbd
    have hnz : deriv riemannZeta a ≠ 0 :=
      simple a ⟨ha.1, ha.2.1, ha.2.2.1, le_rfl, ha.2.2.2.2⟩
    refine ⟨hT, a, ha, ?_⟩
    unfold inverseDerivative
    apply (le_inv_comm₀ (by positivity) (norm_pos_iff.mpr hnz)).mpr
    rw [Real.rpow_neg hT0.le] at hnorm
    exact hnorm
  obtain ⟨T₀,h₀⟩ := eventually_atTop.1 hall
  exact ⟨T₀, (h₀ T₀ le_rfl).1, fun T hT => (h₀ T hT).2⟩

end OMA.R_mo_411943_R1_H2_R1
