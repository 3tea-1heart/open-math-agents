import OMAReductions.R_oeis_a058265_R1
import Mathlib

/-! Jacobi's complementary-parameter identity. `D` is the difference `X0 - X1 - X2` of the eighth
powers of the Weber functions built from the Dedekind eta function. It is (up to a cube root of
unity) invariant under `T` and `S`, holomorphic on the upper half plane and tends to `0` at the
cusp, so `D ^ 3` is a level one cusp form of weight `0`, hence `D = 0`. The relation `D = 0` at
`z = I t`, combined with the behaviour of the three terms under `S`, is the identity. -/

namespace OMA.Th8

open Complex MatrixGroups ModularForm
open UpperHalfPlane hiding I
open scoped Real
open Filter Topology

noncomputable def e8 (z : ℂ) : ℂ := ModularForm.eta z ^ 8
noncomputable def u (z : ℂ) : ℂ := cexp (π * I * z / 3)
noncomputable def P (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

theorem u_add (a b : ℂ) : u (a + b) = u a * u b := by
  simp only [u, ← exp_add]; ring_nf

theorem e8_u (z w : ℂ) (n : ℕ) (h : 2 * w = n * z) : e8 w = u z ^ n * P (u z ^ (3 * n)) ^ 8 := by
  change (Function.Periodic.qParam 24 w * P (Function.Periodic.qParam 1 w)) ^ 8 = _
  simp only [mul_pow, Function.Periodic.qParam, u, ← exp_nat_mul]
  refine congrArg₂ (fun a b => cexp a * P (cexp b) ^ 8) ?_ ?_ <;> push_cast
  exacts [by linear_combination π * I / 3 * h, by linear_combination π * I * h]

theorem u_three (z : ℂ) : u (z + 3) = -u z := by
  rw [u_add, show u 3 = -1 by simp [u], mul_neg_one]

theorem u2 : u 2 ^ 3 = 1 := by
  rw [u, ← exp_nat_mul, ← exp_two_pi_mul_I]; ring_nf

theorem e8_add_one (z : ℂ) : e8 (z + 1) = u 2 * e8 z := by
  rw [e8_u (2 * z + 2) (z + 1) 1 (by push_cast; ring), e8_u (2 * z) z 1 (by push_cast; ring), u_add]
  simp only [pow_one, mul_one, mul_pow, u2]; ring

theorem eta_ne {z : ℂ} (hz : 0 < z.im) : e8 z ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero hz)

theorem e8_S {z : ℂ} (hz : 0 < z.im) : e8 (-1 / z) = z ^ 4 * e8 z := by
  have he : ModularForm.eta (-1 / z) = (sqrt I)⁻¹ * (sqrt z * ModularForm.eta z) := by
    simpa using ModularForm.eta_comp_eq_csqrt_I_inv hz
  have hs (w : ℂ) : sqrt w ^ 8 = w ^ 4 := by rw [sqrt, ← cpow_nat_mul]; norm_num
  simp [e8, he, mul_pow, hs]

noncomputable def D (z : ℂ) : ℂ := (-e8 ((z + 3) / 2) - e8 (z / 2) - 16 * e8 (2 * z)) / e8 z

theorem D_T (z : ℂ) (hz : 0 < z.im) : D (z + 1) = u 2 * D z := by
  have := eta_ne hz
  have : u 2 ≠ 0 := exp_ne_zero _
  simp only [D, show (z + 3) / 2 = (z + 1) / 2 + 1 by ring,
    show (z + 1 + 3) / 2 = z / 2 + 1 + 1 by ring, show 2 * (z + 1) = 2 * z + 1 + 1 by ring, e8_add_one]
  field_simp
  linear_combination e8 ((z + 1) / 2) * u2

theorem X0_S {z : ℂ} (hz : 0 < z.im) : e8 ((-1 / z + 3) / 2) = z ^ 4 * e8 ((z + 3) / 2) := by
  obtain ⟨w, rfl⟩ : ∃ w, 2 * w + 1 = z := ⟨(z - 1) / 2, by ring⟩
  have hw : 0 < w.im := by simpa using hz
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨v, hv⟩ : ∃ v, -1 / w = v + 1 + 1 := ⟨-1 / w - 2, by ring⟩
  have hv' : 0 < v.im := by
    have : 0 < (-1 / w).im := by
      simpa [neg_div] using UpperHalfPlane.im_inv_neg_coe_pos ⟨w, hw⟩
    simpa [hv] using this
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv'
  have hvw : 2 * w + 1 = -(v * w) := by
    rw [div_eq_iff hw0] at hv; linear_combination -hv
  have h := e8_S hw
  rw [hv, e8_add_one, e8_add_one] at h
  rw [show (-1 / (2 * w + 1) + 3) / 2 = -1 / v + 1 by
      rw [hvw]; field_simp; linear_combination hvw,
    show (2 * w + 1 + 3) / 2 = w + 1 + 1 by ring, e8_add_one, e8_add_one, e8_add_one, e8_S hv', hvw]
  linear_combination v ^ 4 * u 2 ^ 2 * h - v ^ 4 * e8 v * u 2 * u2

theorem D_S {z : ℂ} (hz : 0 < z.im) : D (-1 / z) = D z := by
  have : z ≠ 0 := by rintro rfl; simp at hz
  rw [D, D, X0_S hz, e8_S hz, show -1 / z / 2 = -1 / (2 * z) by ring,
    show 2 * (-1 / z) = -1 / (z / 2) by ring, e8_S (show 0 < (z / 2).im by simpa),
    e8_S (show 0 < (2 * z).im by simpa)]
  field_simp
  ring

theorem D_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ D z := by
  have k (w : ℂ) (h : 0 < w.im) : DifferentiableAt ℂ e8 w :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h).pow 8
  have := k ((z + 3) / 2) (by simp; linarith)
  have := k (z / 2) (by simpa)
  have := k (2 * z) (by simpa)
  have := k z hz
  have := eta_ne hz
  unfold D
  fun_prop (disch := assumption)

noncomputable def F (τ : ℍ) : ℂ := D τ ^ 3

theorem F_inv : ∀ γ : SL(2, ℤ), F ∣[(0 : ℤ)] γ = F := by
  refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ <;> ext τ <;> rw [SL_slash_apply]
  · rw [modular_S_smul]; simp [F, ← D_S τ.2, neg_div]
  · rw [modular_T_smul]; simp [F, add_comm (1 : ℂ), D_T _ τ.2, mul_pow, u2]

noncomputable def f (s : ℂ) : ℂ := P (-s) ^ 8 - P s ^ 8

theorem D_u (z : ℂ) : D z =
    u z ^ 2 * (dslope f 0 (u z ^ 3) - 16 * P (u z ^ 12) ^ 8) / P (u z ^ 6) ^ 8 := by
  have : u z ≠ 0 := exp_ne_zero _
  rw [D, e8_u (z + 3) ((z + 3) / 2) 1 (by push_cast; ring), e8_u z (z / 2) 1 (by push_cast; ring),
    e8_u z (2 * z) 4 (by push_cast; ring), e8_u z z 2 (by norm_num), u_three,
    dslope_of_ne _ (pow_ne_zero _ this), slope_def_field]
  simp [f, Odd.neg_pow (show Odd 3 by decide)]
  field_simp

theorem D_tendsto : Tendsto (fun τ : ℍ => D τ) atImInfty (𝓝 0) := by
  have hu (k : ℕ) (hk : k ≠ 0) : Tendsto (fun τ : ℍ => u τ ^ k) atImInfty (𝓝 0) := by
    have := (UpperHalfPlane.qParam_tendsto_atImInfty (h := 6) (by norm_num)).pow k
    rw [zero_pow hk] at this
    refine this.congr fun τ => ?_
    simp only [Function.Periodic.qParam, u]; push_cast; ring_nf
  have hP : DifferentiableAt ℂ P 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt (Metric.ball_mem_nhds _ one_pos)
  have hf : DifferentiableAt ℂ f 0 :=
    ((differentiableAt_comp_neg.2 (by simpa)).pow 8).sub (hP.pow 8)
  have hk (k : ℕ) (hk : k ≠ 0) : Tendsto (fun τ : ℍ => P (u τ ^ k) ^ 8) atImInfty (𝓝 1) := by
    simpa [P, Function.comp_def] using (hP.continuousAt.tendsto.comp (hu k hk)).pow 8
  have := ((hu 2 two_ne_zero).mul (((continuousAt_dslope_same.2 hf).tendsto.comp
    (hu 3 three_ne_zero)).sub ((hk 12 (by decide)).const_mul 16))).div (hk 6 (by decide)) one_ne_zero
  rw [zero_mul, zero_div] at this
  exact this.congr fun τ => (D_u _).symm

noncomputable def MF : CuspForm 𝒮ℒ 0 where
  toFun := F
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact F_inv A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine .congr (fun z hz => ((D_diff hz).pow 3).differentiableWithinAt) fun z hz => ?_
    simp [F, ofComplex_apply_of_im_pos hz]
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [F_inv]
    exact (D_tendsto.pow 3).mono_right (by simp)

theorem D_eq_zero {z : ℂ} (hz : 0 < z.im) : D z = 0 := by
  have h : MF = 0 :=
    rank_zero_iff_forall_zero.1 (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 0) (by decide)) MF
  exact (pow_eq_zero_iff three_ne_zero).1 (DFunLike.congr_fun h ⟨z, hz⟩ :)

theorem A_ofReal (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hP : P x ≠ 0) :
    (OMA.S_oeis_a058265.A x : ℂ) = P (-x) / P x := by
  have hn : ‖(x : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hx0.le]
  have hA : Multipliable fun n : ℕ => (1 + x ^ (2 * n + 1)) / (1 - x ^ (2 * n + 1)) :=
    by_contra fun h => (OMA.R_oeis_a058265_R1.product_gt_one hx0 hx1).ne'
      (tprod_eq_one_of_not_multipliable h)
  have hprod := (ModularForm.multipliable_one_sub_pow (q := -x) (by rwa [norm_neg])).hasProd.div₀
    (ModularForm.multipliable_one_sub_pow hn).hasProd hP
  refine (hA.hasProd.map ofRealHom continuous_ofReal).unique
    ((((mul_right_injective₀ two_ne_zero).hasProd_iff fun n hn => ?_).2 hprod).congr_fun fun k => ?_)
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact (hn ⟨k, rfl⟩).elim
    · have : (x : ℂ) ^ (2 * (k + 1)) ≠ 1 := by
        exact_mod_cast (pow_lt_one₀ hx0.le hx1 (by omega : 2 * (k + 1) ≠ 0)).ne
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, (even_two_mul _).neg_pow]
      exact div_self (sub_ne_zero.2 this.symm)
  · simp [(odd_two_mul_add_one k).neg_pow]

theorem A_e8 (t : ℝ) (ht : 0 < t) : (OMA.S_oeis_a058265.A (Real.exp (-(π * t))) : ℂ) ^ 8 =
    -e8 ((I * t + 3) / 2) / e8 (I * t / 2) := by
  have hq : u (I * t) ^ 3 = Real.exp (-(π * t)) := by
    rw [u, ← exp_nat_mul, ofReal_exp]; congr 1; push_cast; linear_combination π * t * I_sq
  have h2 := eta_ne (show 0 < (I * t / 2).im by simpa)
  rw [e8_u (I * t) (I * t / 2) 1 (by push_cast; ring)] at h2 ⊢
  rw [e8_u (I * t + 3) ((I * t + 3) / 2) 1 (by push_cast; ring), u_three]
  simp only [pow_one, mul_one, Odd.neg_pow (show Odd 3 by decide), hq, neg_mul, neg_neg] at h2 ⊢
  rw [A_ofReal _ (Real.exp_pos _) (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)))
    (ne_zero_pow (by decide) (right_ne_zero_of_mul h2)),
    mul_div_mul_left _ _ (left_ne_zero_of_mul h2), div_pow]

theorem final : OMA.R_oeis_a058265_R1.H1 := by
  intro t ht
  have hz : 0 < (I * t).im := by simpa
  have h2z : 0 < (2 * (I * t)).im := by simpa
  have h1 := A_e8 t ht
  have h4 := A_e8 t⁻¹ (inv_pos.2 ht)
  rw [show I * (t⁻¹ : ℝ) = -1 / (I * t) by simp [div_eq_mul_inv, mul_comm], X0_S hz,
    show -1 / (I * t) / 2 = -1 / (2 * (I * t)) by ring, e8_S h2z] at h4
  have h3 := D_eq_zero hz
  rw [D, div_eq_zero_iff, or_iff_left (eta_ne hz)] at h3
  rw [show e8 ((I * t + 3) / 2) = -(e8 (I * t / 2) + 16 * e8 (2 * (I * t))) by
    linear_combination -h3] at h1 h4
  have := eta_ne (show 0 < (I * t / 2).im by simpa)
  have := eta_ne h2z
  generalize e8 (I * t / 2) = p at *
  generalize e8 (2 * (I * t)) = q at *
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [div_eq_mul_inv Real.pi]
  apply ofReal_injective
  push_cast
  rw [h1, h4]
  field_simp
  ring

end OMA.Th8

theorem OMA.solution : OMA.R_oeis_a058265_R1.H1 := OMA.Th8.final
