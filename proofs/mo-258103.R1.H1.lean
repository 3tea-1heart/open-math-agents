import OMAReductions.R_mo_258103_R1

-- Credit: @GusEllerm

/-!
Proof of cocompact ball-quotient taut embedding (`mo-258103.R1.H1`).

1. Multivariate holomorphic smoothness: any `DifferentiableOn ℂ f U` on an open
   subset `U` of a complex normed space into a complex Banach space has
   `DifferentiableOn ℂ (fderiv ℂ f) U` (via the 1D Cauchy integral formula),
   hence `ContDiffOn ℂ ∞ f U` by induction on derivative order.
2. Compact complex quotient manifold: `Γ` acts freely, continuously, and properly
   discontinuously on `Ball n`. The orbit quotient `N` is compact, Hausdorff,
   second-countable (hence metrizable via Urysohn's metrization theorem), and
   inherits a complex `IsManifold 𝓘(ℂ, E n) ∞ N` structure via local inverses of
   the quotient covering map. The projection `F : E n → N` gives `EmbedsQuotient`.
3. Tautness of `N`: holomorphic discs `f_j : Δ → N` lift along the covering map
   via radial homotopy lifting, are translated by `Γ` so `u_j 0 ∈ K`, are
   uniformly Lipschitz on `closedBall 0 r` (`r < 1`) by Cauchy derivative bounds,
   and yield a locally uniformly convergent subsequence `u_{a_j} → h̃` by diagonal
   extraction on a countable dense subset of `Δ`. By the maximum modulus principle,
   `h̃(Δ) ⊆ Ball n`, and composing with `F` gives the desired holomorphic limit.
-/

namespace BallQuotientH1

open Set Filter Topology Metric
open scoped Manifold ContDiff Classical
open OMA.S_mo_258103 (E Ball FreeDiscreteHolomorphic EmbedsQuotient TautIn)

/-! ### Section 1: Multivariate complex differentiability implies `ContDiffOn ℂ ∞` -/

section MultivariateHolomorphic

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']

private lemma inv_sq_continuousOn :
    ContinuousOn (fun w : ℂ => 1 / (w - 0) ^ 2) (sphere (0 : ℂ) 1) := by
  refine ContinuousOn.div continuousOn_const
    ((continuousOn_id.sub continuousOn_const).pow 2) fun w hw => ?_
  rw [mem_sphere_zero_iff_norm] at hw
  simp only [sub_zero]
  intro h0
  have hw0 : w = 0 := by rwa [sq, mul_self_eq_zero] at h0
  rw [hw0, norm_zero] at hw
  norm_num at hw

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private lemma norm_two_pi_I : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

/-- 1D Cauchy second-order remainder bound on the unit disc. -/
lemma cauchy_remainder_bound {g : ℂ → F'} {M : ℝ} (_hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (closedBall 0 1))
    (hbound : ∀ w ∈ sphere (0 : ℂ) 1, ‖g w‖ ≤ M)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) :
    ‖g ζ - g 0 - ζ • deriv g 0‖ ≤ 2 * M * ‖ζ‖ ^ 2 := by
  have hζ_mem : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hgζ : g ζ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ w in C((0 : ℂ), (1 : ℝ)), (w - ζ)⁻¹ • g w := by
    rw [hg.circleIntegral_sub_inv_smul hζ_mem, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  have hg0 : g 0 = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ w in C((0 : ℂ), (1 : ℝ)), (w - 0)⁻¹ • g w := by
    rw [hg.circleIntegral_sub_inv_smul h0_mem, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  have hdg0 : deriv g 0 = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ w in C((0 : ℂ), (1 : ℝ)), (1 / (w - 0) ^ 2) • g w := by
    rw [hg.deriv_eq_smul_circleIntegral zero_lt_one, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero,
      one_smul]
  have hcont_g : ContinuousOn g (sphere (0 : ℂ) 1) :=
    hg.continuousOn.mono sphere_subset_closedBall
  have hcont1 : ContinuousOn (fun w : ℂ => (w - ζ)⁻¹ • g w) (sphere 0 1) := by
    refine ContinuousOn.smul ?_ hcont_g
    refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw => ?_
    rw [mem_sphere_zero_iff_norm] at hw
    intro h0; have : w = ζ := sub_eq_zero.mp h0; rw [this] at hw; linarith
  have hcont2 : ContinuousOn (fun w : ℂ => (w - 0)⁻¹ • g w) (sphere 0 1) := by
    refine ContinuousOn.smul ?_ hcont_g
    refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw => ?_
    rw [mem_sphere_zero_iff_norm] at hw; simp only [sub_zero]
    intro h0; rw [h0, norm_zero] at hw; norm_num at hw
  have hcont3 : ContinuousOn (fun w : ℂ => ζ • (1 / (w - 0) ^ 2) • g w) (sphere 0 1) :=
    continuousOn_const.smul (inv_sq_continuousOn.smul hcont_g)
  have hint1 : CircleIntegrable (fun w : ℂ => (w - ζ)⁻¹ • g w) 0 1 :=
    hcont1.circleIntegrable zero_le_one
  have hint2 : CircleIntegrable (fun w : ℂ => (w - 0)⁻¹ • g w) 0 1 :=
    hcont2.circleIntegrable zero_le_one
  have hint12 : CircleIntegrable (fun w : ℂ => (w - ζ)⁻¹ • g w - (w - 0)⁻¹ • g w) 0 1 :=
    (hcont1.sub hcont2).circleIntegrable zero_le_one
  have hint3 : CircleIntegrable (fun w : ℂ => ζ • (1 / (w - 0) ^ 2) • g w) 0 1 :=
    hcont3.circleIntegrable zero_le_one
  have hcomb : g ζ - g 0 - ζ • deriv g 0 =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ w in C((0 : ℂ), (1 : ℝ)), ((w - ζ)⁻¹ - (w - 0)⁻¹ - ζ * (1 / (w - 0) ^ 2)) • g w := by
    rw [hgζ, hg0, hdg0, smul_comm ζ, ← smul_sub, ← smul_sub]
    congr 1
    rw [← circleIntegral.integral_smul ζ, ← circleIntegral.integral_sub hint1 hint2]
    have hsub_eq : (∮ w in C((0 : ℂ), (1 : ℝ)), (w - ζ)⁻¹ • g w - (w - 0)⁻¹ • g w) -
        (∮ w in C((0 : ℂ), (1 : ℝ)), ζ • (1 / (w - 0) ^ 2) • g w) =
        ∮ w in C((0 : ℂ), (1 : ℝ)), ((w - ζ)⁻¹ • g w - (w - 0)⁻¹ • g w) - ζ • (1 / (w - 0) ^ 2) • g w :=
      (circleIntegral.integral_sub hint12 hint3).symm
    change (∮ w in C((0 : ℂ), (1 : ℝ)), (w - ζ)⁻¹ • g w - (w - 0)⁻¹ • g w) -
        (∮ w in C((0 : ℂ), (1 : ℝ)), ζ • (1 / (w - 0) ^ 2) • g w) = _
    rw [hsub_eq]
    refine circleIntegral.integral_congr zero_le_one fun w _ => ?_
    simp only [sub_smul, smul_smul]
  rw [hcomb, norm_smul, norm_inv, norm_two_pi_I]
  have hint_bound :
      ‖∮ w in C((0 : ℂ), (1 : ℝ)), ((w - ζ)⁻¹ - (w - 0)⁻¹ - ζ * (1 / (w - 0) ^ 2)) • g w‖ ≤
      2 * Real.pi * 1 * (2 * ‖ζ‖ ^ 2 * M) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun w hw => ?_
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; norm_num at hw1
    have hwζ_ge : (1 / 2 : ℝ) ≤ ‖w - ζ‖ := by
      have htri := norm_sub_norm_le w ζ
      linarith
    have hwζ_ne : w - ζ ≠ 0 := by
      intro h; rw [h, norm_zero] at hwζ_ge; norm_num at hwζ_ge
    have halg : (w - ζ)⁻¹ - (w - 0)⁻¹ - ζ * (1 / (w - 0) ^ 2) =
        ζ ^ 2 / (w ^ 2 * (w - ζ)) := by
      simp only [sub_zero]
      field_simp [hw0, hwζ_ne]
      ring
    rw [halg, norm_smul, norm_div, norm_mul, norm_pow, norm_pow, hw1, one_pow, one_mul]
    have hdiv_le : ‖ζ‖ ^ 2 / ‖w - ζ‖ ≤ 2 * ‖ζ‖ ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < ‖w - ζ‖)]
      nlinarith [sq_nonneg ‖ζ‖]
    exact mul_le_mul hdiv_le (hbound w hw) (norm_nonneg _) (by positivity)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ *
        ‖∮ w in C((0 : ℂ), (1 : ℝ)), ((w - ζ)⁻¹ - (w - 0)⁻¹ - ζ * (1 / (w - 0) ^ 2)) • g w‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (2 * ‖ζ‖ ^ 2 * M)) :=
        mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr hpi_pos.le)
    _ = 2 * M * ‖ζ‖ ^ 2 := by field_simp [hpi_pos.ne']

/-- 1D Cauchy representation of a directional Fréchet derivative. -/
lemma fderiv_eq_circleIntegral {f : E' → F'} {U : Set E'} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {y v : E'}
    (hsub : ∀ w ∈ closedBall (0 : ℂ) 1, y + w • v ∈ U) :
    fderiv ℂ f y v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ w in C((0 : ℂ), (1 : ℝ)), (1 / (w - 0) ^ 2) • f (y + w • v) := by
  let g : ℂ → F' := fun w => f (y + w • v)
  have hg : DifferentiableOn ℂ g (closedBall 0 1) := by
    intro w hw
    have h1 : DifferentiableAt ℂ f (y + w • v) :=
      (hf (y + w • v) (hsub w hw)).differentiableAt (hU.mem_nhds (hsub w hw))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => y + z • v) w :=
      (differentiableAt_const y).add (differentiableAt_id.smul_const v)
    exact (h1.comp w h2).differentiableWithinAt
  have hderiv : deriv g 0 = fderiv ℂ f y v := by
    have h0U : y ∈ U := by simpa using hsub 0 (by simp)
    have h1 : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]
      exact ((hf y h0U).differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
    have h2 : HasDerivAt (fun z : ℂ => y + z • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
    exact (h1.comp_hasDerivAt 0 h2).deriv
  have hci := hg.deriv_eq_smul_circleIntegral zero_lt_one
  rw [← hderiv]
  symm
  rw [hci, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

/-- Step 1–3 helper for `differentiableOn_fderiv_of_differentiableOn`: pointwise remainder bound,
continuity of `w ↦ fderiv ℂ f (x + w • v) h` on `sphere 0 1`, and the circle-integral quadratic
remainder bound for `B0`. -/
private lemma fderiv_circleIntegral_quad_bound {f : E' → F'} {U : Set E'}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {x : E'} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hclosed_sub : closedBall x (3 * r) ⊆ U)
    (hM_bound : ∀ y ∈ closedBall x (2 * r), ‖f y‖ ≤ M) :
    (∀ (v h : E'), ‖v‖ ≤ r / 2 →
      ContinuousOn (fun w : ℂ => fderiv ℂ f (x + w • v) h) (sphere 0 1)) ∧
    (∀ (h v : E'), ‖h‖ ≤ r / 4 → ‖v‖ ≤ r / 2 →
      ‖fderiv ℂ f (x + h) v - fderiv ℂ f x v -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ w in C((0 : ℂ), (1 : ℝ)), (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h‖ ≤
        (8 * M / r ^ 2) * ‖h‖ ^ 2) := by
  have hpoint_rem : ∀ (v h : E') (w : ℂ), ‖v‖ ≤ r / 2 → ‖h‖ ≤ r / 4 → w ∈ sphere (0 : ℂ) 1 →
      ‖f (x + h + w • v) - f (x + w • v) - fderiv ℂ f (x + w • v) h‖ ≤
        (8 * M / r ^ 2) * ‖h‖ ^ 2 := by
    intro v h w hv hh hw
    by_cases hh0 : h = 0
    · subst hh0; simp
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      let ζ : ℂ := ((2 * ‖h‖ / r : ℝ) : ℂ)
      let h' : E' := (r / (2 * ‖h‖)) • h
      have hζ_norm : ‖ζ‖ = 2 * ‖h‖ / r := by
        dsimp [ζ]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hζ_le : ‖ζ‖ ≤ 1 / 2 := by rw [hζ_norm, div_le_iff₀ hr]; linarith
      have hh'_norm : ‖h'‖ = r / 2 := by
        dsimp [h']
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hhpos.ne']
      have hζh' : ζ • h' = h := by
        dsimp [ζ, h']
        rw [smul_smul]
        have : (2 * ‖h‖ / r) * (r / (2 * ‖h‖)) = 1 := by field_simp [hr.ne', hhpos.ne']
        rw [this, one_smul]
      let g : ℂ → F' := fun t => f (x + w • v + t • h')
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hg_mem : ∀ t ∈ closedBall (0 : ℂ) 1, x + w • v + t • h' ∈ closedBall x (2 * r) := by
        intro t ht
        rw [mem_closedBall_zero_iff] at ht
        rw [mem_closedBall, dist_eq_norm, show x + w • v + t • h' - x = w • v + t • h' by abel]
        calc ‖w • v + t • h'‖ ≤ ‖w • v‖ + ‖t • h'‖ := norm_add_le _ _
          _ = ‖w‖ * ‖v‖ + ‖t‖ * ‖h'‖ := by rw [norm_smul, norm_smul]
          _ ≤ 1 * (r / 2) + 1 * (r / 2) := by rw [hw1, hh'_norm]; gcongr
          _ ≤ 2 * r := by linarith
      have hg_diff : DifferentiableOn ℂ g (closedBall 0 1) := by
        intro t ht
        have hmemU : x + w • v + t • h' ∈ U :=
          hclosed_sub (closedBall_subset_closedBall (by linarith) (hg_mem t ht))
        exact (((hf _ hmemU).differentiableAt (hU.mem_nhds hmemU)).comp t
          ((differentiableAt_const _).add (differentiableAt_id.smul_const h'))).differentiableWithinAt
      have hg_bd : ∀ t ∈ sphere (0 : ℂ) 1, ‖g t‖ ≤ M := fun t ht =>
        hM_bound _ (hg_mem t (sphere_subset_closedBall ht))
      have hdg0 : deriv g 0 = fderiv ℂ f (x + w • v) h' := by
        have hmemU : x + w • v ∈ U := by
          have := hg_mem 0 (by simp); rw [zero_smul, add_zero] at this
          exact hclosed_sub (closedBall_subset_closedBall (by linarith) this)
        have h1 : HasFDerivAt f (fderiv ℂ f (x + w • v)) (x + w • v + (0 : ℂ) • h') := by
          rw [zero_smul, add_zero]
          exact ((hf _ hmemU).differentiableAt (hU.mem_nhds hmemU)).hasFDerivAt
        exact (h1.comp_hasDerivAt 0
          (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h').const_add (x + w • v))).deriv
      have hcr := cauchy_remainder_bound hM hg_diff hg_bd hζ_le
      have hrew : g ζ - g 0 - ζ • deriv g 0 =
          f (x + h + w • v) - f (x + w • v) - fderiv ℂ f (x + w • v) h := by
        dsimp [g]
        rw [hζh', zero_smul, add_zero, hdg0, ← map_smul, hζh',
          show x + w • v + h = x + h + w • v by abel]
      rw [hrew, hζ_norm] at hcr
      calc ‖f (x + h + w • v) - f (x + w • v) - fderiv ℂ f (x + w • v) h‖
          ≤ 2 * M * (2 * ‖h‖ / r) ^ 2 := hcr
        _ = (8 * M / r ^ 2) * ‖h‖ ^ 2 := by ring
  have hcont_fd : ∀ (v h : E'), ‖v‖ ≤ r / 2 →
      ContinuousOn (fun w : ℂ => fderiv ℂ f (x + w • v) h) (sphere 0 1) := by
    intro v h hv
    by_cases hh0 : h = 0
    · subst hh0; simp only [map_zero]; exact continuousOn_const
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      set s0 : ℝ := r / (4 * ‖h‖)
      have hs0 : 0 < s0 := by positivity
      let tR : ℕ → ℝ := fun k => s0 / ((k : ℝ) + 1)
      let tC : ℕ → ℂ := fun k => (tR k : ℂ)
      let seq : ℕ → ℂ → F' := fun k w => (tC k)⁻¹ • (f (x + (tC k) • h + w • v) - f (x + w • v))
      have htC_norm : ∀ k : ℕ, ‖tC k‖ = tR k := fun k => by
        dsimp [tC, tR]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hseq_cont : ∀ k : ℕ, ContinuousOn (seq k) (sphere 0 1) := by
        intro k
        dsimp [seq]
        refine ContinuousOn.smul continuousOn_const (ContinuousOn.sub ?_ ?_)
        · refine hf.continuousOn.comp
            (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) fun w hw => ?_
          have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
          apply hclosed_sub
          rw [mem_closedBall, dist_eq_norm]
          have hsub_eq : x + (tC k) • h + w • v - x = (tC k) • h + w • v := by abel
          change ‖x + (tC k) • h + w • v - x‖ ≤ 3 * r
          rw [hsub_eq]
          have ht_le : tR k ≤ s0 :=
            div_le_self hs0.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have hth : ‖(tC k) • h‖ ≤ r / 4 := by
            rw [norm_smul, htC_norm]
            calc tR k * ‖h‖ ≤ s0 * ‖h‖ := by gcongr
              _ = r / 4 := by dsimp [s0]; field_simp [hhpos.ne']
          have hwv : ‖w • v‖ ≤ r / 2 := by rw [norm_smul, hw1, one_mul]; exact hv
          calc ‖(tC k) • h + w • v‖ ≤ ‖(tC k) • h‖ + ‖w • v‖ := norm_add_le _ _
            _ ≤ r / 4 + r / 2 := add_le_add hth hwv
            _ ≤ 3 * r := by linarith
        · refine hf.continuousOn.comp
            (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) fun w hw => ?_
          have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
          apply hclosed_sub
          rw [mem_closedBall, dist_eq_norm]
          change ‖x + w • v - x‖ ≤ 3 * r
          rw [show x + w • v - x = w • v by abel, norm_smul, hw1, one_mul]
          linarith
      have hunif : TendstoUniformlyOn seq (fun w : ℂ => fderiv ℂ f (x + w • v) h) atTop (sphere 0 1) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((8 * M / r ^ 2) * ‖h‖ ^ 2 * s0 / ε)
        refine Filter.eventually_atTop.mpr ⟨N, fun k hk w hw => ?_⟩
        have htR_pos : 0 < tR k := by dsimp [tR]; positivity
        have htC_ne : tC k ≠ 0 := Complex.ofReal_ne_zero.mpr htR_pos.ne'
        have htR_le : tR k ≤ s0 := div_le_self hs0.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hth : ‖(tC k) • h‖ ≤ r / 4 := by
          rw [norm_smul, htC_norm]
          calc tR k * ‖h‖ ≤ s0 * ‖h‖ := by gcongr
            _ = r / 4 := by dsimp [s0]; field_simp [hhpos.ne']
        have hrem := hpoint_rem v ((tC k) • h) w hv hth hw
        rw [dist_comm, dist_eq_norm]
        have hdiff : seq k w - fderiv ℂ f (x + w • v) h =
            (tC k)⁻¹ • (f (x + (tC k) • h + w • v) - f (x + w • v) -
              fderiv ℂ f (x + w • v) ((tC k) • h)) := by
          dsimp [seq]
          symm
          rw [map_smul, smul_sub, inv_smul_smul₀ htC_ne]
        rw [hdiff, norm_smul, norm_inv, htC_norm]
        have hnorm_th : ‖(tC k) • h‖ = tR k * ‖h‖ := by rw [norm_smul, htC_norm]
        rw [hnorm_th] at hrem
        calc (tR k)⁻¹ * ‖f (x + (tC k) • h + w • v) - f (x + w • v) - fderiv ℂ f (x + w • v) ((tC k) • h)‖
            ≤ (tR k)⁻¹ * ((8 * M / r ^ 2) * (tR k * ‖h‖) ^ 2) :=
              mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr htR_pos.le)
          _ = (8 * M / r ^ 2) * ‖h‖ ^ 2 * tR k := by field_simp [htR_pos.ne']
          _ < ε := by
              dsimp [tR]
              have hk1 : (N : ℝ) < (k : ℝ) + 1 := by
                have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                linarith
              have hpos1 : 0 < (k : ℝ) + 1 := by positivity
              rw [mul_div_assoc', div_lt_iff₀ hpos1]
              have hmul : (8 * M / r ^ 2) * ‖h‖ ^ 2 * s0 < ε * (N : ℝ) := by
                have := (div_lt_iff₀ hε).mp hN
                linarith
              nlinarith
      exact TendstoUniformlyOn.continuousOn hunif (Filter.Eventually.of_forall hseq_cont).frequently
  refine ⟨hcont_fd, ?_⟩
  intro h v hh hv
  have hsub_xh : ∀ w ∈ closedBall (0 : ℂ) 1, (x + h) + w • v ∈ U := by
    intro w hw; rw [mem_closedBall_zero_iff] at hw
    apply hclosed_sub
    rw [mem_closedBall, dist_eq_norm, show x + h + w • v - x = h + w • v by abel]
    calc ‖h + w • v‖ ≤ ‖h‖ + ‖w • v‖ := norm_add_le _ _
      _ = ‖h‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
      _ ≤ r / 4 + 1 * (r / 2) := by gcongr
      _ ≤ 3 * r := by linarith
  have hsub_x : ∀ w ∈ closedBall (0 : ℂ) 1, x + w • v ∈ U := by
    intro w hw; rw [mem_closedBall_zero_iff] at hw
    apply hclosed_sub
    rw [mem_closedBall, dist_eq_norm, show x + w • v - x = w • v by abel, norm_smul]
    calc ‖w‖ * ‖v‖ ≤ 1 * (r / 2) := by gcongr
      _ ≤ 3 * r := by linarith
  have hfd1 := fderiv_eq_circleIntegral hU hf hsub_xh
  have hfd0 := fderiv_eq_circleIntegral hU hf hsub_x
  have hc1 : ContinuousOn (fun w : ℂ => (1 / (w - 0) ^ 2) • f (x + h + w • v)) (sphere 0 1) :=
    inv_sq_continuousOn.smul (hf.continuousOn.comp
      (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
      fun w hw => hsub_xh w (sphere_subset_closedBall hw))
  have hc2 : ContinuousOn (fun w : ℂ => (1 / (w - 0) ^ 2) • f (x + w • v)) (sphere 0 1) :=
    inv_sq_continuousOn.smul (hf.continuousOn.comp
      (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
      fun w hw => hsub_x w (sphere_subset_closedBall hw))
  have hc3 : ContinuousOn (fun w : ℂ => (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h) (sphere 0 1) :=
    inv_sq_continuousOn.smul (hcont_fd v h hv)
  have hint1 : CircleIntegrable (fun w : ℂ => (1 / (w - 0) ^ 2) • f (x + h + w • v)) 0 1 :=
    hc1.circleIntegrable zero_le_one
  have hint2 : CircleIntegrable (fun w : ℂ => (1 / (w - 0) ^ 2) • f (x + w • v)) 0 1 :=
    hc2.circleIntegrable zero_le_one
  have hint12 : CircleIntegrable (fun w : ℂ =>
      (1 / (w - 0) ^ 2) • f (x + h + w • v) - (1 / (w - 0) ^ 2) • f (x + w • v)) 0 1 :=
    (hc1.sub hc2).circleIntegrable zero_le_one
  have hint3 : CircleIntegrable (fun w : ℂ => (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h) 0 1 :=
    hc3.circleIntegrable zero_le_one
  have hcomb : fderiv ℂ f (x + h) v - fderiv ℂ f x v -
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ w in C((0 : ℂ), (1 : ℝ)), (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ w in C((0 : ℂ), (1 : ℝ)),
          (1 / (w - 0) ^ 2) • (f (x + h + w • v) - f (x + w • v) - fderiv ℂ f (x + w • v) h) := by
    rw [hfd1, hfd0, ← smul_sub, ← smul_sub]
    congr 1
    rw [← circleIntegral.integral_sub hint1 hint2]
    have hsub_eq := (circleIntegral.integral_sub hint12 hint3).symm
    change (∮ w in C((0 : ℂ), (1 : ℝ)),
        (1 / (w - 0) ^ 2) • f (x + h + w • v) - (1 / (w - 0) ^ 2) • f (x + w • v)) -
      (∮ w in C((0 : ℂ), (1 : ℝ)), (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h) = _
    rw [hsub_eq]
    refine circleIntegral.integral_congr zero_le_one fun w _ => ?_
    simp only [smul_sub]
  rw [hcomb, norm_smul, norm_inv, norm_two_pi_I]
  have hint_bd :
      ‖∮ w in C((0 : ℂ), (1 : ℝ)),
          (1 / (w - 0) ^ 2) • (f (x + h + w • v) - f (x + w • v) - fderiv ℂ f (x + w • v) h)‖ ≤
      2 * Real.pi * 1 * ((8 * M / r ^ 2) * ‖h‖ ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun w hw => ?_
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    rw [norm_smul, sub_zero, norm_div, norm_one, norm_pow, hw1, one_pow, div_one, one_mul]
    exact hpoint_rem v h w hv hh hw
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * ((8 * M / r ^ 2) * ‖h‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hpi_pos.le)
    _ = (8 * M / r ^ 2) * ‖h‖ ^ 2 := by field_simp [hpi_pos.ne']

/-- Core step: if `f : E' → F'` is complex differentiable on an open set `U`, then
`fderiv ℂ f : E' → (E' →L[ℂ] F')` is also complex differentiable on `U`. -/
lemma differentiableOn_fderiv_of_differentiableOn {f : E' → F'} {U : Set E'}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  have hfx : ContinuousAt f x :=
    ((hf x hx).differentiableAt (hU.mem_nhds hx)).continuousAt
  obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.mp hU x hx
  have hbd_nhds : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ < 1 := by
    have := Metric.tendsto_nhds.mp hfx.tendsto 1 zero_lt_one
    simpa [dist_eq_norm] using this
  obtain ⟨r2, hr2, hsub2⟩ := Metric.eventually_nhds_iff.mp hbd_nhds
  set r : ℝ := min (r1 / 4) (r2 / 3)
  have hr : 0 < r := by positivity
  have hclosed_sub : closedBall x (3 * r) ⊆ U := by
    intro y hy
    apply hsub1
    rw [mem_ball]; rw [mem_closedBall] at hy
    have : r ≤ r1 / 4 := min_le_left _ _
    linarith
  set M : ℝ := ‖f x‖ + 1
  have hM : 0 ≤ M := by positivity
  have hM_bound : ∀ y ∈ closedBall x (2 * r), ‖f y‖ ≤ M := by
    intro y hy
    rw [mem_closedBall] at hy
    have hr2' : r ≤ r2 / 3 := min_le_right _ _
    have hlt : dist y x < r2 := by linarith
    have h1 : ‖f y - f x‖ < 1 := hsub2 hlt
    have h2 : ‖f y‖ - ‖f x‖ ≤ ‖f y - f x‖ := norm_sub_norm_le (f y) (f x)
    linarith
  obtain ⟨hcont_fd, hB0_rem⟩ :=
    fderiv_circleIntegral_quad_bound hU hf hr hM hclosed_sub hM_bound
  let B0 : E' → E' → F' := fun h v =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ w in C((0 : ℂ), (1 : ℝ)), (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h
  -- Step 4: `B0 h v` is the directional derivative limit of `fderiv ℂ f`, hence `ℂ`-bilinear & bounded
  have hB0_smul_h : ∀ (c : ℂ) (h v : E'), B0 (c • h) v = c • B0 h v := by
    intro c h v
    dsimp [B0]
    rw [smul_comm c]
    congr 1
    rw [← circleIntegral.integral_smul c]
    refine circleIntegral.integral_congr zero_le_one fun w _ => ?_
    rw [map_smul, smul_comm]
  have hB0_lim : ∀ (h v : E'), ‖v‖ ≤ r / 2 →
      Tendsto (fun t : ℂ => t⁻¹ • (fderiv ℂ f (x + t • h) v - fderiv ℂ f x v))
        (𝓝[≠] 0) (𝓝 (B0 h v)) := by
    intro h v hv
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set δ : ℝ := min (r / (4 * (‖h‖ + 1))) (ε / ((8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun t ht_ne ht_lt => ?_⟩
    rw [dist_zero_right] at ht_lt
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
    have hth_le : ‖t • h‖ ≤ r / 4 := by
      rw [norm_smul]
      have h1 : ‖t‖ ≤ r / (4 * (‖h‖ + 1)) := le_trans ht_lt.le (min_le_left _ _)
      have h2 : ‖h‖ ≤ ‖h‖ + 1 := by linarith
      calc ‖t‖ * ‖h‖ ≤ (r / (4 * (‖h‖ + 1))) * (‖h‖ + 1) := by gcongr
        _ = r / 4 := by field_simp [show (‖h‖ + 1 : ℝ) ≠ 0 by positivity]
    have hrem := hB0_rem (t • h) v hth_le hv
    change ‖fderiv ℂ f (x + t • h) v - fderiv ℂ f x v - B0 (t • h) v‖ ≤ _ at hrem
    rw [hB0_smul_h t] at hrem
    rw [dist_eq_norm]
    have hdiff : t⁻¹ • (fderiv ℂ f (x + t • h) v - fderiv ℂ f x v) - B0 h v =
        t⁻¹ • (fderiv ℂ f (x + t • h) v - fderiv ℂ f x v - t • B0 h v) := by
      symm
      rw [smul_sub, inv_smul_smul₀ ht_ne]
    rw [hdiff, norm_smul, norm_inv]
    have hcoef_nn : 0 ≤ 8 * M / r ^ 2 := by positivity
    calc ‖t‖⁻¹ * ‖fderiv ℂ f (x + t • h) v - fderiv ℂ f x v - t • B0 h v‖
        ≤ ‖t‖⁻¹ * ((8 * M / r ^ 2) * ‖t • h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr ht_pos.le)
      _ = (8 * M / r ^ 2) * ‖h‖ ^ 2 * ‖t‖ := by
          rw [norm_smul, mul_pow]; field_simp [ht_pos.ne']
      _ ≤ ((8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1) * ‖t‖ := by
          have hsq : ‖h‖ ^ 2 ≤ (‖h‖ + 1) ^ 2 := by nlinarith [norm_nonneg h]
          have h1 : (8 * M / r ^ 2) * ‖h‖ ^ 2 ≤ (8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1 := by
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 ht_pos.le
      _ < ((8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1) * δ :=
          mul_lt_mul_of_pos_left ht_lt (by positivity)
      _ ≤ ε := by
          have h1 : δ ≤ ε / ((8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1) := min_le_right _ _
          have hpos : 0 < (8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1 := by positivity
          calc ((8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1) * δ
              ≤ ((8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1) *
                  (ε / ((8 * M / r ^ 2) * (‖h‖ + 1) ^ 2 + 1)) := by gcongr
            _ = ε := mul_div_cancel₀ ε hpos.ne'
  -- Step 5: `B0 h` is homogeneous on small vectors, so define `B h v` globally by real scaling
  have hB0_smul_v : ∀ (h v : E') (c : ℂ), ‖v‖ ≤ r / 2 → ‖c • v‖ ≤ r / 2 →
      B0 h (c • v) = c • B0 h v := by
    intro h v c hv hcv
    have h1 := hB0_lim h (c • v) hcv
    have h2 := (hB0_lim h v hv).const_smul c
    have heq : (fun t : ℂ => t⁻¹ • (fderiv ℂ f (x + t • h) (c • v) - fderiv ℂ f x (c • v))) =
        (fun t : ℂ => c • (t⁻¹ • (fderiv ℂ f (x + t • h) v - fderiv ℂ f x v))) := by
      funext t
      rw [map_smul, map_smul, ← smul_sub, smul_comm]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hB0_rsmul_v : ∀ (h v : E') (s : ℝ), ‖v‖ ≤ r / 2 → ‖s • v‖ ≤ r / 2 →
      B0 h (s • v) = s • B0 h v := by
    intro h v s hv hsv
    have := hB0_smul_v h v (s : ℂ) hv (by simpa [Complex.coe_smul] using hsv)
    simpa [Complex.coe_smul] using this
  have hB0_add_v : ∀ (h v₁ v₂ : E'), ‖v₁‖ ≤ r / 4 → ‖v₂‖ ≤ r / 4 →
      B0 h (v₁ + v₂) = B0 h v₁ + B0 h v₂ := by
    intro h v₁ v₂ hv₁ hv₂
    have hv12 : ‖v₁ + v₂‖ ≤ r / 2 := by
      calc ‖v₁ + v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le _ _
        _ ≤ r / 4 + r / 4 := by gcongr
        _ = r / 2 := by ring
    have h1 := hB0_lim h (v₁ + v₂) hv12
    have h2 := (hB0_lim h v₁ (by linarith)).add (hB0_lim h v₂ (by linarith))
    have heq : (fun t : ℂ => t⁻¹ • (fderiv ℂ f (x + t • h) (v₁ + v₂) - fderiv ℂ f x (v₁ + v₂))) =
        (fun t : ℂ => t⁻¹ • (fderiv ℂ f (x + t • h) v₁ - fderiv ℂ f x v₁) +
          t⁻¹ • (fderiv ℂ f (x + t • h) v₂ - fderiv ℂ f x v₂)) := by
      funext t
      rw [map_add, map_add, ← smul_add]
      congr 1; abel
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  -- Bound `‖B0 h v‖` for `‖v‖ ≤ r / 2`
  have hB0_bound : ∀ (h v : E'), ‖v‖ ≤ r / 2 → ‖B0 h v‖ ≤ (2 * M / r) * ‖h‖ := by
    intro h v hv
    by_cases hh0 : h = 0
    · subst hh0
      have h0 : B0 0 v = 0 := by simpa using hB0_smul_h 0 0 v
      simp [h0]
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hfd_bd : ∀ w ∈ sphere (0 : ℂ) 1, ‖fderiv ℂ f (x + w • v) h‖ ≤ (2 * M / r) * ‖h‖ := by
        intro w hw
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        let h' : E' := (r / (2 * ‖h‖)) • h
        have hh'_norm : ‖h'‖ = r / 2 := by
          dsimp [h']
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp [hhpos.ne']
        let g : ℂ → F' := fun t => f (x + w • v + t • h')
        have hg_mem : ∀ t ∈ closedBall (0 : ℂ) 1, x + w • v + t • h' ∈ closedBall x (2 * r) := by
          intro t ht
          rw [mem_closedBall_zero_iff] at ht
          rw [mem_closedBall, dist_eq_norm, show x + w • v + t • h' - x = w • v + t • h' by abel]
          calc ‖w • v + t • h'‖ ≤ ‖w • v‖ + ‖t • h'‖ := norm_add_le _ _
            _ = ‖w‖ * ‖v‖ + ‖t‖ * ‖h'‖ := by rw [norm_smul, norm_smul]
            _ ≤ 1 * (r / 2) + 1 * (r / 2) := by rw [hw1, hh'_norm]; gcongr
            _ ≤ 2 * r := by linarith
        have hg_diff : DifferentiableOn ℂ g (closedBall 0 1) := by
          intro t ht
          have hmemU := hclosed_sub (closedBall_subset_closedBall (by linarith) (hg_mem t ht))
          exact (((hf _ hmemU).differentiableAt (hU.mem_nhds hmemU)).comp t
            ((differentiableAt_const _).add (differentiableAt_id.smul_const h'))).differentiableWithinAt
        have hdg0 : deriv g 0 = fderiv ℂ f (x + w • v) h' := by
          have hmemU : x + w • v ∈ U := by
            have := hg_mem 0 (by simp); rw [zero_smul, add_zero] at this
            exact hclosed_sub (closedBall_subset_closedBall (by linarith) this)
          have h1 : HasFDerivAt f (fderiv ℂ f (x + w • v)) (x + w • v + (0 : ℂ) • h') := by
            rw [zero_smul, add_zero]
            exact ((hf _ hmemU).differentiableAt (hU.mem_nhds hmemU)).hasFDerivAt
          exact (h1.comp_hasDerivAt 0
            (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h').const_add (x + w • v))).deriv
        have hnd : ‖deriv g 0‖ ≤ M / 1 :=
          Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
            (hg_diff.mono closure_ball_subset_closedBall).diffContOnCl
            fun t ht => hM_bound _ (hg_mem t (sphere_subset_closedBall ht))
        rw [hdg0, div_one] at hnd
        have hscale : fderiv ℂ f (x + w • v) h = (2 * ‖h‖ / r) • fderiv ℂ f (x + w • v) h' := by
          rw [← Complex.coe_smul, ← map_smul, Complex.coe_smul]; congr 1
          dsimp [h']
          rw [smul_smul]
          have : (2 * ‖h‖ / r) * (r / (2 * ‖h‖)) = 1 := by field_simp [hr.ne', hhpos.ne']
          rw [this, one_smul]
        rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (2 * ‖h‖ / r) * ‖fderiv ℂ f (x + w • v) h'‖
            ≤ (2 * ‖h‖ / r) * M := by gcongr
          _ = (2 * M / r) * ‖h‖ := by ring
      dsimp [B0]
      rw [norm_smul, norm_inv, norm_two_pi_I]
      have hint_bd :
          ‖∮ w in C((0 : ℂ), (1 : ℝ)), (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h‖ ≤
          2 * Real.pi * 1 * ((2 * M / r) * ‖h‖) := by
        refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun w hw => ?_
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        rw [norm_smul, sub_zero, norm_div, norm_one, norm_pow, hw1, one_pow, div_one, one_mul]
        exact hfd_bd w hw
      have hpi_pos : 0 < 2 * Real.pi := by positivity
      calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * ((2 * M / r) * ‖h‖)) :=
            mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hpi_pos.le)
        _ = (2 * M / r) * ‖h‖ := by field_simp [hpi_pos.ne']
  -- Build global continuous bilinear map `B : E' →L[ℂ] (E' →L[ℂ] F')`
  let scaleV : E' → ℝ := fun v => 2 * (‖v‖ + 1) / r
  have hscaleV_pos : ∀ v : E', 0 < scaleV v := fun v => by dsimp [scaleV]; positivity
  have hscaled_norm : ∀ v : E', ‖(scaleV v)⁻¹ • v‖ ≤ r / 2 := by
    intro v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hscaleV_pos v).le)]
    dsimp [scaleV]
    rw [inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [norm_nonneg v]
  let Bval : E' → E' → F' := fun h v =>
    (scaleV v) • B0 h ((scaleV v)⁻¹ • v)
  have hBval_eq_B0 : ∀ (h v : E'), ‖v‖ ≤ r / 2 → Bval h v = B0 h v := by
    intro h v hv
    dsimp [Bval]
    rw [hB0_rsmul_v h v (scaleV v)⁻¹ hv (hscaled_norm v),
      smul_smul, mul_inv_cancel₀ (hscaleV_pos v).ne', one_smul]
  have hBval_scale : ∀ (h v : E') (s : ℝ), 0 < s → ‖s⁻¹ • v‖ ≤ r / 2 →
      Bval h v = s • B0 h (s⁻¹ • v) := by
    intro h v s hs hnv
    set t : ℝ := max s (scaleV v)
    have ht : 0 < t := lt_of_lt_of_le hs (le_max_left _ _)
    have hnt : ‖t⁻¹ • v‖ ≤ r / 2 := by
      have : t⁻¹ • v = (s / t) • (s⁻¹ • v) := by
        rw [smul_smul]; congr 1; field_simp [hs.ne', ht.ne']
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hst : s / t ≤ 1 := (div_le_one ht).mpr (le_max_left _ _)
      calc (s / t) * ‖s⁻¹ • v‖ ≤ 1 * (r / 2) := by gcongr
        _ = r / 2 := one_mul _
    have h1 : B0 h (t⁻¹ • v) = (s / t) • B0 h (s⁻¹ • v) := by
      have : t⁻¹ • v = (s / t) • (s⁻¹ • v) := by
        rw [smul_smul]; congr 1; field_simp [hs.ne', ht.ne']
      rw [this]
      exact hB0_rsmul_v h _ _ hnv (this ▸ hnt)
    have h2 : B0 h (t⁻¹ • v) = (scaleV v / t) • B0 h ((scaleV v)⁻¹ • v) := by
      have : t⁻¹ • v = (scaleV v / t) • ((scaleV v)⁻¹ • v) := by
        rw [smul_smul]; congr 1; field_simp [(hscaleV_pos v).ne', ht.ne']
      rw [this]
      exact hB0_rsmul_v h _ _ (hscaled_norm v) (this ▸ hnt)
    dsimp [Bval]
    have h1' : t • B0 h (t⁻¹ • v) = s • B0 h (s⁻¹ • v) := by
      rw [h1, smul_smul, mul_div_cancel₀ _ ht.ne']
    have h2' : t • B0 h (t⁻¹ • v) = (scaleV v) • B0 h ((scaleV v)⁻¹ • v) := by
      rw [h2, smul_smul, mul_div_cancel₀ _ ht.ne']
    rw [← h2', h1']
  have hBval_add_v : ∀ h v₁ v₂ : E', Bval h (v₁ + v₂) = Bval h v₁ + Bval h v₂ := by
    intro h v₁ v₂
    set s : ℝ := 4 * (‖v₁‖ + ‖v₂‖ + 1) / r
    have hs : 0 < s := by positivity
    have hv1 : ‖s⁻¹ • v₁‖ ≤ r / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      dsimp [s]; rw [inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg v₁, norm_nonneg v₂]
    have hv2 : ‖s⁻¹ • v₂‖ ≤ r / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      dsimp [s]; rw [inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg v₁, norm_nonneg v₂]
    have hv12 : ‖s⁻¹ • (v₁ + v₂)‖ ≤ r / 2 := by
      rw [smul_add]; calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
        _ ≤ r / 4 + r / 4 := by gcongr
        _ = r / 2 := by ring
    rw [hBval_scale h (v₁ + v₂) s hs hv12, hBval_scale h v₁ s hs (by linarith),
      hBval_scale h v₂ s hs (by linarith), smul_add, hB0_add_v h _ _ hv1 hv2, smul_add]
  have hBval_smul_v : ∀ (h v : E') (c : ℂ), Bval h (c • v) = c • Bval h v := by
    intro h v c
    set s : ℝ := 2 * ((‖c‖ + 1) * ‖v‖ + 1) / r
    have hs : 0 < s := by positivity
    have hv : ‖s⁻¹ • v‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      dsimp [s]; rw [inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      have h1 : ‖v‖ ≤ (‖c‖ + 1) * ‖v‖ + 1 := by nlinarith [norm_nonneg c, norm_nonneg v]
      nlinarith [hr]
    have hcv : ‖s⁻¹ • (c • v)‖ ≤ r / 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      dsimp [s]; rw [inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      have h1 : ‖c‖ * ‖v‖ ≤ (‖c‖ + 1) * ‖v‖ + 1 := by nlinarith [norm_nonneg v]
      nlinarith [hr]
    rw [hBval_scale h (c • v) s hs hcv, hBval_scale h v s hs hv, smul_comm s⁻¹ c,
      hB0_smul_v h _ c hv (by rwa [smul_comm c]), smul_comm]
  have hBval_bd : ∀ h v : E', ‖Bval h v‖ ≤ (4 * M / r ^ 2) * ‖h‖ * ‖v‖ := by
    intro h v
    by_cases hv0 : v = 0
    · subst hv0
      have : Bval h 0 = 0 := by simpa using hBval_smul_v h 0 0
      simp [this]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set s : ℝ := 2 * ‖v‖ / r
      have hs : 0 < s := by positivity
      have hnv : ‖s⁻¹ • v‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
        dsimp [s]; field_simp [hvpos.ne']; linarith
      rw [hBval_scale h v s hs hnv, norm_smul, Real.norm_of_nonneg hs.le]
      calc s * ‖B0 h (s⁻¹ • v)‖
          ≤ s * ((2 * M / r) * ‖h‖) := mul_le_mul_of_nonneg_left (hB0_bound h _ hnv) hs.le
        _ = (4 * M / r ^ 2) * ‖h‖ * ‖v‖ := by dsimp [s]; ring
  let B_lin : E' → (E' →L[ℂ] F') := fun h =>
    LinearMap.mkContinuous
      { toFun := Bval h
        map_add' := hBval_add_v h
        map_smul' := fun c v => hBval_smul_v h v c }
      ((4 * M / r ^ 2) * ‖h‖)
      (fun v => hBval_bd h v)
  have hB0_add_h : ∀ h₁ h₂ v : E', ‖v‖ ≤ r / 2 → B0 (h₁ + h₂) v = B0 h₁ v + B0 h₂ v := by
    intro h₁ h₂ v hv
    dsimp [B0]
    rw [← smul_add]
    congr 1
    have hi1 : CircleIntegrable (fun w : ℂ => (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h₁) 0 1 :=
      (inv_sq_continuousOn.smul (hcont_fd v h₁ hv)).circleIntegrable zero_le_one
    have hi2 : CircleIntegrable (fun w : ℂ => (1 / (w - 0) ^ 2) • fderiv ℂ f (x + w • v) h₂) 0 1 :=
      (inv_sq_continuousOn.smul (hcont_fd v h₂ hv)).circleIntegrable zero_le_one
    rw [← circleIntegral.integral_add hi1 hi2]
    refine circleIntegral.integral_congr zero_le_one fun w _ => ?_
    rw [map_add, smul_add]
  let B : E' →L[ℂ] (E' →L[ℂ] F') :=
    LinearMap.mkContinuous
      { toFun := B_lin
        map_add' := fun h₁ h₂ => by
          ext v
          change Bval (h₁ + h₂) v = Bval h₁ v + Bval h₂ v
          dsimp [Bval]
          rw [hB0_add_h h₁ h₂ _ (hscaled_norm v), smul_add]
        map_smul' := fun c h => by
          ext v
          change Bval (c • h) v = c • Bval h v
          dsimp [Bval]
          rw [hB0_smul_h c h _, smul_comm] }
      (4 * M / r ^ 2)
      (fun h => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => hBval_bd h v)
  -- Step 6: Prove `HasFDerivAt (fderiv ℂ f) B x`
  refine HasFDerivAt.differentiableAt (f' := B) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := min (r / 4) (c * r ^ 3 / (16 * M + 1))
  have hδ : 0 < δ := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh_le : ‖h‖ ≤ r / 4 := le_trans hh.le (min_le_left _ _)
  have hop : ‖fderiv ℂ f (x + h) - fderiv ℂ f x - B h‖ ≤ (16 * M / r ^ 3) * ‖h‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set s : ℝ := 2 * ‖v‖ / r
      have hs : 0 < s := by positivity
      let v' : E' := s⁻¹ • v
      have hv' : ‖v'‖ ≤ r / 2 := by
        dsimp [v']
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
        dsimp [s]; field_simp [hvpos.ne']; linarith
      have hv_eq : v = s • v' := by
        dsimp [v']
        rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      have hrem := hB0_rem h v' hh_le hv'
      have hBv' : (B h) v' = B0 h v' := hBval_eq_B0 h v' hv'
      have hstep : (fderiv ℂ f (x + h) - fderiv ℂ f x - B h) v =
          s • (fderiv ℂ f (x + h) v' - fderiv ℂ f x v' - B0 h v') := by
        rw [hv_eq, ← Complex.coe_smul, map_smul, Complex.coe_smul]
        simp only [FunLike.coe_sub, Pi.sub_apply, hBv']
      rw [hstep, norm_smul, Real.norm_of_nonneg hs.le]
      calc s * ‖fderiv ℂ f (x + h) v' - fderiv ℂ f x v' - B0 h v'‖
          ≤ s * ((8 * M / r ^ 2) * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hrem hs.le
        _ = (16 * M / r ^ 3) * ‖h‖ ^ 2 * ‖v‖ := by dsimp [s]; ring
  calc ‖fderiv ℂ f (x + h) - fderiv ℂ f x - B h‖
      ≤ (16 * M / r ^ 3) * ‖h‖ ^ 2 := hop
    _ = ((16 * M / r ^ 3) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have h1 : ‖h‖ ≤ c * r ^ 3 / (16 * M + 1) := le_trans hh.le (min_le_right _ _)
        have hpos : 0 < 16 * M + 1 := by positivity
        calc (16 * M / r ^ 3) * ‖h‖
            ≤ (16 * M / r ^ 3) * (c * r ^ 3 / (16 * M + 1)) := by gcongr
          _ = c * (16 * M / (16 * M + 1)) := by field_simp [hr.ne', hpos.ne']
          _ ≤ c * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ hc.le
              rw [div_le_one hpos]; linarith
          _ = c := mul_one c

lemma contDiffOn_nat_of_differentiableOn :
    ∀ (k : ℕ) {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
      [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
      {f : E' → F'} {U : Set E'}, IsOpen U → DifferentiableOn ℂ f U → ContDiffOn ℂ k f U
  | 0, _, _, _, _, _, _, _, _, _, _, hf => by
      simpa using hf.continuousOn
  | k + 1, _, _, _, _, _, _, _, f, U, hU, hf => by
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨hf, fun htop => ?_,
        contDiffOn_nat_of_differentiableOn k hU (differentiableOn_fderiv_of_differentiableOn hU hf)⟩
      exact absurd htop (by simp)

lemma contDiffOn_infty_of_differentiableOn {E' F' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
    {f : E' → F'} {U : Set E'}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U := by
  rw [contDiffOn_infty]
  intro k
  exact contDiffOn_nat_of_differentiableOn k hU hf

end MultivariateHolomorphic

/-! ### Section 2: Compact complex ball quotient manifold -/

section QuotientManifold

lemma continuous_ball_perm {n : ℕ} {Γ : Subgroup (Equiv.Perm (Ball n))}
    (hΓ : FreeDiscreteHolomorphic Γ) (g : Γ) :
    Continuous (g.val : Ball n → Ball n) := by
  obtain ⟨A, hA_diff, hA_eq⟩ := hΓ.1 g
  rw [continuous_induced_rng]
  have heq : (Subtype.val ∘ (g.val : Ball n → Ball n)) = A ∘ Subtype.val := by
    funext z; exact (hA_eq z).symm
  rw [heq]
  exact hA_diff.continuousOn.comp_continuous continuous_subtype_val fun z => z.property

/-- Helper: second-countability transfers along an open continuous surjection. -/
lemma secondCountable_of_isOpenQuotientMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] {f : X → Y} (hf : IsOpenQuotientMap f) :
    SecondCountableTopology Y := by
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  refine ⟨⟨(fun U => f '' U) '' B, hB_cnt.image _, ?_⟩⟩
  refine TopologicalSpace.IsTopologicalBasis.eq_generateFrom ?_
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, hU, rfl⟩
    exact hf.isOpenMap U (hB_basis.isOpen hU)
  · intro y V hy hV
    obtain ⟨x, rfl⟩ := hf.surjective y
    have hfx : x ∈ f ⁻¹' V := hy
    have hopen : IsOpen (f ⁻¹' V) := hV.preimage hf.continuous
    obtain ⟨U, hUB, hxU, hUV⟩ := hB_basis.exists_subset_of_mem_open hfx hopen
    exact ⟨f '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, image_subset_iff.mpr hUV⟩

end QuotientManifold

/-! ### Section 3: Montel diagonal extraction on the open unit disc -/

section Montel

/-- Uniform Lipschitz bound on `closedBall 0 r` for holomorphic maps `Δ → Ball n`. -/
lemma holomorphic_ball_lipschitz {n : ℕ} {u : ℂ → E n}
    (hu_diff : DifferentiableOn ℂ u (ball 0 1))
    (hu_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ < 1)
    {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ x ∈ closedBall (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) r,
      ‖u y - u x‖ ≤ (2 / (1 - r)) * ‖y - x‖ := by
  intro x hx y hy
  have hconv : Convex ℝ (closedBall (0 : ℂ) r) := convex_closedBall 0 r
  refine hconv.norm_image_sub_le_of_norm_deriv_le ?_ ?_ hx hy
  · intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hz; linarith
    exact (hu_diff z hz1).differentiableAt (isOpen_ball.mem_nhds hz1)
  · intro z hz
    set R : ℝ := (1 - r) / 2
    have hR : 0 < R := by dsimp [R]; linarith
    have hsub : closedBall z R ⊆ ball (0 : ℂ) 1 := by
      intro w hw
      rw [mem_ball_zero_iff]
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_closedBall, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
      calc ‖w‖ ≤ ‖w - z‖ + ‖z‖ := htri
        _ ≤ R + r := by linarith
        _ < 1 := by dsimp [R]; linarith
    have hbd : ∀ w ∈ sphere z R, ‖u w‖ ≤ 1 := fun w hw =>
      (hu_bd w (hsub (sphere_subset_closedBall hw))).le
    have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
      ((hu_diff.mono hsub).mono closure_ball_subset_closedBall).diffContOnCl hbd
    have hdiv : (1 : ℝ) / R = 2 / (1 - r) := by
      dsimp [R]; field_simp [show (1 - r) ≠ 0 by linarith]
    rwa [hdiv] at hle

private lemma compact_subseq_step {α : Type*} [MetricSpace α] [CompactSpace α]
    (u : ℕ → ℕ → α) (k : ℕ) (b : ℕ → ℕ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∃ l : α, Tendsto (fun j => u (b (c j)) k) atTop (𝓝 l) := by
  obtain ⟨l, _, c, hc, hlim⟩ := isCompact_univ.tendsto_subseq (fun j => mem_univ (u (b j) k))
  exact ⟨c, hc, l, hlim⟩

private noncomputable def diagSubseq {α : Type*} [MetricSpace α] [CompactSpace α]
    (u : ℕ → ℕ → α) : ℕ → { b : ℕ → ℕ // StrictMono b }
  | 0 =>
    let h := compact_subseq_step u 0 id
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  | k + 1 =>
    let prev := diagSubseq u k
    let h := compact_subseq_step u (k + 1) prev.1
    ⟨prev.1 ∘ Classical.choose h, prev.2.comp (Classical.choose_spec h).1⟩

/-- Diagonal subsequence extraction on a countable set of sequences in a compact metric space. -/
lemma exists_subseq_forall_tendsto {α : Type*} [MetricSpace α] [CompactSpace α]
    (u : ℕ → ℕ → α) :
    ∃ (a : ℕ → ℕ), StrictMono a ∧ ∀ k : ℕ, ∃ l : α, Tendsto (fun j => u (a j) k) atTop (𝓝 l) := by
  have hconv : ∀ k : ℕ, ∃ l : α, Tendsto (fun j => u ((diagSubseq u k).1 j) k) atTop (𝓝 l) := by
    intro k
    cases k with
    | zero =>
      exact (Classical.choose_spec (compact_subseq_step u 0 id)).2
    | succ k =>
      exact (Classical.choose_spec (compact_subseq_step u (k + 1) (diagSubseq u k).1)).2
  have hsub : ∀ k : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (diagSubseq u (k + 1)).1 = (diagSubseq u k).1 ∘ φ := by
    intro k
    exact ⟨Classical.choose (compact_subseq_step u (k + 1) (diagSubseq u k).1),
      (Classical.choose_spec (compact_subseq_step u (k + 1) (diagSubseq u k).1)).1, rfl⟩
  have hsub_le : ∀ {k m : ℕ}, k ≤ m →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (diagSubseq u m).1 = (diagSubseq u k).1 ∘ φ := by
    intro k m hkm
    induction hkm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m' _ ih =>
      obtain ⟨φ₁, hφ₁, heq₁⟩ := ih
      obtain ⟨φ₂, hφ₂, heq₂⟩ := hsub m'
      exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, by rw [heq₂, heq₁]; rfl⟩
  let a : ℕ → ℕ := fun j => (diagSubseq u j).1 j
  have ha_mono : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    obtain ⟨φ, hφ, heq⟩ := hsub j
    have hle : j + 1 ≤ φ (j + 1) := hφ.id_le (j + 1)
    have hlt : j < φ (j + 1) := by omega
    change (diagSubseq u j).1 j < (diagSubseq u (j + 1)).1 (j + 1)
    rw [heq]
    exact (diagSubseq u j).2 hlt
  refine ⟨a, ha_mono, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hconv k
  refine ⟨l, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hl ε hε
  refine ⟨max N k, fun j hj => ?_⟩
  have hkj : k ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨φ, hφ, heq⟩ := hsub_le hkj
  have hφj : N ≤ φ j := le_trans (le_trans (le_max_left _ _) hj) (hφ.id_le j)
  change dist (u ((diagSubseq u j).1 j) k) l < ε
  rw [heq]
  exact hN (φ j) hφj

/-- Montel's theorem for holomorphic maps `Δ → Ball n`. -/
lemma montel_ball {n : ℕ} (u : ℕ → ℂ → E n)
    (hu_diff : ∀ j, DifferentiableOn ℂ (u j) (ball 0 1))
    (hu_bd : ∀ j, ∀ z ∈ ball (0 : ℂ) 1, ‖u j z‖ < 1) :
    ∃ (a : ℕ → ℕ) (h : ℂ → E n), StrictMono a ∧
      DifferentiableOn ℂ h (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 1) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 →
        TendstoUniformlyOn (fun j => u (a j)) h atTop K := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (ball (0 : ℂ) 1)
  have hD_ne : D.Nonempty := hD_dense.nonempty
  obtain ⟨e, he⟩ := hD_cnt.exists_eq_range hD_ne
  let q : ℕ → ℂ := fun k => (e k : ℂ)
  have hq_mem : ∀ k, q k ∈ ball (0 : ℂ) 1 := fun k => (e k).2
  have hq_dense : ∀ z ∈ ball (0 : ℂ) 1, ∀ δ > 0, ∃ k, dist (q k) z < δ := by
    intro z hz δ hδ
    have hopen : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' ball z δ) :=
      isOpen_ball.preimage continuous_subtype_val
    have hne : ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' ball z δ).Nonempty :=
      ⟨⟨z, hz⟩, mem_ball_self hδ⟩
    obtain ⟨w, hw1, hw2⟩ := hD_dense.inter_open_nonempty _ hopen hne
    rw [he] at hw2
    obtain ⟨k, rfl⟩ := hw2
    exact ⟨k, hw1⟩
  have hcomp_cb : IsCompact (closedBall (0 : E n) 1) := isCompact_closedBall 0 1
  have : CompactSpace (closedBall (0 : E n) 1) := isCompact_iff_compactSpace.mp hcomp_cb
  let uCB : ℕ → ℕ → closedBall (0 : E n) 1 := fun j k =>
    ⟨u j (q k), mem_closedBall_zero_iff.mpr (hu_bd j (q k) (hq_mem k)).le⟩
  obtain ⟨a, ha_mono, ha_lim⟩ := exists_subseq_forall_tendsto uCB
  have hucauchy : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ l ≥ N, ∀ z ∈ closedBall (0 : ℂ) r,
        ‖u (a j) z - u (a l) z‖ < ε := by
    intro r hr0 hr1 ε hε
    set r' : ℝ := (r + 1) / 2
    have hr'0 : 0 ≤ r' := by dsimp [r']; linarith
    have hr'1 : r' < 1 := by dsimp [r']; linarith
    set L : ℝ := 2 / (1 - r')
    have hL : 0 < L := by dsimp [L]; positivity
    set δ : ℝ := min ((1 - r) / 4) (ε / (4 * L))
    have hδ : 0 < δ := by positivity
    have hcov : closedBall (0 : ℂ) r ⊆ ⋃ k : ℕ, ball (q k) δ := by
      intro z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hz; linarith
      obtain ⟨k, hk⟩ := hq_dense z hz1 δ hδ
      exact mem_iUnion.mpr ⟨k, by rwa [mem_ball, dist_comm]⟩
    obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover
      (fun k : ℕ => ball (q k) δ) (fun _ => isOpen_ball) hcov
    have hcauchy_k : ∀ k ∈ S, ∃ N_k : ℕ, ∀ j ≥ N_k, ∀ l ≥ N_k,
        ‖u (a j) (q k) - u (a l) (q k)‖ < ε / 2 := by
      intro k _
      obtain ⟨lim_k, hlim_k⟩ := ha_lim k
      have hlimE : Tendsto (fun j => u (a j) (q k)) atTop (𝓝 (lim_k : E n)) :=
        continuous_subtype_val.continuousAt.tendsto.comp hlim_k
      obtain ⟨Nk, hNk⟩ := Metric.cauchySeq_iff.mp hlimE.cauchySeq (ε / 2) (by linarith)
      exact ⟨Nk, fun j hj l hl => by simpa [dist_eq_norm] using hNk j hj l hl⟩
    choose Nk hNk using hcauchy_k
    let N : ℕ := S.attach.sup (fun k => Nk k.1 k.2)
    refine ⟨N, fun j hj l hl z hz => ?_⟩
    obtain ⟨k, hkS, hzk⟩ := mem_iUnion₂.mp (hS hz)
    have hzk' : ‖z - q k‖ < δ := by simpa [mem_ball, dist_eq_norm] using hzk
    have hz_r' : z ∈ closedBall (0 : ℂ) r' := by
      rw [mem_closedBall_zero_iff] at hz ⊢; dsimp [r']; linarith
    have hqk_r' : q k ∈ closedBall (0 : ℂ) r' := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      have h1 : ‖q k‖ ≤ ‖q k - z‖ + ‖z‖ := by simpa using norm_add_le (q k - z) z
      have h2 : ‖q k - z‖ = ‖z - q k‖ := norm_sub_rev _ _
      have h3 : δ ≤ (1 - r) / 4 := min_le_left _ _
      dsimp [r']; linarith
    have hj_lip := holomorphic_ball_lipschitz (hu_diff (a j)) (hu_bd (a j)) hr'0 hr'1
      (q k) hqk_r' z hz_r'
    have hl_lip := holomorphic_ball_lipschitz (hu_diff (a l)) (hu_bd (a l)) hr'0 hr'1
      (q k) hqk_r' z hz_r'
    have hNj : Nk k hkS ≤ j := le_trans (Finset.le_sup (f := fun x : {x // x ∈ S} => Nk x.1 x.2)
      (Finset.mem_attach S ⟨k, hkS⟩)) hj
    have hNl : Nk k hkS ≤ l := le_trans (Finset.le_sup (f := fun x : {x // x ∈ S} => Nk x.1 x.2)
      (Finset.mem_attach S ⟨k, hkS⟩)) hl
    have hmid := hNk k hkS j hNj l hNl
    have hLδ : L * ‖z - q k‖ < ε / 4 := by
      have h1 : δ ≤ ε / (4 * L) := min_le_right _ _
      calc L * ‖z - q k‖ < L * δ := mul_lt_mul_of_pos_left hzk' hL
        _ ≤ L * (ε / (4 * L)) := by gcongr
        _ = ε / 4 := by field_simp [hL.ne']
    have htri : u (a j) z - u (a l) z =
        (u (a j) z - u (a j) (q k)) + (u (a j) (q k) - u (a l) (q k)) +
          (u (a l) (q k) - u (a l) z) := by abel
    rw [htri]
    calc ‖(u (a j) z - u (a j) (q k)) + (u (a j) (q k) - u (a l) (q k)) +
            (u (a l) (q k) - u (a l) z)‖
        ≤ ‖u (a j) z - u (a j) (q k)‖ + ‖u (a j) (q k) - u (a l) (q k)‖ +
            ‖u (a l) (q k) - u (a l) z‖ := by
          calc _ ≤ ‖(u (a j) z - u (a j) (q k)) + (u (a j) (q k) - u (a l) (q k))‖ + _ := norm_add_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ ≤ L * ‖z - q k‖ + ‖u (a j) (q k) - u (a l) (q k)‖ + L * ‖z - q k‖ := by
          rw [norm_sub_rev (u (a l) (q k))]
          gcongr
      _ < ε / 4 + ε / 2 + ε / 4 := by linarith
      _ = ε := by ring
  have hpt_cauchy : ∀ z ∈ ball (0 : ℂ) 1, CauchySeq (fun j => u (a j) z) := by
    intro z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [mem_ball_zero_iff] at hz
    obtain ⟨N, hN⟩ := hucauchy (norm_nonneg z) hz ε hε
    exact ⟨N, fun j hj l hl => by simpa [dist_eq_norm] using hN j hj l hl z (by simp)⟩
  have hpt_lim : ∀ z : ℂ, ∃ y : E n, z ∈ ball (0 : ℂ) 1 → Tendsto (fun j => u (a j) z) atTop (𝓝 y) := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hpt_cauchy z hz)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose h hh using hpt_lim
  have hunif_cb : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      TendstoUniformlyOn (fun j => u (a j)) h atTop (closedBall 0 r) := by
    intro r hr0 hr1
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hucauchy hr0 hr1 (ε / 2) (by linarith)
    refine Filter.eventually_atTop.mpr ⟨N, fun j hj z hz => ?_⟩
    have hz1 : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hz; linarith
    have hlim_z := hh z hz1
    have hle : ‖u (a j) z - h z‖ ≤ ε / 2 := by
      have htend : Tendsto (fun l => ‖u (a j) z - u (a l) z‖) atTop (𝓝 ‖u (a j) z - h z‖) :=
        (tendsto_const_nhds.sub hlim_z).norm
      refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun l hl => (hN j hj l hl z hz).le⟩)
    rw [dist_comm, dist_eq_norm]
    linarith
  have hcomp_in_cb : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 →
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ K ⊆ closedBall 0 r := by
    intro K hK hKsub
    by_cases hKne : K.Nonempty
    · obtain ⟨z0, hz0K, hz0max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hr1 : ‖z0‖ < 1 := mem_ball_zero_iff.mp (hKsub hz0K)
      exact ⟨‖z0‖, norm_nonneg z0, hr1, fun z hz => by
        rw [mem_closedBall_zero_iff]; exact hz0max hz⟩
    · rw [not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨0, le_rfl, zero_lt_one, empty_subset _⟩
  have hunif_comp : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 →
      TendstoUniformlyOn (fun j => u (a j)) h atTop K := by
    intro K hK hKsub
    obtain ⟨r, hr0, hr1, hKr⟩ := hcomp_in_cb K hK hKsub
    exact (hunif_cb hr0 hr1).mono hKr
  have hloc : TendstoLocallyUniformlyOn (fun j => u (a j)) h atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKsub hK
    exact hunif_comp K hK hKsub
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    hloc.differentiableOn (Filter.Eventually.of_forall fun j => hu_diff (a j)) isOpen_ball
  have hh_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 1 := by
    intro z hz
    exact le_of_tendsto (hh z hz).norm (Filter.Eventually.of_forall fun j => (hu_bd (a j) z hz).le)
  exact ⟨a, h, ha_mono, hh_diff, hh_bd, hunif_comp⟩

end Montel

/-! ### Section 4: Main theorem assembly -/

section MainProof

theorem main_proof :
    ∀ (n : ℕ), 0 < n → ∀ Γ : Subgroup (Equiv.Perm (Ball n)),
      FreeDiscreteHolomorphic Γ →
      (∃ K : Set (Ball n), IsCompact K ∧ ∀ z : Ball n, ∃ g : Γ, g.val z ∈ K) →
      ∃ (N : Type) (_ : MetricSpace N) (_ : SecondCountableTopology N)
        (_ : ChartedSpace (E n) N) (_ : IsManifold 𝓘(ℂ, E n) ∞ N)
        (F : E n → N), IsCompact (univ : Set N) ∧ F '' Metric.ball 0 1 = univ ∧
          EmbedsQuotient (m := n) Γ F ∧ TautIn (m := n) (univ : Set N) := by
  intro n _ Γ hΓ ⟨K, hK_comp, hK_cov⟩
  -- Equip `Ball n` with the free, continuous, properly discontinuous `Γ`-action
  let _ : MulAction Γ (Ball n) :=
    { smul := fun g z => g.val z
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul Γ (Ball n) := ⟨fun g => continuous_ball_perm hΓ g⟩
  have : IsCancelSMul Γ (Ball n) := by
    refine ⟨fun g₁ g₂ z h => ?_⟩
    have h1 : (g₂⁻¹ * g₁).val z = z := by
      change g₂.val.symm (g₁.val z) = z
      exact g₂.val.symm_apply_eq.mpr h
    have h2 := hΓ.2.1 (g₂⁻¹ * g₁) z h1
    exact (inv_mul_eq_one.mp h2).symm
  have : ProperlyDiscontinuousSMul Γ (Ball n) := by
    refine ⟨fun {K L} hK hL => ?_⟩
    have hKL : IsCompact (K ∪ L) := hK.union hL
    have hfin : {g : Γ | ∃ z ∈ K ∪ L, g.val z ∈ K ∪ L}.Finite := hΓ.2.2 (K ∪ L) hKL
    refine hfin.subset fun g hg => ?_
    obtain ⟨y, ⟨z, hzK, rfl⟩, hyL⟩ := hg
    exact ⟨z, Or.inl hzK, Or.inr hyL⟩
  have : LocallyCompactSpace (Ball n) := isOpen_ball.locallyCompactSpace
  -- Quotient space `N = Ball n / Γ`
  let N : Type := Quotient (MulAction.orbitRel Γ (Ball n))
  let π : Ball n → N := Quotient.mk (MulAction.orbitRel Γ (Ball n))
  have hcov_q : IsQuotientCoveringMap π Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hcov : IsCoveringMap π := hcov_q.isCoveringMap
  have hopq : IsOpenQuotientMap π := hcov_q.isOpenQuotientMap
  -- `N` is T2, compact, second-countable, hence metrizable
  have : T2Space N := inferInstance
  have hN_comp_univ : IsCompact (univ : Set N) := by
    have hsurj : π '' K = univ := by
      refine eq_univ_of_forall fun q => ?_
      obtain ⟨z, rfl⟩ := hopq.surjective q
      obtain ⟨g, hg⟩ := hK_cov z
      refine ⟨g.val z, hg, ?_⟩
      exact hcov_q.map_smul g
    rw [← hsurj]
    exact hK_comp.image hopq.continuous
  have : CompactSpace N := isCompact_univ_iff.mp hN_comp_univ
  have : SecondCountableTopology N := secondCountable_of_isOpenQuotientMap hopq
  have : TopologicalSpace.MetrizableSpace N :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable N
  let mN : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  -- Helper: open ball in `E n` inside `ball 0 1` whose `Γ`-translates are pairwise disjoint
  have hex_slice : ∀ z : Ball n, ∃ r : ℝ, 0 < r ∧ ball (z : E n) r ⊆ ball (0 : E n) 1 ∧
      ∀ g : Γ, ((g • ·) '' ((Subtype.val : Ball n → E n) ⁻¹' ball (z : E n) r) ∩
        ((Subtype.val : Ball n → E n) ⁻¹' ball (z : E n) r)).Nonempty → g = 1 := by
    intro z
    obtain ⟨U, hU_nhds, hU_disj⟩ := hcov_q.disjoint z
    obtain ⟨r1, hr1, hsub1⟩ := Metric.mem_nhds_iff.mp hU_nhds
    obtain ⟨r2, hr2, hsub2⟩ := Metric.isOpen_iff.mp isOpen_ball (z : E n) z.2
    set r : ℝ := min r1 r2
    refine ⟨r, lt_min hr1 hr2, subset_trans (ball_subset_ball (min_le_right _ _)) hsub2, ?_⟩
    intro g hg
    refine hU_disj g (hg.mono (inter_subset_inter (image_mono ?_) ?_))
    · intro w hw
      have hdist : dist w z < r1 := lt_of_lt_of_le (show dist w z < r from hw) (min_le_left _ _)
      exact hsub1 hdist
    · intro w hw
      have hdist : dist w z < r1 := lt_of_lt_of_le (show dist w z < r from hw) (min_le_left _ _)
      exact hsub1 hdist
  -- Build a local `OpenPartialHomeomorph N (E n)` around any `z : Ball n`
  let mkChart : ∀ (z : Ball n) (r : ℝ), 0 < r → ball (z : E n) r ⊆ ball (0 : E n) 1 →
      (∀ g : Γ, ((g • ·) '' ((Subtype.val : Ball n → E n) ⁻¹' ball (z : E n) r) ∩
        ((Subtype.val : Ball n → E n) ⁻¹' ball (z : E n) r)).Nonempty → g = 1) →
      OpenPartialHomeomorph N (E n) := fun z r hr hsub hdisj =>
    let U : Set (Ball n) := (Subtype.val : Ball n → E n) ⁻¹' ball (z : E n) r
    have hU_open : IsOpen U := isOpen_ball.preimage continuous_subtype_val
    have hπU_open : IsOpen (π '' U) := hopq.isOpenMap U hU_open
    have hπ_inj : InjOn π U := by
      intro x hx y hy hxy
      obtain ⟨g, hg⟩ := hcov_q.apply_eq_iff_mem_orbit.mp hxy
      have hg' : g • y = x := hg
      have hg1 : g = 1 := hdisj g ⟨x, ⟨y, hy, hg'⟩, hx⟩
      rw [← hg', hg1, one_smul]
    let toFun : N → E n := fun q =>
      if hq : q ∈ π '' U then ((Classical.choose hq : Ball n) : E n) else (z : E n)
    let invFun : E n → N := fun w =>
      if hw : w ∈ ball (0 : E n) 1 then π ⟨w, hw⟩ else π z
    have hto_eq : ∀ x ∈ U, toFun (π x) = (x : E n) := by
      intro x hx
      have hmem : π x ∈ π '' U := ⟨x, hx, rfl⟩
      dsimp [toFun]
      rw [dif_pos hmem]
      have hspec := Classical.choose_spec hmem
      exact congrArg Subtype.val (hπ_inj hspec.1 hx hspec.2)
    have hinv_eq : ∀ (w : E n) (hw : w ∈ ball (z : E n) r), invFun w = π ⟨w, hsub hw⟩ := by
      intro w hw
      dsimp [invFun]
      rw [dif_pos (hsub hw)]
    { toFun := toFun
      invFun := invFun
      source := π '' U
      target := ball (z : E n) r
      map_source' := by
        rintro _ ⟨x, hx, rfl⟩
        rw [hto_eq x hx]
        exact hx
      map_target' := fun w hw => by
        rw [hinv_eq w hw]
        exact ⟨⟨w, hsub hw⟩, hw, rfl⟩
      left_inv' := by
        rintro _ ⟨x, hx, rfl⟩
        rw [hto_eq x hx, hinv_eq (x : E n) hx]
      right_inv' := fun w hw => by
        rw [hinv_eq w hw, hto_eq ⟨w, hsub hw⟩ hw]
      open_source := hπU_open
      open_target := isOpen_ball
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict, continuous_def]
        intro V hV
        rw [isOpen_induced_iff]
        let W : Set (Ball n) := U ∩ ((Subtype.val : Ball n → E n) ⁻¹' V)
        have hW_open : IsOpen W := hU_open.inter (hV.preimage continuous_subtype_val)
        refine ⟨π '' W, hopq.isOpenMap W hW_open, ?_⟩
        ext ⟨q, hq⟩
        simp only [mem_preimage, domRestrict_apply]
        obtain ⟨x, hxU, rfl⟩ := hq
        rw [hto_eq x hxU]
        constructor
        · rintro ⟨y, ⟨hyU, hyV⟩, hxy⟩
          have : y = x := hπ_inj hyU hxU hxy
          subst this; exact hyV
        · intro hxV
          exact ⟨x, ⟨hxU, hxV⟩, rfl⟩
      continuousOn_invFun := by
        intro w hw
        have hmem : w ∈ ball (0 : E n) 1 := hsub hw
        have hcont_at : ContinuousAt invFun w := by
          rw [Metric.continuousAt_iff]
          have hπc : ContinuousAt π ⟨w, hmem⟩ := hopq.continuous.continuousAt
          intro ε hε
          obtain ⟨δ1, hδ1, hball1⟩ := Metric.continuousAt_iff.mp hπc ε hε
          obtain ⟨δ2, hδ2, hball2⟩ := Metric.isOpen_iff.mp isOpen_ball w hmem
          refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun w' hw' => ?_⟩
          have hw'1 : w' ∈ ball (0 : E n) 1 := hball2 (lt_of_lt_of_le hw' (min_le_right _ _))
          dsimp [invFun]
          rw [dif_pos hw'1, dif_pos hmem]
          exact hball1 (lt_of_lt_of_le hw' (min_le_left _ _))
        exact hcont_at.continuousWithinAt }
  -- Pick one chart per `q : N` and build `ChartedSpace (E n) N`
  have hex_chart : ∀ q : N, ∃ (z : Ball n) (r : ℝ) (_ : 0 < r) (_ : ball (z : E n) r ⊆ ball 0 1)
      (_ : ∀ g : Γ, ((g • ·) '' ((Subtype.val : Ball n → E n) ⁻¹' ball (z : E n) r) ∩
        ((Subtype.val : Ball n → E n) ⁻¹' ball (z : E n) r)).Nonempty → g = 1),
      π z = q := by
    intro q
    obtain ⟨z, rfl⟩ := hopq.surjective q
    obtain ⟨r, hr, hsub, hdisj⟩ := hex_slice z
    exact ⟨z, r, hr, hsub, hdisj, rfl⟩
  let chAt : N → OpenPartialHomeomorph N (E n) := fun q =>
    let z := Classical.choose (hex_chart q)
    let h1 := Classical.choose_spec (hex_chart q)
    let r := Classical.choose h1
    let h2 := Classical.choose_spec h1
    mkChart z r h2.1 h2.2.1 h2.2.2.1
  have hmem_chAt : ∀ q : N, q ∈ (chAt q).source := by
    intro q
    dsimp [chAt, mkChart]
    set z := Classical.choose (hex_chart q)
    set h1 := Classical.choose_spec (hex_chart q)
    set r := Classical.choose h1
    set h2 := Classical.choose_spec h1
    exact ⟨z, mem_ball_self h2.1, h2.2.2.2⟩
  let csN : ChartedSpace (E n) N :=
    { atlas := range chAt
      chartAt := chAt
      mem_chart_source := hmem_chAt
      chart_mem_atlas := fun q => ⟨q, rfl⟩ }
  -- Prove chart transition maps are locally given by `A_g` (hence `ContDiffOn ℂ ∞`)
  have htrans_diff : ∀ q₁ q₂ : N,
      DifferentiableOn ℂ ((chAt q₁).symm.trans (chAt q₂)) ((chAt q₁).symm.trans (chAt q₂)).source := by
    intro q₁ q₂ w hw
    set z₁ := Classical.choose (hex_chart q₁)
    set h1₁ := Classical.choose_spec (hex_chart q₁)
    set r₁ := Classical.choose h1₁
    set h2₁ := Classical.choose_spec h1₁
    set z₂ := Classical.choose (hex_chart q₂)
    set h1₂ := Classical.choose_spec (hex_chart q₂)
    set r₂ := Classical.choose h1₂
    set h2₂ := Classical.choose_spec h1₂
    have hw_t1 : w ∈ ball (z₁ : E n) r₁ := hw.1
    have hw_b1 : w ∈ ball (0 : E n) 1 := h2₁.2.1 hw_t1
    have hsymm_w : (chAt q₁).symm w = π ⟨w, hw_b1⟩ := by
      change (if hw' : w ∈ ball (0 : E n) 1 then π ⟨w, hw'⟩ else π z₁) = π ⟨w, hw_b1⟩
      rw [dif_pos hw_b1]
    have hmem_s2 : π ⟨w, hw_b1⟩ ∈ (chAt q₂).source := by rw [← hsymm_w]; exact hw.2
    obtain ⟨y, hyU2, hπy⟩ := hmem_s2
    obtain ⟨g, hg⟩ := hcov_q.apply_eq_iff_mem_orbit.mp hπy
    have hg' : g.val ⟨w, hw_b1⟩ = y := hg
    obtain ⟨A, hA_diff, hA_eq⟩ := hΓ.1 g
    have hA_mem : A w ∈ ball (z₂ : E n) r₂ := by
      rw [hA_eq ⟨w, hw_b1⟩, hg']; exact hyU2
    have hA_cont : ContinuousAt A w :=
      ((hA_diff w hw_b1).differentiableAt (isOpen_ball.mem_nhds hw_b1)).continuousAt
    have hev_t1 : ∀ᶠ w' in 𝓝 w, w' ∈ ball (z₁ : E n) r₁ := isOpen_ball.mem_nhds hw_t1
    have hev_t2 : ∀ᶠ w' in 𝓝 w, A w' ∈ ball (z₂ : E n) r₂ :=
      hA_cont.preimage_mem_nhds (isOpen_ball.mem_nhds hA_mem)
    have hev_eq : ((chAt q₁).symm.trans (chAt q₂)) =ᶠ[𝓝 w] A := by
      filter_upwards [hev_t1, hev_t2] with w' hw'1 hw'2
      have hw'b : w' ∈ ball (0 : E n) 1 := h2₁.2.1 hw'1
      have hsymm' : (chAt q₁).symm w' = π ⟨w', hw'b⟩ := by
        change (if h : w' ∈ ball (0 : E n) 1 then π ⟨w', h⟩ else π z₁) = π ⟨w', hw'b⟩
        rw [dif_pos hw'b]
      have hg_memU2 : g.val ⟨w', hw'b⟩ ∈ (Subtype.val : Ball n → E n) ⁻¹' ball (z₂ : E n) r₂ := by
        change (g.val ⟨w', hw'b⟩ : E n) ∈ ball (z₂ : E n) r₂
        rw [← hA_eq ⟨w', hw'b⟩]; exact hw'2
      have hπ_eq : π ⟨w', hw'b⟩ = π (g.val ⟨w', hw'b⟩) := (hcov_q.map_smul g).symm
      change chAt q₂ ((chAt q₁).symm w') = A w'
      rw [hsymm', hπ_eq]
      have hmem2 : π (g.val ⟨w', hw'b⟩) ∈ (chAt q₂).source := ⟨g.val ⟨w', hw'b⟩, hg_memU2, rfl⟩
      have hπ2_inj : InjOn π ((Subtype.val : Ball n → E n) ⁻¹' ball (z₂ : E n) r₂) := by
        intro a ha b hb hab
        obtain ⟨k, hk⟩ := hcov_q.apply_eq_iff_mem_orbit.mp hab
        have hk' : k • b = a := hk
        have hk1 : k = 1 := h2₂.2.2.1 k ⟨a, ⟨b, hb, hk'⟩, ha⟩
        rw [← hk', hk1, one_smul]
      change (if hq : π (g.val ⟨w', hw'b⟩) ∈ (chAt q₂).source then
        ((Classical.choose hq : Ball n) : E n) else (z₂ : E n)) = A w'
      rw [dif_pos hmem2]
      have hsp := Classical.choose_spec hmem2
      have heq_b : Classical.choose hmem2 = g.val ⟨w', hw'b⟩ := hπ2_inj hsp.1 hg_memU2 hsp.2
      rw [heq_b, ← hA_eq ⟨w', hw'b⟩]
    have hAd : DifferentiableAt ℂ A w :=
      (hA_diff w hw_b1).differentiableAt (isOpen_ball.mem_nhds hw_b1)
    exact (hAd.congr_of_eventuallyEq hev_eq).differentiableWithinAt
  have hGrp : HasGroupoid N (contDiffGroupoid ∞ 𝓘(ℂ, E n)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    obtain ⟨q₁, rfl⟩ := he
    obtain ⟨q₂, rfl⟩ := he'
    change ContDiffOn ℂ ∞ _ _ ∧ ContDiffOn ℂ ∞ _ _
    constructor
    · simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, preimage_id, range_id, inter_univ] using
        contDiffOn_infty_of_differentiableOn ((chAt q₁).symm.trans (chAt q₂)).open_source
          (htrans_diff q₁ q₂)
    · have htarget : ((chAt q₁).symm.trans (chAt q₂)).target =
          ((chAt q₂).symm.trans (chAt q₁)).source := by
        ext x
        simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_source,
          mem_inter_iff, mem_preimage]
        exact Iff.rfl
      have hfn : ((((chAt q₁).symm.trans (chAt q₂)).symm : E n → E n)) =
          ((chAt q₂).symm.trans (chAt q₁) : E n → E n) := rfl
      simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, preimage_id, range_id, inter_univ, htarget, hfn] using
        contDiffOn_infty_of_differentiableOn ((chAt q₂).symm.trans (chAt q₁)).open_source
          (htrans_diff q₂ q₁)
  have hMan : IsManifold 𝓘(ℂ, E n) ∞ N := IsManifold.mk
  -- Define `F : E n → N`
  have h0_mem : (0 : E n) ∈ ball (0 : E n) 1 := by simp
  let F : E n → N := fun w => if hw : w ∈ ball (0 : E n) 1 then π ⟨w, hw⟩ else π ⟨0, h0_mem⟩
  have hF_ball : ∀ z : Ball n, F (z : E n) = π z := fun z => dif_pos z.2
  have hF_img : F '' ball 0 1 = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨z, rfl⟩ := hopq.surjective q
    exact ⟨(z : E n), z.2, hF_ball z⟩
  -- Local holomorphic biholomorphism of `F` in charts
  have hF_local : ∀ w : E n, ∀ hw : w ∈ ball (0 : E n) 1,
      ∃ g : Γ, ∃ A : E n → E n, DifferentiableOn ℂ A (ball 0 1) ∧
        (∀ z : Ball n, A z = (g.val z : E n)) ∧
        (chAt (F w) ∘ F) =ᶠ[𝓝 w] A := by
    intro w hw
    set q := F w
    set z0 := Classical.choose (hex_chart q)
    set h1 := Classical.choose_spec (hex_chart q)
    set r0 := Classical.choose h1
    set h2 := Classical.choose_spec h1
    have hπ_eq : π z0 = π ⟨w, hw⟩ := by
      have : π z0 = q := h2.2.2.2
      rw [this]; exact dif_pos hw
    obtain ⟨g, hg⟩ := hcov_q.apply_eq_iff_mem_orbit.mp hπ_eq
    have hg' : g.val ⟨w, hw⟩ = z0 := hg
    obtain ⟨A, hA_diff, hA_eq⟩ := hΓ.1 g
    refine ⟨g, A, hA_diff, hA_eq, ?_⟩
    have hAw : A w ∈ ball (z0 : E n) r0 := by
      rw [hA_eq ⟨w, hw⟩, hg']; exact mem_ball_self h2.1
    have hA_cont : ContinuousAt A w :=
      ((hA_diff w hw).differentiableAt (isOpen_ball.mem_nhds hw)).continuousAt
    have hev1 : ∀ᶠ w' in 𝓝 w, w' ∈ ball (0 : E n) 1 := isOpen_ball.mem_nhds hw
    have hev2 : ∀ᶠ w' in 𝓝 w, A w' ∈ ball (z0 : E n) r0 :=
      hA_cont.preimage_mem_nhds (isOpen_ball.mem_nhds hAw)
    filter_upwards [hev1, hev2] with w' hw'1 hw'2
    change chAt q (F w') = A w'
    rw [show F w' = π ⟨w', hw'1⟩ from dif_pos hw'1, show π ⟨w', hw'1⟩ = π (g.val ⟨w', hw'1⟩) from
      (hcov_q.map_smul g).symm]
    have hgU : g.val ⟨w', hw'1⟩ ∈ (Subtype.val : Ball n → E n) ⁻¹' ball (z0 : E n) r0 := by
      change (g.val ⟨w', hw'1⟩ : E n) ∈ ball (z0 : E n) r0
      rw [← hA_eq ⟨w', hw'1⟩]; exact hw'2
    have hmem : π (g.val ⟨w', hw'1⟩) ∈ (chAt q).source := ⟨g.val ⟨w', hw'1⟩, hgU, rfl⟩
    have hπ_inj : InjOn π ((Subtype.val : Ball n → E n) ⁻¹' ball (z0 : E n) r0) := by
      intro a ha b hb hab
      obtain ⟨k, hk⟩ := hcov_q.apply_eq_iff_mem_orbit.mp hab
      have hk' : k • b = a := hk
      have hk1 : k = 1 := h2.2.2.1 k ⟨a, ⟨b, hb, hk'⟩, ha⟩
      rw [← hk', hk1, one_smul]
    change (if hq : π (g.val ⟨w', hw'1⟩) ∈ (chAt q).source then
      ((Classical.choose hq : Ball n) : E n) else (z0 : E n)) = A w'
    rw [dif_pos hmem]
    have hsp := Classical.choose_spec hmem
    have heq_b : Classical.choose hmem = g.val ⟨w', hw'1⟩ := hπ_inj hsp.1 hgU hsp.2
    rw [heq_b, ← hA_eq ⟨w', hw'1⟩]
  -- Continuity of `F` on `ball 0 1`
  have hF_contAt : ∀ w ∈ ball (0 : E n) 1, ContinuousAt F w := by
    intro w hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp (hopq.continuous.continuousAt (x := ⟨w, hw⟩)) ε hε
    obtain ⟨δ2, hδ2, h2⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun w' hw' => ?_⟩
    have hw'b : w' ∈ ball (0 : E n) 1 := h2 (lt_of_lt_of_le hw' (min_le_right _ _))
    rw [show F w' = π ⟨w', hw'b⟩ from dif_pos hw'b, show F w = π ⟨w, hw⟩ from dif_pos hw]
    exact h1 (lt_of_lt_of_le hw' (min_le_left _ _))
  -- `MDifferentiableOn` and injective `mfderiv` for `F` on `ball 0 1`
  have hF_mdiffAt : ∀ w ∈ ball (0 : E n) 1, MDifferentiableAt 𝓘(ℂ, E n) 𝓘(ℂ, E n) F w := by
    intro w hw
    obtain ⟨g, A, hA_diff, _, hev⟩ := hF_local w hw
    rw [mdifferentiableAt_iff_target]
    refine ⟨hF_contAt w hw, ?_⟩
    have hAd : DifferentiableAt ℂ A w := (hA_diff w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    have hcomp : DifferentiableAt ℂ (chAt (F w) ∘ F) w := hAd.congr_of_eventuallyEq hev
    exact hcomp.mdifferentiableAt
  have hF_inj_deriv : ∀ w ∈ ball (0 : E n) 1,
      Function.Injective (mfderiv 𝓘(ℂ, E n) 𝓘(ℂ, E n) F w) := by
    intro w hw
    obtain ⟨g, A, hA_diff, hA_eq, hev⟩ := hF_local w hw
    obtain ⟨B, hB_diff, hB_eq⟩ := hΓ.1 g⁻¹
    have hBA : (B ∘ A) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
      simp only [Function.comp_apply, id_eq]
      rw [hA_eq ⟨w', hw'⟩, hB_eq (g.val ⟨w', hw'⟩)]
      have : g⁻¹.val (g.val ⟨w', hw'⟩) = ⟨w', hw'⟩ := g.val.symm_apply_apply _
      rw [this]
    have hAd : HasFDerivAt A (fderiv ℂ A w) w :=
      ((hA_diff w hw).differentiableAt (isOpen_ball.mem_nhds hw)).hasFDerivAt
    have hAw_mem : A w ∈ ball (0 : E n) 1 := by
      rw [hA_eq ⟨w, hw⟩]; exact (g.val ⟨w, hw⟩).2
    have hBd : HasFDerivAt B (fderiv ℂ B (A w)) (A w) :=
      ((hB_diff (A w) hAw_mem).differentiableAt (isOpen_ball.mem_nhds hAw_mem)).hasFDerivAt
    have hcomp : HasFDerivAt (B ∘ A) ((fderiv ℂ B (A w)).comp (fderiv ℂ A w)) w := hBd.comp w hAd
    have hid : HasFDerivAt (B ∘ A) (ContinuousLinearMap.id ℂ (E n)) w :=
      (hasFDerivAt_id w).congr_of_eventuallyEq hBA
    have hlin_id : (fderiv ℂ B (A w)).comp (fderiv ℂ A w) = ContinuousLinearMap.id ℂ (E n) :=
      hcomp.unique hid
    have hA_inj : Function.Injective (fderiv ℂ A w) := by
      intro u v huv
      have h1 : (fderiv ℂ B (A w)) ((fderiv ℂ A w) u) = u := by
        simpa using congrArg (fun L => L u) hlin_id
      have h2 : (fderiv ℂ B (A w)) ((fderiv ℂ A w) v) = v := by
        simpa using congrArg (fun L => L v) hlin_id
      rw [← h1, ← h2, huv]
    have hmf : mfderiv 𝓘(ℂ, E n) 𝓘(ℂ, E n) F w = fderiv ℂ A w := by
      have h1 := (hF_mdiffAt w hw).mfderiv
      have h2 : fderivWithin ℂ (writtenInExtChartAt 𝓘(ℂ, E n) 𝓘(ℂ, E n) w F) (range 𝓘(ℂ, E n))
          (extChartAt 𝓘(ℂ, E n) w w) = fderiv ℂ (chAt (F w) ∘ F) w := by
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
          PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq, Function.comp_id, range_id]
        have hch : (extChartAt 𝓘(ℂ, E n) (F w) : N → E n) = chAt (F w) := rfl
        rw [hch]
        exact congrFun fderivWithin_univ w
      rw [h1, h2, hev.fderiv_eq]
    rw [hmf]
    exact hA_inj
  -- Assemble `EmbedsQuotient Γ F`
  have hEmbed : EmbedsQuotient (m := n) Γ F := by
    refine ⟨fun w hw => (hF_mdiffAt w hw).mdifferentiableWithinAt, hF_inj_deriv, ?_, ?_⟩
    · intro x y
      rw [hF_ball x, hF_ball y, hcov_q.apply_eq_iff_mem_orbit]
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g⁻¹, by
          change g.val.symm x = y
          exact g.val.symm_apply_eq.mpr hg.symm⟩
      · rintro ⟨g, hg⟩
        exact ⟨g⁻¹, by
          change g.val.symm y = x
          exact g.val.symm_apply_eq.mpr hg.symm⟩
    · intro V hV
      refine ⟨π '' V, hopq.isOpenMap V hV, ?_⟩
      have h1 : (fun z : Ball n => F z) = π := funext hF_ball
      rw [h1, hopq.surjective.range_eq, inter_univ]
  -- Assemble `TautIn (univ : Set N)`
  have hTaut : TautIn (m := n) (univ : Set N) := by
    intro f hf
    let Δ : Set ℂ := ball (0 : ℂ) 1
    -- Step A: Lift each `f j : Δ → N` to a holomorphic map `u j : ℂ → E n` with `u j 0 ∈ K`
    have hlift : ∀ j : ℕ, ∃ u : ℂ → E n, DifferentiableOn ℂ u Δ ∧
        (∀ z ∈ Δ, ‖u z‖ < 1) ∧
        (∃ hz0 : ‖u 0‖ < 1, (⟨u 0, by simpa [mem_ball_zero_iff] using hz0⟩ : Ball n) ∈ K) ∧
        (∀ z ∈ Δ, F (u z) = f j z) := by
      intro j
      have hf_cont : ContinuousOn (f j) Δ := (hf j).1.continuousOn
      have h0Δ : (0 : ℂ) ∈ Δ := by simp [Δ]
      obtain ⟨x0, hx0⟩ := hopq.surjective (f j 0)
      let H : C(unitInterval × Δ, N) :=
        { toFun := fun p => f j ((p.1 : ℝ) • (p.2 : ℂ))
          continuous_toFun := by
            have hmaps : ∀ p : unitInterval × Δ, ((p.1 : ℝ) • (p.2 : ℂ)) ∈ Δ := fun p => by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg p.1.2.1]
              have hz : ‖(p.2 : ℂ)‖ < 1 := mem_ball_zero_iff.mp p.2.2
              calc (p.1 : ℝ) * ‖(p.2 : ℂ)‖ ≤ 1 * ‖(p.2 : ℂ)‖ := by gcongr; exact p.1.2.2
                _ < 1 := by linarith
            exact hf_cont.comp_continuous
              ((continuous_subtype_val.comp continuous_fst).smul
                (continuous_subtype_val.comp continuous_snd)) hmaps }
      let f0 : C(Δ, Ball n) := ContinuousMap.const Δ x0
      have hH0 : ∀ z : Δ, H (0, z) = π (f0 z) := fun z => by
        change f j ((0 : ℝ) • (z : ℂ)) = π x0
        rw [zero_smul, hx0]
      let liftH := hcov.liftHomotopy H f0 hH0
      let lift0 : Δ → Ball n := fun z => liftH (1, z)
      have hlift0_cont : Continuous lift0 :=
        liftH.continuous.comp (continuous_const.prodMk continuous_id)
      have hlift0_proj : ∀ z : Δ, π (lift0 z) = f j z := fun z => by
        have h1 : π (liftH (1, z)) = H (1, z) :=
          congrFun (hcov.liftHomotopy_lifts H f0 hH0) (1, z)
        have h2 : H (1, z) = f j z := by
          change f j ((1 : ℝ) • (z : ℂ)) = f j (z : ℂ)
          rw [one_smul]
        exact h1.trans h2
      obtain ⟨g, hgK⟩ := hK_cov (lift0 ⟨0, h0Δ⟩)
      let lift1 : Δ → Ball n := fun z => g.val (lift0 z)
      have hlift1_cont : Continuous lift1 := (continuous_ball_perm hΓ g).comp hlift0_cont
      have hlift1_proj : ∀ z : Δ, π (lift1 z) = f j z := fun z => by
        have h1 : π (g • lift0 z) = π (lift0 z) := hcov_q.map_smul g
        exact h1.trans (hlift0_proj z)
      let u : ℂ → E n := fun z => if hz : z ∈ Δ then (lift1 ⟨z, hz⟩ : E n) else 0
      have hu_bd : ∀ z ∈ Δ, ‖u z‖ < 1 := fun z hz => by
        dsimp [u]; rw [dif_pos hz]; exact mem_ball_zero_iff.mp (lift1 ⟨z, hz⟩).2
      have hu_proj : ∀ z ∈ Δ, F (u z) = f j z := fun z hz => by
        dsimp [u]; rw [dif_pos hz, hF_ball, hlift1_proj ⟨z, hz⟩]
      have hu_diff : DifferentiableOn ℂ u Δ := by
        intro z hz
        apply DifferentiableAt.differentiableWithinAt
        have huz_ball : u z ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr (hu_bd z hz)
        obtain ⟨k, A, hA_diff, hA_eq, hevA⟩ := hF_local (u z) huz_ball
        obtain ⟨B, hB_diff, hB_eq⟩ := hΓ.1 k⁻¹
        have hu_contAt : ContinuousAt u z := by
          have hsub_cont : ContinuousAt (fun w : Δ => (lift1 w : E n)) ⟨z, hz⟩ :=
            continuous_subtype_val.continuousAt.comp hlift1_cont.continuousAt
          rw [Metric.continuousAt_iff] at hsub_cont ⊢
          intro ε hε
          obtain ⟨δ1, hδ1, h1⟩ := hsub_cont ε hε
          obtain ⟨δ2, hδ2, h2⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
          refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun w hw => ?_⟩
          have hwΔ : w ∈ Δ := h2 (lt_of_lt_of_le hw (min_le_right _ _))
          dsimp [u]; rw [dif_pos hwΔ, dif_pos hz]
          exact h1 (lt_of_lt_of_le hw (min_le_left _ _))
        have hfj_mdiff : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E n) (f j) z :=
          ((hf j).1 z hz).mdifferentiableAt (isOpen_ball.mem_nhds hz)
        have hfj_chart : DifferentiableAt ℂ (chAt (f j z) ∘ f j) z := by
          have h1 := (mdifferentiableAt_iff_target.mp hfj_mdiff).2
          exact h1.differentiableAt
        have hev_u : (B ∘ (chAt (f j z) ∘ f j)) =ᶠ[𝓝 z] u := by
          have h1 : ∀ᶠ w in 𝓝 z, w ∈ Δ := isOpen_ball.mem_nhds hz
          have h2 : ∀ᶠ w in 𝓝 z, (chAt (F (u z)) ∘ F) (u w) = A (u w) :=
            hu_contAt.eventually hevA
          have h3 : ∀ᶠ w in 𝓝 z, u w ∈ ball (0 : E n) 1 :=
            hu_contAt.eventually (isOpen_ball.mem_nhds huz_ball)
          filter_upwards [h1, h2, h3] with w hwΔ hAw huw_b
          simp only [Function.comp_apply]
          rw [← hu_proj z hz, ← hu_proj w hwΔ]
          change B ((chAt (F (u z)) ∘ F) (u w)) = u w
          rw [hAw, hA_eq ⟨u w, huw_b⟩, hB_eq (k.val ⟨u w, huw_b⟩)]
          have : k⁻¹.val (k.val ⟨u w, huw_b⟩) = ⟨u w, huw_b⟩ := k.val.symm_apply_apply _
          rw [this]
        have hB_at : DifferentiableAt ℂ B ((chAt (f j z) ∘ f j) z) := by
          have hval : (chAt (f j z) ∘ f j) z = A (u z) := by
            simp only [Function.comp_apply, ← hu_proj z hz]
            exact hevA.self_of_nhds
          rw [hval, hA_eq ⟨u z, huz_ball⟩]
          exact (hB_diff _ (k.val ⟨u z, huz_ball⟩).2).differentiableAt
            (isOpen_ball.mem_nhds (k.val ⟨u z, huz_ball⟩).2)
        exact (hB_at.comp z hfj_chart).congr_of_eventuallyEq hev_u.symm
      refine ⟨u, hu_diff, hu_bd, ⟨hu_bd 0 h0Δ, ?_⟩, hu_proj⟩
      have heq0 : (⟨u 0, by simpa [mem_ball_zero_iff] using hu_bd 0 h0Δ⟩ : Ball n) =
          lift1 ⟨0, h0Δ⟩ := Subtype.ext (dif_pos h0Δ)
      rw [heq0]
      exact hgK
    choose u hu_diff hu_bd hu_K hu_proj using hlift
    -- Step B: Extract locally uniformly convergent subsequence via Montel's theorem
    obtain ⟨a, h_tilde, ha_mono, hh_diff, hh_bd, hh_unif⟩ := montel_ball u hu_diff hu_bd
    -- Step C: Show `‖h_tilde 0‖ < 1` because `u (a j) 0 ∈ K` and `K` is compact in `Ball n`
    have hh0_lt : ‖h_tilde 0‖ < 1 := by
      have hK_img_comp : IsCompact ((Subtype.val : Ball n → E n) '' K) :=
        hK_comp.image continuous_subtype_val
      have hlim0 : Tendsto (fun j => u (a j) 0) atTop (𝓝 (h_tilde 0)) := by
        have h1 := hh_unif {0} isCompact_singleton (by simp)
        exact h1.tendsto_at (mem_singleton 0)
      have hmem0 : ∀ j, u (a j) 0 ∈ (Subtype.val : Ball n → E n) '' K := fun j => by
        obtain ⟨hz0, hK0⟩ := hu_K (a j)
        exact ⟨⟨u (a j) 0, by simpa [mem_ball_zero_iff] using hz0⟩, hK0, rfl⟩
      have hh0_mem : h_tilde 0 ∈ (Subtype.val : Ball n → E n) '' K :=
        hK_img_comp.isClosed.mem_of_tendsto hlim0 (Filter.Eventually.of_forall hmem0)
      obtain ⟨w0, _, hw0_eq⟩ := hh0_mem
      rw [← hw0_eq]
      exact mem_ball_zero_iff.mp w0.2
    -- Step D: Maximum modulus principle keeps `h_tilde(Δ) ⊆ ball 0 1`
    have hh_ball : ∀ z ∈ Δ, ‖h_tilde z‖ < 1 := by
      intro z hz
      by_contra hge
      push Not at hge
      have hnorm1 : ‖h_tilde z‖ = 1 := le_antisymm (hh_bd z hz) hge
      have hmax : IsMaxOn (norm ∘ h_tilde) Δ z := fun w hw => by
        change ‖h_tilde w‖ ≤ ‖h_tilde z‖
        rw [hnorm1]; exact hh_bd w hw
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hh_diff hz hmax
      have heq0 : h_tilde 0 = h_tilde z := hconst (by simp)
      rw [heq0, hnorm1] at hh0_lt
      exact lt_irrefl 1 hh0_lt
    -- Step E: Project `h := F ∘ h_tilde : ℂ → N` and conclude uniform convergence on compacts
    let h : ℂ → N := F ∘ h_tilde
    have hh_mdiff : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E n) h Δ := by
      have h1 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E n) h_tilde Δ :=
        fun z hz => (hh_diff z hz).mdifferentiableWithinAt
      have h2 : MDifferentiableOn 𝓘(ℂ, E n) 𝓘(ℂ, E n) F (ball 0 1) :=
        fun w hw => (hF_mdiffAt w hw).mdifferentiableWithinAt
      exact h2.comp h1 (fun z hz => mem_ball_zero_iff.mpr (hh_ball z hz))
    refine ⟨a, h, ha_mono, hh_mdiff, fun _ _ => subset_closure (mem_univ _), ?_⟩
    intro C hC_comp hC_sub
    by_cases hCne : C.Nonempty
    · have hC_img_comp : IsCompact (h_tilde '' C) :=
        hC_comp.image_of_continuousOn (hh_diff.continuousOn.mono hC_sub)
      obtain ⟨w0, ⟨z0, hz0C, rfl⟩, hw0_max⟩ :=
        hC_img_comp.exists_isMaxOn (hCne.image h_tilde) continuous_norm.continuousOn
      have hr0 : ‖h_tilde z0‖ < 1 := hh_ball z0 (hC_sub hz0C)
      set R : ℝ := (‖h_tilde z0‖ + 1) / 2
      have hR1 : R < 1 := by dsimp [R]; linarith
      set δ : ℝ := (1 - ‖h_tilde z0‖) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hF_cont_cb : ContinuousOn F (closedBall (0 : E n) R) := fun w hw => by
        have hwb : w ∈ ball (0 : E n) 1 := by
          rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hw; linarith
        exact (hF_contAt w hwb).continuousWithinAt
      have hF_uc : UniformContinuousOn F (closedBall (0 : E n) R) :=
        (isCompact_closedBall (0 : E n) R).uniformContinuousOn_of_continuous hF_cont_cb
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp hF_uc ε hε
      have hu_C := Metric.tendstoUniformlyOn_iff.mp (hh_unif C hC_comp hC_sub) (min δ η) (lt_min hδ hη)
      filter_upwards [hu_C] with j hj z hzC
      have hdist_lt : dist (h_tilde z) (u (a j) z) < min δ η := hj z hzC
      have hhz_R : h_tilde z ∈ closedBall (0 : E n) R := by
        rw [mem_closedBall_zero_iff]
        have : ‖h_tilde z‖ ≤ ‖h_tilde z0‖ := hw0_max ⟨z, hzC, rfl⟩
        dsimp [R]; linarith
      have huz_R : u (a j) z ∈ closedBall (0 : E n) R := by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖h_tilde z‖ ≤ ‖h_tilde z0‖ := hw0_max ⟨z, hzC, rfl⟩
        have h2 : ‖u (a j) z - h_tilde z‖ < δ := by
          have := lt_of_lt_of_le hdist_lt (min_le_left _ _)
          rwa [dist_comm, dist_eq_norm] at this
        have h3 : ‖u (a j) z‖ ≤ ‖u (a j) z - h_tilde z‖ + ‖h_tilde z‖ := by
          simpa using norm_add_le (u (a j) z - h_tilde z) (h_tilde z)
        dsimp [R, δ] at *; linarith
      rw [← hu_proj (a j) z (hC_sub hzC)]
      exact huc (h_tilde z) hhz_R (u (a j) z) huz_R (lt_of_lt_of_le hdist_lt (min_le_right _ _))
    · rw [not_nonempty_iff_eq_empty] at hCne
      subst hCne
      simp [Metric.tendstoUniformlyOn_iff]
  exact ⟨N, mN, inferInstance, csN, hMan, F, hN_comp_univ, hF_img, hEmbed, hTaut⟩

end MainProof

end BallQuotientH1

theorem OMA.solution : OMA.R_mo_258103_R1.H1 :=
  BallQuotientH1.main_proof
