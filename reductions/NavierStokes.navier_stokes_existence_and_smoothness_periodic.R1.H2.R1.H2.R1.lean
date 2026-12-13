import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1

/-!
# First passage and sparse critical velocity levels

A bound M on the velocity up to a given time gives a natural spatial
derivative scale of M². At the first crossing of 2a this forces a whole
ball of radius 1/(4Ca) above level a. Its volume times a³ is independent
of a. Thus it suffices to find arbitrarily high levels with small critical
mass, uniformly in space and time. The levels may have arbitrarily large
gaps. No bound on the integral of the velocity cubed is assumed.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry MeasureTheory Metric
open scoped Laplacian

private def cube : Set ℝ³ :=
  WithLp.toLp 2 '' Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)

private theorem cube_compact : IsCompact cube :=
  (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

private theorem representative {w : ℝ³ → ℝ³} (hw : IsOnePeriodic w) (x : ℝ³) :
    ∃ y ∈ cube, w y = w x := by
  let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  have per (i : Fin 3) : Function.Periodic w (e i) := fun z => hw z i
  let f := fun i : Fin 3 => Int.fract (x i)
  refine ⟨WithLp.toLp 2 f, ⟨f, fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
  have he : WithLp.toLp 2 f = x - ⌊x 0⌋ • e 0 - ⌊x 1⌋ • e 1 - ⌊x 2⌋ • e 2 := by
    ext i
    fin_cases i <;> simp [f, e]
  rw [he, (per 2).sub_zsmul_eq, (per 1).sub_zsmul_eq, (per 0).sub_zsmul_eq]

/-- Minimize time on the compact level set, then rule out an earlier overshoot
at any other point by the intermediate value theorem. -/
private theorem first_hit {v : ℝ³ → ℝ → ℝ³} {T b M : ℝ}
    (hv : ContinuousOn (↿v) (univ ×ˢ Ico 0 T))
    (hp : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hb : b ∈ Ico 0 T) (hzero : ∀ x ∈ cube, ‖v x 0‖ ≤ M)
    (high : ∃ z, M < ‖v z b‖) :
    ∃ t ∈ Ico 0 T, (∃ x, ‖v x t‖ = M) ∧ ∀ y, ∀ s ∈ Icc 0 t, ‖v y s‖ ≤ M := by
  let K := cube ×ˢ Icc (0 : ℝ) b
  have sub : K ⊆ univ ×ˢ Ico 0 T :=
    fun z hz => ⟨mem_univ _, hz.2.1, hz.2.2.trans_lt hb.2⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp (cube_compact.prod isCompact_Icc)
  let S : Set K := {z | ‖v z.val.1 z.val.2‖ = M}
  have hS : IsCompact S :=
    (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hv.mono sub)).norm
      (continuous_const (y := M))).isCompact
  have cross (y : ℝ³) (hy : y ∈ cube) (s : ℝ) (hs : s ∈ Icc 0 b) (h : M < ‖v y s‖) :
      ∃ z ∈ S, z.val.2 < s := by
    have hc : ContinuousOn (fun r => ‖v y r‖) (Icc 0 s) :=
      (hv.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => ⟨mem_univ _, hr.1, (hr.2.trans hs.2).trans_lt hb.2⟩)).norm
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hs.1 hc
      (show M ∈ Icc ‖v y 0‖ ‖v y s‖ from ⟨hzero y hy, h.le⟩)
    refine ⟨⟨(y, r), hy, hr.1, hr.2.trans hs.2⟩, he, lt_of_le_of_ne hr.2 ?_⟩
    intro eq
    change r = s at eq
    subst r
    exact h.ne he.symm
  obtain ⟨w, hw⟩ := high
  obtain ⟨y, hy, eq⟩ := representative (hp b hb) w
  obtain ⟨z, hz, _⟩ := cross y hy b ⟨hb.1, le_rfl⟩ (by rw [eq]; exact hw)
  obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn ⟨z, hz⟩
    (continuous_snd.comp continuous_subtype_val).continuousOn
  refine ⟨q.val.2, (sub q.property).2, ⟨q.val.1, hq⟩, ?_⟩
  intro u s hs
  have hs' : s ∈ Icc 0 b := ⟨hs.1, hs.2.trans q.property.2.2⟩
  obtain ⟨a, ha, ea⟩ := representative (hp s ⟨hs.1, hs'.2.trans_lt hb.2⟩) u
  rw [← ea]
  by_contra! h
  obtain ⟨r, hr, hlt⟩ := cross a ha s hs' h
  exact (not_lt_of_ge (hmin hr)) (hlt.trans_le hs.2)

private theorem mass_at_hit {w : ℝ³ → ℝ³} {C a : ℝ} (hC : 1 ≤ C) (ha : 1 ≤ a)
    (hd : Differentiable ℝ w) (hg : ∀ y, ‖fderiv ℝ w y‖ ≤ C * (2 * a) ^ 2)
    {x : ℝ³} (hx : ‖w x‖ = 2 * a) :
    (1 / (4 * C)) ^ 3 * volume.real (ball (0 : ℝ³) 1) ≤
      a ^ 3 * volume.real {y ∈ ball x 1 | a < ‖w y‖} := by
  have hc : 0 < C := by linarith
  have hp : 0 < a := by linarith
  let r := 1 / (4 * C * a)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * C * a)).mpr
    nlinarith
  have hsub : ball x r ⊆ {y ∈ ball x 1 | a < ‖w y‖} := by
    intro y hy
    refine ⟨ball_subset_ball hr1 hy, ?_⟩
    have hdist : ‖x - y‖ < r := by rw [← dist_eq_norm, dist_comm]; exact hy
    have hdiff : ‖w x - w y‖ < a := calc
      _ ≤ C * (2*a)^2 * ‖x-y‖ :=
        (convex_univ : Convex ℝ (univ : Set ℝ³)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hd z) (fun z _ => hg z) (mem_univ y) (mem_univ x)
      _ < C * (2*a)^2 * r := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = a := by unfold r; field_simp; ring
    linarith [norm_sub_norm_le (w x) (w y)]
  have hfin : volume {y ∈ ball x 1 | a < ‖w y‖} ≠ ⊤ :=
    ne_of_lt ((measure_mono (fun _ h => h.1)).trans_lt measure_ball_lt_top)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) (by positivity))
  have hvol : volume.real (ball x r) = r ^ 3 * volume.real (ball (0 : ℝ³) 1) := by
    simp only [Measure.real, Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le 3)]
  rw [hvol, ← mul_assoc, ← mul_pow, show a * r = 1 / (4 * C) by unfold r; field_simp]

/-- Spatial derivative estimate conditional on a bound up to the observation time. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Ico 0 T,
        (∀ x : ℝ³, ∀ s ∈ Icc 0 t, ‖v x s‖ ≤ M) →
        ∀ x : ℝ³, ‖fderiv ℝ (v · t) x‖ ≤ C * M ^ 2

/-- A sparse sequence of levels with uniformly small local weak L³ tails. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x : ℝ³, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x : ℝ³, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x : ℝ³, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      (¬ ∃ t₀ : ℝ, t₀ ∈ Ico 0 T ∧ ∀ x : ℝ³, ∀ t ∈ Ico t₀ T, ‖v x t‖ ≤ ‖v x t₀‖) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, v x t = v 0 t) →
      (¬ ∀ t ∈ Ico 0 T, ∀ x : ℝ³, ∀ s : ℝ,
        v (x + s • EuclideanSpace.single (2 : Fin 3) 1) t = v x t) →
      ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 1 ≤ A → ∃ a : ℝ, A ≤ a ∧
        ∀ t ∈ Ico 0 T, ∀ x : ℝ³,
          a ^ 3 * volume.real {y ∈ ball x 1 | a < ‖v y t‖} < ε

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1.H2 := by
  intro grad tail u₀ hu T hT v p sol ht hn hz
  obtain ⟨C, hC, hg⟩ := grad u₀ hu T hT v p sol ht hn hz
  have hc : 0 < C := by linarith
  have hv := sol.2.2.2.1
  have hper := sol.2.2.2.2.2.1
  have hinit : ContinuousOn (fun x => v x 0) cube :=
    hv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨mem_univ _, le_rfl, hT⟩)
  obtain ⟨B, hB⟩ := cube_compact.exists_bound_of_continuousOn hinit
  have hpos : 0 < volume.real (ball (0 : ℝ³) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  obtain ⟨a, ha, small⟩ := tail u₀ hu T hT v p sol ht hn hz
    ((1 / (4 * C)) ^ 3 * volume.real (ball (0 : ℝ³) 1)) (by positivity)
    (max 1 B) (le_max_left _ _)
  have ha1 := (le_max_left _ _).trans ha
  have hBa := (le_max_right _ _).trans ha
  refine ⟨2 * a, ?_⟩
  intro z b hb
  by_contra! high
  obtain ⟨t, htm, ⟨x, hx⟩, bound⟩ :=
    first_hit hv.continuousOn hper hb (M := 2 * a)
      (fun y hy => (hB y hy).trans (by linarith)) ⟨z, high⟩
  have hd : Differentiable ℝ (v · t) := by
    apply differentiableOn_univ.mp
    exact (hv.differentiableOn (by simp)).comp
      (differentiable_id.prodMk (differentiable_const t)).differentiableOn
      (fun _ _ => ⟨mem_univ _, htm⟩)
  exact (not_lt_of_ge (mass_at_hit hC ha1 hd (hg (2*a) (by linarith) t htm bound) hx))
    (small t htm x)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1
