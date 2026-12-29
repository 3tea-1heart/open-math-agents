import OMAStatements.S_mo_279706

namespace CircleMatching

open MeasureTheory Set Metric

local instance : IsProbabilityMeasure (volume : Measure Circle) := circleProbability

variable {r b : ℕ} [NeZero b] (x : Circle) (ω : Fin b → Circle)

noncomputable def nearest : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j => dist (ω j) x

theorem nearest_le (j) : nearest x ω ≤ dist (ω j) x := Finset.inf'_le _ (Finset.mem_univ j)

theorem nearest_nonneg : 0 ≤ nearest x ω := Finset.le_inf' _ _ fun _ _ => dist_nonneg

theorem continuous_nearest : Continuous (nearest (b := b) x) :=
  .finset_inf'_apply _ fun j _ => (continuous_apply j).dist continuous_const

theorem nearest_integrable (p : ℕ) : Integrable (fun ω => nearest x ω ^ p) (samples b) :=
  ((continuous_nearest x).pow p).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem circle_bound (y : Circle) : dist y x ≤ 1/2 := by
  simpa [dist_eq_norm] using AddCircle.norm_le_half_period (x := y-x) 1 one_ne_zero

theorem tail {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ 1/2) :
    (samples b).real {ω | s < nearest x ω} = (1-2*s)^b := by
  have boxes : {ω : Fin b → Circle | s < nearest x ω} = univ.pi fun _ => (closedBall x s)ᶜ := by
    ext; simp [nearest]
  have comp : volume.real (closedBall x s)ᶜ = 1-2*s := by
    rw [probReal_compl_eq_one_sub measurableSet_closedBall, measureReal_def,
      AddCircle.volume_closedBall, min_eq_right (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp [boxes, samples, measureReal_def, ← comp]

theorem moment (n : ℕ) : ∫ ω, nearest x ω ^ (n+1) ∂samples b =
    ∫ t in (0:ℝ)..1/2, (n+1) * t^n * (1-2*t)^b := by
  have e (y : ℝ) : ∫ t in (0:ℝ)..y, (n+1) * t^n = y^(n+1) := by
    simp [mul_div_cancel₀, Nat.cast_add_one_ne_zero]
  have layer := lintegral_comp_eq_lintegral_meas_lt_mul (samples b) (.of_forall (nearest_nonneg x))
    (continuous_nearest x).aemeasurable (g := fun t => (n+1) * t^n)
    (fun t _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ : 0 < t) => by positivity)
  simp only [e] at layer
  rw [intervalIntegral.integral_of_le (by norm_num), integral_eq_lintegral_of_nonneg_ae,
    integral_eq_lintegral_of_nonneg_ae]
  · rw [layer, ← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1/2 by norm_num),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    · congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [← ofReal_measureReal, tail x ht.1.le ht.2,
        ← ENNReal.ofReal_mul (pow_nonneg (by linarith [ht.2]) _), mul_comm]
    · intro t (ht : 1/2 < t)
      simp only [show {ω : Fin b → Circle | t < nearest x ω} = ∅ from eq_empty_of_forall_notMem fun ω h =>
        (h.trans_le ((nearest_le x ω 0).trans (circle_bound x _))).not_gt ht, measure_empty,
        zero_mul, Pi.zero_apply]
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
      have := ht.1
      have : 0 ≤ 1-2*t := by linarith [ht.2]
      positivity
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact .of_forall fun ω => pow_nonneg (nearest_nonneg x ω) _
  · exact ((continuous_nearest x).pow _).aestronglyMeasurable

theorem affine (b : ℕ) : ∫ t in (0:ℝ)..1/2, (1-2*t)^b = 1/(2*(b+1)) := by
  rw [intervalIntegral.integral_comp_sub_mul (· ^ b) two_ne_zero]
  norm_num [integral_pow]
  ring

theorem first_moment : ∫ ω, nearest x ω ^ 1 ∂samples b = 1/(2*(b+1)) := by
  rw [moment x 0, ← affine]; simp

theorem second_moment : ∫ ω, nearest x ω ^ 2 ∂samples b = 1/(2*(b+1)*(b+2)) := by
  have e (t : ℝ) : ((1:ℕ)+1) * t^1 * (1-2*t)^b = (1-2*t)^b - (1-2*t)^(b+1) := by push_cast; ring
  rw [moment x 1]
  simp_rw [e]
  rw [intervalIntegral.integral_sub, affine, affine]
  · push_cast; field_simp; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem grid_moment_error (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal (equallySpaced r) ω (f ω) ∨ IsSerialGreedy (equallySpaced r) ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle => dist (ω (f ω i)) (equallySpaced r i))
    (p : ℕ) :
    (∫ ω, dist (ω (f ω i)) (equallySpaced r i) ^ p ∂samples b) -
      (∫ ω, nearest (equallySpaced r i) ω ^ p ∂samples b) ∈ Icc 0 ((1/2:ℝ)^p * r * (1-1/r)^b) := by
  have hr : (0:ℝ) < r := Nat.cast_pos.2 i.pos
  obtain ⟨s, hs⟩ : ∃ s : ℝ, 2*s = 1/r := ⟨_, mul_div_cancel₀ _ two_ne_zero⟩
  have s0 : 0 < s := by linarith [one_div_pos.2 hr]
  have sep (i j : Fin r) (hij : i ≠ j) : 1/(r:ℝ) ≤ dist (equallySpaced r i) (equallySpaced r j) := by
    rw [dist_eq_norm, equallySpaced, equallySpaced, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    generalize round (_ : ℝ) = n
    have : (i:ℤ) - j - n * r ≠ 0 := fun h => hij <| Fin.ext <| by
      have := Int.eq_zero_of_abs_lt_dvd (m := r) (x := (i:ℤ) - j) ⟨n, by linarith⟩
        (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    rw [show (i:ℝ)/r - j/r - n = ((i - j - n*r : ℤ) : ℝ)/r by push_cast; field_simp,
      abs_div, Nat.abs_cast]
    gcongr
    exact_mod_cast Int.one_le_abs this
  have Xle (ω : Fin b → Circle) : dist (ω (f ω i)) (equallySpaced r i) ^ p ≤ (1/2)^p :=
    pow_le_pow_left₀ dist_nonneg (circle_bound _ _) _
  have Xint : Integrable (fun ω => dist (ω (f ω i)) (equallySpaced r i) ^ p) (samples b) :=
    .of_bound (meas.pow_const p).aestronglyMeasurable ((1/2)^p) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact Xle ω)
  have Yint := nearest_integrable (b := b) (equallySpaced r i) p
  let bad : Set (Fin b → Circle) := ⋃ i, {ω | s ≤ nearest (equallySpaced r i) ω}
  have mbad : MeasurableSet bad :=
    .iUnion fun i => measurableSet_le measurable_const (continuous_nearest _).measurable
  rw [← integral_sub Xint Yint]
  refine ⟨integral_nonneg fun ω => sub_nonneg.2
    (pow_le_pow_left₀ (nearest_nonneg _ ω) (nearest_le _ ω _) _), ?_⟩
  calc _ ≤ ∫ ω, bad.indicator (fun _ => (1/2:ℝ)^p) ω ∂samples b :=
        integral_mono (Xint.sub Yint) ((integrable_const _).indicator mbad) fun ω => ?_
    _ ≤ _ := by
      rw [integral_indicator_const _ mbad, smul_eq_mul, mul_assoc, mul_comm]
      gcongr
      have le j : (samples b).real {ω | s ≤ nearest (equallySpaced r j) ω} ≤ (1-2*s)^b :=
        ge_of_tendsto ((show Continuous fun t : ℝ => (1-2*t)^b by fun_prop).continuousWithinAt
          (s := Iio s)) (by
          filter_upwards [Ioo_mem_nhdsLT s0] with t ht using
            (measureReal_mono fun ω h => ht.2.trans_le h).trans_eq (tail _ ht.1.le
              (by linarith [ht.2, div_le_self zero_le_one (show (1:ℝ) ≤ r by exact_mod_cast i.pos)])))
      refine ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => le j)).trans_eq ?_
      simp [hs]
  by_cases h : ω ∈ bad
  · rw [indicator_of_mem h]
    exact (sub_le_self _ (pow_nonneg (nearest_nonneg _ ω) _)).trans (Xle ω)
  have near i : nearest (equallySpaced r i) ω < s :=
    lt_of_not_ge fun hi => h (mem_iUnion_of_mem i hi)
  have key : dist (ω (f ω i)) (equallySpaced r i) = nearest (equallySpaced r i) ω := by
    choose g _ hg using fun i =>
      Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j => dist (ω j) (equallySpaced r i)
    have far {i k j} (hi : dist (ω j) (equallySpaced r i) < s)
        (hk : dist (ω j) (equallySpaced r k) < s) : i = k := by
      by_contra h
      linarith [sep i k h, dist_triangle_left (equallySpaced r i) (equallySpaced r k) (ω j)]
    have hg' i : dist (ω (g i)) (equallySpaced r i) < s := (hg i).symm.trans_lt (near i)
    rcases valid ω with ⟨_, opt⟩ | ⟨_, order, greedy⟩
    · have le i := nearest_le (equallySpaced r i) ω (f ω i)
      have sums := opt g fun i k e => far (hg' i) (e ▸ hg' k)
      simp_rw [← hg] at sums
      exact ((Finset.sum_eq_sum_iff_of_le fun i _ => le i).1
        (le_antisymm (Finset.sum_le_sum fun i _ => le i) sums) i (Finset.mem_univ _)).symm
    · have go j : dist (ω (f ω (order j))) (equallySpaced r (order j)) =
          nearest (equallySpaced r (order j)) ω := by
        induction j using WellFoundedLT.induction with
        | _ j ih =>
          refine le_antisymm ((greedy j (g (order j)) fun k hk e => hk.ne (order.injective
            (far ?_ (hg' _)))).trans_eq (hg _).symm) (nearest_le _ _ _)
          rw [← e, ih k hk]; exact near _
      simpa using go (order.symm i)
  simp [indicator_of_notMem h, key]

end CircleMatching

theorem OMA.solution : type_of% @OMA.S_mo_279706.main :=
  fun _ hb f valid i meas => by
  have := NeZero.of_pos hb
  have one := CircleMatching.grid_moment_error f valid i meas 1
  have two := CircleMatching.grid_moment_error f valid i meas 2
  rw [CircleMatching.first_moment] at one
  rw [CircleMatching.second_moment] at two
  simp only [pow_one] at one
  exact ⟨one.1, one.2.trans_eq (by ring), two.1, two.2.trans_eq (by ring)⟩
