import OMAReductions.R_mo_331892_R1

-- Credit: @longvvy

-- Credit: @bigdegenenergy
section
open Set MeasureTheory OMA.S_mo_331892 MvPolynomial

def MaassBasic {n : ℕ} (s : Set (Fin n → ℝ)) : Prop :=
  ∃ ps : Finset (MvPolynomial (Fin n) ℚ), s = {x | ∀ p ∈ ps, 0 < polyValue p x}

def maassE : (Fin 4 → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finSumFinEquiv (m := 2) (n := 2))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi _)

theorem maass_sq {s : Set (Fin 2 → ℝ)} (hs : MaassBasic s) : MaassBasic (maassE ⁻¹' (s ×ˢ s)) := by
  obtain ⟨ps, rfl⟩ := hs
  refine ⟨ps.image (rename (Fin.castAdd 2)) ∪ ps.image (rename (Fin.natAdd 2)), Set.ext fun x => ?_⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, polyValue, eval₂_rename]
  rfl

theorem maass_vol (s : Set (Fin 2 → ℝ)) : volume (maassE ⁻¹' (s ×ˢ s)) = volume s ^ 2 := by
  rw [sq, ← Measure.prod_prod]
  exact (((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finSumFinEquiv (m := 2) (n := 2))).symm _).trans
    (volume_measurePreserving_sumPiEquivProdPi _)).measure_preimage_equiv _

theorem maass_period {n : ℕ} {s t : Set (Fin n → ℝ)} {v : ℝ} (hs : MaassBasic s) (ht : MaassBasic t)
    (hv : volume (s ∪ t) = ENNReal.ofReal v) (h : 0 ≤ v) : IsPeriod v := by
  obtain ⟨ps, hs⟩ := hs
  obtain ⟨qs, ht⟩ := ht
  exact ⟨⟨n, s ∪ t, 1, 1, ⟨2, fun _ => ∅, ![ps, qs], by simp [hs, ht, Set.ext_iff, Fin.exists_fin_two]⟩, by simp [polyValue],
    by simp only [polyValue, eval₂_one, div_one]; exact integrableOn_const (hv ▸ ENNReal.ofReal_ne_top), by simp [polyValue, Measure.real, hv, h]⟩,
    ⟨0, ∅, 1, 1, ⟨0, ![], ![], by simp⟩, by simp, integrableOn_empty, by simp⟩⟩

theorem maass_log {u : ℝ} {a b : ℤ} (hu : 1 < u) (hb : b = 1 ∨ b = -1)
    (he : u ^ 2 - (a : ℝ) * u + (b : ℝ) = 0) (c : ℚ) (hc : 0 ≤ (c : ℝ)) :
    ∃ s : Set (Fin 2 → ℝ), MaassBasic s ∧ volume s = ENNReal.ofReal (c * Real.log u) ∧ ∀ x ∈ s, 1 < x 0 := by
  refine ⟨MeasurableEquiv.finTwoArrow ⁻¹' regionBetween (fun _ => 0) (fun y => c / y) (Ioo 1 u),
    ⟨{X 0 - 1, -(X 0 ^ 2 - C (a : ℚ) * X 0 + C (b : ℚ)), X 1, C c - X 0 * X 1}, Set.ext fun x => ?_⟩,
    ?_, fun x h => h.1.1⟩
  · simp [regionBetween, polyValue, ← aeval_def, and_assoc]
    intro h
    refine and_congr ?_ (and_congr_right fun _ => lt_div_iff₀' (one_pos.trans h))
    have h₁ : u * (a * x 0 - x 0 ^ 2 - b) = (u - x 0) * (u * x 0 - b) := by linear_combination -x 0 * he
    have h₂ : 0 < u * x 0 - b := by rcases hb with rfl | rfl <;> push_cast <;> nlinarith
    rw [← sub_pos, ← mul_pos_iff_of_pos_right h₂, ← h₁, mul_pos_iff_of_pos_left (one_pos.trans hu), sub_pos]
  · rw [(volume_preserving_finTwoArrow ℝ).measure_preimage_equiv]
    refine (volume_regionBetween_eq_integral integrableOn_zero
      ((continuousOn_const.div continuousOn_id fun y (hy : y ∈ Icc 1 u) =>
        (one_pos.trans_le hy.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun y hy => div_nonneg hc (one_pos.trans hy.1).le).trans ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le]
    simp [div_eq_mul_inv]
    rw [integral_inv_of_pos one_pos (one_pos.trans hu), div_one]

theorem maass_disk (ρ : ℚ) (hρ : 0 ≤ (ρ : ℝ)) :
    ∃ s : Set (Fin 2 → ℝ), MaassBasic s ∧ volume s = ENNReal.ofReal (ρ * Real.pi) ∧
      (∀ x ∈ s, x 0 < 1) ∧ MeasurableSet s := by
  refine ⟨{x | (x 0 + ρ + 1) ^ 2 + x 1 ^ 2 < ρ},
    ⟨{C ρ - (X 0 + C ρ + 1) ^ 2 - X 1 ^ 2}, by ext; simp [polyValue, sub_sub]⟩, ?_,
    fun x h => by nlinarith [show _ < (ρ : ℝ) from h], measurableSet_lt (by fun_prop) (by fun_prop)⟩
  have h : {x : Fin 2 → ℝ | (x 0 + ρ + 1) ^ 2 + x 1 ^ 2 < ρ} =
      Complex.measurableEquivPi.symm ⁻¹' Metric.ball (-(ρ + 1)) (√ρ) := by
    ext x
    simp [Complex.dist_eq_re_im, Real.sqrt_lt_sqrt_iff, add_nonneg, sq_nonneg]
    ring_nf
  rw [h, (Complex.volume_preserving_equiv_pi.symm _).measure_preimage_equiv, Complex.volume_ball,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hρ, ENNReal.ofReal_mul hρ,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem OMA.solution : OMA.R_mo_331892_R1.H1 := by
  intro r u a b hu _ hb he
  have hL := Real.log_pos hu
  obtain ⟨A, hA, vA, -⟩ := maass_log hu hb he 1 (by simp)
  obtain ⟨B, hB, vB, sB⟩ := maass_log hu hb he (1 / 2) (by norm_num)
  obtain ⟨D, hD, vD, sD, mD⟩ := maass_disk |r| (by simp)
  have hq : IsPeriod (Real.log u ^ 2 : ℝ) := maass_period (maass_sq hA) (maass_sq hA)
    (by simp [maass_vol, vA, ENNReal.ofReal_pow hL.le]) (sq_nonneg _)
  have hp : IsPeriod ((Real.log u / 2) ^ 2 + (r * Real.pi) ^ 2 : ℝ) :=
    maass_period (maass_sq hB) (maass_sq hD) (by
      rw [measure_union (disjoint_left.2 fun x h h' => lt_asymm (sB _ h.1) (sD _ h'.1))
        ((mD.prod mD).preimage maassE.measurable), maass_vol, maass_vol, vB, vD,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      simp [mul_pow]
      ring_nf) (by positivity)
  refine ⟨_, _, hp, hq, Complex.ofReal_ne_zero.2 (pow_ne_zero 2 hL.ne'), ?_⟩
  rw [← Complex.ofReal_div]
  congr 1
  field_simp
  ring

end
