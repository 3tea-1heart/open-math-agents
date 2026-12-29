import OMAStatements.S_mo_418768
import Mathlib
-- Credit: @pankajarm

namespace OMA.X89W1C

open MeasureTheory

instance : Fact (0 < (2:ℝ)) := ⟨two_pos⟩

lemma vol (n : ℕ) (hn : 1 < n) (S : Set (AddCircle (2:ℝ))) (hS : MeasurableSet S) :
    volume (Metric.ball (0:ℝ) 1 ∩ {x : ℝ | n • (x : AddCircle (2:ℝ)) ∈ S}) = volume S := by
  rw [← ((AddCircle.ergodic_nsmul hn).toMeasurePreserving.comp
    (AddCircle.measurePreserving_mk 2 (-1))).measure_preimage hS.nullMeasurableSet,
    Measure.restrict_apply' measurableSet_Ioc, Set.inter_comm, Real.ball_eq_Ioo]
  norm_num
  exact measure_congr ((Filter.EventuallyEq.refl _ _).inter Ioo_ae_eq_Ioc)

lemma gag (u : ℝ → ℝ) (L s : ℝ) (hs : s < 1) (h0 : 0 < s) (hu : ∀ x y, |u x - u y| ≤ L * ‖x - y‖) :
    OMA.S_mo_418768.gagliardoSeminorm (Metric.ball (0:ℝ) 1) u (1 + s) < ⊤ := by
  have hi : IntegrableOn (fun z : ℝ => ‖z‖ ^ (-s)) (Metric.ball 0 2) :=
    integrableOn_ball_of_norm_le_rpow (C := 1) (α := s) (by simp) (by simpa)
      (.of_forall fun z => by rw [one_mul, Real.norm_of_nonneg (by positivity)])
      (measurable_norm.pow_const _).aestronglyMeasurable
  refine (setLIntegral_mono' measurableSet_ball fun x hx => ?_).trans_lt ((setLIntegral_const _ _).trans_lt
    (ENNReal.mul_lt_top (IntegrableOn.setLIntegral_lt_top (hi.const_mul L)) measure_ball_lt_top))
  refine (setLIntegral_mono' measurableSet_ball fun y _ => ?_).trans <|
    (lintegral_mono_set (t := (x - ·) ⁻¹' Metric.ball 0 2) fun y hy => ?_).trans_eq <|
    (Measure.measurePreserving_sub_left volume x).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ENNReal.ofReal (L * ‖z‖ ^ (-s))) _
  · apply ENNReal.ofReal_le_ofReal
    rw [show -s = 1 - (1+s) by ring, Real.rpow_sub' (norm_nonneg _) (by linarith), Real.rpow_one,
      ← mul_div_assoc]
    gcongr
    exact hu x y
  · exact mem_ball_zero_iff.2 ((norm_sub_le x y).trans_lt
      (by linarith [mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hy]))

end OMA.X89W1C

section

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_418768.main := by
  refine ⟨fun N B u s k l hB hu _ hkl => ?_, fun s k l M hs0 hs1 hkl => ?_⟩
  · unfold OMA.S_mo_418768.gagliardoSeminorm OMA.S_mo_418768.levelSetInteraction
    set p : ℝ := (N : ℝ) + s
    set E := {x ∈ B | u x < k}
    set F := {y ∈ B | l < u y}
    have hE : MeasurableSet E := hB.inter (hu measurableSet_Iio)
    have hF : MeasurableSet F := hB.inter (hu measurableSet_Ioi)
    have h : ∀ E F, MeasurableSet E → MeasurableSet F → F ⊆ B → (∀ x ∈ E, ∀ y ∈ F, l - k ≤ |u x - u y|) →
        ENNReal.ofReal (l - k) * ∫⁻ x in E, ∫⁻ y in F, ENNReal.ofReal (1 / ‖x - y‖ ^ p) ≤
          ∫⁻ x in E, ∫⁻ y in B, ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p) := by
      intro E F hE hF hFB h
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hE fun x hx => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' hF fun y hy => ?_).trans (lintegral_mono_set hFB)
      rw [← ENNReal.ofReal_mul (by linarith), mul_one_div]
      gcongr
      exact h x hx y hy
    have key := add_le_add
      (h E F hE hF (Set.sep_subset _ _) fun x hx y hy =>
        (by linarith [hx.2, hy.2] : l - k ≤ -(u x - u y)).trans (neg_le_abs _))
      (h F E hF hE (Set.sep_subset _ _) fun x hx y hy =>
        (by linarith [hx.2, hy.2] : l - k ≤ u x - u y).trans (le_abs_self _))
    have hs : ∫⁻ x in F, ∫⁻ y in E, ENNReal.ofReal (1 / ‖x - y‖ ^ p) =
        ∫⁻ x in E, ∫⁻ y in F, ENNReal.ofReal (1 / ‖x - y‖ ^ p) :=
      (lintegral_lintegral_swap (by fun_prop)).trans (by simp only [norm_sub_rev])
    rw [hs, ← two_mul, ← mul_assoc, ← lintegral_union hF
      (Set.disjoint_left.2 fun x hx hy => by linarith [hx.2, hy.2])] at key
    exact key.trans (lintegral_mono_set (Set.union_subset (Set.sep_subset _ _) (Set.sep_subset _ _)))
  · obtain ⟨n, hnM, hn⟩ := ((((tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (16 * M)).and (Filter.eventually_ge_atTop 1)).exists
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : 1 < 2 * n := by omega
    let t : ℝ → AddCircle (2:ℝ) := fun x => (2 * n) • (x : AddCircle (2:ℝ))
    set u : ℝ → ℝ := fun x => k + (l - k) * (2 * ‖t x‖ - 1 / 2) with hu
    have hk : ∀ x, u x < k ↔ ‖t x‖ < 1/4 := fun x => by
      simp only [hu]; constructor <;> intro h <;> nlinarith
    have hl : ∀ x, l < u x ↔ 3/4 < ‖t x‖ := fun x => by
      simp only [hu]; constructor <;> intro h <;> nlinarith
    have hm : Measurable u := Continuous.measurable (by fun_prop)
    have hE : volume {x ∈ Metric.ball (0:ℝ) 1 | u x < k} = ENNReal.ofReal (1/2) := by
      rw [show {x ∈ Metric.ball (0:ℝ) 1 | u x < k} = Metric.ball 0 1 ∩ {x | t x ∈ Metric.ball 0 (1/4)} from
        Set.ext fun x => and_congr_right' ((hk x).trans mem_ball_zero_iff.symm),
        OMA.X89W1C.vol _ h2 _ measurableSet_ball, ← measure_congr AddCircle.closedBall_ae_eq_ball,
        AddCircle.volume_closedBall]
      norm_num
    have hF : volume {y ∈ Metric.ball (0:ℝ) 1 | l < u y} = ENNReal.ofReal (1/2) := by
      rw [show {y ∈ Metric.ball (0:ℝ) 1 | l < u y} = Metric.ball 0 1 ∩ {x | t x ∈ (Metric.closedBall 0 (3/4))ᶜ} from
        Set.ext fun x => and_congr_right' ((hl x).trans (not_le.symm.trans mem_closedBall_zero_iff.symm.not)),
        OMA.X89W1C.vol _ h2 _ measurableSet_closedBall.compl,
        measure_compl measurableSet_closedBall (measure_ne_top _ _), AddCircle.measure_univ,
        AddCircle.volume_closedBall, ← ENNReal.ofReal_sub] <;> norm_num
    refine ⟨u, hm, OMA.X89W1C.gag u (2 * (l - k) * (2 * n : ℕ)) s hs1 hs0 fun x y => ?_, hE, hF, ?_⟩
    · have h3 : ‖t x - t y‖ ≤ (2 * n : ℕ) * ‖x - y‖ := by
        simp only [t, ← smul_sub]
        exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left QuotientAddGroup.norm_mk_le_norm (Nat.cast_nonneg _))
      rw [show u x - u y = 2 * (l - k) * (‖t x‖ - ‖t y‖) by simp only [hu]; ring, abs_mul,
        abs_of_pos (by linarith), mul_assoc (2 * (l - k))]
      exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans h3) (by linarith)
    have hlow : ∀ x ∈ {x ∈ Metric.ball (0:ℝ) 1 | u x < k},
        ENNReal.ofReal ((n:ℝ) ^ (1 + s)) * ENNReal.ofReal (1 / (8 * n)) ≤
          ∫⁻ y in {y ∈ Metric.ball (0:ℝ) 1 | l < u y}, ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
      intro x hx
      have hx' := hx.1
      rw [Real.ball_eq_Ioo] at hx'
      obtain ⟨x1, x2⟩ := hx'
      set m := ⌊(n:ℝ) * x⌋
      have m1 : (m:ℝ) ≤ n * x := Int.floor_le _
      have m2 : n * x < (m:ℝ) + 1 := Int.lt_floor_add_one _
      have m3 : (-n : ℝ) ≤ m := by
        exact_mod_cast (Int.le_floor.2 (by push_cast; nlinarith) : -(n:ℤ) ≤ m)
      have m4 : (m:ℝ) + 1 ≤ n := by
        exact_mod_cast (Int.floor_lt.2 (by push_cast; nlinarith) : m < (n:ℤ))
      have hJ : ∀ y ∈ Set.Ioo ((m + 3/8) / (n:ℝ)) ((m + 1/2) / n),
          y ∈ {y ∈ Metric.ball (0:ℝ) 1 | l < u y} ∧ ‖x - y‖ ≤ 1 / n := by
        rintro y ⟨y1, y2⟩
        rw [div_lt_iff₀ hn0] at y1
        rw [lt_div_iff₀ hn0] at y2
        refine ⟨⟨?_, (hl y).2 ?_⟩, ?_⟩
        · rw [Real.ball_eq_Ioo]; constructor <;> nlinarith
        · have e : t y = ((2 * n * y - 2 * m : ℝ) : AddCircle (2:ℝ)) := by
            rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (2:ℝ) (x := 2 * m)).2 ⟨m, by simp [mul_comm]⟩,
              sub_zero]
            simp only [t, ← AddCircle.coe_nsmul]
            simp
          have : |2 * n * y - 2 * m| = 2 * n * y - 2 * m := abs_of_nonneg (by nlinarith)
          rw [e, (AddCircle.norm_coe_eq_abs_iff 2 two_ne_zero).2 (by rw [this, abs_two]; nlinarith), this]
          nlinarith
        · rw [le_div_iff₀' hn0, ← Real.norm_of_nonneg hn0.le, ← norm_mul, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
      calc _ = ∫⁻ y in Set.Ioo ((m + 3/8) / (n:ℝ)) ((m + 1/2) / n), ENNReal.ofReal ((n:ℝ) ^ (1 + s)) := by
            rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
        _ ≤ ∫⁻ y in Set.Ioo ((m + 3/8) / (n:ℝ)) ((m + 1/2) / n), ENNReal.ofReal (1 / ‖x - y‖ ^ (1 + s)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun y hy => ENNReal.ofReal_le_ofReal ?_
            have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (ne_of_apply_ne u (by
              linarith [hx.2, (hJ y hy).1.2])))
            rw [one_div, ← Real.inv_rpow this.le]
            exact Real.rpow_le_rpow hn0.le ((le_inv_comm₀ hn0 this).2 ((hJ y hy).2.trans_eq (one_div _)))
              (by linarith)
        _ ≤ _ := lintegral_mono_set fun y hy => (hJ y hy).1
    refine lt_of_lt_of_le ?_ ((setLIntegral_const _ _).symm.trans_le
      (setLIntegral_mono' (measurableSet_ball.inter (measurableSet_lt hm measurable_const)) hlow))
    rw [hE, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity), Real.rpow_add hn0, Real.rpow_one]
    field_simp
    simp only [Function.comp] at hnM
    linarith

end
