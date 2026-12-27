import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R1

open Real MeasureTheory

private lemma integrand_ge_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (1 : ℝ) ≤ 1 / Real.log (1 + u) + 1 / Real.log (1 - u) := by
  let h : ℝ → ℝ := fun x =>
    (1 + x) * (1 - Real.log (1 + x)) - (1 - x) * (1 - Real.log (1 - x))
  have hh_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt h (-Real.log (1 + x) - Real.log (1 - x)) x := by
    intro x ⟨hx0, hx1⟩
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith
    have d1 : HasDerivAt (fun t => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have d2 : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have dl1 : HasDerivAt (fun t => 1 - Real.log (1 + t)) (-(1 / (1 + x))) x :=
      (d1.log h1p).const_sub 1
    have dl2 : HasDerivAt (fun t => 1 - Real.log (1 - t)) (-(-1 / (1 - x))) x :=
      (d2.log h1m).const_sub 1
    have hsub := (d1.mul dl1).sub (d2.mul dl2)
    have heq : 1 * (1 - Real.log (1 + x)) + (1 + x) * -(1 / (1 + x)) -
        (-1 * (1 - Real.log (1 - x)) + (1 - x) * -(-1 / (1 - x))) =
        -Real.log (1 + x) - Real.log (1 - x) := by
      field_simp [h1p, h1m]
      ring
    rw [heq] at hsub
    exact hsub
  have hh_nonneg : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ h x := by
    intro x hx
    have hmono : MonotoneOn h (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t ht => (hh_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hh_deriv t ⟨ht.1.le, lt_trans ht.2 hx.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hh_deriv t ⟨ht.1.le, lt_trans ht.2 hx.2⟩).deriv]
        have hmul : (1 + t) * (1 - t) ≤ 1 := by nlinarith [ht.1]
        have hlog : Real.log ((1 + t) * (1 - t)) ≤ 0 :=
          Real.log_nonpos (by nlinarith [ht.1, ht.2, hx.2]) hmul
        rw [Real.log_mul (by linarith [ht.1]) (by linarith [ht.2, hx.2])] at hlog
        linarith
    have h0 : h 0 = 0 := by simp [h]
    simpa [h0] using hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
  let g : ℝ → ℝ := fun x =>
    -Real.log (1 - x) - Real.log (1 + x) + Real.log (1 + x) * Real.log (1 - x)
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (h x / (1 - x ^ 2)) x := by
    intro x ⟨hx0, hx1⟩
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith
    have h1sq : (1 - x ^ 2 : ℝ) ≠ 0 := by nlinarith
    have d1 : HasDerivAt (fun t => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have d2 : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have dl1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := d1.log h1p
    have dl2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := d2.log h1m
    have hadd := (dl2.neg.sub dl1).add (dl1.mul dl2)
    have heq : -(-1 / (1 - x)) - 1 / (1 + x) +
        (1 / (1 + x) * Real.log (1 - x) + Real.log (1 + x) * (-1 / (1 - x))) =
        h x / (1 - x ^ 2) := by
      dsimp only [h]
      field_simp [h1p, h1m, h1sq]
      ring
    rw [heq] at hadd
    exact hadd
  have hg_nonneg : 0 ≤ g u := by
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hg_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 hu1⟩).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨ht.1.le, lt_trans ht.2 hu1⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ⟨ht.1.le, lt_trans ht.2 hu1⟩).deriv]
        exact div_nonneg (hh_nonneg t ⟨ht.1.le, lt_trans ht.2 hu1⟩) (by nlinarith [ht.1, ht.2, hu1])
    have g0 : g 0 = 0 := by simp [g]
    simpa [g0] using hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
  have hpos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hneg : Real.log (1 - u) < 0 := Real.log_neg (by linarith) (by linarith)
  rw [div_add_div _ _ hpos.ne' hneg.ne]
  rw [le_div_iff_of_neg (mul_neg_of_pos_of_neg hpos hneg)]
  dsimp only [g] at hg_nonneg
  linarith

theorem OMA.solution :
    OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  have hpc : Nat.primeCounting 2 = 1 := by decide
  rw [hpc, Nat.cast_one, Nat.cast_ofNat, Real.logIntegral_two, Real.logIntegralTwo]
  calc (1 : ℝ)
      = ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by simp
    _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (1 / Real.log (1 + u) + 1 / Real.log (1 - u)) := by
        refine MeasureTheory.setIntegral_mono_on
          (MeasureTheory.integrableOn_const (hs := by simp) (hC := by simp))
          Real.logIntegralTwo_integrand_integrableOn measurableSet_Ioo ?_
        intro u ⟨hu0, hu1⟩
        exact integrand_ge_one hu0 hu1
