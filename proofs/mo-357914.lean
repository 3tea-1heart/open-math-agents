import OMAStatements.S_mo_357914

-- compositions of arsinh, inverse and sinh through the order isomorphism sinhOrderIso
open OMA.S_mo_357914 Filter Set Real in
theorem OMA.solution : type_of% @OMA.S_mo_357914.main := by
  have s l (h : l ∈ Ioi (0:ℝ)) : sinh (l / 2) ∈ Ioi 0 := sinh_pos_iff.2 (half_pos h)
  have e : collarW = fun l => arsinh (sinh (l / 2))⁻¹ := by ext; simp [collarW]
  have j : Tendsto (fun l => sinh (l / 2)) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    simpa using ContinuousWithinAt.tendsto_nhdsWithin (x := (0 : ℝ)) (by fun_prop) s
  rw [e]
  refine ⟨fun l h => ?_, ⟨fun a h b _ i => ?_, sinhOrderIso.symm.tendsto_atTop.comp j.inv_tendsto_nhdsGT_zero, ?_⟩, fun r d C h k => ?_, (tendsto_neg_atTop_iff.2 tendsto_log_nhdsGT_zero).inv_tendsto_atTop⟩
  · have p : 0 < sinh (l / 2) := s l h
    refine ⟨arsinh_pos_iff.2 (by positivity), by simp [p.ne'], ?_⟩
    rw [cosh_arsinh, ← sqrt_sq (by positivity : 0 ≤ cosh (l / 2) / sinh (l / 2)), div_pow, cosh_sq]
    field_simp
  · exact arsinh_lt_arsinh.2 (inv_strictAnti₀ (s a h) (sinh_lt_sinh.2 (by linarith)))
  · simpa [Function.comp_def] using (continuous_arsinh.tendsto 0).comp (sinhOrderIso.tendsto_atTop.comp (tendsto_id.atTop_div_const two_pos)).inv_tendsto_atTop
  · have p := neg_pos.2 (log_neg h k)
    simp only [mul_inv, ← div_div, ← mul_assoc]
    exact ⟨inv_pos.2 p, trivial, fun h => by gcongr, fun M h => by gcongr⟩
