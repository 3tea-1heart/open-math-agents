import OMAReductions.R_Bugeaud08_problem_10_8_R2

-- Proof of step Bugeaud08.problem_10_8.R2.H1:
-- Exact p-adic norm cancellation, nonnegativity and upper bound, rational elimination,
-- and fundamental-domain folding into (0, 1 / 2) \ ℚ.

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_R2.H1 := by
  have hn (x : ℝ) : distToNearestInt x = ‖(x : UnitAddCircle)‖ := UnitAddCircle.norm_eq.symm
  refine ⟨fun p k m hp hndvd => ?_, fun p q t hp => ?_, fun ξ => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have := hp.ne_zero
    push_cast
    rw [padicNorm.mul, (padicNorm.nat_eq_one_iff m).2 hndvd, IsAbsoluteValue.abv_pow (padicNorm p),
      padicNorm.padicNorm_p_of_prime, inv_pow]
    push_cast
    field_simp
  · have : Fact p.Prime := ⟨hp⟩
    have h0 : (0 : ℝ) ≤ padicNorm p q := mod_cast padicNorm.nonneg _
    have h1 : (padicNorm p q : ℝ) ≤ 1 := mod_cast padicNorm.of_nat _
    exact ⟨mul_nonneg (mul_nonneg q.cast_nonneg h0) (abs_nonneg _),
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right q.cast_nonneg h1) (abs_nonneg _)⟩
  · by_cases hirr : Irrational ξ
    · right
      have hf : Irrational (Int.fract ξ) := hirr.sub_intCast _
      have h2 : Int.fract ξ ≠ 1 / 2 := fun h => hf ⟨1 / 2, by simp [h]⟩
      rcases h2.lt_or_gt with h | h
      · exact ⟨_, Int.fract_pos.2 (hirr.ne_int _), h, hf, fun q => by
          simp only [hn, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_fract]⟩
      · refine ⟨1 - Int.fract ξ, sub_pos.2 (Int.fract_lt_one ξ), by linarith,
          mod_cast hf.natCast_sub 1, fun q => ?_⟩
        simp only [hn, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_sub, AddCircle.coe_period,
          AddCircle.coe_fract, zero_sub, smul_neg, norm_neg]
    · obtain ⟨r, rfl⟩ := not_not.1 hirr
      have h : (r.den : ℝ) * r = r.num := mod_cast r.den_mul_eq_num
      exact Or.inl ⟨r.den, r.den_pos, by simp [h, distToNearestInt]⟩
