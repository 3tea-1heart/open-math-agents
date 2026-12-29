import OMAStatements.S_mo_291273

open OMA.S_mo_291273 Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hP hr hπ _ hs K
  have c k (f : ι → ℝ) : energy π (P ^ k *ᵥ f) ≤ energy π f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      refine le_trans ?_ ih
      generalize P ^ k *ᵥ f = g
      calc
        _ ≤ ∑ i, π i * ∑ j, P i j * g j ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
          simpa [mulVec, dotProduct] using even_two.convexOn_pow.map_sum_le (fun j _ => hP i j) (hr i) fun j _ => Set.mem_univ (g j)) (hπ i).le
        _ = _ := by
          simp_rw [mul_sum]
          rw [sum_comm]
          simp [energy, ← mul_assoc, ← sum_mul, hs]
  have b k : 0 ≤ gapRatio P π k ∧ gapRatio P π k ≤ 1 / (k + 1) := by
    have : sSup (rayleighValues P π (k + 1)) ≤ 1 := Real.sSup_le (by
      rintro a (rfl | ⟨f, -, h, rfl⟩)
      · simp
      · exact h ▸ c _ f) zero_le_one
    have := Real.sSup_nonneg' (s := rayleighValues P π (k+1)) ⟨0, .inl rfl, le_rfl⟩
    unfold gapRatio
    constructor <;> bound
  have r : BddAbove (Set.range (gapRatio P π)) :=
    ⟨_, Set.forall_mem_range.2 fun k => (b k).2.trans (Nat.one_div_le_one_div k.zero_le)⟩
  have t : 0 ≤ truncatedGap P π K := Real.sSup_nonneg' ⟨0, .inl rfl, le_rfl⟩
  have l := (b 0).1.trans (le_csSup r ⟨0,rfl⟩)
  refine ⟨Real.sSup_le ?_ l, ciSup_le fun k => ?_⟩
  · rintro a (rfl | ⟨k, -, rfl⟩)
    · exact l
    · exact le_csSup r ⟨k, rfl⟩
  · obtain h | h := lt_or_ge k K
    · exact le_add_of_le_of_nonneg (le_csSup ((r.insert 0).mono (by grind)) (.inr ⟨k,h,rfl⟩)) (by positivity)
    · linarith [b k, Nat.one_div_le_one_div (α := ℝ) h]
