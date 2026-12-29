import OMAReductions.R_mo_412623_R2

-- Step mo-412623.R2.H2: hypothesis H2 of reduction mo-412623.R2
-- Credit: @ebastos

theorem OMA.solution : OMA.R_mo_412623_R2.H2 := by
  intro n _ ⟨B, hB⟩
  have hmaps : ∀ t ∈ Finset.range (B + 2),
      OMA.S_mo_412623.step^[t] n ∈ Finset.range (B + 1) :=
    fun t _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hB t))
  have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by
    simp
  obtain ⟨i, _, j, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hne with hij | hji
  · refine ⟨i, j - i, by omega, fun t ht => ?_⟩
    have h1 : t = (t - i) + i := by omega
    have h2 : t + (j - i) = (t - i) + j := by omega
    rw [h2, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, ← h1]
  · refine ⟨j, i - j, by omega, fun t ht => ?_⟩
    have h1 : t = (t - j) + j := by omega
    have h2 : t + (i - j) = (t - j) + i := by omega
    rw [h2, Function.iterate_add_apply, heq, ← Function.iterate_add_apply, ← h1]
