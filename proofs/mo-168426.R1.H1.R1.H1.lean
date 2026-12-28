import OMAReductions.R_mo_168426_R1_H1_R1

-- Step mo-168426.R1.H1.R1.H1
-- Credit: @Whiteoak789
-- Source: https://mathoverflow.net/questions/168426

open Finset

theorem OMA.solution : OMA.R_mo_168426_R1_H1_R1.H1 := by
  intro p _ f
  classical
  have hcard : (univ : Finset (ZMod p)).card = p := by simp [ZMod.card]
  let S := (univ : Finset (ZMod p)).filter fun z => 2 * (univ.filter fun x => f z < f x).card ≤ p
  obtain ⟨z0, -, hz0⟩ := exists_max_image (univ : Finset (ZMod p)) f univ_nonempty
  have hS : S.Nonempty := by
    refine ⟨z0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have : (univ.filter fun x => f z0 < f x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx
      exact not_lt.mpr (hz0 x hx)
    rw [this]; simp
  obtain ⟨z, hz, hmin⟩ := exists_min_image S f hS
  refine ⟨f z, (mem_filter.mp hz).2, ?_⟩
  let L := (univ : Finset (ZMod p)).filter fun x => f x < f z
  change 2 * L.card ≤ p
  by_cases hL : L.Nonempty
  · obtain ⟨y, hy, hymax⟩ := exists_max_image L f hL
    have hyS : y ∉ S := fun h => not_le.mpr (mem_filter.mp hy).2 (hmin y h)
    have hy' : ¬ 2 * (univ.filter fun x => f y < f x).card ≤ p := fun h => hyS (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (ZMod p))) (fun x => f y < f x)
    have hsub : L ⊆ univ.filter fun x => ¬ f y < f x := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, not_lt.mpr (hymax x hx)⟩
    have := card_le_card hsub
    omega
  · rw [not_nonempty_iff_eq_empty.mp hL]; simp
