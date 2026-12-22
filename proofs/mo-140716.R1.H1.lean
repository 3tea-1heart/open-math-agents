import OMAReductions.R_mo_140716_R1

open OMA.S_mo_140716

private def quadHeight (t : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  t.1.natAbs + t.2.1.natAbs + t.2.2.1.natAbs + t.2.2.2.natAbs

theorem OMA.solution : OMA.R_mo_140716_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by decide, by decide⟩
  · refine ⟨by norm_num, by decide, by decide⟩
  · refine ⟨by norm_num, by decide, by decide⟩
  · intro hunb hfin
    let s : Finset ℕ := (hfin.image quadHeight).toFinset
    let B : ℕ := s.sup id
    obtain ⟨t, ht, hB⟩ := hunb (B + 1)
    have hmem : quadHeight t ∈ s :=
      (hfin.image quadHeight).mem_toFinset.mpr ⟨t, ht, rfl⟩
    have hle : quadHeight t ≤ B := Finset.le_sup (f := id) hmem
    dsimp [quadHeight] at hle
    omega
