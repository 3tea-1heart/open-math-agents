import OMAReductions.R_mo_198749_R1_H2_R1

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1.H2 := by
  intro n p hp G w hw h hd
  obtain ⟨c, t, rfl, d, hc, e⟩ := Equiv.Perm.mem_cycleType_iff.mp
    (Multiset.count_pos.mp (show 0 < w.cycleType.count p by omega))
  rw [d.cycleType_mul, hc.cycleType, e] at h hd
  rw [Multiset.count_add, Multiset.count_singleton_self] at h
  have hcop : p.Coprime t.cycleType.prod := by
    apply Nat.coprime_multiset_prod_right_iff.mpr
    intro q hq
    apply hp.coprime_iff_not_dvd.mpr
    apply hd q (Multiset.mem_add.mpr (.inr hq))
    rintro rfl
    have := Multiset.count_pos.mpr hq
    omega
  have ht : t ^ t.cycleType.prod = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← t.lcm_cycleType]
    exact Multiset.lcm_dvd.mpr fun _ hq => Multiset.dvd_prod hq
  refine ⟨(c * t) ^ t.cycleType.prod, G.pow_mem hw _, ?_⟩
  rw [d.commute.mul_pow, ht, mul_one, hc.pow_iff, hc.orderOf, e,
    hc.support_pow_eq_iff.mpr (by rw [hc.orderOf, e]; exact hp.coprime_iff_not_dvd.mp hcop), e]
  exact ⟨hcop.symm, rfl⟩
