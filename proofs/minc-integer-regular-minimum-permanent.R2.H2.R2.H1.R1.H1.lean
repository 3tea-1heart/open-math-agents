import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1

-- Step minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1.H1: hypothesis H1 of reduction minc-integer-regular-minimum-permanent.R2.H2.R2.H1.R1
-- Credit: @benfavre

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R1.H1 := by
  intro n D x v h i z t hzx hzv hth hti hpos
  have hex : ∃ p : Equiv.Perm (Fin n), p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) ∧
      0 < (if p x = h ∧ p z = t ∧ p v = i then
        ∏ b ∈ ((Finset.univ.erase x).erase z).erase v, D (p b) b else 0) :=
    Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos) |>.imp fun p ⟨hp1, hp2⟩ =>
      ⟨hp1, Nat.pos_of_ne_zero hp2⟩
  obtain ⟨p, _, hp_pos⟩ := hex
  have hcond : p x = h ∧ p z = t ∧ p v = i := by
    by_contra hnot
    rw [if_neg hnot] at hp_pos
    exact Nat.lt_irrefl 0 hp_pos
  rw [if_pos hcond] at hp_pos
  obtain ⟨hpx, hpz, hpv⟩ := hcond
  have hDpos : ∀ b : Fin n, b ≠ x → b ≠ z → b ≠ v → 0 < D (p b) b := by
    intro b hbx hbz hbv
    have hmem : b ∈ ((Finset.univ.erase x).erase z).erase v := by
      simp [hbx, hbz, hbv]
    by_contra h0
    have hD0 : D (p b) b = 0 := by omega
    have hprod0 : (∏ c ∈ ((Finset.univ.erase x).erase z).erase v, D (p c) c) = 0 :=
      Finset.prod_eq_zero hmem hD0
    omega
  constructor
  · intro X Y hhX hiX htX hzY hXY
    have hsub : insert z (X.map p.symm.toEmbedding) ⊆ Y := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hzY
      · obtain ⟨j, hjX, rfl⟩ := Finset.mem_map.mp hb'
        have hpb : p (p.symm j) = j := p.apply_symm_apply j
        have hbx : p.symm j ≠ x := fun heq => hhX (by rw [← hpx, ← heq, hpb]; exact hjX)
        have hbz : p.symm j ≠ z := fun heq => htX (by rw [← hpz, ← heq, hpb]; exact hjX)
        have hbv : p.symm j ≠ v := fun heq => hiX (by rw [← hpv, ← heq, hpb]; exact hjX)
        have hposD : 0 < D j (p.symm j) := by
          have := hDpos (p.symm j) hbx hbz hbv
          rwa [hpb] at this
        exact hXY j hjX (p.symm j) hposD
    have hz_not : z ∉ X.map p.symm.toEmbedding := by
      intro hz_mem
      obtain ⟨j, hjX, hjz⟩ := Finset.mem_map.mp hz_mem
      have hjt : j = t := by
        have := congrArg p hjz
        simpa [hpz] using this
      exact htX (hjt ▸ hjX)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hz_not, Finset.card_map] at hcard
    omega
  · intro Y X hxY hvY hzY htX hYX
    have hsub : insert t (Y.map p.toEmbedding) ⊆ X := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact htX
      · obtain ⟨y, hyY, rfl⟩ := Finset.mem_map.mp hj'
        have hyx : y ≠ x := fun heq => hxY (heq ▸ hyY)
        have hyz : y ≠ z := fun heq => hzY (heq ▸ hyY)
        have hyv : y ≠ v := fun heq => hvY (heq ▸ hyY)
        exact hYX y hyY (p y) (hDpos y hyx hyz hyv)
    have ht_not : t ∉ Y.map p.toEmbedding := by
      intro ht_mem
      obtain ⟨y, hyY, hyt⟩ := Finset.mem_map.mp ht_mem
      have hyz : y = z := p.injective (hyt.trans hpz.symm)
      exact hzY (hyz ▸ hyY)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ht_not, Finset.card_map] at hcard
    omega
