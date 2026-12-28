import OMAReductions.R_arxiv_2103_04040_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_arxiv_2103_04040_R1_H2_R1_H1_R1.H1 := by
  intro G _ _ p hG hp _ hp5 _ _ _ hP
  exfalso
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  set H : Subgroup G := (P : Subgroup G) with hH
  have hHc : Nat.card H ≤ 100 :=
    (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)).trans hG
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  have hk2 : k ≤ 2 := by
    by_contra h
    have h3 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
    have h5 : 5 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp5 3
    change Nat.card H = p ^ k at hk
    omega
  change Nat.card H = p ^ k at hk
  have h0 : H ≠ ⊥ := by
    intro h
    exact hP P ∅ (by simp) (by simpa using h.symm)
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ H, x ≠ 1 := by
    by_contra h
    push Not at h
    exact h0 ((Subgroup.eq_bot_iff_forall H).mpr h)
  have hA : Subgroup.closure ({x} : Set G) ≤ H := (Subgroup.closure_le H).mpr (by simpa using hx)
  have hAne : Subgroup.closure ({x} : Set G) ≠ H := by
    simpa using hP P {x} (by simp)
  obtain ⟨y, hy, hyA⟩ : ∃ y ∈ H, y ∉ Subgroup.closure ({x} : Set G) := by
    by_contra h
    push Not at h
    exact hAne (le_antisymm hA h)
  have hB : Subgroup.closure ({x, y} : Set G) ≤ H :=
    (Subgroup.closure_le H).mpr (by intro z hz; rcases hz with rfl | rfl <;> assumption)
  have hBne : Subgroup.closure ({x, y} : Set G) ≠ H := by
    simpa using hP P {x, y} (Finset.card_le_two)
  have hAB : Subgroup.closure ({x} : Set G) ≤ Subgroup.closure ({x, y} : Set G) :=
    Subgroup.closure_mono (by simp)
  have hABne : Subgroup.closure ({x} : Set G) ≠ Subgroup.closure ({x, y} : Set G) := by
    intro h
    apply hyA
    rw [h]
    exact Subgroup.subset_closure (by simp)
  have hA0 : (⊥ : Subgroup G) ≠ Subgroup.closure ({x} : Set G) := by
    intro h
    apply hx1
    have : x ∈ Subgroup.closure ({x} : Set G) := Subgroup.subset_closure (by simp)
    rw [← h] at this
    simpa using this
  have grow : ∀ K L : Subgroup G, K ≤ L → K ≠ L → L ≤ H → p * Nat.card K ≤ Nat.card L := by
    intro K L hKL hne hL
    obtain ⟨a, ha⟩ := (P.isPGroup'.to_le (hKL.trans hL)).exists_card_eq
    obtain ⟨b, hb⟩ := (P.isPGroup'.to_le hL).exists_card_eq
    have hlt : Nat.card K < Nat.card L := by
      by_contra h
      exact hne (Subgroup.eq_of_le_of_card_ge hKL (by omega))
    change Nat.card K = p ^ a at ha
    change Nat.card L = p ^ b at hb
    rw [ha, hb] at hlt ⊢
    have hab : a < b := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp.pos hab
  have g1 := grow ⊥ _ bot_le hA0 hA
  have g2 := grow _ _ hAB hABne hB
  have g3 := grow _ _ hB hBne le_rfl
  rw [Subgroup.card_bot] at g1
  have hle : p ^ k ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos hk2
  have m2 : p * p ≤ Nat.card (Subgroup.closure ({x, y} : Set G)) :=
    (Nat.mul_le_mul_left p (by simpa using g1)).trans g2
  have m3 : p * (p * p) ≤ Nat.card H := (Nat.mul_le_mul_left p m2).trans g3
  have hpos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have : 2 * (p * p) ≤ p * (p * p) := Nat.mul_le_mul_right _ hp.two_le
  rw [hk] at g3 m3
  rw [sq] at hle
  omega
