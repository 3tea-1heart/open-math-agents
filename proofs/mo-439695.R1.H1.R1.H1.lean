import OMAReductions.R_mo_439695_R1_H1_R1

-- Step mo-439695.R1.H1.R1.H1: hypothesis H1 of reduction mo-439695.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ), Fintype.card G ≤ 10 → IsSimpleGroup G → ¬ IsMulCommutative G →       p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →       DividesOnce G p → DividesOnce G q → DividesOnce G r →       (∃ a : G, orderOf a = p * q ∧ IsReal a) →       (∃ b : G, orderOf b = q * r ∧ IsReal b) →       (∃ c : G, orderOf c = r * p ∧ IsReal c) →       ∃ g : G, orderOf g = p * q * r

theorem OMA.solution : OMA.R_mo_439695_R1_H1_R1.H1 := by
  intro G _ _ p q r hcard _ _ hp hq _ hpo hqo _ hpq _ _ _ _ _ ha _ _
  exfalso
  obtain ⟨a, ha, _⟩ := ha
  have h1 : orderOf a ≤ Fintype.card G := by
    first
      | exact orderOf_le_card_univ
      | exact Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  rw [ha] at h1
  have hpq10 : p * q ≤ 10 := le_trans h1 hcard
  have hp3 : 3 ≤ p := by
    obtain ⟨m, hm⟩ := hpo
    have h2 := hp.two_le
    omega
  have hq3 : 3 ≤ q := by
    obtain ⟨m, hm⟩ := hqo
    have h2 := hq.two_le
    omega
  have hp_le : p ≤ 3 := by
    by_contra h
    have h4 : 4 ≤ p := by omega
    exact absurd (le_trans (Nat.mul_le_mul h4 hq3) hpq10) (by norm_num)
  have hq_le : q ≤ 3 := by
    by_contra h
    have h4 : 4 ≤ q := by omega
    exact absurd (le_trans (Nat.mul_le_mul hp3 h4) hpq10) (by norm_num)
  omega
