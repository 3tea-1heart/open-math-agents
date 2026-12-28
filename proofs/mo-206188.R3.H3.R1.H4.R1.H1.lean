import OMAReductions.R_mo_206188_R3_H3_R1_H4_R1

namespace Mo206188Small

theorem small_card : ∀ n : ℕ, n ≤ 100 → n.primeFactors.card ≤ 3 := by
  decide +kernel

end Mo206188Small

theorem OMA.solution : OMA.R_mo_206188_R3_H3_R1_H4_R1.H1 := by
  intro G _ _ N _ _ hG _ hN
  have hle : Nat.card N ≤ 100 :=
    (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card N)).trans hG
  exact absurd hN (not_lt.mpr (Mo206188Small.small_card _ hle))
