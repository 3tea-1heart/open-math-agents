import OMAReductions.R_mo_278218_R1_H2_R1


theorem OMA.solution : OMA.R_mo_278218_R1_H2_R1.H1 := by
  intro G _ _ p q r s L M M' hcfg ⟨φ, ⟨e⟩⟩
  have hcM : Nat.card M = p * q := OMA.R_mo_278218_R1.card_overgroup hcfg
  have hcM' : Nat.card M' = r * s := by
    calc Nat.card M' = Nat.card (SemidirectProduct (Multiplicative (ZMod r))
          (Multiplicative (ZMod s)) φ) := Nat.card_congr e.toEquiv
      _ = r * s := by
        rw [SemidirectProduct.card]
        exact congrArg₂ (· * ·) (Nat.card_zmod r) (Nat.card_zmod s)
  exact ⟨hcM, hcM', hcM ▸ M.card_subgroup_dvd_card, hcM' ▸ M'.card_subgroup_dvd_card⟩
