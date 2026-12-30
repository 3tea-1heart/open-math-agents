import OMAStatements.S_mo_490190

theorem OMA.solution : type_of% @OMA.S_mo_490190.main := by
  intro H _ a b
  have hnn_em : (a ⊔ aᶜ)ᶜᶜ = ⊤ := by
    have hbot : (a ⊔ aᶜ)ᶜ = ⊥ := by
      rw [compl_sup, inf_compl_eq_bot]
    rw [hbot, compl_bot]
  have hpeirce : aᶜᶜ = a → ((a ⇨ b) ⇨ a) ≤ a := by
    intro hstab
    conv_rhs => rw [← hstab]
    rw [le_compl_iff_disjoint_right, disjoint_iff]
    have h1 : ((a ⇨ b) ⇨ a) ⊓ aᶜ ≤ (a ⇨ b) := by
      rw [le_himp_iff]
      calc (((a ⇨ b) ⇨ a) ⊓ aᶜ) ⊓ a
          = ((a ⇨ b) ⇨ a) ⊓ (aᶜ ⊓ a) := inf_assoc _ _ _
        _ = ((a ⇨ b) ⇨ a) ⊓ ⊥ := by rw [inf_comm aᶜ a, inf_compl_eq_bot]
        _ = ⊥ := inf_bot_eq _
        _ ≤ b := bot_le
    have h2 : ((a ⇨ b) ⇨ a) ⊓ aᶜ ≤ a := by
      calc ((a ⇨ b) ⇨ a) ⊓ aᶜ
          ≤ ((a ⇨ b) ⇨ a) ⊓ (a ⇨ b) := le_inf inf_le_left h1
        _ ≤ a := le_himp_iff.mp le_rfl
    have h3 : ((a ⇨ b) ⇨ a) ⊓ aᶜ ≤ a ⊓ aᶜ := le_inf h2 inf_le_right
    rw [inf_compl_eq_bot] at h3
    exact le_bot_iff.mp h3
  refine ⟨le_himp_iff.mp le_rfl, himp_self, himp_eq_top_iff.symm,
    le_compl_compl, compl_compl_compl a, compl_compl_inf_distrib a b, hnn_em, hpeirce⟩
