import OMAStatements.S_mo_34980

theorem OMA.solution : type_of% @OMA.S_mo_34980.main := by
  intro α _ F P C δ hPF hCF hdisj hlarge
  have hsub : P ∪ C ⊆ F := Finset.union_subset hPF hCF
  have hcard_le : (P.card : ℝ) + (C.card : ℝ) ≤ (F.card : ℝ) := by
    have hnat : P.card + C.card ≤ F.card := by
      calc P.card + C.card = (P ∪ C).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ F.card := Finset.card_le_card hsub
    exact_mod_cast hnat
  have h1 : (C.card : ℝ) ≤ (F.card : ℝ) - (P.card : ℝ) := le_sub_iff_add_le'.mpr hcard_le
  have h2 : (F.card : ℝ) - (P.card : ℝ) ≤ (F.card : ℝ) - δ * (F.card : ℝ) :=
    sub_le_sub_left hlarge _
  have h3 : (F.card : ℝ) - δ * (F.card : ℝ) = (1 - δ) * (F.card : ℝ) := by
    rw [sub_mul, one_mul]
  exact le_trans h1 (h3 ▸ h2)
