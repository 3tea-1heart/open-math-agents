import OMAReductions.R_e_polygrid_steinitz_R1

theorem OMA.solution : OMA.R_e_polygrid_steinitz_R1.H1 := by
  intro n G hn h3c i
  have hex1 : ∃ x : Fin n, x ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      rw [h0] at hv
      simp at hv
    · exact ⟨⟨0, by omega⟩, fun heq => h0 heq.symm⟩
  obtain ⟨x, hxi⟩ := hex1
  have hconn0 := h3c ∅ (by simp)
  obtain ⟨w1⟩ := hconn0 ⟨i, by simp⟩ ⟨x, by simp⟩
  have hj : ∃ j : Fin n, G.Adj i j := by
    cases w1 with
    | nil => exact absurd rfl hxi.symm
    | @cons _ b _ hadj _ => exact ⟨b.1, hadj⟩
  obtain ⟨j, hij⟩ := hj
  have hne_ij : i ≠ j := G.ne_of_adj hij
  have hex2 : ∃ y : Fin n, y ≠ i ∧ y ≠ j := by
    have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      have h1 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have h2 : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
      omega
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact ⟨y, hy.1, hy.2⟩
  obtain ⟨y, hyi, hyj⟩ := hex2
  have hconn1 := h3c {j} (by simp)
  have hi_mem : i ∈ (({j} : Finset (Fin n)) : Set (Fin n))ᶜ := by
    simp [hne_ij]
  have hy_mem : y ∈ (({j} : Finset (Fin n)) : Set (Fin n))ᶜ := by
    simp [hyj]
  obtain ⟨w2⟩ := hconn1 ⟨i, hi_mem⟩ ⟨y, hy_mem⟩
  cases w2 with
  | nil => exact absurd rfl hyi.symm
  | @cons _ b _ hadj _ =>
    have hbj : b.1 ≠ j := by
      have hb := b.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton] at hb
      exact hb
    exact ⟨j, b.1, hij, hadj, hbj.symm⟩
