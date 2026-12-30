import OMAStatements.S_mo_112058
open OMA.S_mo_112058 Set Finset SimpleGraph SimpleGraph.ConnectedComponent
lemma z {V} [Fintype V] (s : Set V) [DecidablePred (· ∈ s)] : (s.ncard : ℤ) = ∑ v, if v ∈ s then 1 else 0 := by simp [ncard_eq_toFinset_card']
theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  classical
  intro V _ G A B h u d d' ⟨⟨X, i, e⟩, m⟩ ⟨⟨S, j⟩, n⟩
  have := Fintype.ofFinite V
  have a := ncard_union_eq h.disjoint
  rw [u, ncard_univ] at a
  apply le_antisymm
  · let H := G.induce Sᶜ
    let f (t : ↥Sᶜ) : ℤ := if t.1 ∈ A then 1 else -1
    choose p q using λ c : H.ConnectedComponent => show ∃ p : Prop, (if c ∈ H.oddComponents then 1 else 0 : ℤ) ≤ ∑ t with H.connectedComponentMk t = c, if p then f t else - f t by
      have : (2 : ℤ) ∣ ∑ t with H.connectedComponentMk t = c, (f t + 1) := dvd_sum λ t _ ↦ by simp only [f]; split_ifs <;> simp
      have e : c.supp.ncard = card {t | H.connectedComponentMk t = c} := by
        rw [← ncard_coe_finset]; congr; ext; simp
      by_contra! u
      have := u True
      have := u False
      simp [sum_add_distrib, ← e, Nat.odd_iff] at *
      split_ifs at * <;> omega
    have r := sum_le_sum λ c (_ : c ∈ Finset.univ) => q c
    simp only [sum_filter] at r
    rw [sum_comm] at r
    let P v := ∃ h : v ∈ Sᶜ, p (H.connectedComponentMk ⟨v, h⟩)
    let F t := if p (H.connectedComponentMk t) then f t else - f t
    have y : ∑ t, F t = S.ncard + 2 * ({v ∈ A | P v}.ncard - {v ∈ B | v ∈ S ∨ P v}.ncard) + B.ncard - A.ncard := by
      rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective _ (λ v ↦ if h : v ∈ Sᶜ then F ⟨v, h⟩ else 0) (by simp +contextual) (by simp +contextual)]
      simp only [F, z, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl λ v _ ↦ ?_
      have := u ▸ Set.mem_univ v
      have := Set.disjoint_left.1 h.disjoint
      grind
    have := m ⟨{v ∈ A | P v}, λ _ h ↦ h.1, rfl⟩
    have := ncard_le_ncard (s := Gam G {v ∈ A | P v}) (t := {v ∈ B | v ∈ S ∨ P v}) (by
      rintro w ⟨x, ⟨k, l, o⟩, g⟩
      refine ⟨h.mem_of_mem_adj k g, or_iff_not_imp_left.2 λ a ↦ ⟨a, ?_⟩⟩
      rwa [← connectedComponentMk_eq_of_adj (v := ⟨x, l⟩) g])
    rw [← z] at r
    simp at r
    dsimp only [F, H] at *
    omega
  · set T := A \ X ∪ Gam G X with t
    have b : G.induce Tᶜ = ⊥ := by
      ext ⟨x, k⟩ ⟨y, l⟩
      simp [t, Gam] at k l ⊢
      intro g
      rcases h.mem_of_adj g with o | o
      · exact l.2 x (k.1 o.1) g
      · exact k.2 y (l.1 o.2) g.symm
    have := n ⟨T, rfl⟩
    have := ncard_union_le (A \ X) (Gam G X)
    have := ncard_diff_add_ncard_of_subset i
    have := ncard_add_ncard_compl T
    have : Tᶜ.ncard ≤ (G.induce Tᶜ).oddComponents.ncard := by
      rw [b]
      exact Nat.card_le_card_of_injective (λ a ↦ ⟨connectedComponentMk _ a, by simp [supp]⟩) λ a b ↦ by simp
    rw [← t] at *
    omega
