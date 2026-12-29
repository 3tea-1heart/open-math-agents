import OMAStatements.S_mo_112058
open OMA.S_mo_112058 Finset
lemma z {V} [Fintype V] (s : Set V) [DecidablePred (· ∈ s)] : (s.ncard : ℤ) = ∑ v, if v ∈ s then 1 else 0 := by simp [Set.ncard_eq_toFinset_card']
theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  classical
  intro V _ G A B h u d d' ⟨⟨X, i, e⟩, m⟩ ⟨⟨S, j⟩, n⟩
  have := Fintype.ofFinite V
  have a := Set.ncard_union_eq h.disjoint
  rw [u, Set.ncard_univ] at a
  apply le_antisymm
  · let H := G.induce Sᶜ
    let f (t : ↥Sᶜ) : ℤ := if t.1 ∈ A then 1 else -1
    choose p q using fun c : H.ConnectedComponent => show ∃ p : Prop, (if c ∈ H.oddComponents then 1 else 0 : ℤ) ≤ ∑ t with H.connectedComponentMk t = c, if p then f t else - f t by
      have : (2 : ℤ) ∣ ∑ t with H.connectedComponentMk t = c, (f t + 1) := dvd_sum fun t _ => by simp only [f]; split_ifs <;> simp
      have e : c.supp.ncard = card {t | H.connectedComponentMk t = c} := by
        rw [← Set.ncard_coe_finset]; congr; ext; simp
      by_contra! u
      have := u True
      have := u False
      simp [sum_add_distrib, ← e, Nat.odd_iff] at *
      split_ifs at * <;> omega
    have r := sum_le_sum fun c (_ : c ∈ univ) => q c
    simp only [sum_filter] at r
    rw [sum_comm] at r
    let P v := ∃ h : v ∈ Sᶜ, p (H.connectedComponentMk ⟨v, h⟩)
    have y : ∑ t : ↥Sᶜ, (if p (H.connectedComponentMk t) then f t else - f t) = S.ncard + 2 * ({v ∈ A | P v}.ncard - {v ∈ B | v ∈ S ∨ P v}.ncard) + B.ncard - A.ncard := by
      rw [Fintype.sum_of_injective Subtype.val Subtype.val_injective _ (fun v => if h : v ∈ Sᶜ then if p (H.connectedComponentMk ⟨v, h⟩) then f ⟨v, h⟩ else - f ⟨v, h⟩ else 0) (by simp +contextual) (by simp +contextual)]
      simp only [z, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := u ▸ Set.mem_univ v
      have := Set.disjoint_left.1 h.disjoint
      grind
    have := m ⟨{v ∈ A | P v}, fun _ h => h.1, rfl⟩
    have := Set.ncard_le_ncard (s := Gam G {v ∈ A | P v}) (t := {v ∈ B | v ∈ S ∨ P v}) (by
      rintro w ⟨x, ⟨k, l, o⟩, g⟩
      refine ⟨h.mem_of_mem_adj k g, or_iff_not_imp_left.2 fun a => ⟨a, ?_⟩⟩
      rwa [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (v := ⟨x, l⟩) g])
    rw [← z] at r
    simp at r
    dsimp only [H] at *
    omega
  · obtain ⟨T, t⟩ : ∃ T, T = A \ X ∪ Gam G X := ⟨_, rfl⟩
    have b : G.induce Tᶜ = ⊥ := by
      ext ⟨x, k⟩ ⟨y, l⟩
      simp [t, Gam] at k l ⊢
      intro g
      rcases h.mem_of_adj g with o | o
      · exact l.2 x (k.1 o.1) g
      · exact k.2 y (l.1 o.2) g.symm
    have := n ⟨T, rfl⟩
    have := Set.ncard_union_le (A \ X) (Gam G X)
    have := Set.ncard_diff_add_ncard_of_subset i
    have := Set.ncard_add_ncard_compl T
    have : Tᶜ.ncard ≤ (G.induce Tᶜ).oddComponents.ncard := by
      rw [b]
      exact Nat.card_le_card_of_injective (fun a => ⟨SimpleGraph.connectedComponentMk _ a, by simp [SimpleGraph.ConnectedComponent.supp]⟩) fun a b => by simp
    rw [← t] at *
    omega
