import OMAReductions.R_opg_strong_edge_colouring_conjecture_R3_H1_R1

open Finset SimpleGraph

theorem OMA.solution :
    OMA.R_opg_strong_edge_colouring_conjecture_R3_H1_R1.H1 := by
  classical
  intro V _ G _ _ hbip hΔ clash S hS
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hsq : S.card ≤ G.maxDegree ^ 2 := by
    by_cases hSne : S.Nonempty
    · obtain ⟨c⟩ := hbip
      let degS : V → ℕ := fun v => (S.filter (fun e => v ∈ e.val)).card
      obtain ⟨e_init, he_init⟩ := hSne
      have hVne : (Finset.univ : Finset V).Nonempty := by
        rcases e_init with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y => exact ⟨x, Finset.mem_univ x⟩
      obtain ⟨vstar, _, hvstar_max⟩ := Finset.exists_max_image Finset.univ degS hVne
      let c0 : V → Fin 2 := if c vstar = 0 then (fun x => c x) else (fun x => 1 - c x)
      have hc0_valid : ∀ x y, G.Adj x y → c0 x ≠ c0 y := by
        intro x y hxy
        have hne : c x ≠ c y := c.valid hxy
        dsimp only [c0]
        split_ifs
        · exact hne
        · intro heq
          apply hne
          rcases hfin2 (c x) with hx | hx <;> rcases hfin2 (c y) with hy | hy <;> simp_all
      have hc0_vstar : c0 vstar = 0 := by
        dsimp only [c0]
        split_ifs with h0
        · exact h0
        · rcases hfin2 (c vstar) with h1 | h1 <;> simp_all
      have h_ep : ∀ e : G.edgeSet, ∃ u v : V,
          e.val = s(u, v) ∧ c0 u = 0 ∧ c0 v = 1 ∧ G.Adj u v := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := he
          have hne : c0 x ≠ c0 y := hc0_valid x y hxy
          rcases hfin2 (c0 x) with hx | hx <;> rcases hfin2 (c0 y) with hy | hy
          · exact absurd (hx.trans hy.symm) hne
          · exact ⟨x, y, rfl, hx, hy, hxy⟩
          · exact ⟨y, x, Sym2.eq_swap, hy, hx, hxy.symm⟩
          · exact absurd (hx.trans hy.symm) hne
      let u : G.edgeSet → V := fun e => (h_ep e).choose
      let v : G.edgeSet → V := fun e => (h_ep e).choose_spec.choose
      have huv_eq : ∀ e : G.edgeSet, e.val = s(u e, v e) := fun e =>
        (h_ep e).choose_spec.choose_spec.1
      have hu_c : ∀ e : G.edgeSet, c0 (u e) = 0 := fun e =>
        (h_ep e).choose_spec.choose_spec.2.1
      have hv_c : ∀ e : G.edgeSet, c0 (v e) = 1 := fun e =>
        (h_ep e).choose_spec.choose_spec.2.2.1
      have huv_adj : ∀ e : G.edgeSet, G.Adj (u e) (v e) := fun e =>
        (h_ep e).choose_spec.choose_spec.2.2.2
      have h_inj : ∀ e₁ e₂ : G.edgeSet, u e₁ = u e₂ → v e₁ = v e₂ → e₁ = e₂ := by
        intro e₁ e₂ hu hv
        apply Subtype.ext
        rw [huv_eq e₁, huv_eq e₂, hu, hv]
      have h_vstar_iff : ∀ e : G.edgeSet, vstar ∈ e.val ↔ u e = vstar := by
        intro e
        rw [huv_eq e, Sym2.mem_iff]
        constructor
        · rintro (h | h)
          · exact h.symm
          · exfalso
            have := hc0_vstar.symm.trans (h ▸ hv_c e)
            exact absurd this (by decide)
        · intro h; left; exact h.symm
      let k := degS vstar
      have hk_pos : 1 ≤ k := by
        have hmem : e_init ∈ S.filter (fun e => u e_init ∈ e.val) := by
          rw [Finset.mem_filter]
          exact ⟨he_init, by rw [huv_eq]; exact Sym2.mem_mk_left _ _⟩
        have h1 : 1 ≤ degS (u e_init) := Finset.card_pos.mpr ⟨e_init, hmem⟩
        exact h1.trans (hvstar_max (u e_init) (Finset.mem_univ _))
      let E0 := S.filter (fun e => u e = vstar)
      have hE0_card : E0.card = k := by
        dsimp only [E0, k, degS]
        congr 1
        ext e
        simp [h_vstar_iff]
      let N0 := E0.image v
      have hN0_card : N0.card = k := by
        rw [← hE0_card]
        apply Finset.card_image_of_injOn
        intro e₁ he₁ e₂ he₂ hv
        simp only [Finset.mem_coe, Finset.mem_filter, E0] at he₁ he₂
        exact h_inj e₁ e₂ (he₁.2.trans he₂.2.symm) hv
      have hN0_sub : N0 ⊆ G.neighborFinset vstar := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨e, he, rfl⟩
        rw [Finset.mem_filter] at he
        rw [SimpleGraph.mem_neighborFinset, ← he.2]
        exact huv_adj e
      have hk_le : k ≤ G.maxDegree := by
        calc k = N0.card := hN0_card.symm
          _ ≤ (G.neighborFinset vstar).card := Finset.card_le_card hN0_sub
          _ = G.degree vstar := by simp
          _ ≤ G.maxDegree := G.degree_le_maxDegree vstar
      let S1 := S.filter (fun e => G.Adj vstar (v e))
      let S2 := S.filter (fun e => ¬ G.Adj vstar (v e))
      have hS_split : S.card = S1.card + S2.card := by
        exact (Finset.card_filter_add_card_filter_not (s := S) (p := fun e => G.Adj vstar (v e))).symm
      have hS1_le : S1.card ≤ G.maxDegree * k := by
        have hmaps : ∀ e ∈ S1, v e ∈ G.neighborFinset vstar := by
          intro e he
          rw [Finset.mem_filter] at he
          rw [SimpleGraph.mem_neighborFinset]
          exact he.2
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        calc ∑ y ∈ G.neighborFinset vstar, (S1.filter (fun e => v e = y)).card
            ≤ ∑ _y ∈ G.neighborFinset vstar, k := by
              apply Finset.sum_le_sum
              intro y _
              have hsub : S1.filter (fun e => v e = y) ⊆ S.filter (fun e => y ∈ e.val) := by
                intro e he
                rw [Finset.mem_filter, Finset.mem_filter] at he
                rw [Finset.mem_filter]
                refine ⟨he.1.1, ?_⟩
                rw [huv_eq e, he.2]
                exact Sym2.mem_mk_right _ _
              exact (Finset.card_le_card hsub).trans (hvstar_max y (Finset.mem_univ y))
          _ = (G.neighborFinset vstar).card * k := by simp
          _ = G.degree vstar * k := by simp
          _ ≤ G.maxDegree * k := Nat.mul_le_mul_right k (G.degree_le_maxDegree vstar)
      have hS2_adj : ∀ e ∈ S2, ∀ e' ∈ E0, G.Adj (u e) (v e') := by
        intro e he e' he'
        rw [Finset.mem_filter] at he he'
        have hne : e ≠ e' := by
          intro h; subst h
          have := huv_adj e
          rw [he'.2] at this
          exact he.2 this
        have hcl := hS e he.1 e' he'.1 hne
        rcases hcl.2 with ⟨x, hx, y, hy, hxy⟩
        rw [huv_eq e, Sym2.mem_iff] at hx
        rw [huv_eq e', he'.2, Sym2.mem_iff] at hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rcases hxy with h | h
          · exfalso; have hadj := huv_adj e; rw [h] at hadj; exact he.2 hadj
          · exfalso; exact hc0_valid _ _ h ((hu_c e).trans hc0_vstar.symm)
        · rcases hxy with h | h
          · exfalso
            have := (hu_c e).symm.trans (h ▸ hv_c e')
            exact absurd this (by decide)
          · exact h
        · rcases hxy with h | h
          · exfalso
            have := (hv_c e).symm.trans (h ▸ hc0_vstar)
            exact absurd this (by decide)
          · exfalso; exact he.2 h.symm
        · rcases hxy with h | h
          · exfalso
            have := huv_adj e'
            rw [he'.2, ← h] at this
            exact he.2 this
          · exfalso; exact hc0_valid _ _ h ((hv_c e).trans (hv_c e').symm)
      have hE0_ne : E0.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e1, he1⟩ := hE0_ne
      let y1 := v e1
      have hS2_le : S2.card ≤ G.maxDegree * (G.maxDegree - k) := by
        have hmaps : ∀ e ∈ S2, u e ∈ G.neighborFinset y1 := by
          intro e he
          rw [SimpleGraph.mem_neighborFinset]
          exact (hS2_adj e he e1 he1).symm
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        calc ∑ x ∈ G.neighborFinset y1, (S2.filter (fun e => u e = x)).card
            ≤ ∑ _x ∈ G.neighborFinset y1, (G.maxDegree - k) := by
              apply Finset.sum_le_sum
              intro x _
              set Fx := S2.filter (fun e => u e = x)
              by_cases hFx : Fx.Nonempty
              · obtain ⟨e0, he0⟩ := hFx
                have he0' := he0
                rw [Finset.mem_filter] at he0'
                let imFx := Fx.image v
                have him_card : imFx.card = Fx.card := by
                  apply Finset.card_image_of_injOn
                  intro a ha b hb hv
                  simp only [Finset.mem_coe, Finset.mem_filter, Fx] at ha hb
                  exact h_inj a b (ha.2.trans hb.2.symm) hv
                have hN0_sub_x : N0 ⊆ G.neighborFinset x := by
                  intro y hy
                  rw [Finset.mem_image] at hy
                  rcases hy with ⟨e', he', rfl⟩
                  rw [SimpleGraph.mem_neighborFinset, ← he0'.2]
                  exact hS2_adj e0 he0'.1 e' he'
                have him_sub_x : imFx ⊆ G.neighborFinset x := by
                  intro y hy
                  rw [Finset.mem_image] at hy
                  rcases hy with ⟨e, he, rfl⟩
                  rw [Finset.mem_filter] at he
                  rw [SimpleGraph.mem_neighborFinset, ← he.2]
                  exact huv_adj e
                have hdisj : Disjoint N0 imFx := by
                  rw [Finset.disjoint_left]
                  intro y hyN hyF
                  rw [Finset.mem_image] at hyN hyF
                  rcases hyN with ⟨e', he', rfl⟩
                  rcases hyF with ⟨e, he, hve⟩
                  rw [Finset.mem_filter] at he' he
                  rw [Finset.mem_filter] at he
                  have hadj := huv_adj e'
                  rw [he'.2, ← hve] at hadj
                  exact he.1.2 hadj
                have hsum_le : k + Fx.card ≤ G.maxDegree := by
                  calc k + Fx.card = N0.card + imFx.card := by rw [hN0_card, him_card]
                    _ = (N0 ∪ imFx).card := (Finset.card_union_of_disjoint hdisj).symm
                    _ ≤ (G.neighborFinset x).card := Finset.card_le_card (Finset.union_subset hN0_sub_x him_sub_x)
                    _ = G.degree x := by simp
                    _ ≤ G.maxDegree := G.degree_le_maxDegree x
                omega
              · rw [Finset.not_nonempty_iff_eq_empty] at hFx
                simp [hFx]
          _ = (G.neighborFinset y1).card * (G.maxDegree - k) := by simp
          _ = G.degree y1 * (G.maxDegree - k) := by simp
          _ ≤ G.maxDegree * (G.maxDegree - k) := Nat.mul_le_mul_right _ (G.degree_le_maxDegree y1)
      calc S.card = S1.card + S2.card := hS_split
        _ ≤ G.maxDegree * k + G.maxDegree * (G.maxDegree - k) := Nat.add_le_add hS1_le hS2_le
        _ = G.maxDegree * (k + (G.maxDegree - k)) := (Nat.mul_add _ _ _).symm
        _ = G.maxDegree * G.maxDegree := by rw [Nat.add_sub_of_le hk_le]
        _ = G.maxDegree ^ 2 := (sq G.maxDegree).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      simp [hSne]
  refine hsq.trans ?_
  set d := G.maxDegree
  split_ifs
  · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    nlinarith
  · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    have h1 : 2 * d ≤ 5 * d ^ 2 + 1 := by nlinarith
    have h2 : d ^ 2 * 4 + 2 * d ≤ 5 * d ^ 2 + 1 := by nlinarith
    omega
