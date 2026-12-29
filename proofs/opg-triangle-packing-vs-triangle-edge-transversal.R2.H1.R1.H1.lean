import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1

-- Step opg-triangle-packing-vs-triangle-edge-transversal.R2.H1.R1.H1
-- Credit: @PythonProgrammer77

open SimpleGraph

namespace OMA.P_Tuza_K4Free_Le10

-- 1. Basic triangle & clique helpers
private lemma isNClique3_triple {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    G.IsNClique 3 ({a, b, c} : Finset V) := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : a ≠ c := G.ne_of_adj hac
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem (by simp [h1, h3]),
      Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]

private lemma not_clique4_of_free {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hfree : G.CliqueFree 4) {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  apply hfree ({a, b, c, d} : Finset V)
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : a ≠ c := G.ne_of_adj hac
  have h3 : a ≠ d := G.ne_of_adj had
  have h4 : b ≠ c := G.ne_of_adj hbc
  have h5 : b ≠ d := G.ne_of_adj hbd
  have h6 : c ≠ d := G.ne_of_adj hcd
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact hab | exact hab.symm | exact hac | exact hac.symm |
              exact had | exact had.symm | exact hbc | exact hbc.symm | exact hbd | exact hbd.symm |
              exact hcd | exact hcd.symm
  · rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
      Finset.card_insert_of_notMem (by simp [h4, h5]),
      Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]

-- 2. Mantel's Theorem: in any triangle-free graph on n vertices, 2 * ∑ deg(v) ≤ n^2.
private lemma mantel_sum_deg {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (htf : H.CliqueFree 3) :
    2 * (∑ u : α, H.degree u) ≤ (Fintype.card α) ^ 2 := by
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun v => H.degree v) hne
    set N := H.neighborFinset v
    have hsplit : (∑ u : α, H.degree u) = (∑ u ∈ N, H.degree u) + (∑ u ∈ Nᶜ, H.degree u) :=
      (Finset.sum_add_sum_compl N (fun v => H.degree v)).symm
    have hdisj : ∀ u ∈ N, Disjoint (H.neighborFinset u) N := by
      intro u hu
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [SimpleGraph.mem_neighborFinset] at hu hwu hwv
      exact htf {v, u, w} (isNClique3_triple hu hwu hwv)
    have hle1 : ∀ u ∈ N, H.degree u ≤ Fintype.card α - N.card := by
      intro u hu
      have hsub : H.neighborFinset u ⊆ Nᶜ := Finset.subset_compl_iff_disjoint_right.mpr (hdisj u hu)
      calc H.degree u = (H.neighborFinset u).card := rfl
        _ ≤ Nᶜ.card := Finset.card_le_card hsub
        _ = Fintype.card α - N.card := Finset.card_compl N
    have hsum1 : (∑ u ∈ N, H.degree u) ≤ N.card * (Fintype.card α - N.card) := by
      calc (∑ u ∈ N, H.degree u) ≤ ∑ _u ∈ N, (Fintype.card α - N.card) := Finset.sum_le_sum hle1
        _ = N.card * (Fintype.card α - N.card) := by simp
    have hsum2 : (∑ u ∈ Nᶜ, H.degree u) ≤ (Fintype.card α - N.card) * N.card := by
      calc (∑ u ∈ Nᶜ, H.degree u) ≤ ∑ _u ∈ Nᶜ, N.card := Finset.sum_le_sum fun u _ => hvmax u (Finset.mem_univ u)
        _ = Nᶜ.card * N.card := by simp
        _ = (Fintype.card α - N.card) * N.card := by rw [Finset.card_compl]
    have hNle : N.card ≤ Fintype.card α := Finset.card_le_univ N
    have hbound : 2 * (∑ u : α, H.degree u) ≤ 4 * (N.card * (Fintype.card α - N.card)) := by
      rw [hsplit]
      have hcomm : (Fintype.card α - N.card) * N.card = N.card * (Fintype.card α - N.card) := Nat.mul_comm _ _
      omega
    have hquad : 4 * (N.card * (Fintype.card α - N.card)) ≤ (Fintype.card α) ^ 2 := by
      zify [hNle]
      nlinarith [sq_nonneg ((2 : ℤ) * (N.card : ℤ) - (Fintype.card α : ℤ))]
    exact hbound.trans hquad
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : Fintype.card α = 0 := by rw [← Finset.card_univ, hne, Finset.card_empty]
    have hs : (∑ u : α, H.degree u) = 0 := by
      change (∑ u ∈ (Finset.univ : Finset α), H.degree u) = 0
      rw [hne, Finset.sum_empty]
    omega

-- 3. Irreducible triangle-neighborhood property for a triangle-free graph H:
--    No two vertex-disjoint edges e1, e2 and two vertices c1, c2 cover all remaining edges of H.
private def No2Edge2VC {α : Type} (H : SimpleGraph α) : Prop :=
  ∀ x1 y1 x2 y2 c1 c2 : α,
    H.Adj x1 y1 → H.Adj x2 y2 →
    x1 ≠ x2 → x1 ≠ y2 → y1 ≠ x2 → y1 ≠ y2 →
    ∃ p q : α, H.Adj p q ∧
      s(p, q) ≠ s(x1, y1) ∧ s(p, q) ≠ s(x2, y2) ∧
      p ≠ c1 ∧ p ≠ c2 ∧ q ≠ c1 ∧ q ≠ c2

private lemma nbhd_struct_6 {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (htf : H.CliqueFree 3) (hmin : ∀ x : α, 2 ≤ H.degree x) (hno : No2Edge2VC H) :
    6 ≤ Fintype.card α ∧
    (Fintype.card α = 6 →
      ∃ A1 A2 : Finset α, Disjoint A1 A2 ∧ A1.card = 3 ∧ A2.card = 3 ∧
        (∀ x ∈ A1, ∀ y ∈ A1, ¬ H.Adj x y) ∧
        (∀ x ∈ A2, ∀ y ∈ A2, ¬ H.Adj x y) ∧
        16 ≤ ∑ x : α, H.degree x) := by
  -- Helper: cannot have 2 vertices {u, w} hitting EVERY edge of H!
  have hnot_vc2 : ∀ u w : α, u ≠ w → (∀ p q : α, H.Adj p q → p = u ∨ p = w ∨ q = u ∨ q = w) → False := by
    intro u w huw hcov
    have hu2 : 1 < (H.neighborFinset u).card := by have := hmin u; exact Nat.lt_of_lt_of_le (by omega) this
    have hw2 : 1 < (H.neighborFinset w).card := by have := hmin w; exact Nat.lt_of_lt_of_le (by omega) this
    -- Pick b1 ∈ N(u) \ {w}
    obtain ⟨b1, hb1, hb1w⟩ : ∃ b1 ∈ H.neighborFinset u, b1 ≠ w := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hu2
      by_cases haw : a = w
      · exact ⟨b, hb, fun h => hab (haw.trans h.symm)⟩
      · exact ⟨a, ha, haw⟩
    have hub1 : H.Adj u b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hb1
    have hb1u : b1 ≠ u := (H.ne_of_adj hub1).symm
    -- Pick b2 ∈ N(w) \ {u, b1}: since htf, u and b1 cannot BOTH be in N(w)!
    obtain ⟨b2, hb2, hb2u, hb2b1⟩ : ∃ b2 ∈ H.neighborFinset w, b2 ≠ u ∧ b2 ≠ b1 := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hw2
      by_cases h1 : a ≠ u ∧ a ≠ b1
      · exact ⟨a, ha, h1.1, h1.2⟩
      · by_cases h2 : b ≠ u ∧ b ≠ b1
        · exact ⟨b, hb, h2.1, h2.2⟩
        · exfalso
          have haw : H.Adj w a := (SimpleGraph.mem_neighborFinset _ _ _).mp ha
          have hbw : H.Adj w b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
          have hba_eq : (a = u ∧ b = b1) ∨ (a = b1 ∧ b = u) := by
            push Not at h1 h2
            by_cases hau : a = u
            · left; exact ⟨hau, h2 (fun hbu => hab (hau.trans hbu.symm))⟩
            · right; exact ⟨h1 hau, by by_contra hbu; exact hab ((h1 hau).trans (h2 hbu).symm)⟩
          rcases hba_eq with ⟨hau, hbb1⟩ | ⟨hab1, hbu⟩
          · exact htf {u, w, b1} (isNClique3_triple (hau ▸ haw).symm (hbb1 ▸ hbw) hub1)
          · exact htf {u, w, b1} (isNClique3_triple (hbu ▸ hbw).symm (hab1 ▸ haw) hub1)
    have hwb2 : H.Adj w b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hb2
    have hb2w : b2 ≠ w := (H.ne_of_adj hwb2).symm
    obtain ⟨p, q, hpq, _, _, hpu, hpw, hqu, hqw⟩ :=
      hno u b1 w b2 u w hub1 hwb2 huw hb2u.symm hb1w hb2b1.symm
    rcases hcov p q hpq with rfl | rfl | rfl | rfl <;> contradiction
  -- Pick a vertex u of maximum degree Δ!
  obtain ⟨u, _, humax⟩ := Finset.exists_max_image Finset.univ (fun v => H.degree v) Finset.univ_nonempty
  set Δ := H.degree u
  have hΔ2 : 2 ≤ Δ := hmin u
  have hNu_ind : ∀ x ∈ H.neighborFinset u, ∀ y ∈ H.neighborFinset u, ¬ H.Adj x y := by
    intro x hx y hy hxy
    rw [SimpleGraph.mem_neighborFinset] at hx hy
    exact htf {u, x, y} (isNClique3_triple hx hxy hy)
  -- Notice |α| ≥ 4 always (pick any edge u - v: N(u) and N(v) disjoint, each size ≥ 2)
  have hcard_ge4 : 4 ≤ Fintype.card α := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset u).card)
    have huv : H.Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    have hdisj : Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
      rw [Finset.disjoint_left]; intro w hwu hwv
      rw [SimpleGraph.mem_neighborFinset] at hwu hwv
      exact htf {u, v, w} (isNClique3_triple huv hwv hwu)
    have hle := Finset.card_le_univ (H.neighborFinset u ∪ H.neighborFinset v)
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have h1 := hmin u; have h2 := hmin v
    rw [← H.card_neighborFinset_eq_degree] at h1 h2
    omega
  -- Also |α| \ N(u) has size ≥ 3! (If size ≤ 2, since u ∈ (N(u))ᶜ and N(u) is independent, (N(u))ᶜ covers all edges!)
  have hcompl_ge3 : 3 ≤ (H.neighborFinset u)ᶜ.card := by
    by_contra hlt
    have hle2 : (H.neighborFinset u)ᶜ.card ≤ 2 := by omega
    have hu_in : u ∈ (H.neighborFinset u)ᶜ := by simp [SimpleGraph.mem_neighborFinset]
    have hle1 : ((H.neighborFinset u)ᶜ.erase u).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hu_in]; omega
    -- Either empty (all other vertices in N(u) => every x ∈ N(u) has deg ≤ 1) or singleton {w}!
    by_cases hem : ((H.neighborFinset u)ᶜ.erase u).Nonempty
    · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 (Finset.card_pos.mpr hem))
      have hw_mem : w ∈ (H.neighborFinset u)ᶜ.erase u := by rw [hw_eq]; simp
      have hwu : w ≠ u := (Finset.mem_erase.mp hw_mem).1
      apply hnot_vc2 u w hwu.symm
      intro p q hpq
      by_contra hnot
      push Not at hnot
      obtain ⟨hpu, hpw, hqu, hqw⟩ := hnot
      have hpN : p ∈ H.neighborFinset u := by
        by_contra hpc
        have h1 : p ∈ (H.neighborFinset u)ᶜ.erase u := Finset.mem_erase.mpr ⟨hpu, Finset.mem_compl.mpr hpc⟩
        rw [hw_eq, Finset.mem_singleton] at h1; exact hpw h1
      have hqN : q ∈ H.neighborFinset u := by
        by_contra hqc
        have h1 : q ∈ (H.neighborFinset u)ᶜ.erase u := Finset.mem_erase.mpr ⟨hqu, Finset.mem_compl.mpr hqc⟩
        rw [hw_eq, Finset.mem_singleton] at h1; exact hqw h1
      exact hNu_ind p hpN q hqN hpq
    · rw [Finset.not_nonempty_iff_eq_empty] at hem
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset u).card)
      have hsub : H.neighborFinset x ⊆ {u} := by
        intro y hy
        rw [Finset.mem_singleton]
        by_contra hyu
        have hyN : y ∈ H.neighborFinset u := by
          by_contra hyc
          have : y ∈ (H.neighborFinset u)ᶜ.erase u := Finset.mem_erase.mpr ⟨hyu, Finset.mem_compl.mpr hyc⟩
          rw [hem] at this; exact Finset.notMem_empty y this
        exact hNu_ind x hx y hyN ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
      have h1 := hmin x
      have h2 : (H.neighborFinset x).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      rw [← H.card_neighborFinset_eq_degree] at h1
      omega
  -- Notice: if Δ = 2, EVERY vertex has degree 2, so H is a disjoint union of cycles (each length ≥ 4 since htf!).
  -- On |α| ≤ 6 with Δ = 2: MUST be C_4, C_5, or C_6 — ALL THREE fail No2Edge2VC!
  have hnot_deg2_le6 : Fintype.card α ≤ 6 → Δ = 2 → False := by
    intro hle6 hΔeq2
    have hreg : ∀ x : α, H.degree x = 2 := fun x => Nat.le_antisymm (by have := humax x (Finset.mem_univ x); omega) (hmin x)
    -- Walk along a 2-regular triangle-free graph from u!
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; omega : 0 < (H.neighborFinset u).card)
    have huv0 : H.Adj u v0 := (SimpleGraph.mem_neighborFinset _ _ _).mp hv0
    have hdeg_ex : ∀ x y : α, H.Adj x y → ∃ z : α, H.Adj y z ∧ z ≠ x ∧ H.neighborFinset y = {x, z} := by
      intro x y hxy
      have hcard2 : (H.neighborFinset y).card = 2 := by rw [H.card_neighborFinset_eq_degree]; exact hreg y
      have hxmem : x ∈ H.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
      have he1 : ((H.neighborFinset y).erase x).card = 1 := by rw [Finset.card_erase_of_mem hxmem, hcard2]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp he1
      have hzmem : z ∈ (H.neighborFinset y).erase x := by rw [hz_eq]; simp
      obtain ⟨hzx, hzy⟩ := Finset.mem_erase.mp hzmem
      refine ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mp hzy, hzx, ?_⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hwx : w = x
      · subst hwx; simp [hxmem]
      · constructor
        · intro hw
          have : w ∈ (H.neighborFinset y).erase x := Finset.mem_erase.mpr ⟨hwx, hw⟩
          rw [hz_eq, Finset.mem_singleton] at this; exact Or.inr this
        · rintro (rfl | rfl)
          · exact hxmem
          · exact hzy
    obtain ⟨v1, hv01, hv1u, hNv0⟩ := hdeg_ex u v0 huv0
    obtain ⟨v2, hv12, hv2v0, hNv1⟩ := hdeg_ex v0 v1 hv01
    have hv1_ne_v0 : v1 ≠ v0 := (H.ne_of_adj hv01).symm
    have hv0_ne_u : v0 ≠ u := (H.ne_of_adj huv0).symm
    have hv2_ne_v1 : v2 ≠ v1 := (H.ne_of_adj hv12).symm
    have hnot_u_v1 : ¬ H.Adj u v1 := fun h => htf {u, v0, v1} (isNClique3_triple huv0 hv01 h)
    have hv2_ne_u : v2 ≠ u := fun h => hnot_u_v1 (h ▸ hv12.symm)
    -- Also the OTHER neighbor of u is v_prev ≠ v0, v1!
    obtain ⟨vp, huvp, hvp0, hNu⟩ := hdeg_ex v0 u huv0.symm
    have hvp_ne_u : vp ≠ u := (H.ne_of_adj huvp).symm
    have hvp_ne_v1 : vp ≠ v1 := fun h => hnot_u_v1 (h ▸ huvp)
    -- Case 1: vp = v2 (4-cycle u - v0 - v1 - v2 - u)!
    by_cases hc4 : vp = v2
    · subst hc4
      -- Every vertex in {u, v0, v1, vp} has both neighbors inside {u, v0, v1, vp}, so ANY remaining vertices
      -- would have ≤ 2 vertices total (since |α| ≤ 6), impossible since δ = 2 and loopless (need ≥ 3)!
      have hall : ∀ x : α, x ∈ ({u, v0, v1, vp} : Finset α) := by
        intro x; by_contra hx
        have hsub : H.neighborFinset x ⊆ (Finset.univ \ ({u, v0, v1, vp} : Finset α)).erase x := by
          intro y hy
          have hxy : H.Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          refine Finset.mem_erase.mpr ⟨(H.ne_of_adj hxy).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (hyu | hyv0 | hyv1 | hyvp)
          · rw [hyu] at hxy
            have : x ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
            rw [hNu] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h <;> exact hx (by rw [h]; simp)
          · rw [hyv0] at hxy
            have : x ∈ H.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
            rw [hNv0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h <;> exact hx (by rw [h]; simp)
          · rw [hyv1] at hxy
            have : x ∈ H.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
            rw [hNv1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h <;> exact hx (by rw [h]; simp)
          · rw [hyvp] at hxy
            have hNvp : H.neighborFinset vp = {u, v1} := by
              have hsub2 : ({u, v1} : Finset α) ⊆ H.neighborFinset vp := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [SimpleGraph.mem_neighborFinset]
                rcases hz with hz | hz <;> rw [hz]
                · exact huvp.symm
                · exact hv12.symm
              exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [H.card_neighborFinset_eq_degree, hreg vp, Finset.card_pair hv1u.symm])).symm
            have : x ∈ H.neighborFinset vp := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
            rw [hNvp] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h <;> exact hx (by rw [h]; simp)
        have h4 : ({u, v0, v1, vp} : Finset α).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hv0_ne_u.symm, hv1u.symm, hvp_ne_u.symm]),
            Finset.card_insert_of_notMem (by simp [hv1_ne_v0.symm, hvp0.symm]),
            Finset.card_insert_of_notMem (by simp [hvp_ne_v1.symm]), Finset.card_singleton]
        have hrem : ((Finset.univ \ ({u, v0, v1, vp} : Finset α)).erase x).card ≤ 1 := by
          have hx_in : x ∈ Finset.univ \ ({u, v0, v1, vp} : Finset α) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
          rw [Finset.card_erase_of_mem hx_in, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h4]
          omega
        have := Finset.card_le_card hsub
        have h2 := hreg x
        rw [← H.card_neighborFinset_eq_degree] at h2
        omega
      -- Every edge of H = C_4 is hit by {u, v1}!
      apply hnot_vc2 u v1 hv1u.symm
      intro p q hpq
      have hp := hall p; have hq := hall q
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with hp | hp | hp | hp <;> rw [hp] at hpq ⊢
      · exact Or.inl rfl
      · rcases hq with hq | hq | hq | hq <;> rw [hq] at hpq ⊢
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hpq (H.loopless.irrefl _)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso
          have : vp ∈ H.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq
          rw [hNv0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact hvp_ne_u h
          · exact hvp_ne_v1 h
      · exact Or.inr (Or.inl rfl)
      · rcases hq with hq | hq | hq | hq <;> rw [hq] at hpq ⊢
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exfalso
          have : vp ∈ H.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq.symm
          rw [hNv0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact hvp_ne_u h
          · exact hvp_ne_v1 h
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hpq (H.loopless.irrefl _)
    · -- Case 2: vp ≠ v2! So u, v0, v1, v2, vp are 5 DISTINCT vertices!
      -- Check if H.Adj v2 vp (C_5) or there is a 6th vertex w (C_6)!
      by_cases hc5 : H.Adj v2 vp
      · -- 5-cycle u - v0 - v1 - v2 - vp - u!
        -- No 6th vertex can exist (would have deg = 0 since |α| ≤ 6)!
        have hNvp : H.neighborFinset vp = {u, v2} := by
          have hsub : ({u, v2} : Finset α) ⊆ H.neighborFinset vp := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl; exact huvp.symm; exact hc5.symm
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree, hreg vp, Finset.card_pair hv2_ne_u.symm])).symm
        have hNv2 : H.neighborFinset v2 = {v1, vp} := by
          have hsub : ({v1, vp} : Finset α) ⊆ H.neighborFinset v2 := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl; exact hv12.symm; exact hc5
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree, hreg v2, Finset.card_pair hvp_ne_v1.symm])).symm
        have hall : ∀ x : α, x ∈ ({u, v0, v1, v2, vp} : Finset α) := by
          intro x; by_contra hx
          have hsub : H.neighborFinset x ⊆ (Finset.univ \ ({u, v0, v1, v2, vp} : Finset α)).erase x := by
            intro y hy
            have hxy : H.Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
            refine Finset.mem_erase.mpr ⟨(H.ne_of_adj hxy).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (hy | hy | hy | hy | hy) <;> rw [hy] at hxy
            · have : x ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
              rw [hNu] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h <;> exact hx (by rw [h]; simp)
            · have : x ∈ H.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
              rw [hNv0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h <;> exact hx (by rw [h]; simp)
            · have : x ∈ H.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
              rw [hNv1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h <;> exact hx (by rw [h]; simp)
            · have : x ∈ H.neighborFinset v2 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
              rw [hNv2] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h <;> exact hx (by rw [h]; simp)
            · have : x ∈ H.neighborFinset vp := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy.symm
              rw [hNvp] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h <;> exact hx (by rw [h]; simp)
          have h5 : ({u, v0, v1, v2, vp} : Finset α).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hv0_ne_u.symm, hv1u.symm, hv2_ne_u.symm, hvp_ne_u.symm]),
              Finset.card_insert_of_notMem (by simp [hv1_ne_v0.symm, hv2v0.symm, hvp0.symm]),
              Finset.card_insert_of_notMem (by simp [hv2_ne_v1.symm, hvp_ne_v1.symm]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hc4]), Finset.card_singleton]
          have hrem : ((Finset.univ \ ({u, v0, v1, v2, vp} : Finset α)).erase x).card = 0 := by
            have hx_in : x ∈ Finset.univ \ ({u, v0, v1, v2, vp} : Finset α) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
            rw [Finset.card_erase_of_mem hx_in, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h5]
            omega
          have := Finset.card_le_card hsub
          have h2 := hreg x; rw [← H.card_neighborFinset_eq_degree] at h2; omega
        -- For C_5: take e1 = (u, v0), e2 = (v1, v2), cover = {v1, vp}!
        obtain ⟨p, q, hpq, hne1, hne2, hp1, hpp, hq1, hqp⟩ :=
          hno u v0 v1 v2 v1 vp huv0 hv12 hv1u.symm hv2_ne_u.symm hv1_ne_v0.symm hv2v0.symm
        have hp := hall p; have hq := hall q
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        -- p, q ∈ {u, v0, v2}!
        rcases hp with hp | hp | hp | hp | hp
        · rw [hp] at hpq hne1
          have : q ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq
          rw [hNu] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hq | hq
          · exact hne1 (by rw [hq])
          · exact hqp hq
        · rw [hp] at hpq hne1
          have : q ∈ H.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq
          rw [hNv0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hq | hq
          · exact hne1 (by rw [hq, Sym2.eq_swap])
          · exact hq1 hq
        · exact hp1 hp
        · rw [hp] at hpq
          have : q ∈ H.neighborFinset v2 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq
          rw [hNv2] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hq | hq
          · exact hq1 hq
          · exact hqp hq
        · exact hpp hp
      · -- 6th vertex v3 = other neighbor of v2!
        obtain ⟨v3, hv23, hv31, hNv2⟩ := hdeg_ex v1 v2 hv12
        have hv3_ne_v2 : v3 ≠ v2 := (H.ne_of_adj hv23).symm
        have hv3_ne_u : v3 ≠ u := by
          intro h; subst h
          have : v2 ∈ H.neighborFinset v3 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hv23.symm
          rw [hNu] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h1 | h1
          · exact hv2v0 h1
          · exact hc4 h1.symm
        have hv3_ne_v0 : v3 ≠ v0 := by
          intro h; subst h
          have : v2 ∈ H.neighborFinset v3 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hv23.symm
          rw [hNv0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h1 | h1
          · exact hv2_ne_u h1
          · exact hv2_ne_v1 h1
        have hv3_ne_vp : v3 ≠ vp := fun h => hc5 (h ▸ hv23)
        -- Now {u, v0, v1, v2, v3, vp} has card 6 = |α|!
        have h6 : ({u, v0, v1, v2, v3, vp} : Finset α).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [hv0_ne_u.symm, hv1u.symm, hv2_ne_u.symm, hv3_ne_u.symm, hvp_ne_u.symm]),
            Finset.card_insert_of_notMem (by simp [hv1_ne_v0.symm, hv2v0.symm, hv3_ne_v0.symm, hvp0.symm]),
            Finset.card_insert_of_notMem (by simp [hv2_ne_v1.symm, hv31.symm, hvp_ne_v1.symm]),
            Finset.card_insert_of_notMem (by simp [hv3_ne_v2.symm, Ne.symm hc4]),
            Finset.card_insert_of_notMem (by simp [hv3_ne_vp]), Finset.card_singleton]
        have hall : ∀ x : α, x ∈ ({u, v0, v1, v2, v3, vp} : Finset α) := by
          have h6_le := Finset.card_le_univ ({u, v0, v1, v2, v3, vp} : Finset α)
          have heq : ({u, v0, v1, v2, v3, vp} : Finset α) = Finset.univ :=
            Finset.eq_univ_of_card _ (by omega)
          intro x; rw [heq]; exact Finset.mem_univ x
        -- Other neighbor of vp MUST be v3!
        obtain ⟨z, hvpz, hzu, hNvp⟩ := hdeg_ex u vp huvp
        have hz_eq : z = v3 := by
          have hz := hall z
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz | hz | hz
          · exact absurd hz hzu
          · exfalso; rw [hz] at hvpz
            have : vp ∈ H.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvpz.symm
            rw [hNv0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h; exact hvp_ne_u h; exact hvp_ne_v1 h
          · exfalso; rw [hz] at hvpz
            have : vp ∈ H.neighborFinset v1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvpz.symm
            rw [hNv1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h; exact hvp0 h; exact hc4 h
          · rw [hz] at hvpz; exact absurd hvpz.symm hc5
          · exact hz
          · rw [hz] at hvpz; exact absurd hvpz (H.loopless.irrefl _)
        subst z
        have hNv3 : H.neighborFinset v3 = {v2, vp} := by
          have hsub : ({v2, vp} : Finset α) ⊆ H.neighborFinset v3 := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [SimpleGraph.mem_neighborFinset]
            rcases hw with rfl | rfl; exact hv23.symm; exact hvpz.symm
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree, hreg v3, Finset.card_pair (Ne.symm hc4)])).symm
        -- For C_6 (u-v0-v1-v2-v3-vp-u): take e1 = (u, v0), e2 = (v2, v3), cover = {v1, vp}!
        obtain ⟨p, q, hpq, hne1, hne2, hp1, hpp, hq1, hqp⟩ :=
          hno u v0 v2 v3 v1 vp huv0 hv23 hv2_ne_u.symm hv3_ne_u.symm hv2v0.symm hv3_ne_v0.symm
        have hp := hall p
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hp | hp | hp | hp | hp | hp
        · rw [hp] at hpq hne1
          have : q ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq
          rw [hNu] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hq | hq; exact hne1 (by rw [hq]); exact hqp hq
        · rw [hp] at hpq hne1
          have : q ∈ H.neighborFinset v0 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq
          rw [hNv0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hq | hq; exact hne1 (by rw [hq, Sym2.eq_swap]); exact hq1 hq
        · exact hp1 hp
        · rw [hp] at hpq hne2
          have : q ∈ H.neighborFinset v2 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq
          rw [hNv2] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hq | hq; exact hq1 hq; exact hne2 (by rw [hq])
        · rw [hp] at hpq hne2
          have : q ∈ H.neighborFinset v3 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpq
          rw [hNv3] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hq | hq; exact hne2 (by rw [hq, Sym2.eq_swap]); exact hqp hq
        · exact hpp hp
  -- From hcompl_ge3: |α| = Δ + |(N u)ᶜ| ≥ Δ + 3!
  have hcard_eq : Fintype.card α = Δ + (H.neighborFinset u)ᶜ.card := by
    have := Finset.card_add_card_compl (H.neighborFinset u)
    rw [H.card_neighborFinset_eq_degree] at this
    omega
  -- If |α| ≤ 5: since hcompl_ge3 (≥ 3), Δ ≤ 2, so Δ = 2, contradicting hnot_deg2_le6!
  have hge6 : 6 ≤ Fintype.card α := by
    by_contra hlt
    have hΔle2 : Δ ≤ 2 := by omega
    exact hnot_deg2_le6 (by omega) (by omega)
  refine ⟨hge6, fun hcard6 => ?_⟩
  -- Now |α| = 6! Since Δ ≥ 3 (by hnot_deg2_le6) and |(N u)ᶜ| ≥ 3, Δ = 3 and |(N u)ᶜ| = 3!
  have hΔ3 : Δ = 3 := by
    by_contra hne
    have hΔ2' : Δ = 2 := by omega
    exact hnot_deg2_le6 (by omega) hΔ2'
  set A2 := H.neighborFinset u
  set A1 := A2ᶜ
  have hA2_card : A2.card = 3 := by rw [H.card_neighborFinset_eq_degree]; exact hΔ3
  have hA1_card : A1.card = 3 := by omega
  have hdisj : Disjoint A1 A2 := disjoint_compl_left
  -- Show A1 is independent!
  have hA1_ind : ∀ x ∈ A1, ∀ y ∈ A1, ¬ H.Adj x y := by
    intro v hv w hw hvw
    have hu_in : u ∈ A1 := by simp [A1, A2, SimpleGraph.mem_neighborFinset]
    have hvu : v ≠ u := by
      intro h; subst h
      exact (Finset.mem_compl.mp hw) ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvw)
    have hwu : w ≠ u := by
      intro h; subst h
      exact (Finset.mem_compl.mp hv) ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvw.symm)
    have hvw_ne : v ≠ w := H.ne_of_adj hvw
    have hA1_eq : A1 = {u, v, w} := by
      have hsub : ({u, v, w} : Finset α) ⊆ A1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exact hu_in; exact hv; exact hw
      have hc3 : ({u, v, w} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hvu.symm, hwu.symm]),
          Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    -- N(v) ∩ A2 and N(w) ∩ A2 are DISJOINT subsets of A2 (size 3)!
    have hdisj_vw : Disjoint (H.neighborFinset v ∩ A2) (H.neighborFinset w ∩ A2) := by
      rw [Finset.disjoint_left]; intro z hzv hzw
      have hz1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hzv).1
      have hz2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hzw).1
      exact htf {v, w, z} (isNClique3_triple hvw hz2 hz1)
    have hsum_le3 : (H.neighborFinset v ∩ A2).card + (H.neighborFinset w ∩ A2).card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj_vw]
      exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by omega)
    -- Every neighbor of v (other than w) is in A2 (since v not adj u)!
    have hNv_sub : (H.neighborFinset v).erase w ⊆ H.neighborFinset v ∩ A2 := by
      intro z hz; obtain ⟨hzw, hzv⟩ := Finset.mem_erase.mp hz
      refine Finset.mem_inter.mpr ⟨hzv, ?_⟩
      by_contra hzA1
      have hz1 : z ∈ A1 := Finset.mem_compl.mpr hzA1
      rw [hA1_eq] at hz1; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with hz1 | hz1 | hz1
      · rw [hz1] at hzv
        exact (Finset.mem_compl.mp hv) ((SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hzv).symm)
      · rw [hz1] at hzv; exact H.loopless.irrefl v ((SimpleGraph.mem_neighborFinset _ _ _).mp hzv)
      · exact hzw hz1
    have hNw_sub : (H.neighborFinset w).erase v ⊆ H.neighborFinset w ∩ A2 := by
      intro z hz; obtain ⟨hzv, hzw⟩ := Finset.mem_erase.mp hz
      refine Finset.mem_inter.mpr ⟨hzw, ?_⟩
      by_contra hzA1
      have hz1 : z ∈ A1 := Finset.mem_compl.mpr hzA1
      rw [hA1_eq] at hz1; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with hz1 | hz1 | hz1
      · rw [hz1] at hzw
        exact (Finset.mem_compl.mp hw) ((SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hzw).symm)
      · exact hzv hz1
      · rw [hz1] at hzw; exact H.loopless.irrefl w ((SimpleGraph.mem_neighborFinset _ _ _).mp hzw)
    have hv_ge1 : 1 ≤ (H.neighborFinset v ∩ A2).card := by
      have h1 := hmin v; rw [← H.card_neighborFinset_eq_degree] at h1
      have h2 := Finset.card_le_card hNv_sub
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvw)] at h2; omega
    have hw_ge1 : 1 ≤ (H.neighborFinset w ∩ A2).card := by
      have h1 := hmin w; rw [← H.card_neighborFinset_eq_degree] at h1
      have h2 := Finset.card_le_card hNw_sub
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvw.symm)] at h2; omega
    -- WLOG one of v, w (call it v', the other w') has |N(v') ∩ A2| = 1!
    have hdeg1_ex : ∃ v' w' : α, v' ∈ A1 ∧ w' ∈ A1 ∧ v' ≠ u ∧ w' ≠ u ∧ H.Adj v' w' ∧
        A1 = {u, v', w'} ∧ (H.neighborFinset v' ∩ A2).card = 1 := by
      by_cases h1 : (H.neighborFinset v ∩ A2).card = 1
      · exact ⟨v, w, hv, hw, hvu, hwu, hvw, hA1_eq, h1⟩
      · refine ⟨w, v, hw, hv, hwu, hvu, hvw.symm, ?_, by omega⟩
        rw [hA1_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    obtain ⟨v', w', hv', hw', hv'u, hw'u, hv'w', hA1_eq', hcard1⟩ := hdeg1_ex
    obtain ⟨b1, hb1_eq⟩ := Finset.card_eq_one.mp hcard1
    have hb1_mem : b1 ∈ H.neighborFinset v' ∩ A2 := by rw [hb1_eq]; simp
    have hv'b1 : H.Adj v' b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hb1_mem).1
    have hb1A2 : b1 ∈ A2 := (Finset.mem_inter.mp hb1_mem).2
    -- Pick b2 ∈ A2 \ {b1} (since |A2| = 3)!
    have hb2_ex : (A2.erase b1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb1A2, hA2_card]; omega)
    obtain ⟨b2, hb2_mem⟩ := hb2_ex
    obtain ⟨hb2b1, hb2A2⟩ := Finset.mem_erase.mp hb2_mem
    have hub2 : H.Adj u b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hb2A2
    have hb1_ne_u : b1 ≠ u := fun h => (Finset.mem_compl.mp hu_in) (h ▸ hb1A2)
    have hb2_ne_v' : b2 ≠ v' := fun h => (Finset.mem_compl.mp hv') (h ▸ hb2A2)
    have hb1_ne_v' : b1 ≠ v' := (H.ne_of_adj hv'b1).symm
    have hb2_ne_u : b2 ≠ u := (H.ne_of_adj hub2).symm
    -- Apply No2Edge2VC with e1 = (v', b1), e2 = (u, b2), cover = {u, w'}!
    obtain ⟨p, q, hpq, hne1, _, hpu, hpw', hqu, hqw'⟩ :=
      hno v' b1 u b2 u w' hv'b1 hub2 hv'u hb2_ne_v'.symm hb1_ne_u hb2b1.symm
    -- Since A2 is independent and p, q ∉ {u, w'}, neither p nor q can both be in A2,
    -- so one of p, q must be in A1 \ {u, w'} = {v'} and the other in A2!
    have hmem_v' : ∀ z : α, z ∈ A1 → z ≠ u → z ≠ w' → z = v' := by
      intro z hz hzu hzw'; rw [hA1_eq'] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exact absurd rfl hzu; rfl; exact absurd rfl hzw'
    by_cases hpA2 : p ∈ A2
    · by_cases hqA2 : q ∈ A2
      · exact hNu_ind p hpA2 q hqA2 hpq
      · have hq_eq : q = v' := hmem_v' q (Finset.mem_compl.mpr hqA2) hqu hqw'
        rw [hq_eq] at hpq hne1
        have hp_in : p ∈ H.neighborFinset v' ∩ A2 := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hpq.symm, hpA2⟩
        rw [hb1_eq, Finset.mem_singleton] at hp_in
        exact hne1 (by rw [hp_in, Sym2.eq_swap])
    · have hp_eq : p = v' := hmem_v' p (Finset.mem_compl.mpr hpA2) hpu hpw'
      rw [hp_eq] at hpq hne1
      by_cases hqA2 : q ∈ A2
      · have hq_in : q ∈ H.neighborFinset v' ∩ A2 := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hpq, hqA2⟩
        rw [hb1_eq, Finset.mem_singleton] at hq_in
        exact hne1 (by rw [hq_in])
      · have hq_eq : q = v' := hmem_v' q (Finset.mem_compl.mpr hqA2) hqu hqw'
        rw [hq_eq] at hpq; exact H.loopless.irrefl v' hpq
  -- Now H is bipartite between A1 (size 3) and A2 (size 3)! Show ∑ deg ≥ 16 (i.e. ∑_{x ∈ A1} deg(x) ≥ 8)!
  refine ⟨A1, A2, hdisj, hA1_card, hA2_card, hA1_ind, hNu_ind, ?_⟩
  have hsum_eq : (∑ x : α, H.degree x) = 2 * (∑ x ∈ A1, H.degree x) := by
    have hsplit : (∑ x : α, H.degree x) = (∑ x ∈ A1, H.degree x) + (∑ x ∈ A2, H.degree x) := by
      have := Finset.sum_add_sum_compl A2 (fun v => H.degree v)
      change (∑ x ∈ A2, H.degree x) + (∑ x ∈ A1, H.degree x) = ∑ x : α, H.degree x at this
      omega
    -- Double count edges between A1 and A2:
    have hbip : (∑ x ∈ A1, H.degree x) = (∑ y ∈ A2, H.degree y) := by
      have h1 : ∀ x ∈ A1, H.degree x = ∑ y ∈ A2, if H.Adj x y then 1 else 0 := by
        intro x hx
        have hsub : H.neighborFinset x ⊆ A2 := by
          intro y hy; by_contra hy1
          exact hA1_ind x hx y (Finset.mem_compl.mpr hy1) ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
        have heq : H.neighborFinset x = A2.filter (fun y => H.Adj x y) := by
          ext y; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => ⟨hsub ((SimpleGraph.mem_neighborFinset _ _ _).mpr h), h⟩, fun h => h.2⟩
        rw [← H.card_neighborFinset_eq_degree]
        rw [heq, Finset.card_filter]
      have h2 : ∀ y ∈ A2, H.degree y = ∑ x ∈ A1, if H.Adj x y then 1 else 0 := by
        intro y hy
        have hsub : H.neighborFinset y ⊆ A1 := by
          intro x hx; by_contra hx2
          have hxA2 : x ∈ A2 := by simpa [A1] using hx2
          exact hNu_ind y hy x hxA2 ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)
        have heq : H.neighborFinset y = A1.filter (fun x => H.Adj x y) := by
          ext x; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => ⟨hsub ((SimpleGraph.mem_neighborFinset _ _ _).mpr h), h.symm⟩, fun h => h.2.symm⟩
        rw [← H.card_neighborFinset_eq_degree]
        rw [heq, Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    omega
  -- Prove 8 ≤ ∑_{x ∈ A1} H.degree x!
  suffices h8 : 8 ≤ ∑ x ∈ A1, H.degree x by omega
  by_contra hlt8
  -- Enumerate A1 = {x1, x2, x3} where x1 = u (deg 3), so deg x2 + deg x3 ≤ 4, hence deg x2 = deg x3 = 2!
  have hu_in : u ∈ A1 := by simp [A1, A2, SimpleGraph.mem_neighborFinset]
  have hcard2 : (A1.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu_in, hA1_card]
  obtain ⟨x, y, hxy, herase⟩ := Finset.card_eq_two.mp hcard2
  have hxA1 : x ∈ A1 := Finset.mem_of_mem_erase (by rw [herase]; simp)
  have hyA1 : y ∈ A1 := Finset.mem_of_mem_erase (by rw [herase]; simp)
  have hxu : x ≠ u := (Finset.mem_erase.mp (by rw [herase]; simp)).1
  have hyu : y ≠ u := (Finset.mem_erase.mp (by rw [herase]; simp)).1
  have hA1_eq : A1 = {u, x, y} := by
    rw [← Finset.insert_erase hu_in, herase]
  have hsum_A1 : (∑ z ∈ A1, H.degree z) = H.degree u + H.degree x + H.degree y := by
    rw [hA1_eq, Finset.sum_insert (by simp [hxu.symm, hyu.symm]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]; omega
  have hdx : H.degree x = 2 := by have := hmin x; have := hmin y; omega
  have hdy : H.degree y = 2 := by have := hmin x; have := hmin y; omega
  have hNx_sub : H.neighborFinset x ⊆ A2 := fun z hz => by
    by_contra hc; exact hA1_ind x hxA1 z (Finset.mem_compl.mpr hc) ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
  have hNy_sub : H.neighborFinset y ⊆ A2 := fun z hz => by
    by_contra hc; exact hA1_ind y hyA1 z (Finset.mem_compl.mpr hc) ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
  -- Since |N(x)| = 2, |N(y)| = 2 inside |A2| = 3, N(x) ∩ N(y) is nonempty!
  have hinter_pos : 0 < (H.neighborFinset x ∩ H.neighborFinset y).card := by
    have hun := Finset.card_le_card (Finset.union_subset hNx_sub hNy_sub)
    have hiu := Finset.card_union_add_card_inter (H.neighborFinset x) (H.neighborFinset y)
    rw [← H.card_neighborFinset_eq_degree] at hdx hdy
    omega
  obtain ⟨b1, hb1⟩ := Finset.card_pos.mp hinter_pos
  obtain ⟨hb1x, hb1y⟩ := Finset.mem_inter.mp hb1
  -- Other neighbor b2 of x (≠ b1) and other neighbor b3 of y (≠ b1)!
  obtain ⟨b2, hb2_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hb1x]; exact (by rw [← H.card_neighborFinset_eq_degree] at hdx; omega))
  obtain ⟨b3, hb3_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hb1y]; exact (by rw [← H.card_neighborFinset_eq_degree] at hdy; omega))
  have hb2_mem : b2 ∈ (H.neighborFinset x).erase b1 := by rw [hb2_eq]; simp
  have hb3_mem : b3 ∈ (H.neighborFinset y).erase b1 := by rw [hb3_eq]; simp
  obtain ⟨hb21, hb2x⟩ := Finset.mem_erase.mp hb2_mem
  obtain ⟨hb31, hb3y⟩ := Finset.mem_erase.mp hb3_mem
  have hNx_eq : H.neighborFinset x = {b1, b2} := by rw [← Finset.insert_erase hb1x, hb2_eq]
  have hNy_eq : H.neighborFinset y = {b1, b3} := by rw [← Finset.insert_erase hb1y, hb3_eq]
  by_cases hb23 : b2 = b3
  · -- Then N(x) = N(y) = {b1, b2}, so the 3rd vertex of A2 has degree ≤ 1 (only adj to u)!
    subst hb23
    have hrem : (A2 \ {b1, b2}).Nonempty := Finset.card_pos.mp (by
      have hsub : ({b1, b2} : Finset α) ⊆ A2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hNx_sub hb1x; exact hNx_sub hb2x
      rw [Finset.card_sdiff_of_subset hsub, hA2_card, Finset.card_pair hb21.symm]; omega)
    obtain ⟨b0, hb0⟩ := hrem
    obtain ⟨hb0A2, hb0not⟩ := Finset.mem_sdiff.mp hb0
    have hsub0 : H.neighborFinset b0 ⊆ {u} := by
      intro z hz
      rw [Finset.mem_singleton]
      have hzA1 : z ∈ A1 := by
        by_contra h; exact hNu_ind b0 hb0A2 z (by simpa [A1] using h) ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)
      rw [hA1_eq] at hzA1; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA1
      rcases hzA1 with hzA1 | hzA1 | hzA1
      · exact hzA1
      · exfalso; rw [hzA1] at hz
        have : b0 ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hz).symm
        rw [hNx_eq] at this; exact hb0not this
      · exfalso; rw [hzA1] at hz
        have : b0 ∈ H.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hz).symm
        rw [hNy_eq] at this; exact hb0not this
    have h1 := hmin b0; rw [← H.card_neighborFinset_eq_degree] at h1
    have h2 := (Finset.card_le_card hsub0).trans (by simp : ({u} : Finset α).card ≤ 1)
    omega
  · -- b2 ≠ b3! Apply No2Edge2VC with e1 = (x, b2), e2 = (y, b3), cover = {u, b1}!
    have hxb2 : H.Adj x b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hb2x
    have hyb3 : H.Adj y b3 := (SimpleGraph.mem_neighborFinset _ _ _).mp hb3y
    have hb2A2 : b2 ∈ A2 := hNx_sub hb2x
    have hb3A2 : b3 ∈ A2 := hNy_sub hb3y
    have hxb3 : x ≠ b3 := fun h => (Finset.mem_compl.mp hxA1) (h ▸ hb3A2)
    have hb2y : b2 ≠ y := fun h => (Finset.mem_compl.mp hyA1) (h ▸ hb2A2)
    obtain ⟨p, q, hpq, hne1, hne2, hpu, hpb1, hqu, hqb1⟩ :=
      hno x b2 y b3 u b1 hxb2 hyb3 hxy hxb3 hb2y hb23
    -- One of p, q is in A1 (so ∈ {x, y}), the other in A2!
    have hcheck : ∀ a b : α, a ∈ A1 → b ∈ A2 → H.Adj a b → a ≠ u → b ≠ b1 →
        s(a, b) ≠ s(x, b2) → s(a, b) ≠ s(y, b3) → False := by
      intro a b haA1 _ hab hau hbb1 h1 h2
      rw [hA1_eq] at haA1; simp only [Finset.mem_insert, Finset.mem_singleton] at haA1
      rcases haA1 with haA1 | haA1 | haA1
      · exact hau haA1
      · rw [haA1] at hab h1
        have : b ∈ H.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).mpr hab
        rw [hNx_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hb | hb; exact hbb1 hb; exact h1 (by rw [hb])
      · rw [haA1] at hab h2
        have : b ∈ H.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).mpr hab
        rw [hNy_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hb | hb; exact hbb1 hb; exact h2 (by rw [hb])
    by_cases hpA1 : p ∈ A1
    · have hqA2 : q ∈ A2 := by by_contra h; exact hA1_ind p hpA1 q (Finset.mem_compl.mpr h) hpq
      exact hcheck p q hpA1 hqA2 hpq hpu hqb1 hne1 hne2
    · have hpA2 : p ∈ A2 := by simpa [A1] using hpA1
      have hqA1 : q ∈ A1 := by by_contra h; exact hNu_ind p hpA2 q (by simpa [A1] using h) hpq
      exact hcheck q p hqA1 hpA2 hpq.symm hqu hpb1 (fun h => hne1 (Sym2.eq_swap.trans h)) (fun h => hne2 (Sym2.eq_swap.trans h))

-- 4. Main proof of H1!
theorem main_proof : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1.H1 := by
  classical
  intro V _ _ G k hcard_le10 hfree4 hcore hk
  -- Define triangle-edge subgraph G_T!
  let GT : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ ∃ w : V, G.Adj u w ∧ G.Adj v w
    symm := ⟨fun _ _ ⟨h, w, h1, h2⟩ => ⟨h.symm, w, h2, h1⟩⟩
    loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩
  }
  have hGT_le : GT ≤ G := fun _ _ h => h.1
  -- Set of vertices lying in at least one triangle!
  let VT : Finset V := Finset.univ.filter fun v => ∃ u : V, GT.Adj v u
  by_cases hVT_empty : VT = ∅
  · -- G is already triangle-free!
    refine ⟨∅, by simp, ?_⟩
    intro t ht
    obtain ⟨a, b, c, hab, hbc, hac, hteq⟩ : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ t = {a, b, c} := by
      obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := Finset.card_eq_three.mp ht.2
      exact ⟨a, b, c, (SimpleGraph.deleteEdges_adj.mp (ht.1 (by simp) (by simp) hab_ne)).1,
        (SimpleGraph.deleteEdges_adj.mp (ht.1 (by simp) (by simp) hbc_ne)).1,
        (SimpleGraph.deleteEdges_adj.mp (ht.1 (by simp) (by simp) hac_ne)).1, rfl⟩
    have ha : a ∈ VT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab, c, hac, hbc⟩
    rw [hVT_empty] at ha; exact Finset.notMem_empty a ha
  -- VT is nonempty!
  have hVT_ne : VT.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVT_empty
  -- Helper: every GT-edge lies in ≥ 2 triangles (by P = {t}, X = other 2 edges)!
  have hedge_two_tris : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c →
      ∃ d : V, d ≠ c ∧ G.Adj a d ∧ G.Adj b d := by
    intro a b c hab hbc hac
    let t : Finset V := {a, b, c}
    have ht : G.IsNClique 3 t := isNClique3_triple hab hbc hac
    let X : Finset (Sym2 V) := {s(a, c), s(b, c)}
    have hX : X.card ≤ 2 * ({t} : Finset (Finset V)).card := by
      rw [Finset.card_singleton]; exact (Finset.card_le_two)
    obtain ⟨u, hu_del, t', ht'mem, hinter⟩ := hcore {t} (Finset.singleton_nonempty t) (by simp)
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ht)
      (fun x hx y hy hne => absurd (Finset.mem_singleton.mp hx ▸ Finset.mem_singleton.mp hy ▸ rfl) hne)
      X hX
    rw [Finset.mem_singleton.mp ht'mem] at hinter
    -- Every pair in u is G-adjacent and NOT in X = {s(a, c), s(b, c)}!
    have hnot_ac : ¬ (a ∈ u ∧ c ∈ u) := by
      rintro ⟨hau, hcu⟩
      exact (SimpleGraph.deleteEdges_adj.mp (hu_del.1 hau hcu (G.ne_of_adj hac))).2 (by simp [X])
    have hnot_bc : ¬ (b ∈ u ∧ c ∈ u) := by
      rintro ⟨hbu, hcu⟩
      exact (SimpleGraph.deleteEdges_adj.mp (hu_del.1 hbu hcu (G.ne_of_adj hbc))).2 (by simp [X])
    -- Since |(t ∩ u)| ≥ 2 and t = {a, b, c}, c CANNOT be in u (else neither a nor b is in u, so |t ∩ u| ≤ 1)!
    have hc_not : c ∉ u := by
      intro hcu
      have hsub : t ∩ u ⊆ {c} := by
        intro z hz; obtain ⟨hzt, hzu⟩ := Finset.mem_inter.mp hz
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hzt
        rcases hzt with rfl | rfl | rfl
        · exact absurd ⟨hzu, hcu⟩ hnot_ac
        · exact absurd ⟨hzu, hcu⟩ hnot_bc
        · exact Finset.mem_singleton_self _
      have := (Finset.card_le_card hsub).trans (by simp : ({c} : Finset V).card ≤ 1)
      omega
    have hsub_ab : t ∩ u ⊆ {a, b} := by
      intro z hz; obtain ⟨hzt, hzu⟩ := Finset.mem_inter.mp hz
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hzt
      rcases hzt with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hzu hc_not
    have heq_ab : t ∩ u = {a, b} := Finset.eq_of_subset_of_card_le hsub_ab (by rw [Finset.card_pair (G.ne_of_adj hab)]; omega)
    have hau : a ∈ u := (Finset.mem_inter.mp (heq_ab ▸ Finset.mem_insert_self a {b})).2
    have hbu : b ∈ u := (Finset.mem_inter.mp (heq_ab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    have hrem_pos : 0 < ((u.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj hab).symm, hbu⟩),
        Finset.card_erase_of_mem hau, hu_del.2]; omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hrem_pos
    obtain ⟨hdb, hd2⟩ := Finset.mem_erase.mp hd
    obtain ⟨hda, hdu⟩ := Finset.mem_erase.mp hd2
    exact ⟨d, fun h => hc_not (h ▸ hdu),
      (SimpleGraph.deleteEdges_adj.mp (hu_del.1 hau hdu hda.symm)).1,
      (SimpleGraph.deleteEdges_adj.mp (hu_del.1 hbu hdu hdb.symm)).1⟩
  -- For EVERY v ∈ VT, its GT-neighborhood graph H_v satisfies: triangle-free, δ ≥ 2, No2Edge2VC!
  have hnbhd_props : ∀ v ∈ VT,
      let A := GT.neighborFinset v
      let Hv : SimpleGraph {x : V // x ∈ A} := {
        Adj := fun x y => G.Adj x.1 y.1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩
      }
      Hv.CliqueFree 3 ∧ (∀ x : {x : V // x ∈ A}, 2 ≤ Hv.degree x) ∧ No2Edge2VC Hv ∧ Nonempty {x : V // x ∈ A} := by
    intro v hv A Hv
    have hA_ne : A.Nonempty := by
      obtain ⟨u, huv⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv⟩
    obtain ⟨u0, hu0⟩ := hA_ne
    refine ⟨?_, ?_, ?_, ⟨⟨u0, hu0⟩⟩⟩
    · -- Hv is triangle-free (since G is K4-free!)
      intro t ht
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.2
      have h1 : G.Adj x.1 y.1 := ht.1 (by simp) (by simp) hxy
      have h2 : G.Adj x.1 z.1 := ht.1 (by simp) (by simp) hxz
      have h3 : G.Adj y.1 z.1 := ht.1 (by simp) (by simp) hyz
      have hvx : G.Adj v x.1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp x.2).1
      have hvy : G.Adj v y.1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp y.2).1
      have hvz : G.Adj v z.1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp z.2).1
      exact not_clique4_of_free hfree4 hvx hvy hvz h1 h2 h3
    · -- Every x ∈ A has Hv.degree x ≥ 2!
      intro ⟨x, hx⟩
      obtain ⟨hvx, y, hvy, hxy⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
      obtain ⟨z, hzy, hvz, hxz⟩ := hedge_two_tris v x y hvx hxy hvy
      have hyA : y ∈ A := (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hvy, x, hvx, hxy.symm⟩
      have hzA : z ∈ A := (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hvz, x, hvx, hxz.symm⟩
      have hsub : ({⟨y, hyA⟩, ⟨z, hzA⟩} : Finset {w : V // w ∈ A}) ⊆ Hv.neighborFinset ⟨x, hx⟩ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl; exact hxy; exact hxz
      have hne_yz : (⟨y, hyA⟩ : {w : V // w ∈ A}) ≠ ⟨z, hzA⟩ := fun h => hzy (congrArg Subtype.val h).symm
      rw [← Hv.card_neighborFinset_eq_degree]
      calc 2 = ({⟨y, hyA⟩, ⟨z, hzA⟩} : Finset {w : V // w ∈ A}).card := (Finset.card_pair hne_yz).symm
        _ ≤ (Hv.neighborFinset ⟨x, hx⟩).card := Finset.card_le_card hsub
    · -- No2Edge2VC Hv (from hcore with P.card = 2!)
      intro x1 y1 x2 y2 c1 c2 h1 h2 hx12 hx1y2 hy1x2 hy12
      have hvx1 : G.Adj v x1.1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp x1.2).1
      have hvy1 : G.Adj v y1.1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp y1.2).1
      have hvx2 : G.Adj v x2.1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp x2.2).1
      have hvy2 : G.Adj v y2.1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp y2.2).1
      let t1 : Finset V := {v, x1.1, y1.1}
      let t2 : Finset V := {v, x2.1, y2.1}
      have ht1 : G.IsNClique 3 t1 := isNClique3_triple hvx1 h1 hvy1
      have ht2 : G.IsNClique 3 t2 := isNClique3_triple hvx2 h2 hvy2
      have hne_val : ∀ {a b : {w : V // w ∈ A}}, a ≠ b → a.1 ≠ b.1 := fun h he => h (Subtype.ext he)
      have hinter12 : (t1 ∩ t2).card ≤ 1 := by
        have hsub : t1 ∩ t2 ⊆ {v} := by
          intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
          simp only [t1, t2, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl
          · exact Finset.mem_singleton_self _
          · rcases hz2 with h | h | h
            · exact absurd h (G.ne_of_adj hvx1).symm
            · exact absurd h (hne_val hx12)
            · exact absurd h (hne_val hx1y2)
          · rcases hz2 with h | h | h
            · exact absurd h (G.ne_of_adj hvy1).symm
            · exact absurd h (hne_val hy1x2)
            · exact absurd h (hne_val hy12)
        exact (Finset.card_le_card hsub).trans (by simp)
      have ht12_ne : t1 ≠ t2 := by
        intro h; rw [h, Finset.inter_self, ht2.2] at hinter12; omega
      let P : Finset (Finset V) := {t1, t2}
      have hP2 : P.card = 2 := Finset.card_pair ht12_ne
      let X : Finset (Sym2 V) := {s(x1.1, y1.1), s(x2.1, y2.1), s(v, c1.1), s(v, c2.1)}
      have hX4 : X.card ≤ 2 * P.card := by
        rw [hP2]
        calc X.card ≤ ({s(x2.1, y2.1), s(v, c1.1), s(v, c2.1)} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({s(v, c1.1), s(v, c2.1)} : Finset (Sym2 V)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
          _ = 2 * 2 := rfl
      obtain ⟨u, hu_del, t', ht'mem, hinter⟩ := hcore P (by simp [P]) (by omega)
        (fun t hm => by simp only [P, Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl; exact ht1; exact ht2)
        (fun a ha b hb hne => by
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hne
          · exact hinter12
          · rw [Finset.inter_comm]; exact hinter12
          · exact absurd rfl hne)
        X hX4
      -- Show v ∈ u! (Else u ∩ t' ⊆ {x1, y1} or {x2, y2}, forcing a deleted edge in u!)
      have hv_in_u : v ∈ u := by
        by_contra hv_not
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht'mem
        rcases ht'mem with rfl | rfl
        · have hsub : t1 ∩ u ⊆ {x1.1, y1.1} := by
            intro z hz; obtain ⟨hz1, hzu⟩ := Finset.mem_inter.mp hz
            simp only [t1, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl | rfl; exact absurd hzu hv_not; simp; simp
          have heq : t1 ∩ u = {x1.1, y1.1} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (G.ne_of_adj h1)]; omega)
          have hx1u : x1.1 ∈ u := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self _ _)).2
          have hy1u : y1.1 ∈ u := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
          exact (SimpleGraph.deleteEdges_adj.mp (hu_del.1 hx1u hy1u (G.ne_of_adj h1))).2 (by simp [X])
        · have hsub : t2 ∩ u ⊆ {x2.1, y2.1} := by
            intro z hz; obtain ⟨hz2, hzu⟩ := Finset.mem_inter.mp hz
            simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with rfl | rfl | rfl; exact absurd hzu hv_not; simp; simp
          have heq : t2 ∩ u = {x2.1, y2.1} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (G.ne_of_adj h2)]; omega)
          have hx2u : x2.1 ∈ u := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self _ _)).2
          have hy2u : y2.1 ∈ u := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
          exact (SimpleGraph.deleteEdges_adj.mp (hu_del.1 hx2u hy2u (G.ne_of_adj h2))).2 (by simp [X])
      -- The other 2 vertices p, q of u satisfy G.Adj v p, G.Adj v q, G.Adj p q, so p, q ∈ A!
      have hcard2 : (u.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv_in_u, hu_del.2]
      obtain ⟨p, q, hpq_ne, herase⟩ := Finset.card_eq_two.mp hcard2
      have hpu : p ∈ u := Finset.mem_of_mem_erase (by rw [herase]; simp)
      have hqu : q ∈ u := Finset.mem_of_mem_erase (by rw [herase]; simp)
      have hpv : p ≠ v := (Finset.mem_erase.mp (by rw [herase]; simp)).1
      have hqv : q ≠ v := (Finset.mem_erase.mp (by rw [herase]; simp)).1
      have hvp_del := SimpleGraph.deleteEdges_adj.mp (hu_del.1 hv_in_u hpu hpv.symm)
      have hvq_del := SimpleGraph.deleteEdges_adj.mp (hu_del.1 hv_in_u hqu hqv.symm)
      have hpq_del := SimpleGraph.deleteEdges_adj.mp (hu_del.1 hpu hqu hpq_ne)
      have hpA : p ∈ A := (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hvp_del.1, q, hvq_del.1, hpq_del.1⟩
      have hqA : q ∈ A := (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hvq_del.1, p, hvp_del.1, hpq_del.1.symm⟩
      refine ⟨⟨p, hpA⟩, ⟨q, hqA⟩, hpq_del.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; apply hpq_del.2
        have h' : s(p, q) = s(x1.1, y1.1) := by
          rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
          · have ha : p = x1.1 := congrArg Subtype.val a; have hb : q = y1.1 := congrArg Subtype.val b; rw [ha, hb]
          · have ha : p = y1.1 := congrArg Subtype.val a; have hb : q = x1.1 := congrArg Subtype.val b; rw [ha, hb, Sym2.eq_swap]
        rw [h']; simp [X]
      · intro h; apply hpq_del.2
        have h' : s(p, q) = s(x2.1, y2.1) := by
          rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
          · have ha : p = x2.1 := congrArg Subtype.val a; have hb : q = y2.1 := congrArg Subtype.val b; rw [ha, hb]
          · have ha : p = y2.1 := congrArg Subtype.val a; have hb : q = x2.1 := congrArg Subtype.val b; rw [ha, hb, Sym2.eq_swap]
        rw [h']; simp [X]
      · intro h; apply hvp_del.2; have hp1 : p = c1.1 := congrArg Subtype.val h; rw [hp1]; simp [X]
      · intro h; apply hvp_del.2; have hp2 : p = c2.1 := congrArg Subtype.val h; rw [hp2]; simp [X]
      · intro h; apply hvq_del.2; have hq1 : q = c1.1 := congrArg Subtype.val h; rw [hq1]; simp [X]
      · intro h; apply hvq_del.2; have hq2 : q = c2.1 := congrArg Subtype.val h; rw [hq2]; simp [X]
  -- Every v ∈ VT has GT.degree v ≥ 6!
  have hdeg_ge6 : ∀ v ∈ VT, 6 ≤ GT.degree v := by
    intro v hv
    obtain ⟨htf, hmin, hno, hne⟩ := hnbhd_props v hv
    have h6 := (nbhd_struct_6 _ htf hmin hno).1
    rw [Fintype.card_coe, GT.card_neighborFinset_eq_degree] at h6; exact h6
  -- Pick v0 ∈ VT of MINIMUM GT-degree m!
  obtain ⟨v0, hv0_VT, hv0_min⟩ := Finset.exists_min_image VT (fun v => GT.degree v) hVT_ne
  set m := GT.degree v0
  have hm_ge6 : 6 ≤ m := hdeg_ge6 v0 hv0_VT
  -- Apply Mantel to GT[N_{GT}(v0)] to get 3 * m ≤ 2 * VT.card!
  have h3m_le : 3 * m ≤ 2 * VT.card := by
    set A := GT.neighborFinset v0
    have hA_card : A.card = m := GT.card_neighborFinset_eq_degree v0
    have hA_sub : A ⊆ VT := by
      intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v0, ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).symm⟩
    let Hv : SimpleGraph {x : V // x ∈ A} := {
      Adj := fun x y => G.Adj x.1 y.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩
    }
    have htf : Hv.CliqueFree 3 := (hnbhd_props v0 hv0_VT).1
    have hmantel := mantel_sum_deg Hv htf
    rw [Fintype.card_coe, hA_card] at hmantel
    have hdeg_lb : ∀ x : {x : V // x ∈ A}, m - (VT.card - m) ≤ Hv.degree x := by
      intro x
      have hxVT : x.1 ∈ VT := hA_sub x.2
      have hxm : m ≤ (GT.neighborFinset x.1).card := by rw [GT.card_neighborFinset_eq_degree]; exact hv0_min x.1 hxVT
      have hNx_sub : GT.neighborFinset x.1 ⊆ VT := fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, ((SimpleGraph.mem_neighborFinset _ _ _).mp hy).symm⟩
      have hN_inter : (GT.neighborFinset x.1 ∩ A).card ≤ Hv.degree x := by
        have hbi : ((Hv.neighborFinset x).image Subtype.val).card = Hv.degree x := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Hv.card_neighborFinset_eq_degree]
        rw [← hbi]
        apply Finset.card_le_card
        intro y hy
        obtain ⟨hyN, hyA⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_image.mpr ⟨⟨y, hyA⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hyN).1, rfl⟩
      have hunion := Finset.card_le_card (Finset.union_subset hNx_sub hA_sub)
      have hiu := Finset.card_union_add_card_inter (GT.neighborFinset x.1) A
      omega
    have hsum_lb : m * (m - (VT.card - m)) ≤ ∑ x : {x : V // x ∈ A}, Hv.degree x := by
      calc m * (m - (VT.card - m)) = ∑ _x : {x : V // x ∈ A}, (m - (VT.card - m)) := by
            simp [Fintype.card_coe, hA_card]
        _ ≤ ∑ x : {x : V // x ∈ A}, Hv.degree x := Finset.sum_le_sum fun x _ => hdeg_lb x
    have h2 : 2 * (m * (m - (VT.card - m))) ≤ m ^ 2 := (Nat.mul_le_mul_left 2 hsum_lb).trans hmantel
    by_cases hle : VT.card - m ≤ m
    · have hA_le_VT : m ≤ VT.card := by rw [← hA_card]; exact Finset.card_le_card hA_sub
      zify [hle, hA_le_VT] at h2
      nlinarith
    · omega
  -- From 6 ≤ m, VT.card ≤ 10, 3 * m ≤ 2 * VT.card: m = 6 and VT.card ∈ {9, 10}!
  have hVT_le10 : VT.card ≤ 10 := (Finset.card_le_univ VT).trans hcard_le10
  have hm6 : m = 6 := by omega
  have hVT_ge9 : 9 ≤ VT.card := by omega
  -- Apply nbhd_struct_6 to v0!
  set A := GT.neighborFinset v0
  have hA_card : A.card = 6 := by rw [GT.card_neighborFinset_eq_degree]; exact hm6
  have hA_sub : A ⊆ VT := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, v0, ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).symm⟩
  have hv0_notA : v0 ∉ A := by simp [A, SimpleGraph.mem_neighborFinset]
  let Hv : SimpleGraph {x : V // x ∈ A} := {
    Adj := fun x y => G.Adj x.1 y.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩
  }
  obtain ⟨htf_v, hmin_v, hno_v, hne_v⟩ := hnbhd_props v0 hv0_VT
  obtain ⟨B1, B2, hBdisj, hB1c, hB2c, hB1ind, hB2ind, hBsum⟩ :=
    (nbhd_struct_6 Hv htf_v hmin_v hno_v).2 (by rw [Fintype.card_coe, hA_card])
  -- Lift B1, B2 to A1, A2 ⊆ A!
  let A1 : Finset V := B1.image Subtype.val
  let A2 : Finset V := B2.image Subtype.val
  have hA1c : A1.card = 3 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hB1c]
  have hA2c : A2.card = 3 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hB2c]
  have hA1_sub : A1 ⊆ A := by intro x hx; obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hy
  have hA2_sub : A2 ⊆ A := by intro x hx; obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hy
  have hAdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨⟨a, ha⟩, haB1, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨⟨b, hb⟩, hbB2, heq⟩ := Finset.mem_image.mp hx2
    have : (⟨a, ha⟩ : {x : V // x ∈ A}) = ⟨b, hb⟩ := Subtype.ext heq.symm
    exact Finset.disjoint_left.mp hBdisj haB1 (this ▸ hbB2)
  have hA_eq : A = A1 ∪ A2 := by
    symm; apply Finset.eq_of_subset_of_card_le (Finset.union_subset hA1_sub hA2_sub)
    rw [Finset.card_union_of_disjoint hAdisj, hA1c, hA2c, hA_card]
  have hA1_ind : ∀ x ∈ A1, ∀ y ∈ A1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨a, haB1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hbB1, rfl⟩ := Finset.mem_image.mp hy
    exact hB1ind a haB1 b hbB1 hxy
  have hA2_ind : ∀ x ∈ A2, ∀ y ∈ A2, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨a, haB2, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hbB2, rfl⟩ := Finset.mem_image.mp hy
    exact hB2ind a haB2 b hbB2 hxy
  -- Every vertex in A has ≥ 2 G-neighbors in the opposite part of A (since hmin_v)!
  have hA_degA_ge2 : ∀ x ∈ A, 2 ≤ (A.filter (G.Adj x)).card := by
    intro x hx
    have h2 := hmin_v ⟨x, hx⟩
    have hbij : ((Hv.neighborFinset ⟨x, hx⟩).image Subtype.val) = A.filter (G.Adj x) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨by rintro ⟨⟨z, hz⟩, hadj, hzy⟩; dsimp only at hzy; subst hzy; exact ⟨hz, hadj⟩,
        fun ⟨hyA, hadj⟩ => ⟨⟨y, hyA⟩, hadj, rfl⟩⟩
    rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective, Hv.card_neighborFinset_eq_degree]
    exact h2
  -- Total directed edges inside A is ≥ 16, so at least 8 edges between A1 and A2!
  have hA_edges_ge8 : 8 ≤ ∑ x ∈ A1, (A2.filter (G.Adj x)).card := by
    have hsum1 : (∑ x : {x : V // x ∈ A}, Hv.degree x) = ∑ x ∈ A, (A.filter (G.Adj x)).card := by
      have h1 : ∀ x : {x : V // x ∈ A}, Hv.degree x = (A.filter (G.Adj x.1)).card := by
        intro x
        have hbij : ((Hv.neighborFinset x).image Subtype.val) = A.filter (G.Adj x.1) := by
          ext y; simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨by rintro ⟨⟨z, hz⟩, hadj, hzy⟩; dsimp only at hzy; subst hzy; exact ⟨hz, hadj⟩,
            fun ⟨hyA, hadj⟩ => ⟨⟨y, hyA⟩, hadj, rfl⟩⟩
        rw [← Hv.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective, hbij]
      simp_rw [h1]
      exact Finset.sum_coe_sort A (fun x => (A.filter (G.Adj x)).card)
    have hsplit : (∑ x ∈ A, (A.filter (G.Adj x)).card) =
        (∑ x ∈ A1, (A2.filter (G.Adj x)).card) + (∑ y ∈ A2, (A1.filter (G.Adj y)).card) := by
      rw [hA_eq, Finset.sum_union hAdisj]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => congrArg Finset.card ?_
        ext z; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hz, hxz⟩ => ⟨hz.elim (fun hz1 => absurd hxz (hA1_ind x hx z hz1)) id, hxz⟩,
          fun ⟨hz2, hxz⟩ => ⟨Or.inr hz2, hxz⟩⟩
      · refine Finset.sum_congr rfl fun y hy => congrArg Finset.card ?_
        ext z; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hz, hyz⟩ => ⟨hz.elim id (fun hz2 => absurd hyz (hA2_ind y hy z hz2)), hyz⟩,
          fun ⟨hz1, hyz⟩ => ⟨Or.inl hz1, hyz⟩⟩
    have hsym : (∑ x ∈ A1, (A2.filter (G.Adj x)).card) = ∑ y ∈ A2, (A1.filter (G.Adj y)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      exact if_congr (G.adj_comm x y) rfl rfl
    omega
  -- Key property of G[A] (K_{3,3} or K_{3,3}-e):
  -- Every independent subset I ⊆ A of G has |I| ≤ 3, AND if |I| = 3 then I = A1 or I = A2!
  have hind_A_le3 : ∀ I ⊆ A, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 3 ∧ (I.card = 3 → I = A1 ∨ I = A2) := by
    intro I hIA hIind
    have hI_eq : I = (I ∩ A1) ∪ (I ∩ A2) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz
        have := hIA hz; rw [hA_eq, Finset.mem_union] at this
        exact this.imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hIdisj : Disjoint (I ∩ A1) (I ∩ A2) :=
      hAdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hIc : I.card = (I ∩ A1).card + (I ∩ A2).card :=
      (congrArg Finset.card hI_eq).trans (Finset.card_union_of_disjoint hIdisj)
    have h1le3 : (I ∩ A1).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    have h2le3 : (I ∩ A2).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    -- If both I ∩ A1 and I ∩ A2 are nonempty, can't have |I ∩ A1| + |I ∩ A2| ≥ 3!
    have hnot_both : (I ∩ A1).Nonempty → (I ∩ A2).Nonempty → (I ∩ A1).card + (I ∩ A2).card ≤ 2 := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      by_contra hge3
      -- Either |I ∩ A1| ≥ 2 (so b ∈ A2 is non-adj to ≥ 2 vertices of A1 => deg_A(b) ≤ 1!)
      -- OR |I ∩ A2| ≥ 2 (so a ∈ A1 is non-adj to ≥ 2 vertices of A2 => deg_A(a) ≤ 1!)
      by_cases h1 : 2 ≤ (I ∩ A1).card
      · have hbA : b ∈ A := hIA (Finset.mem_inter.mp hb).1
        have hbA2 : b ∈ A2 := (Finset.mem_inter.mp hb).2
        have hsub : A.filter (G.Adj b) ⊆ A1 \ (I ∩ A1) := by
          intro z hz; obtain ⟨hzA, hbz⟩ := Finset.mem_filter.mp hz
          rw [hA_eq, Finset.mem_union] at hzA
          have hzA1 : z ∈ A1 := hzA.elim id (fun hz2 => absurd hbz (hA2_ind b hbA2 z hz2))
          exact Finset.mem_sdiff.mpr ⟨hzA1, fun hzI => hIind b (Finset.mem_inter.mp hb).1 z (Finset.mem_inter.mp hzI).1 hbz⟩
        have hd2 := hA_degA_ge2 b hbA
        have hsd : (A1 \ (I ∩ A1)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hA1c]; omega
        have := Finset.card_le_card hsub; omega
      · have h2 : 2 ≤ (I ∩ A2).card := by omega
        have haA : a ∈ A := hIA (Finset.mem_inter.mp ha).1
        have haA1 : a ∈ A1 := (Finset.mem_inter.mp ha).2
        have hsub : A.filter (G.Adj a) ⊆ A2 \ (I ∩ A2) := by
          intro z hz; obtain ⟨hzA, haz⟩ := Finset.mem_filter.mp hz
          rw [hA_eq, Finset.mem_union] at hzA
          have hzA2 : z ∈ A2 := hzA.elim (fun hz1 => absurd haz (hA1_ind a haA1 z hz1)) id
          exact Finset.mem_sdiff.mpr ⟨hzA2, fun hzI => hIind a (Finset.mem_inter.mp ha).1 z (Finset.mem_inter.mp hzI).1 haz⟩
        have hd2 := hA_degA_ge2 a haA
        have hsd : (A2 \ (I ∩ A2)).card ≤ 1 := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hA2c]; omega
        have := Finset.card_le_card hsub; omega
    constructor
    · by_cases h1 : (I ∩ A1).Nonempty <;> by_cases h2 : (I ∩ A2).Nonempty
      · have := hnot_both h1 h2; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h2; rw [h2, Finset.card_empty] at hIc; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h1; rw [h1, Finset.card_empty] at hIc; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h1 h2; rw [h1, h2, Finset.card_empty] at hIc; omega
    · intro h3
      by_cases h1 : (I ∩ A1).Nonempty <;> by_cases h2 : (I ∩ A2).Nonempty
      · have := hnot_both h1 h2; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h2
        rw [h2, Finset.card_empty] at hIc
        left
        have hIsub : I ⊆ A1 := by rw [hI_eq, h2, Finset.union_empty]; exact Finset.inter_subset_right
        exact Finset.eq_of_subset_of_card_le hIsub (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at h1
        rw [h1, Finset.card_empty] at hIc
        right
        have hIsub : I ⊆ A2 := by rw [hI_eq, h1, Finset.empty_union]; exact Finset.inter_subset_right
        exact Finset.eq_of_subset_of_card_le hIsub (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at h1 h2; rw [h1, h2, Finset.card_empty] at hIc; omega
  -- Define R = VT \ (insert v0 A), so |R| ∈ {2, 3}!
  let R : Finset V := VT \ insert v0 A
  have hins_sub : insert v0 A ⊆ VT := Finset.insert_subset hv0_VT hA_sub
  have hR_card : R.card = VT.card - 7 := by
    rw [Finset.card_sdiff_of_subset hins_sub, Finset.card_insert_of_notMem hv0_notA, hA_card]
  have hR_23 : R.card = 2 ∨ R.card = 3 := by omega
  -- Helper: for any r ∈ R, GT.neighborFinset r ⊆ A ∪ R (since r not GT-adj to v0)!
  have hNr_sub : ∀ r ∈ R, GT.neighborFinset r ⊆ A ∪ R := by
    intro r hr y hy
    have hrVT : r ∈ VT := (Finset.mem_sdiff.mp hr).1
    have hr_not : r ∉ insert v0 A := (Finset.mem_sdiff.mp hr).2
    have hry : GT.Adj r y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
    have hyVT : y ∈ VT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hry.symm⟩
    have hyv0 : y ≠ v0 := by
      intro h; subst h
      exact hr_not (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hry.symm))
    by_cases hyA : y ∈ A
    · exact Finset.mem_union_left R hyA
    · exact Finset.mem_union_right A (Finset.mem_sdiff.mpr ⟨hyVT, by simp [hyv0, hyA]⟩)
  -- Helper: for any r1, r2 ∈ R with GT.Adj r1 r2, their common GT-neighbors in A form an independent set of G!
  have hR_inter_ind : ∀ r1 ∈ R, ∀ r2 ∈ R, GT.Adj r1 r2 →
      ∀ x ∈ (GT.neighborFinset r1 ∩ A) ∩ (GT.neighborFinset r2 ∩ A),
      ∀ y ∈ (GT.neighborFinset r1 ∩ A) ∩ (GT.neighborFinset r2 ∩ A), ¬ G.Adj x y := by
    intro r1 _ r2 _ h12 x hx y hy hxy
    have hx1 : G.Adj r1 x := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).1
    have hx2 : G.Adj r2 x := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1).1
    have hy1 : G.Adj r1 y := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1).1
    have hy2 : G.Adj r2 y := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1).1
    exact not_clique4_of_free hfree4 h12.1 hx1 hy1 hx2 hy2 hxy
  -- Helper: |GT.neighborFinset r ∩ A| + |GT.neighborFinset r ∩ R| = GT.degree r ≥ 6!
  have hNr_split : ∀ r ∈ R, (GT.neighborFinset r ∩ A).card + (GT.neighborFinset r ∩ R).card = GT.degree r := by
    intro r hr
    have hdisj : Disjoint (GT.neighborFinset r ∩ A) (GT.neighborFinset r ∩ R) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hz1).2)
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left]
    rw [Finset.inter_eq_left.mpr (hNr_sub r hr), GT.card_neighborFinset_eq_degree]
  -- MAIN STRUCTURAL CLAIM: NO GT-edge inside R!
  have hR_ind : ∀ r1 ∈ R, ∀ r2 ∈ R, ¬ GT.Adj r1 r2 := by
    intro r1 hr1 r2 hr2 h12
    have hr12 : r1 ≠ r2 := GT.ne_of_adj h12
    have hdisj_r1 : (GT.neighborFinset r1 ∩ R).card ≤ R.card - 1 := by
      have hsub : GT.neighborFinset r1 ∩ R ⊆ R.erase r1 := fun z hz =>
        Finset.mem_erase.mpr ⟨(GT.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1)).symm, (Finset.mem_inter.mp hz).2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hr1])
    have hdisj_r2 : (GT.neighborFinset r2 ∩ R).card ≤ R.card - 1 := by
      have hsub : GT.neighborFinset r2 ∩ R ⊆ R.erase r2 := fun z hz =>
        Finset.mem_erase.mpr ⟨(GT.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1)).symm, (Finset.mem_inter.mp hz).2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hr2])
    have hr1_ge6 : 6 ≤ GT.degree r1 := hdeg_ge6 r1 (Finset.mem_sdiff.mp hr1).1
    have hr2_ge6 : 6 ≤ GT.degree r2 := hdeg_ge6 r2 (Finset.mem_sdiff.mp hr2).1
    have hs1 := hNr_split r1 hr1; have hs2 := hNr_split r2 hr2
    set N1 := GT.neighborFinset r1 ∩ A
    set N2 := GT.neighborFinset r2 ∩ A
    have hI12_le3 := (hind_A_le3 (N1 ∩ N2) (Finset.inter_subset_left.trans Finset.inter_subset_right)
      (hR_inter_ind r1 hr1 r2 hr2 h12)).1
    have hiu12 := Finset.card_union_add_card_inter N1 N2
    have hun12 : (N1 ∪ N2).card ≤ 6 := (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by omega)
    rcases hR_23 with hR2 | hR3
    · -- |R| = 2: N1.card ≥ 5, N2.card ≥ 5 => |N1 ∩ N2| ≥ 4, impossible!
      omega
    · -- |R| = 3: extract the 3rd vertex r3 ∈ R!
      have hR_er : ((R.erase r1).erase r2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, hr2⟩),
          Finset.card_erase_of_mem hr1, hR3]
      obtain ⟨r3, hr3_eq⟩ := Finset.card_eq_one.mp hR_er
      have hr3_mem : r3 ∈ (R.erase r1).erase r2 := by rw [hr3_eq]; simp
      obtain ⟨hr32, hr31, hr3⟩ : r3 ≠ r2 ∧ r3 ≠ r1 ∧ r3 ∈ R := by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hr3_mem
        obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
        exact ⟨h1, h3, h4⟩
      have hR_eq : R = {r1, r2, r3} := by
        rw [← Finset.insert_erase hr1, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hr12.symm, hr2⟩), hr3_eq]
      set N3 := GT.neighborFinset r3 ∩ A
      have hr3_ge6 : 6 ≤ GT.degree r3 := hdeg_ge6 r3 (Finset.mem_sdiff.mp hr3).1
      have hs3 := hNr_split r3 hr3
      -- Helper: if ¬ GT.Adj x y (with x, y, z a perm of r1, r2, r3), then |N(x) ∩ R| ≤ 1 so |N_A(x)| ≥ 5!
      have hdegR_le1 : ∀ x y z : V, R = {x, y, z} → ¬ GT.Adj x y → (GT.neighborFinset x ∩ R).card ≤ 1 := by
        intro x y z hReq hnot
        have hsub : GT.neighborFinset x ∩ R ⊆ {z} := by
          intro w hw; obtain ⟨hwN, hwR⟩ := Finset.mem_inter.mp hw
          rw [hReq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl
          · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hwN) (GT.loopless.irrefl _)
          · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hwN) hnot
          · exact Finset.mem_singleton_self _
        exact (Finset.card_le_card hsub).trans (by simp)
      -- Case A: r1, r2, r3 form a triangle in GT!
      by_cases htri : GT.Adj r1 r3 ∧ GT.Adj r2 r3
      · obtain ⟨h13, h23⟩ := htri
        -- N1 ∩ N2 ∩ N3 = ∅ (else K4!)
        have h3_empty : N1 ∩ N2 ∩ N3 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          have ha1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1).1).1
          have ha2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2).1).1
          have ha3 := ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1).1
          exact not_clique4_of_free hfree4 h12.1 h13.1 ha1 h23.1 ha2 ha3
        have hdisj_r3 : (GT.neighborFinset r3 ∩ R).card ≤ 2 := by
          have hsub : GT.neighborFinset r3 ∩ R ⊆ R.erase r3 := fun z hz =>
            Finset.mem_erase.mpr ⟨(GT.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1)).symm, (Finset.mem_inter.mp hz).2⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hr3, hR3])
        have hN1_ge4 : 4 ≤ N1.card := by omega
        have hN2_ge4 : 4 ≤ N2.card := by omega
        have hN3_ge4 : 4 ≤ N3.card := by change N3.card + _ = _ at hs3; omega
        -- For every a ∈ A, count c(a) = (a ∈ N1) + (a ∈ N2) + (a ∈ N3) ≤ 2!
        have hc_le2 : ∀ a ∈ A, (if a ∈ N1 then (1 : ℕ) else 0) + (if a ∈ N2 then 1 else 0) + (if a ∈ N3 then 1 else 0) ≤ 2 := by
          intro a _
          by_cases h1 : a ∈ N1 <;> by_cases h2 : a ∈ N2 <;> by_cases h3 : a ∈ N3 <;> simp [h1, h2, h3]
          have : a ∈ N1 ∩ N2 ∩ N3 := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, h3⟩
          rw [h3_empty] at this; exact Finset.notMem_empty a this
        have hsum_c : (∑ a ∈ A, ((if a ∈ N1 then (1 : ℕ) else 0) + (if a ∈ N2 then 1 else 0) + (if a ∈ N3 then 1 else 0))) =
            N1.card + N2.card + N3.card := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hf : ∀ S ⊆ A, (∑ a ∈ A, if a ∈ S then (1 : ℕ) else 0) = S.card := by
            intro S hS; rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
          rw [hf N1 Finset.inter_subset_right, hf N2 Finset.inter_subset_right, hf N3 Finset.inter_subset_right]
        -- Since ∑ c(a) ≥ 12 = 2 * |A| and every c(a) ≤ 2, EVERY a ∈ A has c(a) = 2!
        have hc_eq2 : ∀ a ∈ A, (if a ∈ N1 then (1 : ℕ) else 0) + (if a ∈ N2 then 1 else 0) + (if a ∈ N3 then 1 else 0) = 2 := by
          intro a ha
          by_contra hne2
          have hlt : (if a ∈ N1 then (1 : ℕ) else 0) + (if a ∈ N2 then 1 else 0) + (if a ∈ N3 then 1 else 0) < 2 :=
            Nat.lt_of_le_of_ne (hc_le2 a ha) hne2
          have hsum_lt : (∑ x ∈ A, ((if x ∈ N1 then (1 : ℕ) else 0) + (if x ∈ N2 then 1 else 0) + (if x ∈ N3 then 1 else 0))) <
              ∑ _x ∈ A, (2 : ℕ) :=
            Finset.sum_lt_sum hc_le2 ⟨a, ha, hlt⟩
          simp only [Finset.sum_const, hA_card, smul_eq_mul] at hsum_lt
          omega
        -- Thus every a ∈ A has |GT.neighborFinset a ∩ R| = 2, so deg_{G[A]}(a) ≥ 3 (i.e. G[A] = K_{3,3})!
        have hK33 : ∀ x ∈ A1, ∀ y ∈ A2, G.Adj x y := by
          intro x hx y hy
          have hxA : x ∈ A := hA1_sub hx
          -- Show (A2.filter (G.Adj x)).card ≥ 3!
          have hx_deg6 : 6 ≤ GT.degree x := hdeg_ge6 x (hA_sub hxA)
          have hx_sub : GT.neighborFinset x ⊆ insert v0 (A2 ∪ R) := by
            intro z hz
            have hxz : GT.Adj x z := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
            have hzVT : z ∈ VT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxz.symm⟩
            by_cases hzv0 : z = v0
            · rw [hzv0]; exact Finset.mem_insert_self v0 _
            · by_cases hzA : z ∈ A
              · rw [hA_eq, Finset.mem_union] at hzA
                exact Finset.mem_insert_of_mem (Finset.mem_union_left R
                  (hzA.elim (fun hz1 => absurd hxz.1 (hA1_ind x hx z hz1)) id))
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right A2
                  (Finset.mem_sdiff.mpr ⟨hzVT, by simp [hzv0, hzA]⟩))
          -- Count neighbors of x in R: equals c(x) = 2!
          have hxR_card : (GT.neighborFinset x ∩ R).card = 2 := by
            have hcr : (GT.neighborFinset x ∩ R).card =
                (if x ∈ N1 then (1 : ℕ) else 0) + (if x ∈ N2 then 1 else 0) + (if x ∈ N3 then 1 else 0) := by
              rw [hR_eq]
              have hmem_iff : ∀ r : V, r ∈ GT.neighborFinset x ↔ x ∈ GT.neighborFinset r := fun r => by
                simp only [SimpleGraph.mem_neighborFinset, GT.adj_comm]
              have h1 : r1 ∈ GT.neighborFinset x ∩ {r1, r2, r3} ↔ x ∈ N1 := by
                simp [N1, hxA, hmem_iff]
              have h2 : r2 ∈ GT.neighborFinset x ∩ {r1, r2, r3} ↔ x ∈ N2 := by
                simp [N2, hxA, hmem_iff]
              have h3 : r3 ∈ GT.neighborFinset x ∩ {r1, r2, r3} ↔ x ∈ N3 := by
                simp [N3, hxA, hmem_iff]
              have hfilt : GT.neighborFinset x ∩ ({r1, r2, r3} : Finset V) =
                  ({r1, r2, r3} : Finset V).filter (fun r => r ∈ GT.neighborFinset x) := by
                ext r; simp only [Finset.mem_inter, Finset.mem_filter]; exact and_comm
              rw [hfilt, Finset.card_filter,
                Finset.sum_insert (by simp [hr12, hr31.symm]),
                Finset.sum_insert (by simp [hr32.symm]), Finset.sum_singleton]
              have e1 : (if r1 ∈ GT.neighborFinset x then (1 : ℕ) else 0) = if x ∈ N1 then 1 else 0 :=
                if_congr (by simp [N1, hxA, hmem_iff]) rfl rfl
              have e2 : (if r2 ∈ GT.neighborFinset x then (1 : ℕ) else 0) = if x ∈ N2 then 1 else 0 :=
                if_congr (by simp [N2, hxA, hmem_iff]) rfl rfl
              have e3 : (if r3 ∈ GT.neighborFinset x then (1 : ℕ) else 0) = if x ∈ N3 then 1 else 0 :=
                if_congr (by simp [N3, hxA, hmem_iff]) rfl rfl
              omega
            rw [hcr]; exact hc_eq2 x hxA
          -- Therefore x has ≥ 3 GT-neighbors in A2 (so ALL of A2)!
          have hxA2_ge3 : 3 ≤ (GT.neighborFinset x ∩ A2).card := by
            have hle : (GT.neighborFinset x).card ≤ 1 + (GT.neighborFinset x ∩ A2).card + (GT.neighborFinset x ∩ R).card := by
              have hsub2 : GT.neighborFinset x ⊆ ({v0} : Finset V) ∪ ((GT.neighborFinset x ∩ A2) ∪ (GT.neighborFinset x ∩ R)) := by
                intro z hz
                have h := hx_sub hz
                simp only [Finset.mem_insert, Finset.mem_union] at h
                rcases h with rfl | hz2 | hzR
                · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hz2⟩))
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzR⟩))
              calc (GT.neighborFinset x).card
                  ≤ (({v0} : Finset V) ∪ ((GT.neighborFinset x ∩ A2) ∪ (GT.neighborFinset x ∩ R))).card := Finset.card_le_card hsub2
                _ ≤ ({v0} : Finset V).card + ((GT.neighborFinset x ∩ A2) ∪ (GT.neighborFinset x ∩ R)).card := Finset.card_union_le _ _
                _ ≤ 1 + ((GT.neighborFinset x ∩ A2).card + (GT.neighborFinset x ∩ R).card) := by
                    simp only [Finset.card_singleton]; gcongr; exact Finset.card_union_le _ _
                _ = 1 + (GT.neighborFinset x ∩ A2).card + (GT.neighborFinset x ∩ R).card := by omega
            rw [← GT.card_neighborFinset_eq_degree] at hx_deg6
            omega
          have heqA2 : GT.neighborFinset x ∩ A2 = A2 :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have : y ∈ GT.neighborFinset x ∩ A2 := by rw [heqA2]; exact hy
          exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp this).1).1
        -- Now S12 = N1 ∩ N2, S13 = N1 ∩ N3, S23 = N2 ∩ N3 partition A into 3 sets of size 2!
        -- Each S_ij is independent in G[A] = K_{3,3}, hence S_ij ⊆ A1 or S_ij ⊆ A2!
        -- Therefore A1.card is a sum of even numbers (0 or 2), contradicting A1.card = 3!
        set S12 := N1 ∩ N2
        set S13 := N1 ∩ N3
        set S23 := N2 ∩ N3
        have hpart_disj1 : Disjoint S12 S13 := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          have : z ∈ N1 ∩ N2 ∩ N3 := Finset.mem_inter.mpr ⟨hz1, (Finset.mem_inter.mp hz2).2⟩
          rw [h3_empty] at this; exact Finset.notMem_empty z this
        have hpart_disj2 : Disjoint (S12 ∪ S13) S23 := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_union.mp hz1 with h | h
          · have : z ∈ N1 ∩ N2 ∩ N3 := Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hz2).2⟩
            rw [h3_empty] at this; exact Finset.notMem_empty z this
          · have : z ∈ N1 ∩ N2 ∩ N3 := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, (Finset.mem_inter.mp hz2).1⟩, (Finset.mem_inter.mp h).2⟩
            rw [h3_empty] at this; exact Finset.notMem_empty z this
        have hpart_eq : A = S12 ∪ S13 ∪ S23 := by
          ext z; constructor
          · intro hz
            have hc2 := hc_eq2 z hz
            by_cases h1 : z ∈ N1 <;> by_cases h2 : z ∈ N2 <;> by_cases h3 : z ∈ N3 <;>
              simp [h1, h2, h3] at hc2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h2⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h3⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, h3⟩)
          · intro hz
            simp only [Finset.mem_union, S12, S13, S23, Finset.mem_inter] at hz
            rcases hz with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)
            · exact (Finset.mem_inter.mp h).2
            · exact (Finset.mem_inter.mp h).2
            · exact (Finset.mem_inter.mp h).2
        have hN1_eq : N1 = S12 ∪ S13 := by
          ext z; simp only [Finset.mem_union, S12, S13, Finset.mem_inter]
          constructor
          · intro h1
            have hc2 := hc_eq2 z (Finset.mem_inter.mp h1).2
            by_cases h2 : z ∈ N2 <;> by_cases h3 : z ∈ N3 <;> simp [h1, h2, h3] at hc2
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h3⟩
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        have hN2_eq : N2 = S12 ∪ S23 := by
          ext z; simp only [Finset.mem_union, S12, S23, Finset.mem_inter]
          constructor
          · intro h2
            have hc2 := hc_eq2 z (Finset.mem_inter.mp h2).2
            by_cases h1 : z ∈ N1 <;> by_cases h3 : z ∈ N3 <;> simp [h1, h2, h3] at hc2
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h3⟩
          · rintro (⟨_, h2⟩ | ⟨h2, _⟩) <;> exact h2
        have hN3_eq : N3 = S13 ∪ S23 := by
          ext z; simp only [Finset.mem_union, S13, S23, Finset.mem_inter]
          constructor
          · intro h3
            have hc2 := hc_eq2 z (Finset.mem_inter.mp h3).2
            by_cases h1 : z ∈ N1 <;> by_cases h2 : z ∈ N2 <;> simp [h1, h2, h3] at hc2
            · exact Or.inl ⟨h1, h3⟩
            · exact Or.inr ⟨h2, h3⟩
          · rintro (⟨_, h3⟩ | ⟨_, h3⟩) <;> exact h3
        have hdisj_12_23 : Disjoint S12 S23 := Finset.disjoint_of_subset_left Finset.subset_union_left hpart_disj2
        have hdisj_13_23 : Disjoint S13 S23 := Finset.disjoint_of_subset_left Finset.subset_union_right hpart_disj2
        have hc_part : S12.card + S13.card + S23.card = 6 := by
          rw [← Finset.card_union_of_disjoint hpart_disj1, ← Finset.card_union_of_disjoint hpart_disj2, ← hpart_eq, hA_card]
        have hcN1 : S12.card + S13.card = N1.card := by rw [← Finset.card_union_of_disjoint hpart_disj1, ← hN1_eq]
        have hcN2 : S12.card + S23.card = N2.card := by rw [← Finset.card_union_of_disjoint hdisj_12_23, ← hN2_eq]
        have hcN3 : S13.card + S23.card = N3.card := by rw [← Finset.card_union_of_disjoint hdisj_13_23, ← hN3_eq]
        have hS12_2 : S12.card = 2 := by omega
        have hS13_2 : S13.card = 2 := by omega
        have hS23_2 : S23.card = 2 := by omega
        -- Each S_ij is contained in A1 or disjoint from A1 (since K_{3,3} has NO independent edge across A1, A2)!
        have hpure : ∀ S ⊆ A, (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card = 2 → (S ∩ A1).card = 0 ∨ (S ∩ A1).card = 2 := by
          intro S hSA hSind hS2
          by_cases h1 : (S ∩ A1).Nonempty
          · right
            have hsub : S ⊆ A1 := by
              intro z hz; by_contra hz1
              have hzA2 : z ∈ A2 := by
                have := hSA hz; rw [hA_eq, Finset.mem_union] at this; exact this.resolve_left hz1
              obtain ⟨x, hx⟩ := h1
              exact hSind x (Finset.mem_inter.mp hx).1 z hz (hK33 x (Finset.mem_inter.mp hx).2 z hzA2)
            rw [Finset.inter_eq_left.mpr hsub, hS2]
          · left; rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty]
        have hp12 := hpure S12 (Finset.inter_subset_left.trans Finset.inter_subset_right) (hR_inter_ind r1 hr1 r2 hr2 h12) hS12_2
        have hp13 := hpure S13 (Finset.inter_subset_left.trans Finset.inter_subset_right) (hR_inter_ind r1 hr1 r3 hr3 h13) hS13_2
        have hp23 := hpure S23 (Finset.inter_subset_left.trans Finset.inter_subset_right) (hR_inter_ind r2 hr2 r3 hr3 h23) hS23_2
        have hA1_sum : A1.card = (S12 ∩ A1).card + (S13 ∩ A1).card + (S23 ∩ A1).card := by
          have heq : A1 = (S12 ∩ A1) ∪ (S13 ∩ A1) ∪ (S23 ∩ A1) := by
            rw [← Finset.union_inter_distrib_right, ← Finset.union_inter_distrib_right, ← hpart_eq,
              Finset.inter_eq_right.mpr hA1_sub]
          have hd1 : Disjoint (S12 ∩ A1) (S13 ∩ A1) := hpart_disj1.mono Finset.inter_subset_left Finset.inter_subset_left
          have hd2 : Disjoint ((S12 ∩ A1) ∪ (S13 ∩ A1)) (S23 ∩ A1) := by
            rw [← Finset.union_inter_distrib_right]
            exact hpart_disj2.mono Finset.inter_subset_left Finset.inter_subset_left
          calc A1.card = ((S12 ∩ A1) ∪ (S13 ∩ A1) ∪ (S23 ∩ A1)).card := congrArg Finset.card heq
            _ = (S12 ∩ A1).card + (S13 ∩ A1).card + (S23 ∩ A1).card := by
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
        omega
      · -- Case B: NOT a triangle in R (at least one of r1-r3, r2-r3 is a non-edge)!
        -- WLOG pick (u, v, w) = perm of (r1, r2, r3) with GT.Adj u v and ¬ GT.Adj u w!
        have hpair_ex : ∃ u v w : V, u ∈ R ∧ v ∈ R ∧ w ∈ R ∧ R = {u, v, w} ∧ GT.Adj u v ∧ ¬ GT.Adj u w := by
          by_cases h13 : GT.Adj r1 r3
          · have h23 : ¬ GT.Adj r2 r3 := fun h => htri ⟨h13, h⟩
            refine ⟨r2, r1, r3, hr2, hr1, hr3, ?_, h12.symm, h23⟩
            rw [hR_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
          · exact ⟨r1, r2, r3, hr1, hr2, hr3, hR_eq, h12, h13⟩
        obtain ⟨u, v, w, huR, hvR, hwR, hR_uvw, huv, huw_not⟩ := hpair_ex
        set Nu := GT.neighborFinset u ∩ A
        set Nv := GT.neighborFinset v ∩ A
        set Nw := GT.neighborFinset w ∩ A
        have hNu_ge5 : 5 ≤ Nu.card := by
          have := hdegR_le1 u w v (by rw [hR_uvw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩) huw_not
          have hs := hNr_split u huR; change Nu.card + _ = _ at hs
          have := hdeg_ge6 u (Finset.mem_sdiff.mp huR).1; omega
        have hNw_ge5 : 5 ≤ Nw.card := by
          have := hdegR_le1 w u v (by rw [hR_uvw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩) (fun h => huw_not h.symm)
          have hs := hNr_split w hwR; change Nw.card + _ = _ at hs
          have := hdeg_ge6 w (Finset.mem_sdiff.mp hwR).1; omega
        have hNv_ge4 : 4 ≤ Nv.card := by
          have hsub : GT.neighborFinset v ∩ R ⊆ R.erase v := fun z hz =>
            Finset.mem_erase.mpr ⟨(GT.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1)).symm, (Finset.mem_inter.mp hz).2⟩
          have := (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hvR, hR3])
          have hs := hNr_split v hvR; change Nv.card + _ = _ at hs
          have := hdeg_ge6 v (Finset.mem_sdiff.mp hvR).1; omega
        -- |Nu ∩ Nv| ≥ 5 + 4 - 6 = 3, AND independent in A => |Nu ∩ Nv| = 3, so Nu ∩ Nv = A1 or A2!
        have hIuv := hind_A_le3 (Nu ∩ Nv) (Finset.inter_subset_left.trans Finset.inter_subset_right)
          (hR_inter_ind u huR v hvR huv)
        have hiu_uv := Finset.card_union_add_card_inter Nu Nv
        have hun_uv : (Nu ∪ Nv).card ≤ 6 := (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by omega)
        have hIuv_3 : (Nu ∩ Nv).card = 3 := by omega
        have hNv_4 : Nv.card = 4 := by omega
        -- Since Nv.card = 4, |GT.neighborFinset v ∩ R| = 2, so v MUST be GT-adjacent to w!
        have hvw : GT.Adj v w := by
          by_contra hvw_not
          have := hdegR_le1 v w u (by rw [hR_uvw]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩) hvw_not
          have hs := hNr_split v hvR; change Nv.card + _ = _ at hs
          have := hdeg_ge6 v (Finset.mem_sdiff.mp hvR).1; omega
        -- Similarly |Nv ∩ Nw| = 3, so Nv ∩ Nw = A1 or A2!
        have hIvw := hind_A_le3 (Nv ∩ Nw) (Finset.inter_subset_left.trans Finset.inter_subset_right)
          (hR_inter_ind v hvR w hwR hvw)
        have hiu_vw := Finset.card_union_add_card_inter Nv Nw
        have hun_vw : (Nv ∪ Nw).card ≤ 6 := (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans (by omega)
        have hIvw_3 : (Nv ∩ Nw).card = 3 := by omega
        -- Since Nv.card = 4 and A1 ∩ A2 = ∅ (card 3 each), Nv CANNOT contain BOTH A1 and A2!
        -- Therefore Nu ∩ Nv = Nv ∩ Nw (either both A1 or both A2)!
        -- And the 4th vertex b ∈ Nv \ (Nu ∩ Nv) lies in NEITHER Nu NOR Nw => deg_{GT}(b) ≤ 3 + 1 + 1 = 5 < 6!
        have hcontra_side : ∀ P Q : Finset V, Disjoint P Q → P.card = 3 → Q.card = 3 → A = P ∪ Q →
            (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) →
            Nu ∩ Nv = P → False := by
          intro P Q hPQd hPc hQc hAPQ hQind hEqP
          have hP_sub_Nv : P ⊆ Nv := hEqP ▸ Finset.inter_subset_right
          have hQ_not_sub : ¬ (Q ⊆ Nv) := by
            intro hQsub
            have hle := Finset.card_le_card (Finset.union_subset hP_sub_Nv hQsub)
            rw [Finset.card_union_of_disjoint hPQd, hPc, hQc] at hle; omega
          have hVw_eq_P : Nv ∩ Nw = P := by
            rcases hIvw.2 hIvw_3 with h | h
            · -- check if h is P or Q
              by_cases hPA1 : P = A1
              · rw [hPA1]; exact h
              · have hQA1 : Q = A1 := by
                  rcases hIuv.2 hIuv_3 with h1 | h1
                  · exact absurd (hEqP.symm.trans h1) hPA1
                  · have hP2 : P = A2 := hEqP.symm.trans h1
                    have hsub1 : A1 ⊆ Q := by
                      intro z hz; have hzA : z ∈ A := hA1_sub hz
                      rw [hAPQ, Finset.mem_union] at hzA
                      exact hzA.resolve_left (fun hzP => Finset.disjoint_left.mp hAdisj hz (hP2 ▸ hzP))
                    exact (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm
                exact absurd (hQA1 ▸ h ▸ Finset.inter_subset_left) hQ_not_sub
            · by_cases hPA2 : P = A2
              · rw [hPA2]; exact h
              · have hQA2 : Q = A2 := by
                  rcases hIuv.2 hIuv_3 with h1 | h1
                  · have hP1 : P = A1 := hEqP.symm.trans h1
                    have hsub2 : A2 ⊆ Q := by
                      intro z hz; have hzA : z ∈ A := hA2_sub hz
                      rw [hAPQ, Finset.mem_union] at hzA
                      exact hzA.resolve_left (fun hzP => Finset.disjoint_left.mp hAdisj (hP1 ▸ hzP) hz)
                    exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
                  · exact absurd (hEqP.symm.trans h1) hPA2
                exact absurd (hQA2 ▸ h ▸ Finset.inter_subset_left) hQ_not_sub
          -- Pick b ∈ Nv \ P (since Nv.card = 4, P.card = 3)!
          have hb_ex : (Nv \ P).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hP_sub_Nv, hNv_4, hPc]; omega)
          obtain ⟨b, hb⟩ := hb_ex
          obtain ⟨hbNv, hbnotP⟩ := Finset.mem_sdiff.mp hb
          have hbA : b ∈ A := (Finset.mem_inter.mp hbNv).2
          have hbQ : b ∈ Q := by rw [hAPQ, Finset.mem_union] at hbA; exact hbA.resolve_left hbnotP
          have hb_not_u : ¬ GT.Adj b u := fun h => hbnotP (hEqP ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, hbA⟩, hbNv⟩)
          have hb_not_w : ¬ GT.Adj b w := fun h => hbnotP (hVw_eq_P ▸ Finset.mem_inter.mpr ⟨hbNv, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, hbA⟩⟩)
          -- Every GT-neighbor of b is in {v0, v} ∪ P (size ≤ 5)!
          have hb_sub : GT.neighborFinset b ⊆ insert v0 (insert v P) := by
            intro z hz
            have hbz : GT.Adj b z := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
            have hzVT : z ∈ VT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbz.symm⟩
            by_cases hzv0 : z = v0
            · exact hzv0 ▸ Finset.mem_insert_self _ _
            · by_cases hzA : z ∈ A
              · rw [hAPQ, Finset.mem_union] at hzA
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hzA.elim id (fun hzQ => absurd hbz.1 (hQind b hbQ z hzQ))))
              · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hzVT, by simp [hzv0, hzA]⟩
                rw [hR_uvw] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
                rcases hzR with rfl | rfl | rfl
                · exact absurd hbz hb_not_u
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · exact absurd hbz hb_not_w
          have hb_deg6 : 6 ≤ (GT.neighborFinset b).card := by rw [GT.card_neighborFinset_eq_degree]; exact hdeg_ge6 b (hA_sub hbA)
          have hcard_le5 : (insert v0 (insert v P)).card ≤ 5 := by
            calc (insert v0 (insert v P)).card ≤ (insert v P).card + 1 := Finset.card_insert_le _ _
              _ ≤ P.card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ = 5 := by omega
          have := (Finset.card_le_card hb_sub).trans hcard_le5
          omega
        rcases hIuv.2 hIuv_3 with h | h
        · exact hcontra_side A1 A2 hAdisj hA1c hA2c hA_eq hA2_ind h
        · exact hcontra_side A2 A1 hAdisj.symm hA2c hA1c (by rw [hA_eq, Finset.union_comm]) hA1_ind h
  -- NOW R HAS ZERO GT-EDGES! Therefore every r ∈ R is GT-adjacent to ALL 6 vertices of A!
  have hR_all_A : ∀ r ∈ R, ∀ a ∈ A, G.Adj r a := by
    intro r hr a ha
    have hrR0 : (GT.neighborFinset r ∩ R).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact hR_ind r hr z (Finset.mem_inter.mp hz).2 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hz).1)
    have hrA6 : (GT.neighborFinset r ∩ A).card = 6 := by
      have h1 := hNr_split r hr
      have h2 : 6 ≤ GT.degree r := hdeg_ge6 r (Finset.mem_sdiff.mp hr).1
      have h3 : (GT.neighborFinset r ∩ A).card ≤ 6 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
      omega
    have heq : GT.neighborFinset r ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have : a ∈ GT.neighborFinset r ∩ A := by rw [heq]; exact ha
    exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp this).1).1
  -- Enumerate A1 = {a0, a1, a2}, A2 = {b0, b1, b2}, and pick 3 distinct vertices c0, c1, c2 ∈ insert v0 R!
  obtain ⟨a0, a1, a2, ha01, ha02, ha12, hA1_enum⟩ := Finset.card_eq_three.mp hA1c
  obtain ⟨b0, b1, b2, hb01, hb02, hb12, hA2_enum⟩ := Finset.card_eq_three.mp hA2c
  have hR_ge2 : 2 ≤ R.card := by omega
  obtain ⟨r1, hr1, r2, hr2, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  let a : Fin 3 → V := ![a0, a1, a2]
  let b : Fin 3 → V := ![b0, b1, b2]
  let c : Fin 3 → V := ![v0, r1, r2]
  have ha_mem : ∀ i : Fin 3, a i ∈ A1 := by
    intro i; fin_cases i <;> simp [a, hA1_enum]
  have hb_mem : ∀ j : Fin 3, b j ∈ A2 := by
    intro j; fin_cases j <;> simp [b, hA2_enum]
  have ha_inj : Function.Injective a := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [a] at h ⊢ <;>
      first | rfl | exact absurd h ha01 | exact absurd h ha02 | exact absurd h ha12 |
              exact absurd h.symm ha01 | exact absurd h.symm ha02 | exact absurd h.symm ha12
  have hb_inj : Function.Injective b := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [b] at h ⊢ <;>
      first | rfl | exact absurd h hb01 | exact absurd h hb02 | exact absurd h hb12 |
              exact absurd h.symm hb01 | exact absurd h.symm hb02 | exact absurd h.symm hb12
  have hr1_ne_v0 : r1 ≠ v0 := fun h => (Finset.mem_sdiff.mp hr1).2 (h ▸ Finset.mem_insert_self v0 A)
  have hr2_ne_v0 : r2 ≠ v0 := fun h => (Finset.mem_sdiff.mp hr2).2 (h ▸ Finset.mem_insert_self v0 A)
  have hc_inj : Function.Injective c := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [c] at h ⊢ <;>
      first | rfl | exact absurd h hr1_ne_v0.symm | exact absurd h hr2_ne_v0.symm |
              exact absurd h hr1_ne_v0 | exact absurd h hr12 |
              exact absurd h hr2_ne_v0 | exact absurd h hr12.symm
  have hc_notA : ∀ m : Fin 3, c m ∉ A := by
    intro m; fin_cases m
    · exact hv0_notA
    · exact fun h => (Finset.mem_sdiff.mp hr1).2 (Finset.mem_insert_of_mem h)
    · exact fun h => (Finset.mem_sdiff.mp hr2).2 (Finset.mem_insert_of_mem h)
  have hc_adj_A : ∀ m : Fin 3, ∀ x ∈ A, G.Adj (c m) x := by
    intro m x hx; fin_cases m
    · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).1
    · exact hR_all_A r1 hr1 x hx
    · exact hR_all_A r2 hr2 x hx
  -- Index set of edges between A1 and A2:
  let I : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p => G.Adj (a p.1) (b p.2)
  -- Explicit transversal S = {s(a i, b j) | (i, j) ∈ I}!
  let S : Finset (Sym2 V) := I.image fun p => s(a p.1, b p.2)
  -- Explicit edge-disjoint triangle packing T = {{a i, b j, c (i + j)} | (i, j) ∈ I}!
  let T : Finset (Finset V) := I.image fun p => ({a p.1, b p.2, c (p.1 + p.2)} : Finset V)
  have hab_ne : ∀ i j : Fin 3, a i ≠ b j := fun i j h =>
    Finset.disjoint_left.mp hAdisj (ha_mem i) (h ▸ hb_mem j)
  have hac_ne : ∀ i m : Fin 3, a i ≠ c m := fun i m h => hc_notA m (h ▸ hA1_sub (ha_mem i))
  have hbc_ne : ∀ j m : Fin 3, b j ≠ c m := fun j m h => hc_notA m (h ▸ hA2_sub (hb_mem j))
  -- T consists of triangles of G!
  have hT_tris : ∀ t ∈ T, G.IsNClique 3 t := by
    intro t ht
    obtain ⟨⟨i, j⟩, hpI, rfl⟩ := Finset.mem_image.mp ht
    have hab : G.Adj (a i) (b j) := (Finset.mem_filter.mp hpI).2
    have hbc : G.Adj (b j) (c (i + j)) := (hc_adj_A (i + j) (b j) (hA2_sub (hb_mem j))).symm
    have hac : G.Adj (a i) (c (i + j)) := (hc_adj_A (i + j) (a i) (hA1_sub (ha_mem i))).symm
    exact isNClique3_triple hab hbc hac
  -- Triangles of T are pairwise edge-disjoint (and distinct for distinct (i, j) ∈ I)!
  have hT_inj_disj : ∀ p q : Fin 3 × Fin 3, p ≠ q →
      (({a p.1, b p.2, c (p.1 + p.2)} : Finset V) ∩ {a q.1, b q.2, c (q.1 + q.2)}).card ≤ 1 := by
    intro ⟨i1, j1⟩ ⟨i2, j2⟩ hne
    -- Every vertex of {a i1, b j1, c (i1+j1)} belongs to a different one of A1, A2, Aᶜ!
    -- So the intersection can ONLY contain a i1 (if i1=i2), b j1 (if j1=j2), c (i1+j1) (if i1+j1=i2+j2)!
    -- If ≥ 2 of those three equalities hold in Fin 3, then ALL THREE hold, so (i1, j1) = (i2, j2)!
    have hmem : ∀ z ∈ ({a i1, b j1, c (i1 + j1)} : Finset V) ∩ {a i2, b j2, c (i2 + j2)},
        (z = a i1 ∧ i1 = i2) ∨ (z = b j1 ∧ j1 = j2) ∨ (z = c (i1 + j1) ∧ i1 + j1 = i2 + j2) := by
      intro z hz
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · rcases h2 with h | h | h
        · exact Or.inl ⟨rfl, ha_inj h⟩
        · exact absurd h (hab_ne i1 j2)
        · exact absurd h (hac_ne i1 (i2 + j2))
      · rcases h2 with h | h | h
        · exact absurd h.symm (hab_ne i2 j1)
        · exact Or.inr (Or.inl ⟨rfl, hb_inj h⟩)
        · exact absurd h (hbc_ne j1 (i2 + j2))
      · rcases h2 with h | h | h
        · exact absurd h.symm (hac_ne i2 (i1 + j1))
        · exact absurd h.symm (hbc_ne j2 (i1 + j1))
        · exact Or.inr (Or.inr ⟨rfl, hc_inj h⟩)
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    rcases hmem x hx with ⟨rfl, hi⟩ | ⟨rfl, hj⟩ | ⟨rfl, hs⟩ <;>
      rcases hmem y hy with ⟨rfl, hi'⟩ | ⟨rfl, hj'⟩ | ⟨rfl, hs'⟩
    · rfl
    · exact absurd (Prod.ext hi hj') hne
    · have hj' : j1 = j2 := by subst hi; exact add_left_cancel hs'
      exact absurd (Prod.ext hi hj') hne
    · exact absurd (Prod.ext hi' hj) hne
    · rfl
    · have hi' : i1 = i2 := by subst hj; exact add_right_cancel hs'
      exact absurd (Prod.ext hi' hj) hne
    · have hj' : j1 = j2 := by subst hi'; exact add_left_cancel hs
      exact absurd (Prod.ext hi' hj') hne
    · have hi' : i1 = i2 := by subst hj'; exact add_right_cancel hs
      exact absurd (Prod.ext hi' hj') hne
    · rfl
  have hT_disj : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1 := by
    intro t ht u hu htu
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
    exact hT_inj_disj p q (fun h => htu (by rw [h]))
  have hT_card : T.card = I.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    dsimp only at heq
    by_contra hne
    have h1 := hT_inj_disj p q hne
    rw [heq, Finset.inter_self] at h1
    have h3 := (hT_tris _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)).2
    omega
  have hS_le : S.card ≤ I.card := Finset.card_image_le
  have hT_le_k : T.card ≤ k := hk T hT_tris hT_disj
  -- Finally prove (G.deleteEdges S).CliqueFree 3!
  refine ⟨S, by omega, ?_⟩
  intro t ht
  obtain ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, rfl⟩ := Finset.card_eq_three.mp ht.2
  have hxy := SimpleGraph.deleteEdges_adj.mp (ht.1 (by simp) (by simp) hxy_ne)
  have hxz := SimpleGraph.deleteEdges_adj.mp (ht.1 (by simp) (by simp) hxz_ne)
  have hyz := SimpleGraph.deleteEdges_adj.mp (ht.1 (by simp) (by simp) hyz_ne)
  -- Since {x, y, z} is a triangle in G, all 3 edges are in GT and x, y, z ∈ VT = A ∪ {v0} ∪ R!
  have hxyT : GT.Adj x y := ⟨hxy.1, z, hxz.1, hyz.1⟩
  have hxzT : GT.Adj x z := ⟨hxz.1, y, hxy.1, hyz.1.symm⟩
  have hyzT : GT.Adj y z := ⟨hyz.1, x, hxy.1.symm, hxz.1.symm⟩
  have hxVT : x ∈ VT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hxyT⟩
  have hyVT : y ∈ VT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxyT.symm⟩
  have hzVT : z ∈ VT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxzT.symm⟩
  -- No two vertices of VT \ A (= insert v0 R) can be GT-adjacent!
  have hnotA_ind : ∀ p ∈ VT, ∀ q ∈ VT, p ∉ A → q ∉ A → ¬ GT.Adj p q := by
    intro p hp q hq hpA hqA hpq
    by_cases hpv : p = v0
    · subst hpv; exact hqA ((SimpleGraph.mem_neighborFinset _ _ _).mpr hpq)
    · by_cases hqv : q = v0
      · subst hqv; exact hpA ((SimpleGraph.mem_neighborFinset _ _ _).mpr hpq.symm)
      · exact hR_ind p (Finset.mem_sdiff.mpr ⟨hp, by simp [hpv, hpA]⟩)
          q (Finset.mem_sdiff.mpr ⟨hq, by simp [hqv, hqA]⟩) hpq
  -- Any GT-edge with BOTH endpoints in A is in S (one in A1, one in A2)!
  have hinS : ∀ p ∈ A, ∀ q ∈ A, G.Adj p q → s(p, q) ∈ (S : Set (Sym2 V)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe]
    have hex_i : ∀ w ∈ A1, ∃ i : Fin 3, a i = w := by
      intro w hw; rw [hA1_enum] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have hex_j : ∀ w ∈ A2, ∃ j : Fin 3, b j = w := by
      intro w hw; rw [hA2_enum] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rw [hA_eq, Finset.mem_union] at hp hq
    rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
    · exact absurd hpq (hA1_ind p hp1 q hq1)
    · obtain ⟨i, rfl⟩ := hex_i p hp1; obtain ⟨j, rfl⟩ := hex_j q hq2
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := hex_i q hq1; obtain ⟨j, rfl⟩ := hex_j p hp2
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.symm⟩, Sym2.eq_swap⟩
    · exact absurd hpq (hA2_ind p hp2 q hq2)
  -- At least two of x, y, z MUST be in A (since no two outside A can be GT-adjacent)!
  by_cases hxA : x ∈ A
  · by_cases hyA : y ∈ A
    · exact hxy.2 (hinS x hxA y hyA hxy.1)
    · by_cases hzA : z ∈ A
      · exact hxz.2 (hinS x hxA z hzA hxz.1)
      · exact hnotA_ind y hyVT z hzVT hyA hzA hyzT
  · by_cases hyA : y ∈ A
    · by_cases hzA : z ∈ A
      · exact hyz.2 (hinS y hyA z hzA hyz.1)
      · exact hnotA_ind x hxVT z hzVT hxA hzA hxzT
    · exact hnotA_ind x hxVT y hyVT hxA hyA hxyT

end OMA.P_Tuza_K4Free_Le10

theorem OMA.solution : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1.H1 :=
  OMA.P_Tuza_K4Free_Le10.main_proof
