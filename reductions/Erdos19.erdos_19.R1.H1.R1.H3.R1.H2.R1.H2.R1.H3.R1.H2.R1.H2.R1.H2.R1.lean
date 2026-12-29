import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1` (A3):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2` on 3-Stage Exact Galvin-Rank Bipartite + Bipartite +
(Subcubic 4-List OR `L''`-Degenerate Greedy) coloring of the High-Slack core `E* ⊆ L_2`:
- `H1` (proved in `.H1`): `E*` is closed by the 3-Stage Exact Galvin-Rank Engine.
- `H2`: Remaining core where `E*` fails 3-Stage Exact Galvin-Rank Bipartite + Bipartite + (Subcubic/Degenerate). -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- H1: Closed by 3-Stage Exact Galvin-Rank Bipartite + Bipartite + (Subcubic/Degenerate) on `E*`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    let L3 := L.filter fun a => 3 ≤ a.card
    let L2 := L.filter fun a => a.card = 2
    let deg (S : Finset (Finset (Fin n))) (v : Fin n) := (S.filter fun a => v ∈ a).card
    let t := deg L3
    (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
    (∃ E0 ⊆ L2,
      (∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        deg (E0 ∪ S) u + deg (E0 ∪ S) v + t u + t v ≤ n + 1) ∧
      (∃ A₁ A₂ : Finset (Fin n), ∃ rk₁ rk₂ : Fin n × Fin n → ℕ, let E1 := E0.filter fun e => (e ∩ A₁).card = 1; let E2 := (E0 \ E1).filter fun e => (e ∩ A₂).card = 1; let E3 := (E0 \ E1) \ E2; let E12 := E1 ∪ E2; let G (A : Finset (Fin n)) E := (A ×ˢ (univ \ A)).filter fun p => ({p.1, p.2} : Finset _) ∈ E; let ok (G' : Finset (Fin n × Fin n)) (r : _ → ℕ) P := (∀ e ∈ G', ∀ f ∈ G', e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → r e ≠ r f) ∧ ∀ e ∈ G', (G'.filter fun f => f.1 = e.1 ∧ r f < r e).card + (G'.filter fun f => f.2 = e.2 ∧ r e < r f).card + deg P e.1 + deg P e.2 + t e.1 + t e.2 < n; let d12 u v := deg E12 u + deg E12 v + t u + t v; ok (G A₁ E1) rk₁ ∅ ∧ ok (G A₂ E2) rk₂ E1 ∧ (((∀ v, deg E3 v ≤ 3) ∧ ∀ e ∈ E3, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E3 u + deg E3 v + 2 * d12 u v ≤ 2 * n) ∨ (∀ S ⊆ E3, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → deg S u + deg S v + d12 u v ≤ n + 1)))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Residual core failing 3-Stage Exact Galvin-Rank Bipartite + Bipartite + (Subcubic/Degenerate). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n → (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (∀ b ∈ L, 2 * b.card < n) →
    let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
    let deg (S : Finset (Finset (Fin n))) (v : Fin n) := (S.filter fun a => v ∈ a).card; let t := deg L3
    n < L3.card →
    (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
    (∃ E0 ⊆ L2, E0.Nonempty ∧
      (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg E0 u + deg E0 v + t u + t v) ∧
      (∃ v : Fin n, 4 ≤ deg E0 v) ∧
      ¬ (∃ A₁ A₂ : Finset (Fin n), ∃ rk₁ rk₂ : Fin n × Fin n → ℕ, let E1 := E0.filter fun e => (e ∩ A₁).card = 1; let E2 := (E0 \ E1).filter fun e => (e ∩ A₂).card = 1; let E3 := (E0 \ E1) \ E2; let E12 := E1 ∪ E2; let G (A : Finset (Fin n)) E := (A ×ˢ (univ \ A)).filter fun p => ({p.1, p.2} : Finset _) ∈ E; let ok (G' : Finset (Fin n × Fin n)) (r : _ → ℕ) P := (∀ e ∈ G', ∀ f ∈ G', e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → r e ≠ r f) ∧ ∀ e ∈ G', (G'.filter fun f => f.1 = e.1 ∧ r f < r e).card + (G'.filter fun f => f.2 = e.2 ∧ r e < r f).card + deg P e.1 + deg P e.2 + t e.1 + t e.2 < n; let d12 u v := deg E12 u + deg E12 v + t u + t v; ok (G A₁ E1) rk₁ ∅ ∧ ok (G A₂ E2) rk₂ E1 ∧ (((∀ v, deg E3 v ≤ 3) ∧ ∀ e ∈ E3, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E3 u + deg E3 v + 2 * d12 u v ≤ 2 * n) ∨ (∀ S ⊆ E3, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → deg S u + deg S v + d12 u v ≤ n + 1)))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L hn13 hsize hlin hcov hcore hfilt hsmall hL3big
  dsimp only
  intro hdeg3 hE0_old
  let L3 := L.filter fun a => 3 ≤ a.card
  let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) (v : Fin n) := (S.filter fun a => v ∈ a).card
  let t := deg L3
  let P_hs (S : Finset (Finset (Fin n))) :=
    S ⊆ L2 ∧ ∀ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg S u + deg S v + t u + t v
  obtain ⟨E0_old, hE0_oldL2, hE0_old_ne, hE0_old_hs, hE0_old_deg4, _, _⟩ := hE0_old
  let cands := L2.powerset.filter P_hs
  have hcands_ne : cands.Nonempty := ⟨E0_old, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hE0_oldL2, hE0_oldL2, fun e he u hu v hv huv => (hE0_old_hs e he u hu v hv huv).1⟩⟩
  obtain ⟨E0, hE0_mem, hE0_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  obtain ⟨hE0L2, hE0_hs⟩ := (Finset.mem_filter.mp hE0_mem).2
  have hE0_peel : ∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      deg (E0 ∪ S) u + deg (E0 ∪ S) v + t u + t v ≤ n + 1 := by
    intro S hS hSne
    by_contra hno
    push Not at hno
    have hES_L2 : E0 ∪ S ⊆ L2 := Finset.union_subset hE0L2 (hS.trans Finset.sdiff_subset)
    have hES_hs : P_hs (E0 ∪ S) := by
      refine ⟨hES_L2, fun e he u hu v hv huv => ?_⟩
      rcases Finset.mem_union.mp he with he0 | heS
      · have h1 := hE0_hs e he0 u hu v hv huv
        have hdu : deg E0 u ≤ deg (E0 ∪ S) u := Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        have hdv : deg E0 v ≤ deg (E0 ∪ S) v := Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        omega
      · obtain ⟨u', hu', v', hv', huv', hgt⟩ := hno e heS
        have he2 : e.card = 2 := (Finset.mem_filter.mp (hES_L2 he)).2
        have hpair : e = {u', v'} := by
          have hsub : ({u', v'} : Finset (Fin n)) ⊆ e := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv', he2])).symm
        have hu_in : u ∈ ({u', v'} : Finset (Fin n)) := hpair ▸ hu
        have hv_in : v ∈ ({u', v'} : Finset (Fin n)) := hpair ▸ hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
        rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
        · exact (huv rfl).elim
        · omega
        · omega
        · exact (huv rfl).elim
    have hlt : E0.card < (E0 ∪ S).card := by
      obtain ⟨e, heS⟩ := hSne
      have he_not : e ∉ E0 := (Finset.mem_sdiff.mp (hS heS)).2
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => he_not (h ▸ Finset.mem_union_right _ heS)⟩)
    have hle := hE0_max (E0 ∪ S) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hES_L2, hES_hs⟩)
    omega
  by_cases h3s : ∃ A₁ A₂ : Finset (Fin n), ∃ rk₁ rk₂ : Fin n × Fin n → ℕ, let E1 := E0.filter fun e => (e ∩ A₁).card = 1; let E2 := (E0 \ E1).filter fun e => (e ∩ A₂).card = 1; let E3 := (E0 \ E1) \ E2; let E12 := E1 ∪ E2; let G (A : Finset (Fin n)) E := (A ×ˢ (univ \ A)).filter fun p => ({p.1, p.2} : Finset _) ∈ E; let ok (G' : Finset (Fin n × Fin n)) (r : _ → ℕ) P := (∀ e ∈ G', ∀ f ∈ G', e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → r e ≠ r f) ∧ ∀ e ∈ G', (G'.filter fun f => f.1 = e.1 ∧ r f < r e).card + (G'.filter fun f => f.2 = e.2 ∧ r e < r f).card + deg P e.1 + deg P e.2 + t e.1 + t e.2 < n; let d12 u v := deg E12 u + deg E12 v + t u + t v; ok (G A₁ E1) rk₁ ∅ ∧ ok (G A₂ E2) rk₂ E1 ∧ (((∀ v, deg E3 v ≤ 3) ∧ ∀ e ∈ E3, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E3 u + deg E3 v + 2 * d12 u v ≤ 2 * n) ∨ (∀ S ⊆ E3, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → deg S u + deg S v + d12 u v ≤ n + 1))
  · exact h1 n L hn13 hsize hlin hcov hdeg3 ⟨E0, hE0L2, hE0_peel, h3s⟩
  · have hE0_ne : E0.Nonempty := by
      have hge := hE0_max E0_old (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hE0_oldL2, hE0_oldL2, fun e he u hu v hv huv => (hE0_old_hs e he u hu v hv huv).1⟩)
      exact Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hE0_old_ne) hge)
    have hE0_deg4 : ∃ v : Fin n, 4 ≤ deg E0 v := by
      by_contra hsub3
      push Not at hsub3
      apply h3s
      refine ⟨∅, ∅, fun _ => 0, fun _ => 0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro e he; simp at he
      · intro v
        have hsub : ((E0 \ E0.filter fun e => (e ∩ ∅).card = 1) \
            (E0 \ E0.filter fun e => (e ∩ ∅).card = 1).filter fun e => (e ∩ ∅).card = 1) ⊆ E0 :=
          Finset.sdiff_subset.trans Finset.sdiff_subset
        have hle := Finset.card_le_card (Finset.filter_subset_filter (fun e => v ∈ e) hsub)
        have h3 := hsub3 v; dsimp only [deg] at h3 ⊢; omega
      · intro e he u hu v hv huv
        have heE0 : e ∈ E0 := (Finset.sdiff_subset.trans Finset.sdiff_subset) he
        have he2 : e.card = 2 := (Finset.mem_filter.mp (hE0L2 heE0)).2
        have hdeg_le : ∀ w : Fin n, deg E0 w + 2 * t w ≤ n - 1 := by
          intro w
          let S2 := E0.filter (fun f => w ∈ f)
          let S3 := L3.filter (fun a => w ∈ a)
          have hdisj : Disjoint S2 S3 := Finset.disjoint_left.mpr fun a h1 h2 => by
            have := (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp h1).1)).2
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
          have hpw : ((S2 ∪ S3 : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
              (fun a => a.erase w) := by
            intro a₁ h1 a₂ h2 hne
            exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
              have hxw : x ≠ w := (Finset.mem_erase.mp hx1).1
              have ha1L : a₁ ∈ L := by
                rcases Finset.mem_union.mp h1 with h | h
                · exact (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp h).1)).1
                · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
              have ha2L : a₂ ∈ L := by
                rcases Finset.mem_union.mp h2 with h | h
                · exact (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp h).1)).1
                · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
              have hw1 : w ∈ a₁ := by
                rcases Finset.mem_union.mp h1 with h | h
                · exact (Finset.mem_filter.mp h).2
                · exact (Finset.mem_filter.mp h).2
              have hw2 : w ∈ a₂ := by
                rcases Finset.mem_union.mp h2 with h | h
                · exact (Finset.mem_filter.mp h).2
                · exact (Finset.mem_filter.mp h).2
              have hsub2 : ({x, w} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
                · exact Finset.mem_inter.mpr ⟨hw1, hw2⟩
              have h2c : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hxw).symm ▸ Finset.card_le_card hsub2
              have := hlin a₁ ha1L a₂ ha2L hne; omega
          have hsum : S2.card + 2 * S3.card ≤ ((S2 ∪ S3).biUnion fun a => a.erase w).card := by
            rw [Finset.card_biUnion hpw, Finset.sum_union hdisj]
            refine Nat.add_le_add ?_ ?_
            · calc S2.card = ∑ _a ∈ S2, 1 := by simp
                _ ≤ ∑ a ∈ S2, (a.erase w).card := Finset.sum_le_sum fun a ha => by
                    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2,
                        (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp ha).1)).2]
            · calc 2 * S3.card = ∑ _a ∈ S3, 2 := by simp [mul_comm]
                _ ≤ ∑ a ∈ S3, (a.erase w).card := Finset.sum_le_sum fun a ha => by
                    have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]; omega
          have hsubU : (S2 ∪ S3).biUnion (fun a => a.erase w) ⊆ Finset.univ.erase w :=
            Finset.biUnion_subset.mpr fun a _ x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
          have hcard := Finset.card_le_card hsubU
          rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin] at hcard
          change S2.card + 2 * S3.card ≤ n - 1; omega
        have h1 := hdeg_le u; have h2 := hdeg_le v
        have h3u := hsub3 u; have h3v := hsub3 v
        have he12_emp : (E0.filter fun f => (f ∩ ∅).card = 1) ∪
            (E0 \ E0.filter fun f => (f ∩ ∅).card = 1).filter (fun f => (f ∩ ∅).card = 1) = ∅ := by ext x; simp
        have hE3_eq : (E0 \ E0.filter fun f => (f ∩ ∅).card = 1) \
            (E0 \ E0.filter fun f => (f ∩ ∅).card = 1).filter (fun f => (f ∩ ∅).card = 1) = E0 := by ext x; simp
        change 2 + deg _ u + deg _ v + 2 * (deg _ u + deg _ v + t u + t v) ≤ 2 * n
        rw [he12_emp, hE3_eq]
        have h0u : deg ∅ u = 0 := by simp [deg]
        have h0v : deg ∅ v = 0 := by simp [deg]
        have hs := hE0_hs e heE0 u hu v hv huv
        dsimp only [deg, t] at h1 h2 h3u h3v h0u h0v hs ⊢; omega
    exact h2 n L hn13 hsize hlin hcov hcore hsmall hL3big hdeg3 ⟨E0, hE0L2, hE0_ne, hE0_hs, hE0_deg4, h3s⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
