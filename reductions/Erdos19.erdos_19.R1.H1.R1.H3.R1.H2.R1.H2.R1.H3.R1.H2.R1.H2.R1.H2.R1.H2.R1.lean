import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1` (A3 Wave 6):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2` on Bidirectional Bondy-Boppana-Siegel Kernel-Perfect Orientation + Subcubic 4-List
coloring of the High-Slack core `E* ⊆ L_2` (subsuming all `k`-stage Galvin-bipartite + degenerate stacks
and all Maffray kernel-perfect line graphs in both orders with Subcubic 4-List):
- `H1` (proved in `.H1`): `E*` is closed by Bidirectional Kernel-Perfect + Subcubic 4-List.
- `H2`: Remaining `(n-1)`-degenerate `L_3` core where `E*` fails Bidirectional Kernel-Perfect + Subcubic 4-List. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: Closed by Bidirectional Kernel-Perfect Orientation + Subcubic 4-List on `E*`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  13 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) v := (S.filter fun a => v ∈ a).card; let t := deg L3
  (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
  (∃ E0 ⊆ L2, (∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
    deg (E0 ∪ S) u + deg (E0 ∪ S) v + t u + t v ≤ n + 1) ∧ (∃ E_kp ⊆ E0, ∃ D : Finset (Fin n) → Finset (Fin n) → Prop, let E_s := E0 \ E_kp; (∀ S ⊆ E_kp, S.Nonempty → ∃ K ⊆ S, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b) ∧ ∀ a ∈ S \ K, ∃ b ∈ K, (a ∩ b).Nonempty ∧ D a b) ∧ (((∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + t u + t v < n) ∧ (∀ v, deg E_s v ≤ 3) ∧ ∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (deg E_kp u + deg E_kp v + t u + t v) ≤ 2 * n) ∨ ((∀ v, deg E_s v ≤ 3) ∧ (∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (t u + t v) ≤ 2 * n) ∧ ∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + deg E_s u + deg E_s v + t u + t v < n)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Residual `(n-1)`-degenerate `L_3` core failing Bidirectional Kernel-Perfect + Subcubic 4-List. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  13 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  (∀ b ∈ L, 2 * b.card < n) →
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) v := (S.filter fun a => v ∈ a).card; let t := deg L3
  n < L3.card →
  (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
  (∃ E0 ⊆ L2, E0.Nonempty ∧ (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg E0 u + deg E0 v + t u + t v) ∧
    (∃ v, 4 ≤ deg E0 v) ∧ ¬ (∃ E_kp ⊆ E0, ∃ D : Finset (Fin n) → Finset (Fin n) → Prop, let E_s := E0 \ E_kp; (∀ S ⊆ E_kp, S.Nonempty → ∃ K ⊆ S, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b) ∧ ∀ a ∈ S \ K, ∃ b ∈ K, (a ∩ b).Nonempty ∧ D a b) ∧ (((∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + t u + t v < n) ∧ (∀ v, deg E_s v ≤ 3) ∧ ∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (deg E_kp u + deg E_kp v + t u + t v) ≤ 2 * n) ∨ ((∀ v, deg E_s v ≤ 3) ∧ (∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (t u + t v) ≤ 2 * n) ∧ ∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + deg E_s u + deg E_s v + t u + t v < n)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L hn13 hsize hlin hcov hcore hsmall
  dsimp only
  intro hL3big hdeg3 hE0_old
  let L3 := L.filter fun a => 3 ≤ a.card
  let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) v := (S.filter fun a => v ∈ a).card
  let t := deg L3
  let P_hs (S : Finset (Finset (Fin n))) :=
    S ⊆ L2 ∧ ∀ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg S u + deg S v + t u + t v
  obtain ⟨E0_old, hE0_oldL2, hE0_old_ne, hE0_old_hs, _, _⟩ := hE0_old
  let cands := L2.powerset.filter P_hs
  have hcands_ne : cands.Nonempty := ⟨E0_old, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hE0_oldL2, hE0_oldL2, hE0_old_hs⟩⟩
  obtain ⟨E0, hE0_mem, hE0_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  obtain ⟨hE0L2, hE0_hs⟩ := (Finset.mem_filter.mp hE0_mem).2
  have hE0_peel : ∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      deg (E0 ∪ S) u + deg (E0 ∪ S) v + t u + t v ≤ n + 1 := by
    intro S hS hSne
    by_contra hno; push Not at hno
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
  by_cases hkp_cond : ∃ E_kp ⊆ E0, ∃ D : Finset (Fin n) → Finset (Fin n) → Prop, let E_s := E0 \ E_kp; (∀ S ⊆ E_kp, S.Nonempty → ∃ K ⊆ S, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b) ∧ ∀ a ∈ S \ K, ∃ b ∈ K, (a ∩ b).Nonempty ∧ D a b) ∧ (((∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + t u + t v < n) ∧ (∀ v, deg E_s v ≤ 3) ∧ ∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (deg E_kp u + deg E_kp v + t u + t v) ≤ 2 * n) ∨ ((∀ v, deg E_s v ≤ 3) ∧ (∀ e ∈ E_s, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E_s u + deg E_s v + 2 * (t u + t v) ≤ 2 * n) ∧ ∀ e ∈ E_kp, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ((E_kp.erase e).filter fun f => (e ∩ f).Nonempty ∧ D e f).card + deg E_s u + deg E_s v + t u + t v < n))
  · exact h1 n L hn13 hsize hlin hcov hdeg3 ⟨E0, hE0L2, hE0_peel, hkp_cond⟩
  · have hE0_ne : E0.Nonempty := by
      have hge := hE0_max E0_old (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE0_oldL2, hE0_oldL2, hE0_old_hs⟩)
      exact Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hE0_old_ne) hge)
    have hE0_deg4 : ∃ v, 4 ≤ deg E0 v := by
        by_contra hsub3; push Not at hsub3; apply hkp_cond
        refine ⟨∅, Finset.empty_subset _, fun _ _ => False, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
        · intro S hS hSne; obtain ⟨a, ha⟩ := hSne; exact (Finset.notMem_empty a (hS ha)).elim
        · intro e he; exact (Finset.notMem_empty e he).elim
        · intro v; rw [Finset.sdiff_empty]; have := hsub3 v; dsimp only [deg] at this ⊢; omega
        · intro e he u hu v hv huv
          rw [Finset.sdiff_empty] at he ⊢
          have hdeg_le : ∀ w : Fin n, deg E0 w + 2 * t w ≤ n - 1 := by
            intro w
            let S2 := E0.filter (fun f => w ∈ f)
            let S3' := L3.filter (fun a => w ∈ a)
            have hdisj : Disjoint S2 S3' := Finset.disjoint_left.mpr fun a h1 h2 => by
              have := (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp h1).1)).2
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
            have hpw : ((S2 ∪ S3' : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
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
                have hw1 : w ∈ a₁ := by rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2
                have hw2 : w ∈ a₂ := by rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2
                have hsub2 : ({x, w} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
                  · exact Finset.mem_inter.mpr ⟨hw1, hw2⟩
                have h2c : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hxw).symm ▸ Finset.card_le_card hsub2
                have := hlin a₁ ha1L a₂ ha2L hne; omega
            have hsum : S2.card + 2 * S3'.card ≤ ((S2 ∪ S3').biUnion fun a => a.erase w).card := by
              rw [Finset.card_biUnion hpw, Finset.sum_union hdisj]
              refine Nat.add_le_add ?_ ?_
              · calc S2.card = ∑ _a ∈ S2, 1 := by simp
                  _ ≤ ∑ a ∈ S2, (a.erase w).card := Finset.sum_le_sum fun a ha => by
                      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2,
                          (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp ha).1)).2]
              · calc 2 * S3'.card = ∑ _a ∈ S3', 2 := by simp [mul_comm]
                  _ ≤ ∑ a ∈ S3', (a.erase w).card := Finset.sum_le_sum fun a ha => by
                      have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]; omega
            have hsubU : (S2 ∪ S3').biUnion (fun a => a.erase w) ⊆ Finset.univ.erase w :=
              Finset.biUnion_subset.mpr fun a _ x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
            have hcard := Finset.card_le_card hsubU
            rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin] at hcard
            change S2.card + 2 * S3'.card ≤ n - 1; omega
          have h1 := hdeg_le u; have h2 := hdeg_le v
          have h3u := hsub3 u; have h3v := hsub3 v
          have h0u : deg ∅ u = 0 := by simp [deg]
          have h0v : deg ∅ v = 0 := by simp [deg]
          dsimp only [deg, t] at h1 h2 h3u h3v h0u h0v ⊢; omega
    exact h2 n L hn13 hsize hlin hcov hcore hsmall hL3big hdeg3 ⟨E0, hE0L2, hE0_ne, hE0_hs, hE0_deg4, hkp_cond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
