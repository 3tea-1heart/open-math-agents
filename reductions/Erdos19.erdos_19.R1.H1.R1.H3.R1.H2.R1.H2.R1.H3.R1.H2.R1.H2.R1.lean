import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1`:
Extracts a maximal High-Slack core `E* ⊆ L_2`, proves `∀ e ∈ E*, t(u) + t(v) + 4 ≤ n`, and splits
`R1.H2.R1.H2.R1.H3.R1.H2.R1.H2` into:
- `H1`: Two-Stage Bipartite Galvin (`E* = E_1 ∪ E_2` both bipartite, covering 4-colorable `E*`) OR
  Reverse-Order Bipartite-Galvin-First + Subcubic-Second (`E_1` bipartite Galvin, `E_2` subcubic).
- `H2`: Narrowed open leaf with explicit `t(u) + t(v) + 4 ≤ n` on `E*` and excluding both regimes. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical


private lemma high_slack_t_sum_le {n : ℕ} {L E0 : Finset (Finset (Fin n))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (hE0_core : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      n + 2 ≤ (E0.filter fun f => u ∈ f).card + (E0.filter fun f => v ∈ f).card +
        ((L.filter fun a => 3 ≤ a.card).filter fun a => u ∈ a).card +
        ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card) :
    ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      ((L.filter fun a => 3 ≤ a.card).filter fun a => u ∈ a).card +
      ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card + 4 ≤ n := by
  classical
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  have hdeg_cap : ∀ w : Fin n, (E0.filter fun f => w ∈ f).card + 2 * (L3.filter fun a => w ∈ a).card ≤ n - 1 := by
    intro w
    have hdisj : ((L.filter fun a => w ∈ a) : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.erase w) := by
      intro a₁ ha₁ a₂ ha₂ hne
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      obtain ⟨hzw, hza1⟩ := Finset.mem_erase.mp hz1
      obtain ⟨_, hza2⟩ := Finset.mem_erase.mp hz2
      have hsub : ({w, z} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2⟩
        · exact Finset.mem_inter.mpr ⟨hza1, hza2⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hzw.symm).symm.trans_le (Finset.card_le_card hsub)
      have h1 := hlin a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 hne; omega
    have hsub : (L.filter fun a => w ∈ a).biUnion (fun a => a.erase w) ⊆ (Finset.univ : Finset (Fin n)).erase w := by
      intro z hz; obtain ⟨a, _, hza⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hza).1, Finset.mem_univ z⟩
    have hle_n : ∑ a ∈ L.filter (fun a => w ∈ a), (a.erase w).card ≤ n - 1 := by
      rw [← Finset.card_biUnion hdisj]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin] at h1; exact h1
    have hdisj23 : Disjoint (E0.filter fun f => w ∈ f) (L3.filter fun a => w ∈ a) :=
      Finset.disjoint_left.mpr fun a h1 h2 => by
        have := (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp h1).1)).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
    have hunion : (E0.filter fun f => w ∈ f) ∪ (L3.filter fun a => w ∈ a) ⊆ L.filter (fun a => w ∈ a) := by
      refine Finset.union_subset ?_ ?_
      · intro a ha; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp ha).1)).1, (Finset.mem_filter.mp ha).2⟩
      · intro a ha; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
    have hsum_le : ∑ a ∈ (E0.filter fun f => w ∈ f) ∪ (L3.filter fun a => w ∈ a), (a.erase w).card ≤ n - 1 :=
      (Finset.sum_le_sum_of_subset hunion).trans hle_n
    rw [Finset.sum_union hdisj23] at hsum_le
    have h1 : (E0.filter fun f => w ∈ f).card ≤ ∑ a ∈ E0.filter (fun f => w ∈ f), (a.erase w).card := by
      calc (E0.filter fun f => w ∈ f).card = ∑ _a ∈ E0.filter (fun f => w ∈ f), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun a ha => by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]
            have := hsize a (Finset.mem_filter.mp (hE0L2 (Finset.mem_filter.mp ha).1)).1; omega
    have h2 : 2 * (L3.filter fun a => w ∈ a).card ≤ ∑ a ∈ L3.filter (fun a => w ∈ a), (a.erase w).card := by
      calc 2 * (L3.filter fun a => w ∈ a).card = ∑ _a ∈ L3.filter (fun a => w ∈ a), 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun a ha => by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2; omega
    omega
  intro e he u hu v hv huv
  have h1 := hE0_core e he u hu v hv huv
  have h2 := hdeg_cap u
  have h3 := hdeg_cap v
  dsimp only [L3] at h2 h3; omega

/-- H1: `(n - 1)`-degenerate `L_{≥3}` with maximal High-Slack core `E*` solvable via Two-Stage Bipartite Galvin or Reverse-Order Galvin+Subcubic. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    let deg (S : Finset (Finset (Fin n))) (v : Fin n) := (S.filter fun a => v ∈ a).card
    (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
    (∃ E0 ⊆ L2,
      (∀ F ⊆ L2, E0 ⊆ F → E0 ≠ F →
        ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ deg F u + deg F v + deg L3 u + deg L3 v ≤ n + 1) ∧
      ((∃ A₁ A₂ : Finset (Fin n), ∃ D₁ D₂ : ℕ,
          let E1 := E0.filter fun e => (e ∩ A₁).card = 1
          let E2 := E0.filter fun e => (e ∩ A₁).card ≠ 1
          (∀ e ∈ E2, (e ∩ A₂).card = 1) ∧
          (∀ v : Fin n, deg E1 v ≤ D₁) ∧ (∀ e ∈ E1, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D₁ + deg L3 u + deg L3 v ≤ n) ∧
          (∀ v : Fin n, deg E2 v ≤ D₂) ∧
          (∀ e ∈ E2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D₂ + deg E1 u + deg E1 v + deg L3 u + deg L3 v ≤ n)) ∨
       (∃ A : Finset (Fin n), ∃ D : ℕ,
          let E1 := E0.filter fun e => (e ∩ A).card = 1
          let E2 := E0.filter fun e => (e ∩ A).card ≠ 1
          (∀ v : Fin n, deg E1 v ≤ D) ∧ (∀ e ∈ E1, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D + deg L3 u + deg L3 v ≤ n) ∧
          (∀ v : Fin n, deg E2 v ≤ 3) ∧
          (∀ e ∈ E2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
            2 + deg E2 u + deg E2 v + 2 * (deg E1 u + deg E1 v + deg L3 u + deg L3 v) ≤ 2 * n)))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Narrowed open leaf with explicit `t(u) + t(v) + 4 ≤ n` on `E*`, excluding Two-Stage Bipartite Galvin and Reverse-Order Galvin+Subcubic. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    13 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    ¬ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card)) →
    (∀ b ∈ L, 2 * b.card < n) →
    n < (L.filter fun a => 3 ≤ a.card).card →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    let deg (S : Finset (Finset (Fin n))) (v : Fin n) := (S.filter fun a => v ∈ a).card
    let t := deg L3
    (∀ S ⊆ L3, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) →
    (∃ E0 ⊆ L2, E0.Nonempty ∧
      (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg E0 u + deg E0 v + t u + t v ∧ t u + t v + 4 ≤ n) ∧
      (∃ v : Fin n, 4 ≤ deg E0 v) ∧
      ¬ (∃ A₁ A₂ : Finset (Fin n), ∃ D₁ D₂ : ℕ,
        let E1 := E0.filter fun e => (e ∩ A₁).card = 1
        let E2 := E0.filter fun e => (e ∩ A₁).card ≠ 1
        (∀ e ∈ E2, (e ∩ A₂).card = 1) ∧
        (∀ v, deg E1 v ≤ D₁) ∧ (∀ e ∈ E1, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D₁ + t u + t v ≤ n) ∧
        (∀ v, deg E2 v ≤ D₂) ∧ (∀ e ∈ E2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D₂ + deg E1 u + deg E1 v + t u + t v ≤ n)) ∧
      ¬ (∃ A : Finset (Fin n), ∃ D : ℕ,
        let E1 := E0.filter fun e => (e ∩ A).card = 1
        let E2 := E0.filter fun e => (e ∩ A).card ≠ 1
        (∀ v, deg E1 v ≤ D) ∧ (∀ e ∈ E1, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D + t u + t v ≤ n) ∧
        (∀ v, deg E2 v ≤ 3) ∧
        (∀ e ∈ E2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E2 u + deg E2 v + 2 * (deg E1 u + deg E1 v + t u + t v) ≤ 2 * n))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n L hn13 hsize hlin hcov hcore hnot13 hsmall hdense
  dsimp only
  intro hdeg3 ⟨E_init, hEiL2, hEi_ne, hEi_core, _, _, _⟩
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  let deg (S : Finset (Finset (Fin n))) (v : Fin n) := (S.filter fun a => v ∈ a).card
  let isCore (E : Finset (Finset (Fin n))) : Prop :=
    ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg E u + deg E v + deg L3 u + deg L3 v
  let cores := L2.powerset.filter isCore
  have hEi_mem : E_init ∈ cores := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEiL2, hEi_core⟩
  obtain ⟨E0, hE0_mem, hE0_max_card⟩ := Finset.exists_max_image cores Finset.card ⟨E_init, hEi_mem⟩
  obtain ⟨hE0_pow, hE0_core⟩ := Finset.mem_filter.mp hE0_mem
  have hE0L2 : E0 ⊆ L2 := Finset.mem_powerset.mp hE0_pow
  have hE0_ne : E0.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hEi_ne) (hE0_max_card E_init hEi_mem))
  have hE0_peel : ∀ F ⊆ L2, E0 ⊆ F → E0 ≠ F →
      ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ deg F u + deg F v + deg L3 u + deg L3 v ≤ n + 1 := by
    intro F hFL2 hE0F hne
    have hlt : E0.card < F.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE0F, hne⟩)
    have hF_not : ¬ isCore F := fun hFc => by
      have hle := hE0_max_card F (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFL2, hFc⟩); omega
    dsimp only [isCore] at hF_not; push Not at hF_not
    obtain ⟨e, heF, u, hu, v, hv, huv, hle⟩ := hF_not
    have he_not0 : e ∉ E0 := fun he0 => by
      have hc := hE0_core e he0 u hu v hv huv
      have h1 : deg E0 u ≤ deg F u := Finset.card_le_card (Finset.filter_subset_filter _ hE0F)
      have h2 : deg E0 v ≤ deg F v := Finset.card_le_card (Finset.filter_subset_filter _ hE0F)
      omega
    exact ⟨e, Finset.mem_sdiff.mpr ⟨heF, he_not0⟩, u, hu, v, hv, huv, by omega⟩
  by_cases hC1 : ∃ A₁ A₂ : Finset (Fin n), ∃ D₁ D₂ : ℕ,
      let E1 := E0.filter fun e => (e ∩ A₁).card = 1
      let E2 := E0.filter fun e => (e ∩ A₁).card ≠ 1
      (∀ e ∈ E2, (e ∩ A₂).card = 1) ∧
      (∀ v : Fin n, deg E1 v ≤ D₁) ∧ (∀ e ∈ E1, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D₁ + deg L3 u + deg L3 v ≤ n) ∧
      (∀ v : Fin n, deg E2 v ≤ D₂) ∧
      (∀ e ∈ E2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D₂ + deg E1 u + deg E1 v + deg L3 u + deg L3 v ≤ n)
  · exact h1 n L hn13 hsize hlin hcov hdeg3 ⟨E0, hE0L2, hE0_peel, Or.inl hC1⟩
  · by_cases hC2 : ∃ A : Finset (Fin n), ∃ D : ℕ,
        let E1 := E0.filter fun e => (e ∩ A).card = 1
        let E2 := E0.filter fun e => (e ∩ A).card ≠ 1
        (∀ v : Fin n, deg E1 v ≤ D) ∧ (∀ e ∈ E1, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D + deg L3 u + deg L3 v ≤ n) ∧
        (∀ v : Fin n, deg E2 v ≤ 3) ∧
        (∀ e ∈ E2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
          2 + deg E2 u + deg E2 v + 2 * (deg E1 u + deg E1 v + deg L3 u + deg L3 v) ≤ 2 * n)
    · exact h1 n L hn13 hsize hlin hcov hdeg3 ⟨E0, hE0L2, hE0_peel, Or.inr hC2⟩
    · have ht_sum := high_slack_t_sum_le hsize hlin hcov hE0L2 hE0_core
      have hv4 : ∃ v : Fin n, 4 ≤ deg E0 v := by
        by_contra hno4; push Not at hno4
        refine hC2 ⟨∅, 0, fun v => ?_, fun e he => by simp at he, fun v => ?_, fun e he u hu v hv huv => ?_⟩
        · have heq : E0.filter (fun e => (e ∩ ∅).card = 1) = ∅ := by ext e; simp
          rw [heq]; simp [deg]
        · have heq : E0.filter (fun e => (e ∩ ∅).card ≠ 1) = E0 := by ext e; simp
          rw [heq]; have := hno4 v; omega
        · have heq1 : E0.filter (fun e => (e ∩ ∅).card = 1) = ∅ := by ext f; simp
          have heq2 : E0.filter (fun e => (e ∩ ∅).card ≠ 1) = E0 := by ext f; simp
          rw [heq2] at he ⊢; rw [heq1]
          have h1 := hno4 u; have h2 := hno4 v; have h3 := ht_sum e he u hu v hv huv
          have h0u : deg ∅ u = 0 := by simp [deg]
          have h0v : deg ∅ v = 0 := by simp [deg]
          rw [h0u, h0v]; dsimp only [deg, L3] at *; omega
      exact h2 n L hn13 hsize hlin hcov hcore hnot13 hsmall hdense hdeg3
        ⟨E0, hE0L2, hE0_ne, fun e he u hu v hv huv => ⟨hE0_core e he u hu v hv huv, ht_sum e he u hu v hv huv⟩, hv4, hC1, hC2⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
