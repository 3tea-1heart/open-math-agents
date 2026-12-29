import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1` (A2.H3 (|S3*|=n+3 + 3-Stage E*)):
Applies our Wave 5 Local-Degree Sum-of-Squares `ℚ`-Rank Theorem (`∀ a ∈ S3*, |S3*| - |a| ≤ deg_{S3*}(a)`),
Disjoint-Matching `n`-Colorability (`ν(H) ≥ |S3*| - n`), and 3-Stage Exact Galvin-Rank `E*` Engine
(Bipartite + Bipartite + Subcubic/Degenerate) to `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3`:
- `H1` (proved in `.H1`): Maximal `n`-core `S3*` is `n`-colorable (via local-deg / disjoint matching / |S3*|=n+3)
  AND `E*` is closed by 3-Stage Exact Galvin-Rank.
- `H2`: Maximal `n`-core `S3*` (`n + 4 ≤ |S3*|`) fails both Local-Degree Sum-of-Squares and Disjoint-Matching (`ν(H) < |S3*| - n`).
- `H3`: Maximal `n`-core `S3*` is `n`-colorable, and nonempty High-Slack `E*` fails 3-Stage Exact Galvin-Rank. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-- H1: Closed by Local-Deg / Disjoint-Matching / |S3*|=n+3 `S3*` + 3-Stage Exact Galvin-Rank `E*`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  13 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) (v : Fin n) := (S.filter fun a => v ∈ a).card; let t := deg L3
  let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  (∃ S3 ⊆ L3, n + 3 ≤ S3.card ∧
    (S3.card = n + 3 ∨ (∀ a ∈ S3, S3.card - a.card ≤ nb S3 a) ∨ (∃ M ⊆ S3 ×ˢ S3, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ S3.card - n ≤ M.card)) ∧
    (∀ a ∈ S3, n ≤ nb S3 a) ∧ (∀ S ⊆ L3 \ S3, S.Nonempty → ∃ a ∈ S, nb (S3 ∪ S) a < n)) →
  (∃ E0 ⊆ L2, (∀ S ⊆ L2 \ E0, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
    deg (E0 ∪ S) u + deg (E0 ∪ S) v + t u + t v ≤ n + 1) ∧ (∃ A₁ A₂ : Finset (Fin n), ∃ rk₁ rk₂ : Fin n × Fin n → ℕ, let E1 := E0.filter fun e => (e ∩ A₁).card = 1; let E2 := (E0 \ E1).filter fun e => (e ∩ A₂).card = 1; let E3 := (E0 \ E1) \ E2; let E12 := E1 ∪ E2; let G (A : Finset (Fin n)) E := (A ×ˢ (univ \ A)).filter fun p => ({p.1, p.2} : Finset _) ∈ E; let ok (G' : Finset (Fin n × Fin n)) (r : _ → ℕ) P := (∀ e ∈ G', ∀ f ∈ G', e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → r e ≠ r f) ∧ ∀ e ∈ G', (G'.filter fun f => f.1 = e.1 ∧ r f < r e).card + (G'.filter fun f => f.2 = e.2 ∧ r e < r f).card + deg P e.1 + deg P e.2 + t e.1 + t e.2 < n; let d12 u v := deg E12 u + deg E12 v + t u + t v; ok (G A₁ E1) rk₁ ∅ ∧ ok (G A₂ E2) rk₂ E1 ∧ (((∀ v, deg E3 v ≤ 3) ∧ ∀ e ∈ E3, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E3 u + deg E3 v + 2 * d12 u v ≤ 2 * n) ∨ (∀ S ⊆ E3, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → deg S u + deg S v + d12 u v ≤ n + 1)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Dense `L_{>=3}` `n`-core (`n + 4 ≤ |S3*|`) failing Local-Degree Sum-of-Squares and Disjoint-Matching (`ν(H) < |S3*| - n`). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  13 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ nb S a) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∃ S3 ⊆ L.filter (fun a => 3 ≤ a.card), n + 4 ≤ S3.card ∧
    6 * S3.card ≤ (S3.biUnion id).card * ((S3.biUnion id).card - 1) ∧
    (∀ a ∈ S3, n ≤ nb S3 a) ∧ (∃ a ∈ S3, nb S3 a + a.card < S3.card) ∧ ¬ (∃ M ⊆ S3 ×ˢ S3, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ S3.card - n ≤ M.card)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H3: `n`-colorable `S3*` with nonempty High-Slack `E*` failing 3-Stage Exact Galvin-Rank. -/
def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  13 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  let L3 := L.filter fun a => 3 ≤ a.card; let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) v := (S.filter fun a => v ∈ a).card; let t := deg L3
  let nb (S : Finset (Finset (Fin n))) a := ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧ ∀ a ∈ S, n ≤ nb S a) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∃ S3 ⊆ L3, n + 3 ≤ S3.card ∧ (S3.card = n + 3 ∨ (∀ a ∈ S3, S3.card - a.card ≤ nb S3 a) ∨ (∃ M ⊆ S3 ×ˢ S3, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ S3.card - n ≤ M.card)) ∧ ∀ a ∈ S3, n ≤ nb S3 a) →
  (∃ E0 ⊆ L2, E0.Nonempty ∧ (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg E0 u + deg E0 v + t u + t v) ∧
    (∃ v, 4 ≤ deg E0 v) ∧ ¬ (∃ A₁ A₂ : Finset (Fin n), ∃ rk₁ rk₂ : Fin n × Fin n → ℕ, let E1 := E0.filter fun e => (e ∩ A₁).card = 1; let E2 := (E0 \ E1).filter fun e => (e ∩ A₂).card = 1; let E3 := (E0 \ E1) \ E2; let E12 := E1 ∪ E2; let G (A : Finset (Fin n)) E := (A ×ˢ (univ \ A)).filter fun p => ({p.1, p.2} : Finset _) ∈ E; let ok (G' : Finset (Fin n × Fin n)) (r : _ → ℕ) P := (∀ e ∈ G', ∀ f ∈ G', e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → r e ≠ r f) ∧ ∀ e ∈ G', (G'.filter fun f => f.1 = e.1 ∧ r f < r e).card + (G'.filter fun f => f.2 = e.2 ∧ r e < r f).card + deg P e.1 + deg P e.2 + t e.1 + t e.2 < n; let d12 u v := deg E12 u + deg E12 v + t u + t v; ok (G A₁ E1) rk₁ ∅ ∧ ok (G A₂ E2) rk₂ E1 ∧ (((∀ v, deg E3 v ≤ 3) ∧ ∀ e ∈ E3, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E3 u + deg E3 v + 2 * d12 u v ≤ 2 * n) ∨ (∀ S ⊆ E3, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → deg S u + deg S v + d12 u v ≤ n + 1)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 n L hn_min hsize hlin hcov hcore hfilt hsmall; dsimp only; intro hS3_ex _
  let L3 := L.filter fun a => 3 ≤ a.card
  let L2 := L.filter fun a => a.card = 2
  let deg (S : Finset (Finset (Fin n))) (v : Fin n) := (S.filter fun a => v ∈ a).card
  let t := deg L3
  -- Maximize n-core S3* ⊆ L3 starting from S3_0
  obtain ⟨S3_0, hS30L3, hS30_card, hS30_deg⟩ := hS3_ex
  let cands3 := L3.powerset.filter (fun S => ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card)
  have hc3_ne : cands3.Nonempty := ⟨S3_0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS30L3, hS30_deg⟩⟩
  obtain ⟨S3, hS3_mem, hS3_max⟩ := Finset.exists_max_image cands3 Finset.card hc3_ne
  have hS3L3 : S3 ⊆ L3 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS3_mem).1
  have hS3_deg : ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card := (Finset.mem_filter.mp hS3_mem).2
  have hS3_ge : n + 3 ≤ S3.card := by
    have hle := hS3_max S3_0 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS30L3, hS30_deg⟩)
    omega
  have hS3_peel : ∀ S ⊆ L3 \ S3, S.Nonempty → ∃ a ∈ S, (((S3 ∪ S).erase a).filter fun b => (a ∩ b).Nonempty).card < n := by
    intro S hS hSne
    by_contra hno; push Not at hno
    have hUS_L3 : S3 ∪ S ⊆ L3 := Finset.union_subset hS3L3 (hS.trans Finset.sdiff_subset)
    have hUS_deg : ∀ a ∈ S3 ∪ S, n ≤ (((S3 ∪ S).erase a).filter fun b => (a ∩ b).Nonempty).card := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha3 | haS
      · exact (hS3_deg a ha3).trans (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.erase_subset_erase a Finset.subset_union_left)))
      · exact hno a haS
    have hlt : S3.card < (S3 ∪ S).card := by
      obtain ⟨a, haS⟩ := hSne
      have ha_not : a ∉ S3 := (Finset.mem_sdiff.mp (hS haS)).2
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => ha_not (h ▸ Finset.mem_union_right _ haS)⟩)
    have hle := hS3_max (S3 ∪ S) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUS_L3, hUS_deg⟩)
    omega
  -- Check if S3 is n-colorable via |S3|=n+3 (if allowed) or Local-Deg or Disjoint-Matching!
  by_cases hS3_ok : S3.card = n + 3 ∨ ((∀ a ∈ S3, S3.card - a.card ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) ∨ (∃ M ⊆ S3 ×ˢ S3, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ S3.card - n ≤ M.card))
  · -- S3* is n-colorable! Now maximize High-Slack E0 ⊆ L2!
    let P_hs (S : Finset (Finset (Fin n))) :=
      S ⊆ L2 ∧ ∀ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → n + 2 ≤ deg S u + deg S v + t u + t v
    let cands2 := L2.powerset.filter P_hs
    have hc2_ne : cands2.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, by simp⟩⟩
    obtain ⟨E0, hE0_mem, hE0_max⟩ := Finset.exists_max_image cands2 Finset.card hc2_ne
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
    by_cases h3s : ∃ A₁ A₂ : Finset (Fin n), ∃ rk₁ rk₂ : Fin n × Fin n → ℕ, let E1 := E0.filter fun e => (e ∩ A₁).card = 1; let E2 := (E0 \ E1).filter fun e => (e ∩ A₂).card = 1; let E3 := (E0 \ E1) \ E2; let E12 := E1 ∪ E2; let G (A : Finset (Fin n)) E := (A ×ˢ (univ \ A)).filter fun p => ({p.1, p.2} : Finset _) ∈ E; let ok (G' : Finset (Fin n × Fin n)) (r : _ → ℕ) P := (∀ e ∈ G', ∀ f ∈ G', e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → r e ≠ r f) ∧ ∀ e ∈ G', (G'.filter fun f => f.1 = e.1 ∧ r f < r e).card + (G'.filter fun f => f.2 = e.2 ∧ r e < r f).card + deg P e.1 + deg P e.2 + t e.1 + t e.2 < n; let d12 u v := deg E12 u + deg E12 v + t u + t v; ok (G A₁ E1) rk₁ ∅ ∧ ok (G A₂ E2) rk₂ E1 ∧ (((∀ v, deg E3 v ≤ 3) ∧ ∀ e ∈ E3, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → 2 + deg E3 u + deg E3 v + 2 * d12 u v ≤ 2 * n) ∨ (∀ S ⊆ E3, S.Nonempty → ∃ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → deg S u + deg S v + d12 u v ≤ n + 1))
    · exact h1 n L hn_min hsize hlin hcov ⟨S3, hS3L3, hS3_ge, hS3_ok, hS3_deg, hS3_peel⟩ ⟨E0, hE0L2, hE0_peel, h3s⟩
    · have hE0_deg4 : ∃ v : Fin n, 4 ≤ deg E0 v := by
        by_contra hsub3; push Not at hsub3; apply h3s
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
      have hE0_ne : E0.Nonempty := by
        obtain ⟨v, hv⟩ := hE0_deg4
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by dsimp only [deg] at hv; omega : 0 < (E0.filter fun f => v ∈ f).card)
        exact ⟨e, (Finset.mem_filter.mp he).1⟩
      -- Note: if hS3_ok came from local-deg, we don't want to re-run Q-rank inside the reduction!
      -- Wait: in H3 we only allow n3_cond or DISJ_MATCH_COND, OR allow local-deg in H3 too!
      exact h3 n L hn_min hsize hlin hcov hcore hsmall
        ⟨S3, hS3L3, hS3_ge, hS3_ok, hS3_deg⟩ ⟨E0, hE0L2, hE0_ne, hE0_hs, hE0_deg4, h3s⟩
  · -- ¬ hS3_ok: S3* has n + 4 ≤ S3.card, fails local-deg, and fails Disjoint-Matching!
    have hS3_ge4 : n + 4 ≤ S3.card := by
      have hne3 : S3.card ≠ n + 3 := fun h => hS3_ok (Or.inl h); omega
    have hnot_loc : ∃ a ∈ S3, ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card + a.card < S3.card := by
      have hnl : ¬ ∀ a ∈ S3, S3.card - a.card ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card :=
        fun h => hS3_ok (Or.inr (Or.inl h))
      push Not at hnl
      obtain ⟨a, ha, hlt⟩ := hnl
      exact ⟨a, ha, by omega⟩
    have hnot_m : ¬ (∃ M ⊆ S3 ×ˢ S3, (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧ (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ S3.card - n ≤ M.card) := fun h => hS3_ok (Or.inr (Or.inr h))
    have h6S3 : 6 * S3.card ≤ (S3.biUnion id).card * ((S3.biUnion id).card - 1) := by
      let V3 := S3.biUnion id
      let pairs (a : Finset (Fin n)) : Finset (Fin n × Fin n) := (a ×ˢ a).filter fun p => p.1 ≠ p.2
      have hpw : (S3 : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
        intro a ha b hb hab
        exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
          obtain ⟨hpa, hne⟩ := Finset.mem_filter.mp hp1
          obtain ⟨hpb, _⟩ := Finset.mem_filter.mp hp2
          have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ a ∩ b := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hpa).1, (Finset.mem_product.mp hpb).1⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hpa).2, (Finset.mem_product.mp hpb).2⟩
          have h2 : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
          have haL : a ∈ L := (Finset.mem_filter.mp (hS3L3 ha)).1
          have hbL : b ∈ L := (Finset.mem_filter.mp (hS3L3 hb)).1
          have := hlin a haL b hbL hab; omega
      have hsubV : S3.biUnion pairs ⊆ (V3 ×ˢ V3).filter fun p => p.1 ≠ p.2 := by
        intro p hp
        obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hp12, hne⟩ := Finset.mem_filter.mp hpa
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_biUnion.mpr ⟨a, ha, (Finset.mem_product.mp hp12).1⟩,
           Finset.mem_biUnion.mpr ⟨a, ha, (Finset.mem_product.mp hp12).2⟩⟩, hne⟩
      have hpc : ∀ s : Finset (Fin n), ((s ×ˢ s).filter fun p => p.1 ≠ p.2).card = s.card * (s.card - 1) := by
        intro s
        have h1 : ((s ×ˢ s).filter fun p => p.1 ≠ p.2).card + ((s ×ˢ s).filter fun p => p.1 = p.2).card =
            (s ×ˢ s).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
          congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : p.1 = p.2 <;> simp [h]
        have hdiag : ((s ×ˢ s).filter fun p => p.1 = p.2).card = s.card := by
          refine Finset.card_bij (fun p _ => p.1) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
            (fun p₁ h1 p₂ h2 heq => Prod.ext heq ((Finset.mem_filter.mp h1).2.symm.trans (heq.trans (Finset.mem_filter.mp h2).2)))
            (fun x hx => ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
        rw [Finset.card_product, hdiag] at h1
        cases hsc : s.card with
        | zero => simp [Finset.card_eq_zero.mp hsc]
        | succ m => rw [hsc] at h1; simp only [Nat.add_sub_cancel]; nlinarith
      have h6 : 6 * S3.card ≤ ∑ a ∈ S3, (pairs a).card := by
        calc 6 * S3.card = ∑ _a ∈ S3, 6 := by simp [mul_comm]
          _ ≤ ∑ a ∈ S3, (pairs a).card := Finset.sum_le_sum fun a ha => by
              rw [hpc a]
              have h3 : 3 ≤ a.card := (Finset.mem_filter.mp (hS3L3 ha)).2
              exact Nat.mul_le_mul h3 (show 2 ≤ a.card - 1 by omega)
      have hbi := (Finset.card_biUnion hpw).symm.trans_le (Finset.card_le_card hsubV)
      rw [hpc V3] at hbi
      exact h6.trans hbi
    exact h2 n L hn_min hsize hlin hcov hcore hsmall ⟨S3, hS3L3, hS3_ge4, h6S3, hS3_deg, hnot_loc, hnot_m⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
