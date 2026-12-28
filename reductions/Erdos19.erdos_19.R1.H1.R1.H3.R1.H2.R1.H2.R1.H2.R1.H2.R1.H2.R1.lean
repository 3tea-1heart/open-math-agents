import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1`:
Unconditionally eliminates `n = 13` (`17 ≤ |S3*| ≤ 19`) in `R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` via exact
3-piece double-counting convexity (bumping `13 ≤ n` to `14 ≤ n`!), and splits `14 ≤ n` into:
- `H1`: General-`k` Sum-of-Squares `ℚ`-rank `n`-core (`|S3*| = n + k`, `4 ≤ k ≤ n`, `∀ a ∈ S3*, k ≤ |a|`,
  in particular ALL `|S3*| = n + 4` cores of `≥ 4`-blocks!) with maximal High-Slack core `E*` solvable
  via Bipartite-Cut Subcubic-Inside + Galvin-Crossing.
- `H2`: Narrowed dense `L_{≥3}` `n`-core (`14 ≤ n`, `n + 4 ≤ |S3*|`, `∃ a ∈ S3*, a.card < |S3*| - n`,
  so `|S3*| = n + 4` must contain a 3-block!).
- `H3`: General-`k` `n`-colorable `S3*` (`14 ≤ n`, `∀ a ∈ S3*, |S3*| - n ≤ |a|`) with nonempty `E*`
  failing Bipartite-Cut Subcubic+Galvin. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma six_mul_card_le_V3_sq {n : ℕ} (S : Finset (Finset (Fin n)))
    (h3 : ∀ a ∈ S, 3 ≤ a.card)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) :
    let V := S.biUnion id
    6 * S.card ≤ V.card * (V.card - 1) := by
  classical
  intro V
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.offDiag) := by
    intro a₁ ha₁ a₂ ha₂ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨h11, h12, hne12⟩ := Finset.mem_offDiag.mp hp1
    obtain ⟨h21, h22, _⟩ := Finset.mem_offDiag.mp hp2
    have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h11, h21⟩
      · exact Finset.mem_inter.mpr ⟨h12, h22⟩
    have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card hsub)
    have h1 := hlin a₁ ha₁ a₂ ha₂ hne; omega
  have hbi_sub : S.biUnion (fun a => a.offDiag) ⊆ V.offDiag := fun p hp => by
    obtain ⟨a, haS, hpa⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hpa
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haS, h1⟩, Finset.mem_biUnion.mpr ⟨a, haS, h2⟩, hne⟩
  have hsum : 6 * S.card ≤ S.sum (fun a => a.offDiag.card) := by
    calc 6 * S.card = S.sum (fun _ => 6) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ S.sum (fun a => a.offDiag.card) := Finset.sum_le_sum fun a ha => by
          rw [Finset.offDiag_card]
          have ha3 := h3 a ha
          have : 3 * 3 ≤ a.card * a.card := Nat.mul_le_mul ha3 ha3
          have : 6 + a.card ≤ a.card * a.card := by nlinarith
          omega
  calc 6 * S.card ≤ S.sum (fun a => a.offDiag.card) := hsum
    _ = (S.biUnion fun a => a.offDiag).card := (Finset.card_biUnion hdisj).symm
    _ ≤ V.offDiag.card := Finset.card_le_card hbi_sub
    _ = V.card * V.card - V.card := Finset.offDiag_card V
    _ = V.card * (V.card - 1) := by
        cases hc : V.card with
        | zero => simp
        | succ m => simp [Nat.mul_succ]


namespace E19A1N13Impossible

open Finset
open scoped Classical

/-- Complete unconditional impossibility of `n = 13` in Target A1 (`17 ≤ |S3*| ≤ 19`, `|L3| ≤ 19`,
`33 ≤ |L| ≤ 54`, `∀ b ∈ L, 2*|b| < 13`, `∀ a ∈ S3*, 13 ≤ deg_{S3*}(a)`).
Uses our exact 3-piece double-counting bound `∑ t(t-1) ≤ 8*St - 260 + 2*|V0| + 12*m5 + 6*C(|B4|,2) < 13*m`! -/
private theorem n13_dense_core_impossible
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hnot13 : ¬ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card))
    (hsmall : ∀ b ∈ L, 2 * b.card < 13)
    (S3 : Finset (Finset (Fin 13)))
    (hS3L3 : S3 ⊆ L.filter (fun a => 3 ≤ a.card))
    (hS3_ge17 : 17 ≤ S3.card)
    (hS3_deg : ∀ a ∈ S3, 13 ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) :
    False := by
  classical
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  have hL3_le19 : L3.card ≤ 19 := by
    by_contra h; exact hnot13 (Or.inr (Or.inr (Or.inr (Or.inr (by dsimp only [L3] at h; omega)))))
  have hL_ge33 : 33 ≤ L.card := by
    by_contra h; exact hnot13 (Or.inl (by omega))
  have hS3_le19 : S3.card ≤ 19 := (Finset.card_le_card hS3L3).trans hL3_le19
  have hS3_L : ∀ a ∈ S3, a ∈ L := fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).1
  have hS3_3 : ∀ a ∈ S3, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).2
  have hS3_le6 : ∀ a ∈ S3, a.card ≤ 6 := fun a ha => by have := hsmall a (hS3_L a ha); omega
  -- Pair coverage identity on Fin 13: ∑_{a ∈ L} a.card * (a.card - 1) = 13 * 12 = 156!
  have hL_pairs : ∑ a ∈ L, a.card * (a.card - 1) = 156 := by
    have hdisj : (L : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.offDiag) := by
      intro a₁ ha₁ a₂ ha₂ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨h11, h12, hne12⟩ := Finset.mem_offDiag.mp hp1
      obtain ⟨h21, h22, _⟩ := Finset.mem_offDiag.mp hp2
      have hsub : ({p.1, p.2} : Finset (Fin 13)) ⊆ a₁ ∩ a₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h11, h21⟩
        · exact Finset.mem_inter.mpr ⟨h12, h22⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card hsub)
      have h1 := hlin a₁ ha₁ a₂ ha₂ hne; omega
    have huniv_eq : L.biUnion (fun a => a.offDiag) = (Finset.univ : Finset (Fin 13)).offDiag := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, _, _, _, hne⟩; exact hne
      · intro hne; obtain ⟨a, haL, h1, h2⟩ := hcov p.1 p.2 hne; exact ⟨a, haL, h1, h2, hne⟩
    have hcard_bi := Finset.card_biUnion hdisj
    rw [huniv_eq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hcard_bi
    have hterm : ∀ a ∈ L, a.offDiag.card = a.card * (a.card - 1) := fun a _ => by
      rw [Finset.offDiag_card]
      cases hc : a.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    rw [← Finset.sum_congr rfl hterm, ← hcard_bi]
  -- Deduce ∑_{a ∈ S3} (a.card * (a.card - 1) - 2) ≤ 2 * (78 - L.card) ≤ 90!
  have hS3_excess_le : ∑ a ∈ S3, (a.card * (a.card - 1) - 2) ≤ 90 := by
    have h1 : ∑ a ∈ S3, (a.card * (a.card - 1) - 2) ≤ ∑ a ∈ L, (a.card * (a.card - 1) - 2) :=
      Finset.sum_le_sum_of_subset (fun a ha => hS3_L a ha)
    have h2 : ∑ a ∈ L, (a.card * (a.card - 1) - 2) + 2 * L.card = ∑ a ∈ L, a.card * (a.card - 1) := by
      have : 2 * L.card = ∑ _a ∈ L, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha2 := hsize a ha
      have : 2 ≤ a.card * (a.card - 1) := by
        cases hc : a.card with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k => simp [Nat.mul_succ]; nlinarith
      omega
    omega
  -- Partition S3 by block size: B4 := {a ∈ S3 | 4 ≤ a.card}
  let B4 := S3.filter (fun a => 4 ≤ a.card)
  let B5 := S3.filter (fun a => 5 ≤ a.card)
  let B6 := S3.filter (fun a => 6 ≤ a.card)
  have hB4_sub : B4 ⊆ S3 := Finset.filter_subset _ _
  have hB5_sub : B5 ⊆ B4 := fun a ha => by
    obtain ⟨haS, h5⟩ := Finset.mem_filter.mp ha; exact Finset.mem_filter.mpr ⟨haS, by omega⟩
  have hB6_sub : B6 ⊆ B5 := fun a ha => by
    obtain ⟨haS, h6⟩ := Finset.mem_filter.mp ha; exact Finset.mem_filter.mpr ⟨haS, by omega⟩
  -- For each a ∈ S3: a*(a-1) - 2 ≥ 4 + 6*(if 4≤a) + 8*(if 5≤a) + 10*(if 6≤a)!
  have hS3_sz_bound : 4 * S3.card + 6 * B4.card + 8 * B5.card + 10 * B6.card ≤ 90 := by
    have hle : ∑ a ∈ S3, (4 + (if 4 ≤ a.card then 6 else 0) + (if 5 ≤ a.card then 8 else 0) + (if 6 ≤ a.card then 10 else 0)) ≤
        ∑ a ∈ S3, (a.card * (a.card - 1) - 2) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have h3 := hS3_3 a ha; have h6 := hS3_le6 a ha
      interval_cases a.card <;> norm_num
    have hsum_eq : ∑ a ∈ S3, (4 + (if 4 ≤ a.card then 6 else 0) + (if 5 ≤ a.card then 8 else 0) + (if 6 ≤ a.card then 10 else 0)) =
        4 * S3.card + 6 * B4.card + 8 * B5.card + 10 * B6.card := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite]
      dsimp only [B4, B5, B6]; ring
    omega
  -- Immediately: B6 = ∅ (no 6-blocks!), B5.card ≤ 1, B4.card ≤ 3!
  have hB5_leB4 : B5.card ≤ B4.card := Finset.card_le_card hB5_sub
  have hB6_leB5 : B6.card ≤ B5.card := Finset.card_le_card hB6_sub
  have hB6_empty : B6 = ∅ := Finset.card_eq_zero.mp (by omega)
  have hS3_le5 : ∀ a ∈ S3, a.card ≤ 5 := fun a ha => by
    by_contra hgt
    have : a ∈ B6 := Finset.mem_filter.mpr ⟨ha, by omega⟩
    rw [hB6_empty] at this; exact Finset.notMem_empty _ this
  -- Vertex degree t(v) and pair-capacity bound at each vertex v : Fin 13:
  let t (v : Fin 13) : ℕ := (S3.filter (fun a => v ∈ a)).card
  have hcap_v : ∀ v : Fin 13, ∑ a ∈ S3.filter (fun a => v ∈ a), (a.card - 1) ≤ 12 := by
    intro v
    have hdisj : ((S3.filter fun a => v ∈ a) : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase v) := by
      intro a₁ ha₁ a₂ ha₂ hne
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      obtain ⟨hwv, hwa1⟩ := Finset.mem_erase.mp hw1
      obtain ⟨_, hwa2⟩ := Finset.mem_erase.mp hw2
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ a₁ ∩ a₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2⟩
        · exact Finset.mem_inter.mpr ⟨hwa1, hwa2⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwv.symm).symm.trans_le (Finset.card_le_card hsub)
      have h1 := hlin a₁ (hS3_L a₁ (Finset.mem_filter.mp ha₁).1) a₂ (hS3_L a₂ (Finset.mem_filter.mp ha₂).1) hne
      omega
    have hsub : (S3.filter fun a => v ∈ a).biUnion (fun a => a.erase v) ⊆ (Finset.univ : Finset (Fin 13)).erase v := by
      intro w hw
      obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwa).1, Finset.mem_univ w⟩
    have hterm : ∀ a ∈ S3.filter (fun a => v ∈ a), a.card - 1 = (a.erase v).card := fun a ha =>
      (Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2).symm
    rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion hdisj]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have ht_le6 : ∀ v : Fin 13, t v ≤ 6 := fun v => by
    have h1 := hcap_v v
    have h2 : 2 * t v ≤ ∑ a ∈ S3.filter (fun a => v ∈ a), (a.card - 1) := by
      calc 2 * t v = ∑ _a ∈ S3.filter (fun a => v ∈ a), 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ S3.filter (fun a => v ∈ a), (a.card - 1) :=
            Finset.sum_le_sum fun a ha => by have := hS3_3 a (Finset.mem_filter.mp ha).1; omega
    omega
  -- Every vertex in a ≥4-block has t(v) ≤ 5!
  let V1 : Finset (Fin 13) := B4.biUnion id
  let V0 : Finset (Fin 13) := Finset.univ \ V1
  have ht_V1_le5 : ∀ v ∈ V1, t v ≤ 5 := by
    intro v hv1
    obtain ⟨b0, hb0B4, hvb0⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨hb0S, hb04⟩ := Finset.mem_filter.mp hb0B4
    have hb0T : b0 ∈ S3.filter (fun a => v ∈ a) := Finset.mem_filter.mpr ⟨hb0S, hvb0⟩
    have hcap := hcap_v v
    rw [← Finset.add_sum_erase _ _ hb0T] at hcap
    have her : 2 * (t v - 1) ≤ ∑ a ∈ (S3.filter (fun a => v ∈ a)).erase b0, (a.card - 1) := by
      calc 2 * (t v - 1) = 2 * ((S3.filter (fun a => v ∈ a)).erase b0).card := by
              rw [Finset.card_erase_of_mem hb0T]
        _ = ∑ _a ∈ (S3.filter (fun a => v ∈ a)).erase b0, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ (S3.filter (fun a => v ∈ a)).erase b0, (a.card - 1) :=
              Finset.sum_le_sum fun a ha => by have := hS3_3 a (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).1; omega
    omega
  -- Block degree identity: for every a ∈ S3, ∑_{v ∈ a} (t v - 1) = deg_{S3}(a) ≥ 13!
  have hblock_deg : ∀ a ∈ S3, 13 + a.card ≤ ∑ v ∈ a, t v := by
    intro a haS
    have hdeg_le : ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card ≤
        ∑ v ∈ a, ((S3.erase a).filter fun b => v ∈ b).card := by
      calc ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card
          ≤ (a.biUnion fun v => (S3.erase a).filter fun b => v ∈ b).card := by
              refine Finset.card_le_card fun b hb => ?_
              obtain ⟨hber, v, hv⟩ := Finset.mem_filter.mp hb
              exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1, Finset.mem_filter.mpr ⟨hber, (Finset.mem_inter.mp hv).2⟩⟩
        _ ≤ ∑ v ∈ a, ((S3.erase a).filter fun b => v ∈ b).card := Finset.card_biUnion_le
    have hterm : ∀ v ∈ a, ((S3.erase a).filter fun b => v ∈ b).card + 1 = t v := fun v hv => by
      have heq : (S3.erase a).filter (fun b => v ∈ b) = (S3.filter (fun b => v ∈ b)).erase a := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq]; exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨haS, hv⟩)
    have hsum1 : ∑ v ∈ a, (((S3.erase a).filter fun b => v ∈ b).card + 1) = ∑ v ∈ a, t v :=
      Finset.sum_congr rfl hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    have h13 := hS3_deg a haS; omega
  -- Hence every vertex in a 3-block has t(v) ≥ 4!
  have ht_ge4_of_3blk : ∀ a ∈ S3, a.card = 3 → ∀ v ∈ a, 4 ≤ t v := by
    intro a haS ha3 v hva
    have hsum := hblock_deg a haS
    rw [← Finset.add_sum_erase _ _ hva] at hsum
    have her : ∑ w ∈ a.erase v, t w ≤ 12 := by
      calc ∑ w ∈ a.erase v, t w ≤ ∑ _w ∈ a.erase v, 6 := Finset.sum_le_sum fun w _ => ht_le6 w
        _ = 6 * (a.erase v).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 12 := by rw [Finset.card_erase_of_mem hva, ha3]
    omega
  -- Every vertex in V0 has t(v) ≥ 4 (else |V(S3)| ≤ 12 => every v has t(v) ≤ 5 => NO 3-blocks => impossible)!
  have ht_V0_ge4 : ∀ v ∈ V0, 4 ≤ t v := by
    intro v hv0
    have hv_notV1 : v ∉ V1 := (Finset.mem_sdiff.mp hv0).2
    by_cases hpos : 0 < t v
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      obtain ⟨haS, hva⟩ := Finset.mem_filter.mp ha
      have ha3 : a.card = 3 := by
        have hge3 := hS3_3 a haS
        by_contra hne3
        exact hv_notV1 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, by omega⟩, hva⟩)
      exact ht_ge4_of_3blk a haS ha3 v hva
    · -- t v = 0 => v ∉ any block of S3 => every u ≠ v has cap ≤ 11 => t(u) ≤ 5 => no 3-blocks => |S3| = |B4| ≤ 3 < 17!
      have ht0 : t v = 0 := by omega
      have hv_not_a : ∀ a ∈ S3, v ∉ a := fun a haS hva => by
        have : 0 < t v := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, hva⟩⟩; omega
      have hall_le5 : ∀ u : Fin 13, t u ≤ 5 := fun u => by
        by_cases huv : u = v
        · subst huv; omega
        · have hdisj : ((S3.filter fun a => u ∈ a) : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase u) := by
            intro a₁ ha₁ a₂ ha₂ hne
            refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
            obtain ⟨hwu, hwa1⟩ := Finset.mem_erase.mp hw1
            obtain ⟨_, hwa2⟩ := Finset.mem_erase.mp hw2
            have hsub : ({u, w} : Finset (Fin 13)) ⊆ a₁ ∩ a₂ := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2⟩
              · exact Finset.mem_inter.mpr ⟨hwa1, hwa2⟩
            have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwu.symm).symm.trans_le (Finset.card_le_card hsub)
            have h1 := hlin a₁ (hS3_L a₁ (Finset.mem_filter.mp ha₁).1) a₂ (hS3_L a₂ (Finset.mem_filter.mp ha₂).1) hne
            omega
          have hsub : (S3.filter fun a => u ∈ a).biUnion (fun a => a.erase u) ⊆ ((Finset.univ : Finset (Fin 13)).erase u).erase v := by
            intro w hw
            obtain ⟨a, ha, hwa⟩ := Finset.mem_biUnion.mp hw
            obtain ⟨hwu, hwa'⟩ := Finset.mem_erase.mp hwa
            exact Finset.mem_erase.mpr ⟨fun h => hv_not_a a (Finset.mem_filter.mp ha).1 (h ▸ hwa'),
              Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
          have h2t : 2 * t u ≤ ((S3.filter fun a => u ∈ a).biUnion (fun a => a.erase u)).card := by
            rw [Finset.card_biUnion hdisj]
            calc 2 * t u = ∑ _a ∈ S3.filter (fun a => u ∈ a), 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ a ∈ S3.filter (fun a => u ∈ a), (a.erase u).card := Finset.sum_le_sum fun a ha => by
                    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]
                    have := hS3_3 a (Finset.mem_filter.mp ha).1; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hle
          omega
      have hS3_sub_B4 : S3 ⊆ B4 := fun a haS => by
        refine Finset.mem_filter.mpr ⟨haS, ?_⟩
        by_contra hlt4
        have ha3 : a.card = 3 := by have := hS3_3 a haS; omega
        have hsum := hblock_deg a haS
        have hle15 : ∑ w ∈ a, t w ≤ 15 := by
          calc ∑ w ∈ a, t w ≤ ∑ _w ∈ a, 5 := Finset.sum_le_sum fun w _ => hall_le5 w
            _ = 5 * a.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = 15 := by rw [ha3]
        omega
      have hcard_le : S3.card ≤ B4.card := Finset.card_le_card hS3_sub_B4
      omega
  -- Double counting sum of t(v) and sum of t(v)*(t(v)-1)!
  have hsum_t : ∑ v : Fin 13, t v = 3 * S3.card + B4.card + B5.card := by
    have h1 : ∑ v : Fin 13, t v = ∑ a ∈ S3, a.card := by
      simp only [t, Finset.card_eq_sum_ones]
      trans ∑ v : Fin 13, ∑ a ∈ S3, if v ∈ a then 1 else 0
      · refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => by
          rw [← Finset.sum_filter]
          have : Finset.univ.filter (fun v : Fin 13 => v ∈ a) = a := by ext v; simp
          rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1]
    have h2 : ∑ a ∈ S3, a.card = ∑ a ∈ S3, (3 + (if 4 ≤ a.card then 1 else 0) + (if 5 ≤ a.card then 1 else 0)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have h3 := hS3_3 a ha; have h5 := hS3_le5 a ha
      interval_cases a.card <;> norm_num
    rw [h2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite]
    dsimp only [B4, B5]; ring
  have hsum_deg_ge : 13 * S3.card ≤ ∑ v : Fin 13, t v * (t v - 1) := by
    have h1 : 13 * S3.card ≤ ∑ a ∈ S3, ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card := by
      calc 13 * S3.card = ∑ _a ∈ S3, 13 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun a ha => hS3_deg a ha
    have h2 : ∑ a ∈ S3, ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ ∑ v : Fin 13, t v * (t v - 1) := by
      calc ∑ a ∈ S3, ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card
          ≤ ∑ a ∈ S3, ∑ v ∈ a, ((S3.erase a).filter fun b => v ∈ b).card := by
              refine Finset.sum_le_sum fun a ha => ?_
              calc ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card
                  ≤ (a.biUnion fun v => (S3.erase a).filter fun b => v ∈ b).card := by
                      refine Finset.card_le_card fun b hb => ?_
                      obtain ⟨hber, v, hv⟩ := Finset.mem_filter.mp hb
                      exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1, Finset.mem_filter.mpr ⟨hber, (Finset.mem_inter.mp hv).2⟩⟩
                _ ≤ _ := Finset.card_biUnion_le
        _ = ∑ a ∈ S3, ∑ v ∈ a, (t v - 1) := by
              refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun v hv => ?_
              have heq : (S3.erase a).filter (fun b => v ∈ b) = (S3.filter (fun b => v ∈ b)).erase a := by
                ext b; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
              rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hv⟩)]
        _ = ∑ a ∈ S3, ∑ v : Fin 13, if v ∈ a then (t v - 1) else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_filter]
              have : Finset.univ.filter (fun v : Fin 13 => v ∈ a) = a := by ext v; simp
              rw [this]
        _ = ∑ v : Fin 13, ∑ a ∈ S3, if v ∈ a then (t v - 1) else 0 := Finset.sum_comm
        _ = ∑ v : Fin 13, t v * (t v - 1) := by
              refine Finset.sum_congr rfl fun v _ => by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    exact h1.trans h2
  -- Case 1: B4 = ∅ (all 3-blocks!) => every v ∈ V0 has t ∈ {4,5,6}, so t*(t-1) + 24 ≤ 9*t!
  by_cases hB4e : B4 = ∅
  · have hV1e : V1 = ∅ := by simp [V1, hB4e]
    have hV0u : V0 = Finset.univ := by simp [V0, hV1e]
    have hB5e : B5 = ∅ := Finset.subset_empty.mp (hB4e ▸ hB5_sub)
    have hbound : ∑ v : Fin 13, t v * (t v - 1) + 13 * 24 ≤ 9 * ∑ v : Fin 13, t v := by
      have h13 : 13 * 24 = ∑ _v : Fin 13, 24 := by simp
      rw [h13, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have h4 := ht_V0_ge4 v (hV0u ▸ Finset.mem_univ v)
      have h6 := ht_le6 v
      interval_cases (t v) <;> norm_num
    rw [hsum_t, hB4e, hB5e] at hbound; simp at hbound; omega
  -- Case 2: B4.Nonempty! Split Fin 13 = V0 ∪ V1 and bound excess on V1!
  · -- Lower bound |V1| by |B4| and |B5| (since pairwise intersections ≤ 1)
    have hV1_ge : 4 * B4.card + B5.card - B4.card * (B4.card - 1) / 2 ≤ V1.card := by
      have aux : ∀ T ⊆ B4, 4 * T.card + (T.filter fun a => 5 ≤ a.card).card - T.card * (T.card - 1) / 2 ≤ (T.biUnion id).card := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s has ih =>
          intro hsub
          have haB4 : a ∈ B4 := hsub (Finset.mem_insert_self a s)
          have hsB4 : s ⊆ B4 := (Finset.subset_insert a s).trans hsub
          have hih := ih hsB4
          have hinter_le : (a ∩ s.biUnion id).card ≤ s.card := by
            have hbi : a ∩ s.biUnion id ⊆ s.biUnion (fun b => a ∩ b) := fun w hw => by
              obtain ⟨hwa, hws⟩ := Finset.mem_inter.mp hw
              obtain ⟨b, hbs, hwb⟩ := Finset.mem_biUnion.mp hws
              exact Finset.mem_biUnion.mpr ⟨b, hbs, Finset.mem_inter.mpr ⟨hwa, hwb⟩⟩
            calc (a ∩ s.biUnion id).card ≤ (s.biUnion fun b => a ∩ b).card := Finset.card_le_card hbi
              _ ≤ ∑ b ∈ s, (a ∩ b).card := Finset.card_biUnion_le
              _ ≤ ∑ _b ∈ s, 1 := Finset.sum_le_sum fun b hbs =>
                    hlin a (hS3_L a (hB4_sub haB4)) b (hS3_L b (hB4_sub (hsB4 hbs))) (fun h => has (h ▸ hbs))
              _ = s.card := by simp
          have hcard_u : ((insert a s).biUnion id).card + (a ∩ s.biUnion id).card = a.card + (s.biUnion id).card := by
            rw [Finset.biUnion_insert, id_eq]; exact Finset.card_union_add_card_inter a (s.biUnion id)
          have ha4 : 4 ≤ a.card := (Finset.mem_filter.mp haB4).2
          have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem has
          have hfilt_ins : ((insert a s).filter fun x => 5 ≤ x.card).card =
              (s.filter fun x => 5 ≤ x.card).card + (if 5 ≤ a.card then 1 else 0) := by
            rw [Finset.filter_insert]
            by_cases h5 : 5 ≤ a.card
            · rw [if_pos h5, if_pos h5, Finset.card_insert_of_notMem (fun h => has (Finset.mem_filter.mp h).1)]
            · rw [if_neg h5, if_neg h5]; omega
          have htri : (s.card + 1) * s.card / 2 = s.card * (s.card - 1) / 2 + s.card := by
            cases hc : s.card with
            | zero => simp
            | succ k =>
              have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
              rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; simp
          rw [hcard_ins, hfilt_ins, Nat.add_sub_cancel, htri]
          split_ifs at hfilt_ins ⊢ <;> omega
      have hfilt_eq : B4.filter (fun a => 5 ≤ a.card) = B5 := by
        ext a; simp only [B4, B5, Finset.mem_filter]; constructor
        · rintro ⟨⟨haS, _⟩, h5⟩; exact ⟨haS, h5⟩
        · rintro ⟨haS, h5⟩; exact ⟨⟨haS, by omega⟩, h5⟩
      have h := aux B4 Subset.rfl; rw [hfilt_eq] at h; exact h
    have hV0_card : V0.card + V1.card = 13 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V1)
      rw [Finset.card_univ, Fintype.card_fin] at this; exact this
    -- Count V_t1 := {v ∈ V1 | t v = 1} (≤ B5.card) and V_t23 := {v ∈ V1 | t v = 2 ∨ t v = 3} (≤ C(|B4|, 2))!
    let V_t1 := V1.filter (fun v => t v = 1)
    let V_t23 := V1.filter (fun v => t v = 2 ∨ t v = 3)
    have hVt1_le : V_t1.card ≤ B5.card := by
      -- Each v ∈ V_t1 lies in a 5-block b ∈ B5, and each b ∈ B5 contains at most ONE v ∈ V_t1!
      have hmap : ∀ v ∈ V_t1, ∃ b ∈ B5, v ∈ b := by
        intro v hv
        obtain ⟨hv1, ht1⟩ := Finset.mem_filter.mp hv
        obtain ⟨b, hbB4, hvb⟩ := Finset.mem_biUnion.mp hv1
        simp only [id_eq] at hvb
        have hbS : b ∈ S3 := hB4_sub hbB4
        have hb5 : 5 ≤ b.card := by
          by_contra hlt5
          have hb4 : b.card = 4 := by have := (Finset.mem_filter.mp hbB4).2; omega
          have hsum := hblock_deg b hbS
          rw [← Finset.add_sum_erase _ _ hvb] at hsum
          have her : ∑ w ∈ b.erase v, t w ≤ 15 := by
            calc ∑ w ∈ b.erase v, t w ≤ ∑ _w ∈ b.erase v, 5 := Finset.sum_le_sum fun w hw =>
                    ht_V1_le5 w (Finset.mem_biUnion.mpr ⟨b, hbB4, (Finset.mem_erase.mp hw).2⟩)
              _ = 5 * (b.erase v).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ = 15 := by rw [Finset.card_erase_of_mem hvb, hb4]
          omega
        exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hb5⟩, hvb⟩
      by_cases hB5e : B5 = ∅
      · have : V_t1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
          obtain ⟨b, hb5, _⟩ := hmap v hv; rw [hB5e] at hb5; exact Finset.notMem_empty _ hb5
        rw [this, Finset.card_empty]; omega
      · have hB5_1 : B5.card = 1 := by
          have hpos : 0 < B5.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB5e)
          omega
        obtain ⟨b5, hb5_eq⟩ := Finset.card_eq_one.mp hB5_1
        have hb5_mem : b5 ∈ B5 := hb5_eq ▸ Finset.mem_singleton_self b5
        have hb5_card : b5.card = 5 := by
          have := (Finset.mem_filter.mp hb5_mem).2
          have := hS3_le5 b5 (Finset.mem_filter.mp hb5_mem).1; omega
        rw [hB5_1]
        by_contra hgt1
        obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < V_t1.card)
        obtain ⟨b₁, hb₁, hv1b⟩ := hmap v₁ hv₁
        obtain ⟨b₂, hb₂, hv2b⟩ := hmap v₂ hv₂
        rw [hb5_eq, Finset.mem_singleton] at hb₁ hb₂
        rw [hb₁] at hv1b; rw [hb₂] at hv2b
        have hsum := hblock_deg b5 (Finset.mem_filter.mp hb5_mem).1
        have hv1_t := (Finset.mem_filter.mp hv₁).2
        have hv2_t := (Finset.mem_filter.mp hv₂).2
        have hsub2 : ({v₁, v₂} : Finset (Fin 13)) ⊆ b5 := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have hsum_split : ∑ w ∈ b5, t w = ∑ w ∈ b5 \ {v₁, v₂}, t w + ∑ w ∈ ({v₁, v₂} : Finset (Fin 13)), t w :=
          (Finset.sum_sdiff hsub2).symm
        have hrem3 : (b5 \ {v₁, v₂}).card = 3 := by
          have := Finset.card_sdiff_add_card_eq_card hsub2; rw [Finset.card_pair hv12, hb5_card] at this; omega
        have hle15 : ∑ w ∈ b5 \ {v₁, v₂}, t w ≤ 15 := by
          calc ∑ w ∈ b5 \ {v₁, v₂}, t w ≤ ∑ _w ∈ b5 \ {v₁, v₂}, 5 := Finset.sum_le_sum fun w hw =>
                  ht_V1_le5 w (Finset.mem_biUnion.mpr ⟨b5, hB5_sub hb5_mem, (Finset.mem_sdiff.mp hw).1⟩)
            _ = 5 * (b5 \ {v₁, v₂}).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = 15 := by rw [hrem3]
        rw [Finset.sum_pair hv12] at hsum_split; omega
    have hVt23_le : V_t23.card ≤ B4.card * (B4.card - 1) / 2 := by
      -- Every v ∈ V_t23 lies in ZERO 3-blocks, so lies in ≥ 2 distinct blocks of B4!
      -- Map each v ∈ V_t23 to a distinct unordered pair {b1, b2} ⊆ B4 containing v!
      have h2blks : ∀ v ∈ V_t23, ∃ b₁ ∈ B4, ∃ b₂ ∈ B4, b₁ ≠ b₂ ∧ v ∈ b₁ ∧ v ∈ b₂ := by
        intro v hv
        obtain ⟨_, ht23⟩ := Finset.mem_filter.mp hv
        have hno3 : ∀ a ∈ S3, v ∈ a → 4 ≤ a.card := fun a haS hva => by
          by_contra hlt4
          have ha3 : a.card = 3 := by have := hS3_3 a haS; omega
          have := ht_ge4_of_3blk a haS ha3 v hva; omega
        have h1lt : 1 < (S3.filter (fun a => v ∈ a)).card := by change 1 < t v; omega
        obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp h1lt
        obtain ⟨hb1S, hvb1⟩ := Finset.mem_filter.mp hb₁
        obtain ⟨hb2S, hvb2⟩ := Finset.mem_filter.mp hb₂
        exact ⟨b₁, Finset.mem_filter.mpr ⟨hb1S, hno3 b₁ hb1S hvb1⟩,
               b₂, Finset.mem_filter.mpr ⟨hb2S, hno3 b₂ hb2S hvb2⟩, hb12, hvb1, hvb2⟩
      let pairsB4 := B4.powersetCard 2
      have hcard_p : pairsB4.card = B4.card * (B4.card - 1) / 2 := by
        rw [Finset.card_powersetCard, Nat.choose_two_right]
      rw [← hcard_p]
      let f_p (v : Fin 13) : Finset (Finset (Fin 13)) :=
        if h : v ∈ V_t23 then {(h2blks v h).choose, (h2blks v h).choose_spec.2.choose} else ∅
      have hf_mem : ∀ v ∈ V_t23, f_p v ∈ pairsB4 := fun v hv => by
        dsimp only [f_p]; rw [dif_pos hv]
        have hs := (h2blks v hv).choose_spec
        refine Finset.mem_powersetCard.mpr ⟨fun b hb => ?_, Finset.card_pair hs.2.choose_spec.2.1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl; exact hs.1; exact hs.2.choose_spec.1
      have hf_inj : Set.InjOn f_p (↑V_t23 : Set (Fin 13)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have h1 := Finset.mem_coe.mp hv₁; have h2 := Finset.mem_coe.mp hv₂
        dsimp only [f_p] at heq; rw [dif_pos h1, dif_pos h2] at heq
        set b₁ := (h2blks v₁ h1).choose
        set b₂ := (h2blks v₁ h1).choose_spec.2.choose
        have hb1S : b₁ ∈ S3 := hB4_sub (h2blks v₁ h1).choose_spec.1
        have hb2S : b₂ ∈ S3 := hB4_sub (h2blks v₁ h1).choose_spec.2.choose_spec.1
        have hb12 : b₁ ≠ b₂ := (h2blks v₁ h1).choose_spec.2.choose_spec.2.1
        have hv1_1 : v₁ ∈ b₁ := (h2blks v₁ h1).choose_spec.2.choose_spec.2.2.1
        have hv1_2 : v₁ ∈ b₂ := (h2blks v₁ h1).choose_spec.2.choose_spec.2.2.2
        have hv2_in : v₂ ∈ b₁ ∧ v₂ ∈ b₂ := by
          set c₁ := (h2blks v₂ h2).choose
          set c₂ := (h2blks v₂ h2).choose_spec.2.choose
          have hc1 : v₂ ∈ c₁ := (h2blks v₂ h2).choose_spec.2.choose_spec.2.2.1
          have hc2 : v₂ ∈ c₂ := (h2blks v₂ h2).choose_spec.2.choose_spec.2.2.2
          have heq' : ({b₁, b₂} : Finset (Finset (Fin 13))) = {c₁, c₂} := heq
          have hm1 : b₁ ∈ ({c₁, c₂} : Finset (Finset (Fin 13))) := heq' ▸ Finset.mem_insert_self b₁ _
          have hm2 : b₂ ∈ ({c₁, c₂} : Finset (Finset (Fin 13))) := heq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
          · exact (hb12 (h1'.trans h2'.symm)).elim
          · exact ⟨h1' ▸ hc1, h2' ▸ hc2⟩
          · exact ⟨h1' ▸ hc2, h2' ▸ hc1⟩
          · exact (hb12 (h1'.trans h2'.symm)).elim
        by_contra hne
        have hsub : ({v₁, v₂} : Finset (Fin 13)) ⊆ b₁ ∩ b₂ := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hv1_1, hv1_2⟩
          · exact Finset.mem_inter.mpr hv2_in
        have h2c : 2 ≤ (b₁ ∩ b₂).card := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
        have h1c := hlin b₁ (hS3_L b₁ hb1S) b₂ (hS3_L b₂ hb2S) hb12; omega
      rw [← Finset.card_image_of_injOn hf_inj]
      exact Finset.card_le_card fun p hp => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp; exact hf_mem v hv
    -- Master bound: ∑_{v : Fin 13} (t v * (t v - 1) + 20) ≤ 8 * ∑ t + 2 * V0.card + 12 * V_t1.card + 6 * V_t23.card!
    have hmaster : ∑ v : Fin 13, (t v * (t v - 1) + 20) ≤
        8 * (∑ v : Fin 13, t v) + 2 * V0.card + 12 * V_t1.card + 6 * V_t23.card := by
      have hsplit : ∑ v : Fin 13, (t v * (t v - 1) + 20) ≤
          ∑ v : Fin 13, (8 * t v + (if v ∈ V0 then 2 else 0) + (if v ∈ V_t1 then 12 else 0) + (if v ∈ V_t23 then 6 else 0)) := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hv0 : v ∈ V0
        · have h4 := ht_V0_ge4 v hv0; have h6 := ht_le6 v
          have hn1 : v ∉ V_t1 := fun h => (Finset.mem_sdiff.mp hv0).2 (Finset.mem_filter.mp h).1
          have hn23 : v ∉ V_t23 := fun h => (Finset.mem_sdiff.mp hv0).2 (Finset.mem_filter.mp h).1
          rw [if_pos hv0, if_neg hn1, if_neg hn23]
          interval_cases (t v) <;> norm_num
        · have hv1 : v ∈ V1 := by
            by_contra h; exact hv0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
          have h5 := ht_V1_le5 v hv1
          have hpos : 1 ≤ t v := by
            obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv1
            exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hB4_sub hb, hvb⟩⟩
          rw [if_neg hv0]
          by_cases ht1 : t v = 1
          · have hm1 : v ∈ V_t1 := Finset.mem_filter.mpr ⟨hv1, ht1⟩
            have hn23 : v ∉ V_t23 := fun h => by have := (Finset.mem_filter.mp h).2; omega
            rw [if_pos hm1, if_neg hn23, ht1]
          · by_cases ht23 : t v = 2 ∨ t v = 3
            · have hn1 : v ∉ V_t1 := fun h => ht1 (Finset.mem_filter.mp h).2
              have hm23 : v ∈ V_t23 := Finset.mem_filter.mpr ⟨hv1, ht23⟩
              rw [if_neg hn1, if_pos hm23]
              rcases ht23 with h | h <;> rw [h] <;> norm_num
            · have hn1 : v ∉ V_t1 := fun h => ht1 (Finset.mem_filter.mp h).2
              have hn23 : v ∉ V_t23 := fun h => ht23 (Finset.mem_filter.mp h).2
              rw [if_neg hn1, if_neg hn23]
              have h4 : 4 ≤ t v := by omega
              interval_cases (t v) <;> norm_num
      have hrhs : ∑ v : Fin 13, (8 * t v + (if v ∈ V0 then 2 else 0) + (if v ∈ V_t1 then 12 else 0) + (if v ∈ V_t23 then 6 else 0)) =
          8 * (∑ v : Fin 13, t v) + 2 * V0.card + 12 * V_t1.card + 6 * V_t23.card := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul]
        have h0 : Finset.univ.filter (fun v : Fin 13 => v ∈ V0) = V0 := by ext v; simp
        have h1 : Finset.univ.filter (fun v : Fin 13 => v ∈ V_t1) = V_t1 := by ext v; simp
        have h23 : Finset.univ.filter (fun v : Fin 13 => v ∈ V_t23) = V_t23 := by ext v; simp
        rw [h0, h1, h23]; ring
      exact hsplit.trans_eq hrhs
    have hlhs : ∑ v : Fin 13, (t v * (t v - 1) + 20) = (∑ v : Fin 13, t v * (t v - 1)) + 260 := by
      rw [Finset.sum_add_distrib]; simp
    rw [hlhs, hsum_t] at hmaster
    -- Only 5 possible (B4.card, B5.card) pairs since 6*B4 + 8*B5 ≤ 90 - 68 = 22 and B4 ≥ 1!
    have hB4_pos : 1 ≤ B4.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB4e)
    have hB4_le3 : B4.card ≤ 3 := by omega
    have hB5_le1 : B5.card ≤ 1 := by omega
    interval_cases B4.card <;> interval_cases B5.card <;> omega

end E19A1N13Impossible

/-- H1: General-`k` Sum-of-Squares `n`-core (`14 ≤ n`, `|S3*| = n + k`, `4 ≤ k ≤ n`, `∀ a ∈ S3*, k ≤ |a|`) with Bipartite-Cut Subcubic+Galvin `E*`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∃ S3 ⊆ L3, ∃ k : ℕ, 4 ≤ k ∧ k ≤ n ∧ S3.card = n + k ∧ (∀ a ∈ S3, k ≤ a.card) ∧
      (∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      (∀ T ⊆ L3, S3 ⊆ T → S3 ≠ T → ∃ a ∈ T \ S3, ((T.erase a).filter fun b => (a ∩ b).Nonempty).card < n)) →
    (∃ E0 ⊆ L2,
      (∀ F ⊆ L2, E0 ⊆ F → E0 ≠ F →
        ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
          (F.filter fun f => u ∈ f).card + (F.filter fun f => v ∈ f).card +
          (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n + 1) ∧
      ∃ A : Finset (Fin n),
        let Ein := E0.filter (fun e => (e ∩ A).card ≠ 1)
        let Ecr := E0.filter (fun e => (e ∩ A).card = 1)
        (∀ v : Fin n, (Ein.filter fun e => v ∈ e).card ≤ 3) ∧
        ∃ D : ℕ, (∀ v : Fin n, (Ecr.filter fun e => v ∈ e).card ≤ D) ∧
          ∀ e ∈ Ecr, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
            D + (Ein.filter fun f => u ∈ f).card + (Ein.filter fun f => v ∈ f).card +
              (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Narrowed dense `L_{≥3}` `n`-core (`14 ≤ n`, `n + 4 ≤ |S3*|`, `∃ a ∈ S3*, a.card < |S3*| - n` or `2 * n < |S3*|`). -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (∀ b ∈ L, 2 * b.card < n) →
    (∀ b ∈ L, b.card ≤ ((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).card) →
    (∃ S3 ⊆ L.filter (fun a => 3 ≤ a.card), n + 4 ≤ S3.card ∧
      6 * S3.card ≤ (S3.biUnion id).card * ((S3.biUnion id).card - 1) ∧
      (∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      (2 * n < S3.card ∨ ∃ a ∈ S3, a.card < S3.card - n)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: General-`k` `n`-colorable `S3*` (`14 ≤ n`) with nonempty `E*` failing Bipartite-Cut Subcubic+Galvin. -/
def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (∀ b ∈ L, 2 * b.card < n) →
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    (∃ S3 ⊆ L3, ∃ k : ℕ, 4 ≤ k ∧ k ≤ n ∧ S3.card = n + k ∧ (∀ a ∈ S3, k ≤ a.card) ∧
      ∀ a ∈ S3, n ≤ ((S3.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (∃ E0 ⊆ L2, E0.Nonempty ∧
      (∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
        n + 2 ≤ (E0.filter fun f => u ∈ f).card + (E0.filter fun f => v ∈ f).card +
          (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card) ∧
      (∃ v : Fin n, 4 ≤ (E0.filter fun e => v ∈ e).card) ∧
      ¬ (∃ A : Finset (Fin n),
        let Ein := E0.filter (fun e => (e ∩ A).card ≠ 1)
        let Ecr := E0.filter (fun e => (e ∩ A).card = 1)
        (∀ v : Fin n, (Ein.filter fun e => v ∈ e).card ≤ 3) ∧
        ∃ D : ℕ, (∀ v : Fin n, (Ecr.filter fun e => v ∈ e).card ≤ D) ∧
          ∀ e ∈ Ecr, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
            D + (Ein.filter fun f => u ∈ f).card + (Ein.filter fun f => v ∈ f).card +
              (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n L hn13 hsize hlin hcov hcore hnot13 hsmall hext1 ⟨S_init, hSiL3, hSi_ge, _, hSi_deg⟩
  by_cases hn13_eq : n = 13
  · subst hn13_eq
    exact (E19A1N13Impossible.n13_dense_core_impossible L hsize hlin hcov (fun h => hnot13 ⟨rfl, h⟩) hsmall S_init hSiL3 hSi_ge hSi_deg).elim
  · have hn14 : 14 ≤ n := by omega
    let L3 := L.filter (fun a => 3 ≤ a.card)
    let L2 := L.filter (fun a => a.card = 2)
    let isCore3 (S : Finset (Finset (Fin n))) : Prop :=
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
    let cores3 := L3.powerset.filter isCore3
    have hSi_mem : S_init ∈ cores3 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSiL3, hSi_deg⟩
    obtain ⟨S3, hS3_mem, hS3_max_card⟩ := Finset.exists_max_image cores3 Finset.card ⟨S_init, hSi_mem⟩
    obtain ⟨hS3_pow, hS3_deg⟩ := Finset.mem_filter.mp hS3_mem
    have hS3L3 : S3 ⊆ L3 := Finset.mem_powerset.mp hS3_pow
    have hS3_ge : n + 4 ≤ S3.card := hSi_ge.trans (hS3_max_card S_init hSi_mem)
    by_cases hgenk : S3.card ≤ 2 * n ∧ ∀ a ∈ S3, S3.card - n ≤ a.card
    · let k := S3.card - n
      have hk4 : 4 ≤ k := by omega
      have hkn : k ≤ n := by omega
      have hS3_eq : S3.card = n + k := by omega
      have hS3_peel : ∀ T ⊆ L3, S3 ⊆ T → S3 ≠ T →
          ∃ a ∈ T \ S3, ((T.erase a).filter fun b => (a ∩ b).Nonempty).card < n := by
        intro T hTL3 hS3T hne
        have hlt : S3.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS3T, hne⟩)
        have hT_not : ¬ isCore3 T := fun hTc => by
          have hle := hS3_max_card T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTL3, hTc⟩); omega
        dsimp only [isCore3] at hT_not; push Not at hT_not
        obtain ⟨a, haT, ha_lt⟩ := hT_not
        have ha_not : a ∉ S3 := fun haS => by
          have hdeg := hS3_deg a haS
          have hsub : (S3.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆ (T.erase a).filter (fun b => (a ∩ b).Nonempty) :=
            Finset.filter_subset_filter _ (Finset.erase_subset_erase a hS3T)
          have := Finset.card_le_card hsub; omega
        exact ⟨a, Finset.mem_sdiff.mpr ⟨haT, ha_not⟩, ha_lt⟩
      let isCore2 (E : Finset (Finset (Fin n))) : Prop :=
        ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
          n + 2 ≤ (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card +
            (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card
      let cores2 := L2.powerset.filter isCore2
      have h0_mem : (∅ : Finset (Finset (Fin n))) ∈ cores2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [isCore2]⟩
      obtain ⟨E0, hE0_mem, hE0_max_card⟩ := Finset.exists_max_image cores2 Finset.card ⟨∅, h0_mem⟩
      obtain ⟨hE0_pow, hE0_core⟩ := Finset.mem_filter.mp hE0_mem
      have hE0L2 : E0 ⊆ L2 := Finset.mem_powerset.mp hE0_pow
      have hE0_peel : ∀ F ⊆ L2, E0 ⊆ F → E0 ≠ F →
          ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
            (F.filter fun f => u ∈ f).card + (F.filter fun f => v ∈ f).card +
            (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n + 1 := by
        intro F hFL2 hE0F hne
        have hlt : E0.card < F.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE0F, hne⟩)
        have hF_not : ¬ isCore2 F := fun hFc => by
          have hle := hE0_max_card F (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFL2, hFc⟩); omega
        dsimp only [isCore2] at hF_not; push Not at hF_not
        obtain ⟨e, heF, u, hu, v, hv, huv, hle⟩ := hF_not
        have he_not0 : e ∉ E0 := fun he0 => by
          have hc := hE0_core e he0 u hu v hv huv
          have h1 : (E0.filter fun f => u ∈ f).card ≤ (F.filter fun f => u ∈ f).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hE0F)
          have h2 : (E0.filter fun f => v ∈ f).card ≤ (F.filter fun f => v ∈ f).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hE0F)
          omega
        exact ⟨e, Finset.mem_sdiff.mpr ⟨heF, he_not0⟩, u, hu, v, hv, huv, by omega⟩
      by_cases hC1 : ∃ A : Finset (Fin n),
          let Ein := E0.filter (fun e => (e ∩ A).card ≠ 1)
          let Ecr := E0.filter (fun e => (e ∩ A).card = 1)
          (∀ v : Fin n, (Ein.filter fun e => v ∈ e).card ≤ 3) ∧
          ∃ D : ℕ, (∀ v : Fin n, (Ecr.filter fun e => v ∈ e).card ≤ D) ∧
            ∀ e ∈ Ecr, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
              D + (Ein.filter fun f => u ∈ f).card + (Ein.filter fun f => v ∈ f).card +
                (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card ≤ n
      · exact h1 n L hn14 hsize hlin hcov ⟨S3, hS3L3, k, hk4, hkn, hS3_eq, hgenk.2, hS3_deg, hS3_peel⟩ ⟨E0, hE0L2, hE0_peel, hC1⟩
      · have hv4 : ∃ v : Fin n, 4 ≤ (E0.filter fun e => v ∈ e).card := by
          by_contra hno4; push Not at hno4
          refine hC1 ⟨∅, fun v => ?_, 0, fun v => ?_, fun e he => by simp at he⟩
          · have heq : E0.filter (fun e => (e ∩ ∅).card ≠ 1) = E0 := by ext e; simp
            rw [heq]; have := hno4 v; omega
          · have heq : E0.filter (fun e => (e ∩ ∅).card = 1) = ∅ := by ext e; simp
            rw [heq]; simp
        obtain ⟨v4, hv4'⟩ := hv4
        have hE0_ne : E0.Nonempty := by
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (E0.filter fun e => v4 ∈ e).card)
          exact ⟨e, (Finset.mem_filter.mp he).1⟩
        exact h3 n L hn14 hsize hlin hcov hcore hsmall ⟨S3, hS3L3, k, hk4, hkn, hS3_eq, hgenk.2, hS3_deg⟩
          ⟨E0, hE0L2, hE0_ne, hE0_core, ⟨v4, hv4'⟩, hC1⟩
    · have hquad := six_mul_card_le_V3_sq S3 (fun a ha => (Finset.mem_filter.mp (hS3L3 ha)).2)
        (fun a ha b hb => hlin a (Finset.mem_filter.mp (hS3L3 ha)).1 b (Finset.mem_filter.mp (hS3L3 hb)).1)
      have hdisj : 2 * n < S3.card ∨ ∃ a ∈ S3, a.card < S3.card - n := by
        by_cases hle2n : S3.card ≤ 2 * n
        · right
          have hnot : ¬ ∀ a ∈ S3, S3.card - n ≤ a.card := fun h => hgenk ⟨hle2n, h⟩
          push Not at hnot; exact hnot
        · exact Or.inl (by omega)
      exact h2 n L hn14 hsize hlin hcov hcore hsmall hext1 ⟨S3, hS3L3, hS3_ge, hquad, hS3_deg, hdisj⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
