import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1` (`n = 13`, `n_4 = 7`, `n_3 = 2`)

Closes 100% of the `n = 13, n_4 = 7, |L_3| = 9` (`n_3 = 2`) leaf via four structural ingredients:
- `common_L4_hits_bound`: two intersecting 3-blocks meeting at `x` share at most `d_4(x) + 4`
  common 4-block hits (ruling out a 9-clique and forcing `d_4(x) = 2` on 6 common hits).
- `k4_ge1_props`: a vertex `v_0` with `d_4(v_0) = 4` has `d_3(v_0) = 0`, every 3-block misses
  at least one 4-block through `v_0`, and every disjoint 4-block pair avoids `v_0`.
- `no_star4_L4`: no 4-block is disjoint from 4 other 4-blocks (`9` vertices cannot hold four
  4-blocks in a linear space), so `c_2 <= 34` always admits two vertex-disjoint 4-block pairs.
- `no_over_n4_eq_7_n3_eq_2_k8` and pure-FIRST `exists_explicit_precover` closures for all
  `k = 7` (two disjoint pairs, or one pair plus a paired 3-block) and `k = 8` regimes.
-/

section

open Finset
open scoped Classical
open E19H44Core E19H44H2

namespace E19H44H2H1

private abbrev Block13 := Finset (Fin 13)

private def mkD4 (L : Finset Block13) (v : Fin 13) : ℕ :=
  (L.filter fun b => b.card = 4 ∧ v ∈ b).card

private def mkD3 (L : Finset Block13) (v : Fin 13) : ℕ :=
  (L.filter fun b => b.card = 3 ∧ v ∈ b).card

private def mkL4 (L : Finset Block13) : Finset Block13 :=
  L.filter fun b => b.card = 4

/- ## Structural Helpers -/

set_option maxHeartbeats 400000 in
private lemma common_L4_hits_bound (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {b3a b3b : Block13} (hab : b3a ≠ b3b)
    (hb3a : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b : b3b ∈ L.filter fun b => b.card = 3)
    {x : Fin 13} (hxa : x ∈ b3a) (hxb : x ∈ b3b) :
    ((mkL4 L).filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty).card ≤ mkD4 L x + 4 := by
  dsimp only [mkL4, mkD4]
  let L4 := L.filter fun b => b.card = 4
  let C := L4.filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty
  let C1 := C.filter fun a => x ∈ a
  let C0 := C.filter fun a => x ∉ a
  have hsp : C1.card + C0.card = C.card := card_filter_add_card_filter_not _
  have hC1 : C1.card ≤ (L.filter fun b => b.card = 4 ∧ x ∈ b).card :=
    card_le_card fun a ha => by
      have h1 := mem_filter.mp ha
      have h2 := mem_filter.mp (mem_filter.mp h1.1).1
      exact mem_filter.mpr ⟨h2.1, h2.2, h1.2⟩
  have hC0 : C0.card ≤ 4 := by
    have hpair : ∀ a ∈ C0, ∃ p ∈ b3a.erase x, ∃ q ∈ b3b.erase x, p ∈ a ∧ q ∈ a := fun a ha => by
      obtain ⟨hC, hnx⟩ := mem_filter.mp ha
      obtain ⟨_, ⟨p, hp⟩, ⟨q, hq⟩⟩ := mem_filter.mp hC
      obtain ⟨hpa, hpb3a⟩ := mem_inter.mp hp
      obtain ⟨hqa, hqb3b⟩ := mem_inter.mp hq
      exact ⟨p, mem_erase.mpr ⟨fun h => hnx (h ▸ hpa), hpb3a⟩,
        q, mem_erase.mpr ⟨fun h => hnx (h ▸ hqa), hqb3b⟩, hpa, hqa⟩
    let f : Block13 → Fin 13 × Fin 13 := fun a =>
      if h : a ∈ C0 then
        let hp := hpair a h
        (hp.choose, hp.choose_spec.2.choose)
      else (x, x)
    have hf_mem : ∀ a ∈ C0, f a ∈ (b3a.erase x) ×ˢ (b3b.erase x) := fun a ha => by
      simp only [f, dif_pos ha, mem_product]
      exact ⟨(hpair a ha).choose_spec.1, (hpair a ha).choose_spec.2.choose_spec.1⟩
    have hf_inj : Set.InjOn f (C0 : Set Block13) := fun a₁ ha₁ a₂ ha₂ heq => by
      dsimp only [f] at heq; rw [dif_pos (mem_coe.mp ha₁), dif_pos (mem_coe.mp ha₂)] at heq
      have heq' := (Prod.mk.injEq _ _ _ _).mp heq
      set p := (hpair a₁ ha₁).choose
      set q := (hpair a₁ ha₁).choose_spec.2.choose
      have hp_er : p ∈ b3a.erase x := (hpair a₁ ha₁).choose_spec.1
      have hq_er : q ∈ b3b.erase x := (hpair a₁ ha₁).choose_spec.2.choose_spec.1
      have hpa1 : p ∈ a₁ := (hpair a₁ ha₁).choose_spec.2.choose_spec.2.1
      have hqa1 : q ∈ a₁ := (hpair a₁ ha₁).choose_spec.2.choose_spec.2.2
      have hp_eq : p = (hpair a₂ (mem_coe.mp ha₂)).choose := heq'.1
      have hq_eq : q = (hpair a₂ (mem_coe.mp ha₂)).choose_spec.2.choose := heq'.2
      have hpa2 : p ∈ a₂ := hp_eq ▸ (hpair a₂ (mem_coe.mp ha₂)).choose_spec.2.choose_spec.2.1
      have hqa2 : q ∈ a₂ := hq_eq ▸ (hpair a₂ (mem_coe.mp ha₂)).choose_spec.2.choose_spec.2.2
      have hpq : p ≠ q := fun h => by
        have hsub : ({x, p} : Block13) ⊆ b3a ∩ b3b := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨hxa, hxb⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_erase.mp hp_er).2, h ▸ (mem_erase.mp hq_er).2⟩
        have hpx : x ≠ p := (mem_erase.mp hp_er).1.symm
        have h2 := (card_pair hpx).symm.trans_le (card_le_card hsub)
        have h1 := hlin b3a (mem_filter.mp hb3a).1 b3b (mem_filter.mp hb3b).1 hab
        omega
      by_contra hne
      have hsub : ({p, q} : Block13) ⊆ a₁ ∩ a₂ := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hpa1, hpa2⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hqa1, hqa2⟩
      have h2 := (card_pair hpq).symm.trans_le (card_le_card hsub)
      have ha1L : a₁ ∈ L := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha₁).1).1).1
      have ha2L : a₂ ∈ L := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha₂).1).1).1
      have h1 := hlin a₁ ha1L a₂ ha2L hne
      omega
    have hcard : C0.card ≤ ((b3a.erase x) ×ˢ (b3b.erase x)).card :=
      Finset.card_le_card_of_injOn f hf_mem hf_inj
    rw [card_product, card_erase_of_mem hxa, card_erase_of_mem hxb,
      (mem_filter.mp hb3a).2, (mem_filter.mp hb3b).2] at hcard
    exact hcard
  change C.card ≤ (L.filter fun b => b.card = 4 ∧ x ∈ b).card + 4
  omega

set_option maxHeartbeats 400000 in
private lemma k4_ge1_props (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {v0 : Fin 13} (hv0 : mkD4 L v0 = 4) :
    mkD3 L v0 = 0 ∧
    (∀ b3 ∈ L.filter fun b => b.card = 3, ∃ a ∈ mkL4 L, v0 ∈ a ∧ Disjoint a b3) ∧
    (∀ bA ∈ mkL4 L, ∀ bB ∈ mkL4 L, Disjoint bA bB → v0 ∉ bA ∧ v0 ∉ bB) := by
  dsimp only [mkD4, mkD3, mkL4] at hv0 ⊢
  have h12 : (L.filter fun b => b.card = 2 ∧ v0 ∈ b).card +
      3 * (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card +
      2 * (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card = 12 :=
    deg_eq_12_gen L hsize hlin hcov hb4 v0
  rw [hv0] at h12
  have hd2_0 : (L.filter fun b => b.card = 2 ∧ v0 ∈ b).card = 0 := by omega
  have hd3_0 : (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card = 0 := by omega
  let L4 := L.filter fun b => b.card = 4
  let L4v := L4.filter fun b => v0 ∈ b
  have hL4v_c : L4v.card = 4 := by
    have heq : L4v = L.filter fun b => b.card = 4 ∧ v0 ∈ b := by
      ext b; simp only [L4v, L4, mem_filter, and_assoc]
    rw [heq]; exact hv0
  have hmiss : ∀ b3 ∈ L.filter fun b => b.card = 3, ∃ a ∈ L4, v0 ∈ a ∧ Disjoint a b3 := by
    intro b3 hb3
    have hv0_nb3 : v0 ∉ b3 := fun hm => by
      have hpos : 1 ≤ (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card :=
        Finset.card_pos.mpr ⟨b3, mem_filter.mpr ⟨(mem_filter.mp hb3).1, (mem_filter.mp hb3).2, hm⟩⟩
      omega
    by_contra hno; push Not at hno
    have hhit : ∀ a ∈ L4v, ∃ u ∈ b3, u ∈ a := fun a ha => by
      have hnd := hno a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, hua, hub⟩ := hnd
      exact ⟨u, hub, hua⟩
    let g : Block13 → Fin 13 := fun a => if h : a ∈ L4v then (hhit a h).choose else v0
    have hg_mem : ∀ a ∈ L4v, g a ∈ b3 := fun a ha => by simp only [g, dif_pos ha]; exact (hhit a ha).choose_spec.1
    have hg_inj : Set.InjOn g (L4v : Set Block13) := fun a₁ ha₁ a₂ ha₂ heq => by
      dsimp only [g] at heq; rw [dif_pos (mem_coe.mp ha₁), dif_pos (mem_coe.mp ha₂)] at heq
      set u := (hhit a₁ ha₁).choose
      have hub3 : u ∈ b3 := (hhit a₁ ha₁).choose_spec.1
      have hua1 : u ∈ a₁ := (hhit a₁ ha₁).choose_spec.2
      have hua2 : u ∈ a₂ := heq ▸ (hhit a₂ ha₂).choose_spec.2
      have huv : v0 ≠ u := fun h => hv0_nb3 (h ▸ hub3)
      by_contra hne
      have hsub : ({v0, u} : Block13) ⊆ a₁ ∩ a₂ := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_filter.mp ha₁).2, (mem_filter.mp ha₂).2⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hua1, hua2⟩
      have h2 := (card_pair huv).symm.trans_le (card_le_card hsub)
      have h1 := hlin a₁ (mem_filter.mp (mem_filter.mp ha₁).1).1 a₂ (mem_filter.mp (mem_filter.mp ha₂).1).1 hne
      omega
    have hle := Finset.card_le_card_of_injOn g hg_mem hg_inj
    rw [hL4v_c, (mem_filter.mp hb3).2] at hle; omega
  have hhit_all : ∀ b ∈ L4, v0 ∉ b → ∀ a ∈ L4v, (a ∩ b).Nonempty := by
    intro b hb hv0b a ha
    have hcov_u : ∀ u ∈ b, ∃ e ∈ L4v, u ∈ e := fun u hu => by
      have huv : v0 ≠ u := fun h => hv0b (h ▸ hu)
      obtain ⟨e, heL, hv0e, hue⟩ := hcov v0 u huv
      have he4 : e.card = 4 := by
        have hlo := hsize e heL; have hhi := hb4 e heL
        have hne2 : e.card ≠ 2 := fun h2 => by
          have hpos : 0 < (L.filter fun b => b.card = 2 ∧ v0 ∈ b).card := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h2, hv0e⟩⟩; omega
        have hne3 : e.card ≠ 3 := fun h3 => by
          have hpos : 0 < (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h3, hv0e⟩⟩; omega
        omega
      exact ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he4⟩, hv0e⟩, hue⟩
    let φ : Fin 13 → Block13 := fun u => if h : u ∈ b then (hcov_u u h).choose else ∅
    have hφ_mem : ∀ u ∈ b, φ u ∈ L4v := fun u hu => by simp only [φ, dif_pos hu]; exact (hcov_u u hu).choose_spec.1
    have hφ_inj : Set.InjOn φ (b : Set (Fin 13)) := fun u₁ hu₁ u₂ hu₂ heq => by
      dsimp only [φ] at heq; rw [dif_pos (mem_coe.mp hu₁), dif_pos (mem_coe.mp hu₂)] at heq
      set e := (hcov_u u₁ hu₁).choose
      have heL4v : e ∈ L4v := (hcov_u u₁ hu₁).choose_spec.1
      have hu1e : u₁ ∈ e := (hcov_u u₁ hu₁).choose_spec.2
      have hu2e : u₂ ∈ e := heq ▸ (hcov_u u₂ hu₂).choose_spec.2
      by_contra hne
      have hne_eb : e ≠ b := fun h => hv0b (h ▸ (mem_filter.mp heL4v).2)
      have hsub : ({u₁, u₂} : Block13) ⊆ e ∩ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hu1e, hu₁⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hu2e, hu₂⟩
      have h2 := (card_pair hne).symm.trans_le (card_le_card hsub)
      have h1 := hlin e (mem_filter.mp (mem_filter.mp heL4v).1).1 b (mem_filter.mp hb).1 hne_eb
      omega
    have himg_sub : b.image φ ⊆ L4v := fun e he => by obtain ⟨u, hu, rfl⟩ := mem_image.mp he; exact hφ_mem u hu
    have himg_c : (b.image φ).card = L4v.card := by
      rw [Finset.card_image_of_injOn hφ_inj, (mem_filter.mp hb).2, hL4v_c]
    have himg_eq : b.image φ = L4v := Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_c.symm)
    have ha_img : a ∈ b.image φ := himg_eq.symm ▸ ha
    obtain ⟨u, hub, rfl⟩ := mem_image.mp ha_img
    exact ⟨u, mem_inter.mpr ⟨by simp only [φ, dif_pos hub]; exact (hcov_u u hub).choose_spec.2, hub⟩⟩
  refine ⟨hd3_0, hmiss, fun bA hbA bB hbB hdisj => ⟨?_, ?_⟩⟩
  · intro hv0A
    have hv0B : v0 ∉ bB := Finset.disjoint_left.mp hdisj hv0A
    obtain ⟨u, hu⟩ := hhit_all bB hbB hv0B bA (mem_filter.mpr ⟨hbA, hv0A⟩)
    exact Finset.disjoint_left.mp hdisj (mem_inter.mp hu).1 (mem_inter.mp hu).2
  · intro hv0B
    have hv0A : v0 ∉ bA := Finset.disjoint_right.mp hdisj hv0B
    obtain ⟨u, hu⟩ := hhit_all bA hbA hv0A bB (mem_filter.mpr ⟨hbB, hv0B⟩)
    exact Finset.disjoint_left.mp hdisj (mem_inter.mp hu).2 (mem_inter.mp hu).1

set_option maxHeartbeats 400000 in
private lemma no_star4_L4 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {bA : Block13} (hbA : bA ∈ mkL4 L) :
    ((mkL4 L).filter fun b => Disjoint bA b).card ≤ 3 := by
  dsimp only [mkL4] at hbA ⊢
  let L4 := L.filter fun b => b.card = 4
  by_contra hgt
  have h4 : 4 ≤ (L4.filter fun b => Disjoint bA b).card := by change ¬ (L4.filter fun b => Disjoint bA b).card ≤ 3 at hgt; omega
  obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq h4
  let U : Finset (Fin 13) := Finset.univ \ bA
  have hUc : U.card = 9 := by
    rw [card_sdiff_of_subset (subset_univ bA), card_univ, Fintype.card_fin, (mem_filter.mp hbA).2]
  have hT_subU : ∀ b ∈ T, b ⊆ U := fun b hb v hv =>
    mem_sdiff.mpr ⟨mem_univ v, Finset.disjoint_right.mp (mem_filter.mp (hTsub hb)).2 hv⟩
  have hT_c4 : ∀ b ∈ T, b.card = 4 := fun b hb => (mem_filter.mp (mem_filter.mp (hTsub hb)).1).2
  have hT_L : ∀ b ∈ T, b ∈ L := fun b hb => (mem_filter.mp (mem_filter.mp (hTsub hb)).1).1
  let dT : Fin 13 → ℕ := fun v => (T.filter fun b => v ∈ b).card
  have hdT_le2 : ∀ v ∈ U, dT v ≤ 2 := fun v hv => by
    by_contra h3
    have hge3 : 3 ≤ (T.filter fun b => v ∈ b).card := by dsimp only [dT] at h3; omega
    let Tv := T.filter fun b => v ∈ b
    have hdisj : (Tv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := fun a ha b hb hab => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hwa hwb
      have hvw : v ≠ w := (mem_erase.mp hwa).1.symm
      have hsub : ({v, w} : Block13) ⊆ a ∩ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
      have h2 := (card_pair hvw).symm.trans_le (card_le_card hsub)
      have h1 := hlin a (hT_L a (mem_filter.mp ha).1) b (hT_L b (mem_filter.mp hb).1) hab
      omega
    have hbi_sub : Tv.biUnion (fun b => b.erase v) ⊆ U.erase v := fun w hw => by
      obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, hT_subU b (mem_filter.mp hb).1 (mem_erase.mp hwb).2⟩
    have hbi_c : (Tv.biUnion (fun b => b.erase v)).card = 3 * Tv.card := by
      rw [card_biUnion hdisj]
      have h3e : ∀ b ∈ Tv, (b.erase v).card = 3 := fun b hb => by
        rw [card_erase_of_mem (mem_filter.mp hb).2, hT_c4 b (mem_filter.mp hb).1]
      rw [sum_congr rfl h3e, sum_const, smul_eq_mul]; omega
    have hle := card_le_card hbi_sub
    rw [hbi_c, card_erase_of_mem hv, hUc] at hle; change 3 ≤ Tv.card at hge3; omega
  have hsum1 : ∑ v ∈ U, dT v = 16 := by
    calc ∑ v ∈ U, (T.filter fun b => v ∈ b).card
        = ∑ v ∈ U, ∑ b ∈ T, if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => by rw [card_filter]
      _ = ∑ b ∈ T, ∑ v ∈ U, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ T, b.card := by
          refine sum_congr rfl fun b hb => by
            rw [← card_filter]
            have heq : U.filter (fun v => v ∈ b) = b := by
              ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hT_subU b hb h
            rw [heq]
      _ = 16 := by rw [sum_congr rfl hT_c4, sum_const, smul_eq_mul, hTc]
  have hsum2 : ∑ v ∈ U, dT v * (dT v - 1) ≤ 12 := by
    have hstep : ∀ v ∈ U, dT v * (dT v - 1) = ((T.filter fun b => v ∈ b).offDiag).card := fun v _ => by
      rw [Finset.offDiag_card]; dsimp only [dT]; rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [sum_congr rfl hstep]
    have hdisj : (U : Set (Fin 13)).PairwiseDisjoint (fun v => (T.filter fun b => v ∈ b).offDiag) :=
      fun x _ y _ hxy => by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hpx hpy
        obtain ⟨hpa, hpb, hab⟩ := mem_offDiag.mp hpx
        obtain ⟨hpa', hpb', _⟩ := mem_offDiag.mp hpy
        have hsub : ({x, y} : Block13) ⊆ p.1 ∩ p.2 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_filter.mp hpa).2, (mem_filter.mp hpb).2⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hpa').2, (mem_filter.mp hpb').2⟩
        have h2 := (card_pair hxy).symm.trans_le (card_le_card hsub)
        have h1 := hlin p.1 (hT_L p.1 (mem_filter.mp hpa).1) p.2 (hT_L p.2 (mem_filter.mp hpb).1) hab
        omega
    rw [← card_biUnion hdisj]
    have hsub : U.biUnion (fun v => (T.filter fun b => v ∈ b).offDiag) ⊆ T.offDiag := fun p hp => by
      obtain ⟨_, _, hpo⟩ := mem_biUnion.mp hp
      obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpo
      exact mem_offDiag.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1, hne⟩
    have hle := card_le_card hsub
    rw [Finset.offDiag_card, hTc] at hle; omega
  have hpt : ∑ v ∈ U, 2 * dT v ≤ ∑ v ∈ U, (dT v * (dT v - 1) + 2) :=
    sum_le_sum fun v hv => by
      have hle := hdT_le2 v hv
      rcases (show dT v = 0 ∨ dT v = 1 ∨ dT v = 2 by omega) with h | h | h <;> simp [h]
  rw [← Finset.mul_sum, hsum1, sum_add_distrib, sum_const, smul_eq_mul, hUc] at hpt
  omega

/- ## Zero-Survivor Overload Lemma for `n_4 = 7, n_3 = 2, k = 8` -/

set_option maxHeartbeats 1200000 in
private lemma no_over_n4_eq_7_n3_eq_2_k8 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7)
    {b3a b3b : Block13} (hab : b3a ≠ b3b)
    (hb3a : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b : b3b ∈ L.filter fun b => b.card = 3)
    (hd3_eq : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    (hguard :
      ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∧
        38 ≤ ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card) ∨
      (∃ x : Fin 13, x ∈ b3a ∧ x ∈ b3b ∧ mkD4 L x = 2 ∧
        6 ≤ ∑ v ∈ b3a, mkD4 L v ∧ 6 ≤ ∑ v ∈ b3b, mkD4 L v ∧
        ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∨
          ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42)))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 N : Fin 8 → Finset Block13)
    (hVN :
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card))
    (hNmin :
      let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
      ∀ N' : Fin 8 → Finset Block13,
      ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧
       (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ A, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧
       (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
       (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
         ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card)) →
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card - (13 - 8))) +
        (78 - (Finset.univ.biUnion N).card) ≤
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - 8))) +
        (78 - (Finset.univ.biUnion N').card)) :
    ∀ u : Fin 13,
      u ∉ Finset.univ.filter (fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) →
      ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 13 - 8 := by
  dsimp only [mkL4, mkD4, mkD3] at hn4 hd3_eq hguard
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let rem := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  intro u huP
  by_contra hgt
  have hu_over : 14 - 8 ≤ rem u := by change ¬ rem u ≤ 13 - 8 at hgt; omega
  have hd4u_ge2 : 2 ≤ d4 u := by by_contra hlt; exact huP (mem_filter.mpr ⟨mem_univ u, by change d4 u ≤ 1; omega⟩)
  have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
  change (L.filter fun b => b.card = 2 ∧ u ∈ b).card + 3 * d4 u + 2 * d3 u = 12 at h12u
  have hrem_le_d2u : rem u ≤ (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_le_card sdiff_subset
  have hd4u : d4 u = 2 := by omega
  have hd3u : d3 u = 0 := by omega
  have hremu : rem u = 6 := by omega
  have hob := overload_bounds L hsize hlin hcov hb4 (by omega) c3 hc3 N0 N P hVN hNmin hu_over
  dsimp only at hob
  obtain ⟨hnbr_card, hmax_ineq, hswap_ineq⟩ := hob
  let nbrU := Finset.univ.filter fun w : Fin 13 => ({u, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
  let BAD := (P ∪ Finset.univ.filter fun z : Fin 13 => 13 - 8 ≤ rem z).erase u
  have hnbr_card' : nbrU.card = 6 := by change nbrU.card = rem u at hnbr_card; omega
  have hd4_eq : ∀ v : Fin 13, (L4.filter fun b => v ∈ b).card = d4 v := fun v => by
    dsimp only [L4, d4]; congr 1; ext b; simp only [mem_filter]
    exact ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩⟩
  have hmagic := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hmagic
  obtain ⟨hm1, hm2, hm3, _⟩ := hmagic
  let w0 := (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card
  let w1 := (Finset.univ.filter fun v : Fin 13 => d4 v = 1).card
  let W2 := Finset.univ.filter fun v : Fin 13 => d4 v = 2
  let k3 := (Finset.univ.filter fun v : Fin 13 => d4 v = 3).card
  let k4 := (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card
  have hfilt_eq : ∀ m : ℕ, (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = m).card =
      (Finset.univ.filter fun v : Fin 13 => d4 v = m).card := fun m => by
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => (hd4_eq v).symm.trans h, fun h => (hd4_eq v).trans h⟩
  have hm1' : w0 + w1 + W2.card + k3 + k4 = 13 := by
    have h : (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0).card +
        (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1).card +
        (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 2).card +
        (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 3).card +
        (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 4).card = 13 := by
      convert hm1
    rw [hfilt_eq 0, hfilt_eq 1, hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at h; exact h
  have hm2' : w1 + 2 * W2.card + 3 * k3 + 4 * k4 = 4 * 7 := by
    have h : (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1).card +
        2 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 2).card +
        3 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 3).card +
        4 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 4).card =
        4 * (L.filter fun b => b.card = 4).card := by
      convert hm2
    rw [hfilt_eq 1, hfilt_eq 2, hfilt_eq 3, hfilt_eq 4, hn4] at h; exact h
  have hm3' : 2 * W2.card + 6 * k3 + 12 * k4 = ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
    have h : 2 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 2).card +
        6 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 3).card +
        12 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 4).card =
        ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
      convert hm3
    rw [hfilt_eq 2, hfilt_eq 3, hfilt_eq 4] at h; exact h
  have hk4_le2 : k4 ≤ 2 := by
    have hn4_le8 : (L.filter fun b => b.card = 4).card ≤ 8 := by omega
    convert k4_le_two_of_n4_le_8 L hlin hn4_le8
  have hP_card_eq : P.card = w0 + w1 := by
    have hsp : P = (Finset.univ.filter fun v : Fin 13 => d4 v = 0) ∪
        (Finset.univ.filter fun v : Fin 13 => d4 v = 1) := by
      ext v; simp only [P, mem_filter, mem_union, mem_univ, true_and]; omega
    have hd : Disjoint (Finset.univ.filter fun v : Fin 13 => d4 v = 0)
        (Finset.univ.filter fun v : Fin 13 => d4 v = 1) := by
      rw [Finset.disjoint_left]; intro v h0 h1
      have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
    rw [hsp, card_union_of_disjoint hd]
  have hw_rem_pos : ∀ w ∈ nbrU, 1 ≤ rem w := fun w hw => by
    obtain ⟨he2, henu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    obtain ⟨heL, hec2⟩ := mem_filter.mp he2
    exact Finset.card_pos.mpr ⟨{u, w}, mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2, mem_insert_of_mem (mem_singleton_self w)⟩, henu⟩⟩
  have hnbr_sub : nbrU ⊆ P ∪ (W2.erase u) := by
    intro w hw
    have hwu : w ≠ u := by
      intro rfl
      have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).2).1).2
      rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
    have h1 : rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 16 := hmax_ineq w hw
    have h2 := hw_rem_pos w hw
    by_cases hwP : w ∈ P
    · exact mem_union_left _ hwP
    · have hge2 : 2 ≤ d4 w := by by_contra hlt; exact hwP (mem_filter.mpr ⟨mem_univ w, by omega⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨hwu, mem_filter.mpr ⟨mem_univ w, by omega⟩⟩)
  have huW2 : u ∈ W2 := mem_filter.mpr ⟨mem_univ u, hd4u⟩
  have hBAD_sub : BAD ⊆ P ∪ ((W2.erase u) \ nbrU) := by
    intro z hz
    obtain ⟨hzu, hzPU⟩ := mem_erase.mp hz
    rcases mem_union.mp hzPU with hzP | hzZ
    · exact mem_union_left _ hzP
    · by_cases hzP : z ∈ P
      · exact mem_union_left _ hzP
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzu, mem_filter.mpr ⟨mem_univ z, ?_⟩⟩, ?_⟩)
        · have hz_rem : 5 ≤ rem z := (mem_filter.mp hzZ).2
          have hz_d2 : rem z ≤ (L.filter fun b => b.card = 2 ∧ z ∈ b).card := card_le_card sdiff_subset
          have h12z := deg_eq_12_gen L hsize hlin hcov hb4 z
          change (L.filter fun b => b.card = 2 ∧ z ∈ b).card + 3 * d4 z + 2 * d3 z = 12 at h12z
          have hge2 : 2 ≤ d4 z := by by_contra hlt; exact hzP (mem_filter.mpr ⟨mem_univ z, by omega⟩)
          omega
        · intro hz_nbr
          have h1 : rem u + rem z + (2 * d4 u + d3 u) + (2 * d4 z + d3 z) ≤ 16 := hmax_ineq z hz_nbr
          have hz_rem : 5 ≤ rem z := (mem_filter.mp hzZ).2
          have hge2 : 2 ≤ d4 z := by by_contra hlt; exact hzP (mem_filter.mpr ⟨mem_univ z, by omega⟩)
          omega
  have hnbr_cnt : (nbrU ∩ (W2.erase u)).card + (nbrU ∩ P).card ≥ nbrU.card := by
    have hsp : nbrU ⊆ (nbrU ∩ (W2.erase u)) ∪ (nbrU ∩ P) := fun w hw => by
      rcases mem_union.mp (hnbr_sub hw) with hp | hw2
      · exact mem_union_right _ (mem_inter.mpr ⟨hw, hp⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hw, hw2⟩)
    exact (card_le_card hsp).trans (card_union_le _ _)
  have hW2_er_sdiff : ((W2.erase u) \ nbrU).card + (nbrU ∩ (W2.erase u)).card = W2.card - 1 := by
    have h1 := card_sdiff_add_card_inter (W2.erase u) nbrU
    rw [inter_comm (W2.erase u) nbrU, card_erase_of_mem huW2] at h1; exact h1
  have hW2_pos : 1 ≤ W2.card := Finset.card_pos.mpr ⟨u, huW2⟩
  have hBAD_bound : BAD.card + 7 ≤ P.card + W2.card + (nbrU ∩ P).card := by
    have h1 : BAD.card ≤ P.card + ((W2.erase u) \ nbrU).card :=
      (card_le_card hBAD_sub).trans (card_union_le _ _)
    omega
  have hd3_le2 : ∀ v : Fin 13, d3 v ≤ 2 := fun v => by
    change (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 2; rw [hd3_eq v]; split_ifs <;> omega
  have hpin_leP : (nbrU ∩ P).card ≤ P.card := card_le_card inter_subset_right
  rcases hguard with ⟨hk4_0, hc2_ge38⟩ | ⟨x, hxa, hxb, hdx2, hsum_a, hsum_b, hbranch2⟩
  · -- Branch 1: `k4 = 0` and `c2 ≥ 38`, so `w0 ≥ 1 ∨ P ≥ 2` and `BAD.card ≤ 4 - w0 - (P - pin)`.
    have hk4_zero : k4 = 0 := hk4_0
    have hBAD_le : BAD.card + w0 + P.card ≤ 4 + (nbrU ∩ P).card := by omega
    have hwp : 2 ≤ 3 * w0 + w1 := by omega
    by_cases hpin2 : 2 ≤ (nbrU ∩ P).card
    · obtain ⟨S2, hS2sub, hS2c⟩ := Finset.exists_subset_card_eq hpin2
      obtain ⟨w₁, w₂, hw12, rfl⟩ := Finset.card_eq_two.mp hS2c
      have hw1m := hS2sub (mem_insert_self w₁ {w₂})
      have hw2m := hS2sub (mem_insert_of_mem (mem_singleton_self w₂))
      have hex1 : ∃ w ∈ ({w₁, w₂} : Finset (Fin 13)), d3 w ≤ 1 := by
        by_contra hno; push Not at hno
        have h1 : d3 w₁ = 2 := by have := hno w₁ (mem_insert_self _ _); have := hd3_le2 w₁; omega
        have h2 : d3 w₂ = 2 := by have := hno w₂ (mem_insert_of_mem (mem_singleton_self _)); have := hd3_le2 w₂; omega
        have h1ab : w₁ ∈ b3a ∧ w₁ ∈ b3b := by
          change (L.filter fun b => b.card = 3 ∧ w₁ ∈ b).card = 2 at h1; rw [hd3_eq w₁] at h1
          by_cases ha : w₁ ∈ b3a <;> by_cases hb : w₁ ∈ b3b <;> simp [ha, hb] at h1 ⊢
        have h2ab : w₂ ∈ b3a ∧ w₂ ∈ b3b := by
          change (L.filter fun b => b.card = 3 ∧ w₂ ∈ b).card = 2 at h2; rw [hd3_eq w₂] at h2
          by_cases ha : w₂ ∈ b3a <;> by_cases hb : w₂ ∈ b3b <;> simp [ha, hb] at h2 ⊢
        have hsub : ({w₁, w₂} : Block13) ⊆ b3a ∩ b3b := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr h1ab
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr h2ab
        have hc := (card_pair hw12).symm.trans_le (card_le_card hsub)
        have hl := hlin b3a (mem_filter.mp hb3a).1 b3b (mem_filter.mp hb3b).1 hab
        omega
      obtain ⟨w, hwm, hd3w⟩ := hex1
      have hwnP := hS2sub hwm
      obtain ⟨hwn, hwP⟩ := mem_inter.mp hwnP
      have hwB : w ∈ BAD := mem_erase.mpr ⟨by intro rfl; exact huP hwP, mem_union_left _ hwP⟩
      have her : (BAD.erase w).card = BAD.card - 1 := card_erase_of_mem hwB
      have hd4w : d4 w ≤ 1 := (mem_filter.mp hwP).2
      have hsw : (rem u + 8 - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ (BAD.erase w).card := hswap_ineq w hwn
      omega
    · by_cases hpin1 : (nbrU ∩ P).card = 1
      · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hpin1
        have hwnP : w ∈ nbrU ∩ P := hw_eq ▸ mem_singleton_self w
        obtain ⟨hwn, hwP⟩ := mem_inter.mp hwnP
        have hwB : w ∈ BAD := mem_erase.mpr ⟨by intro rfl; exact huP hwP, mem_union_left _ hwP⟩
        have her : (BAD.erase w).card = BAD.card - 1 := card_erase_of_mem hwB
        have hd4w : d4 w ≤ 1 := (mem_filter.mp hwP).2
        have hd3w := hd3_le2 w
        have hsw : (rem u + 8 - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ (BAD.erase w).card := hswap_ineq w hwn
        omega
      · have hpin0 : (nbrU ∩ P).card = 0 := by omega
        obtain ⟨w, hwn⟩ := Finset.card_pos.mp (by omega : 0 < nbrU.card)
        have h1 : rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 16 := hmax_ineq w hwn
        have h2 := hw_rem_pos w hwn
        have hwnP : w ∉ P := fun hm => by
          have := Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨hwn, hm⟩⟩; omega
        have hd4w : 2 ≤ d4 w := by by_contra hlt; exact hwnP (mem_filter.mpr ⟨mem_univ w, by omega⟩)
        have hsw : (rem u + 8 - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ (BAD.erase w).card := hswap_ineq w hwn
        have her : (BAD.erase w).card ≤ BAD.card := card_le_card (erase_subset _ _)
        omega
  · -- Branch 2: `x ∈ b3a ∩ b3b`, `d4 x = 2`, `d3 x = 2`, so `x ∈ ((W2.erase u) \ nbrU) \ BAD`!
    have hdx2' : d4 x = 2 := hdx2
    have hsum_a' : 6 ≤ ∑ v ∈ b3a, d4 v := hsum_a
    have hsum_b' : 6 ≤ ∑ v ∈ b3b, d4 v := hsum_b
    have hd3x : d3 x = 2 := by
      change (L.filter fun b => b.card = 3 ∧ x ∈ b).card = 2; rw [hd3_eq x, if_pos hxa, if_pos hxb]
    have hxu : x ≠ u := fun h => by rw [h] at hd3x; omega
    have hxW2 : x ∈ W2.erase u := mem_erase.mpr ⟨hxu, mem_filter.mpr ⟨mem_univ x, hdx2'⟩⟩
    have hx_nnbr : x ∉ nbrU := fun hxn => by
      have h1 : rem u + rem x + (2 * d4 u + d3 u) + (2 * d4 x + d3 x) ≤ 16 := hmax_ineq x hxn
      have h2 := hw_rem_pos x hxn
      omega
    have hx_nBAD : x ∉ BAD := fun hxB => by
      rcases mem_union.mp (mem_erase.mp hxB).2 with hxP | hxZ
      · have : d4 x ≤ 1 := (mem_filter.mp hxP).2; omega
      · have hrx : 5 ≤ rem x := (mem_filter.mp hxZ).2
        have hrd : rem x ≤ (L.filter fun b => b.card = 2 ∧ x ∈ b).card := card_le_card sdiff_subset
        have h12x := deg_eq_12_gen L hsize hlin hcov hb4 x
        change (L.filter fun b => b.card = 2 ∧ x ∈ b).card + 3 * d4 x + 2 * d3 x = 12 at h12x
        omega
    have hBAD_sub' : BAD ⊆ P ∪ (((W2.erase u) \ nbrU).erase x) := fun z hz => by
      rcases mem_union.mp (hBAD_sub hz) with hzP | hzR
      · exact mem_union_left _ hzP
      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hx_nBAD (h ▸ hz), hzR⟩)
    have hBAD_bound8 : BAD.card + 8 ≤ P.card + W2.card + (nbrU ∩ P).card := by
      have h1 : BAD.card ≤ P.card + (((W2.erase u) \ nbrU).erase x).card :=
        (card_le_card hBAD_sub').trans (card_union_le _ _)
      have hx_in : x ∈ (W2.erase u) \ nbrU := mem_sdiff.mpr ⟨hxW2, hx_nnbr⟩
      rw [card_erase_of_mem hx_in] at h1
      have hpos_sd : 1 ≤ ((W2.erase u) \ nbrU).card := Finset.card_pos.mpr ⟨x, hx_in⟩
      omega
    have hd3_ne_x : ∀ w : Fin 13, w ≠ x → d3 w ≤ 1 := fun w hwx => by
      change (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≤ 1; rw [hd3_eq w]
      by_contra hgt1
      have hwa : w ∈ b3a := by by_contra hna; simp [hna] at hgt1; split_ifs at hgt1 <;> omega
      have hwb : w ∈ b3b := by by_contra hnb; simp [hnb] at hgt1; split_ifs at hgt1 <;> omega
      have hsub : ({x, w} : Block13) ⊆ b3a ∩ b3b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hxa, hxb⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hwa, hwb⟩
      have h2 := (card_pair hwx.symm).symm.trans_le (card_le_card hsub)
      have h1 := hlin b3a (mem_filter.mp hb3a).1 b3b (mem_filter.mp hb3b).1 hab
      omega
    have hBAD_le3k4 : BAD.card + w0 + P.card ≤ 3 + k4 + (nbrU ∩ P).card := by omega
    have hkill_BAD_le3 : BAD.card ≤ 3 → False := fun hB3 => by
      have hne : (nbrU \ (b3a ∪ b3b)).Nonempty := by
        have h1 := card_sdiff_add_card_inter nbrU (b3a ∪ b3b)
        have hsub : nbrU ∩ (b3a ∪ b3b) ⊆ (b3a ∪ b3b).erase x := fun w hw =>
          mem_erase.mpr ⟨fun h => hx_nnbr (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
        have h2 : (nbrU ∩ (b3a ∪ b3b)).card ≤ ((b3a ∪ b3b).erase x).card := card_le_card hsub
        have hun_c : (b3a ∪ b3b).card ≤ 5 := by
          have := card_union_add_card_inter b3a b3b
          have h1i : 1 ≤ (b3a ∩ b3b).card := Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩
          have ha3 := (mem_filter.mp hb3a).2; have hb3 := (mem_filter.mp hb3b).2; omega
        rw [card_erase_of_mem (mem_union_left _ hxa)] at h2
        exact Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      obtain ⟨hwn, hwn3⟩ := mem_sdiff.mp hw
      have hd3w : d3 w = 0 := by
        change (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 0
        rw [hd3_eq w, if_neg (fun h => hwn3 (mem_union_left _ h)), if_neg (fun h => hwn3 (mem_union_right _ h))]
      have h1 : rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 16 := hmax_ineq w hwn
      have h2 := hw_rem_pos w hwn
      have hsw : (rem u + 8 - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ (BAD.erase w).card := hswap_ineq w hwn
      have her : (BAD.erase w).card ≤ BAD.card := card_le_card (erase_subset _ _)
      omega
    rcases hbranch2 with hk4_0 | hc2_42
    · have hk4_zero : k4 = 0 := hk4_0
      exact hkill_BAD_le3 (by omega)
    · have hc2 : 2 * W2.card + 6 * k3 + 12 * k4 = 42 := by omega
      by_cases hk4_0 : k4 = 0
      · exact hkill_BAD_le3 (by omega)
      · by_cases hk4_1 : k4 = 1
        · by_cases hw0_0 : w0 = 0
          · -- `(w0=0, w1=3, W2=6, k3=3, k4=1)`: `BAD ≤ 4`; if `pin ≥ 1`, any `w ∈ nbrU ∩ P` gives `4 ≤ 3`!
            by_cases hpin0 : (nbrU ∩ P).card = 0
            · exact hkill_BAD_le3 (by omega)
            · obtain ⟨w, hwnP⟩ := Finset.card_pos.mp (by omega : 0 < (nbrU ∩ P).card)
              obtain ⟨hwn, hwP⟩ := mem_inter.mp hwnP
              have hwx : w ≠ x := fun h => hx_nnbr (h ▸ hwn)
              have hd3w := hd3_ne_x w hwx
              have hd4w : d4 w ≤ 1 := (mem_filter.mp hwP).2
              have hwB : w ∈ BAD := mem_erase.mpr ⟨by intro rfl; exact huP hwP, mem_union_left _ hwP⟩
              have her : (BAD.erase w).card = BAD.card - 1 := card_erase_of_mem hwB
              have hsw : (rem u + 8 - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ (BAD.erase w).card := hswap_ineq w hwn
              omega
          · exact hkill_BAD_le3 (by omega)
        · -- `k4 = 2`, so `(w0=0, w1=2, W2=9, k3=0, k4=2)`: every `v ∈ b3a ∪ b3b` has `d4 v = 2`, so `P ∩ (b3a ∪ b3b) = ∅`!
          have hk4_2 : k4 = 2 := by omega
          have hk3_0 : k3 = 0 := by omega
          have hd4_le2_of_d3 : ∀ v : Fin 13, 1 ≤ d3 v → d4 v ≤ 2 := fun v hv => by
            have h12v := deg_eq_12_gen L hsize hlin hcov hb4 v
            change _ + 3 * d4 v + 2 * d3 v = 12 at h12v
            have hne3 : d4 v ≠ 3 := fun h3 => by
              have hpos : 1 ≤ k3 := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h3⟩⟩; omega
            omega
          have hP_nd3 : ∀ w ∈ P, d3 w = 0 := fun w hwP => by
            by_contra hne0
            have hdw : d4 w ≤ 1 := (mem_filter.mp hwP).2
            have hw3 : w ∈ b3a ∨ w ∈ b3b := by
              change (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≠ 0 at hne0
              rw [hd3_eq w] at hne0
              by_cases ha : w ∈ b3a; exact Or.inl ha
              by_cases hb : w ∈ b3b; exact Or.inr hb
              simp [ha, hb] at hne0
            rcases hw3 with hwa | hwb
            · have hle : ∑ v ∈ b3a.erase w, d4 v ≤ ∑ _v ∈ b3a.erase w, 2 :=
                sum_le_sum fun v hv => hd4_le2_of_d3 v (by
                  change 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card
                  rw [hd3_eq v, if_pos (mem_erase.mp hv).2]; omega)
              rw [sum_const, smul_eq_mul, card_erase_of_mem hwa, (mem_filter.mp hb3a).2] at hle
              have hs := add_sum_erase b3a d4 hwa; omega
            · have hle : ∑ v ∈ b3b.erase w, d4 v ≤ ∑ _v ∈ b3b.erase w, 2 :=
                sum_le_sum fun v hv => hd4_le2_of_d3 v (by
                  change 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card
                  rw [hd3_eq v, if_pos (mem_erase.mp hv).2]; omega)
              rw [sum_const, smul_eq_mul, card_erase_of_mem hwb, (mem_filter.mp hb3b).2] at hle
              have hs := add_sum_erase b3b d4 hwb; omega
          by_cases hpin0 : (nbrU ∩ P).card = 0
          · exact hkill_BAD_le3 (by omega)
          · obtain ⟨w, hwnP⟩ := Finset.card_pos.mp (by omega : 0 < (nbrU ∩ P).card)
            obtain ⟨hwn, hwP⟩ := mem_inter.mp hwnP
            have hd3w : d3 w = 0 := hP_nd3 w hwP
            have hd4w : d4 w ≤ 1 := (mem_filter.mp hwP).2
            have hwB : w ∈ BAD := mem_erase.mpr ⟨by intro rfl; exact huP hwP, mem_union_left _ hwP⟩
            have her : (BAD.erase w).card = BAD.card - 1 := card_erase_of_mem hwB
            have hsw : (rem u + 8 - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ (BAD.erase w).card := hswap_ineq w hwn
            omega

/- ## Closure Case A: `k = 7` with two vertex-disjoint 4-block pairs (`c2 <= 38`, `w0 = 0`, `|P| <= 2`) -/

set_option maxHeartbeats 800000 in
private lemma close_k7_two_pairs (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (mkL4 L).card = 7)
    {b3a b3b : Block13} (hab : b3a ≠ b3b)
    (hb3a : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b : b3b ∈ L.filter fun b => b.card = 3)
    (hL3_sp : L.filter (fun b => 3 ≤ b.card) = mkL4 L ∪ {b3a, b3b})
    (hd3_eq : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    {bA bB bC bD : Block13}
    (hbA : bA ∈ mkL4 L) (hbB : bB ∈ mkL4 L) (hbC : bC ∈ mkL4 L) (hbD : bD ∈ mkL4 L)
    (hAB : Disjoint bA bB) (hCD : Disjoint bC bD)
    (hAC : bA ≠ bC) (hAD : bA ≠ bD) (hBC : bB ≠ bC) (hBD : bB ≠ bD) : False := by
  dsimp only [mkL4, mkD3] at hn4 hL3_sp hd3_eq hbA hbB hbC hbD
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hAB_ne : bA ≠ bB := fun h => by
    have h0 : bA = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp (h ▸ hAB); have := (mem_filter.mp hbA).2; rw [h0, card_empty] at this; omega
  have hCD_ne : bC ≠ bD := fun h => by
    have h0 : bC = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp (h ▸ hCD); have := (mem_filter.mp hbC).2; rw [h0, card_empty] at this; omega
  -- `c2 <= 42 - 4 = 38`, so `w0 = 0` and `P.card = w1 <= 2`!
  have hc2_le38 : ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 38 := by
    let D4 : Finset (Block13 × Block13) := {(bA, bB), (bB, bA), (bC, bD), (bD, bC)}
    have hD4_sub : D4 ⊆ L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty := fun p hp => by
      simp only [D4, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact mem_filter.mpr ⟨mem_offDiag.mpr (by first | exact ⟨hbA, hbB, hAB_ne⟩ | exact ⟨hbB, hbA, hAB_ne.symm⟩ | exact ⟨hbC, hbD, hCD_ne⟩ | exact ⟨hbD, hbC, hCD_ne.symm⟩),
          by rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]; first | exact hAB | exact hAB.symm | exact hCD | exact hCD.symm⟩
    have hD4_c : D4.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hCD_ne]
      · simp [hBC, hBD]
      · simp [hAB_ne, hAC, hAD]
    have hsp := card_filter_add_card_filter_not (s := L4.offDiag) (p := fun p => (p.1 ∩ p.2).Nonempty)
    have hoff : L4.offDiag.card = 42 := by rw [Finset.offDiag_card, hn4]
    have hle := card_le_card hD4_sub
    omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, _⟩ := hmag
  rw [hn4] at hmag_eq0
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card + 16 * 7 =
      78 + ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hw0_0 : W0.card = 0 := by omega
  have hw1_le2 : W1.card ≤ 2 := by omega
  have hP_eq : P = W1 := by
    ext v; simp only [P, W1, mem_filter, mem_univ, true_and]
    constructor
    · intro hle
      have hne0 : d4 v ≠ 0 := fun h0 => by
        have hpos : 0 < W0.card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩; omega
      omega
    · intro h1; omega
  let L4rem := (((L4.erase bA).erase bB).erase bC).erase bD
  have hcard3 : L4rem.card = 3 := by
    dsimp only [L4rem]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hCD_ne.symm, mem_erase.mpr ⟨hBD.symm, mem_erase.mpr ⟨hAD.symm, hbD⟩⟩⟩)]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hBC.symm, mem_erase.mpr ⟨hAC.symm, hbC⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hAB_ne.symm, hbB⟩), card_erase_of_mem hbA, hn4]
  let eR : ↑L4rem ≃ Fin 3 := L4rem.equivFinOfCardEq hcard3
  let c3 : ↑L3 → Fin 7 := fun A =>
    if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
    else if A.1 = b3a then ⟨3, by omega⟩
    else if A.1 = b3b then ⟨4, by omega⟩
    else if A.1 = bA ∨ A.1 = bB then ⟨5, by omega⟩
    else ⟨6, by omega⟩
  have hclass : ∀ A : ↑L3, A.1 ∉ L4rem → A.1 = b3a ∨ A.1 = b3b ∨ A.1 = bA ∨ A.1 = bB ∨ A.1 = bC ∨ A.1 = bD := fun A hnr => by
    have hmem : A.1 ∈ L4 ∪ {b3a, b3b} := hL3_sp ▸ A.2
    rcases mem_union.mp hmem with h4 | h3
    · by_cases hA : A.1 = bA; exact Or.inr (Or.inr (Or.inl hA))
      by_cases hB : A.1 = bB; exact Or.inr (Or.inr (Or.inr (Or.inl hB)))
      by_cases hC : A.1 = bC; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC))))
      by_cases hD : A.1 = bD; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hD))))
      exact absurd (mem_erase.mpr ⟨hD, mem_erase.mpr ⟨hC, mem_erase.mpr ⟨hB, mem_erase.mpr ⟨hA, h4⟩⟩⟩⟩) hnr
    · rcases mem_insert.mp h3 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl (mem_singleton.mp h2))
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hint heq
    by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
    · simp only [c3, dif_pos hA, dif_pos hB] at heq
      have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 7 => z.1) heq)
      exact hne (Subtype.ext (congrArg (Subtype.val : ↑L4rem → Block13) (eR.injective h1)))
    · simp only [c3, dif_pos hA, dif_neg hB] at heq
      have := (eR ⟨A.1, hA⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 7 => z.1) heq; try simp at this; omega)
    · simp only [c3, dif_neg hA, dif_pos hB] at heq
      have := (eR ⟨B.1, hB⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 7 => z.1) heq; try simp at this; omega)
    · simp only [c3, dif_neg hA, dif_neg hB] at heq
      have hne_34 : ∀ a ∈ L4, a ≠ b3a ∧ a ≠ b3b := fun a ha =>
        ⟨fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hb3a).2] at this; omega,
         fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hb3b).2] at this; omega⟩
      rcases hclass A hA with hA' | hA' | hA' | hA' | hA' | hA' <;>
        rcases hclass B hB with hB' | hB' | hB' | hB' | hB' | hB'
      all_goals try exact hne (Subtype.ext (hA'.trans hB'.symm))
      all_goals try (rw [hA', hB'] at hint; obtain ⟨z, hz⟩ := hint; first
        | exact Finset.disjoint_left.mp hAB (mem_inter.mp hz).1 (mem_inter.mp hz).2
        | exact Finset.disjoint_right.mp hAB (mem_inter.mp hz).1 (mem_inter.mp hz).2
        | exact Finset.disjoint_left.mp hCD (mem_inter.mp hz).1 (mem_inter.mp hz).2
        | exact Finset.disjoint_right.mp hCD (mem_inter.mp hz).1 (mem_inter.mp hz).2)
      all_goals (
        simp only [hA', hB', hab, hab.symm, hAC, hAC.symm, hAD, hAD.symm, hBC, hBC.symm, hBD, hBD.symm,
          (hne_34 bA hbA).1, (hne_34 bA hbA).2, (hne_34 bB hbB).1, (hne_34 bB hbB).2,
          (hne_34 bC hbC).1, (hne_34 bC hbC).2, (hne_34 bD hbD).1, (hne_34 bD hbD).2,
          ↓reduceIte, or_self, or_true, true_or, or_false, false_or, not_true_eq_false] at heq;
        have := congrArg (fun z : Fin 7 => z.1) heq; simp at this)
  have h1blkR : ∀ j : Fin 3, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := fun j b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb
      have h1 : eR ⟨b.1, hm⟩ = j := Fin.ext (congrArg (fun z : Fin 7 => z.1) hb)
      exact congrArg Subtype.val (show (⟨b.1, hm⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
    · simp only [c3, dif_neg hm] at hb
      have := j.2; split_ifs at hb <;> (have := congrArg (fun z : Fin 7 => z.1) hb; try simp at this; omega)
  have h1blk3 : ∀ b : ↑L3, c3 b = ⟨3, by omega⟩ → b.1 = b3a := fun b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 7 => z.1) hb; simp at this; omega
    · simp only [c3, dif_neg hm] at hb; by_cases ha : b.1 = b3a; exact ha
      simp only [if_neg ha] at hb; split_ifs at hb <;> (have := congrArg (fun z : Fin 7 => z.1) hb; simp at this)
  have h1blk4 : ∀ b : ↑L3, c3 b = ⟨4, by omega⟩ → b.1 = b3b := fun b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 7 => z.1) hb; simp at this; omega
    · simp only [c3, dif_neg hm] at hb; by_cases ha : b.1 = b3a
      · simp only [if_pos ha] at hb; have := congrArg (fun z : Fin 7 => z.1) hb; simp at this
      · simp only [if_neg ha] at hb; by_cases hbb : b.1 = b3b; exact hbb
        simp only [if_neg hbb] at hb; split_ifs at hb <;> (have := congrArg (fun z : Fin 7 => z.1) hb; simp at this)
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
      (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
  · have hP_pos : 0 < P.card := by omega
    let eP : Fin P.card ≃ ↑P := (P.equivFinOfCardEq rfl).symm
    let xs : Fin P.card → Fin 13 := fun i => (eP i).1
    have hxs_inj : Function.Injective xs := fun a b h => eP.injective (Subtype.ext h)
    have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ (eP i).2)).2
    let need_i : Fin P.card → ℕ := fun i => (if i.1 = 0 then 3 else 4) - 2 * d3 (xs i)
    let forbid : Fin P.card → Finset (Fin 7) := fun i =>
      Finset.univ.filter fun t : Fin 7 => ∃ b : ↑L3, c3 b = t ∧ xs i ∈ b.1
    let A_idx : Fin 7 → Finset (Fin P.card) := fun t =>
      if t.1 < 5 then Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i else ∅
    let io : Fin 7 → Fin P.card → ℕ := fun t i =>
      if t.1 < 3 then 5 - 2 * d3 (xs i) else 6 - 2 * d3 (xs i)
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
      exists_explicit_precover L c3 (Equiv.refl (Fin 7)) xs hxs_inj need_i A_idx forbid io
        (fun t i hi b hb hmem => by
          have ht5 : t.1 < 5 := by by_contra hge; simp only [A_idx, if_neg hge] at hi; exact notMem_empty i hi
          simp only [A_idx, if_pos ht5, mem_filter, mem_univ, true_and] at hi
          exact hi.2 (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩))
        (fun t i hav hmem => by
          obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2
          exact hav b hb hxb)
        (fun i => by
          by_cases hd30 : d3 (xs i) = 0
          · have hni : need_i i ≤ 4 := by dsimp only [need_i]; split_ifs <;> omega
            have h3_ok : (⟨3, by omega⟩ : Fin 7) ∉ forbid i := fun hm => by
              obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
              rw [h1blk3 b hb] at hxb
              have h1 : 1 ≤ d3 (xs i) := by
                change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card
                rw [hd3_eq (xs i), if_pos hxb]; omega
              omega
            have h4_ok : (⟨4, by omega⟩ : Fin 7) ∉ forbid i := fun hm => by
              obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
              rw [h1blk4 b hb] at hxb
              have h1 : 1 ≤ d3 (xs i) := by
                change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card
                rw [hd3_eq (xs i), if_pos hxb]; omega
              omega
            have hforb3 : (Finset.univ.filter fun j : Fin 3 => (⟨j.1, by have := j.2; omega⟩ : Fin 7) ∈ forbid i).card ≤ 1 := by
              by_contra hgt1
              have h2 : 2 ≤ (Finset.univ.filter fun j : Fin 3 => (⟨j.1, by have := j.2; omega⟩ : Fin 7) ∈ forbid i).card := by omega
              obtain ⟨S2, hS2sub, hS2c⟩ := Finset.exists_subset_card_eq h2
              obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp hS2c
              obtain ⟨b₁, hb1c, hxb1⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_self j₁ {j₂}))).2).2
              obtain ⟨b₂, hb2c, hxb2⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_of_mem (mem_singleton_self j₂)))).2).2
              have he1 := h1blkR j₁ b₁ hb1c; have he2 := h1blkR j₂ b₂ hb2c
              have hne : (eR.symm j₁).1 ≠ (eR.symm j₂).1 := fun h => hj12 (eR.symm.injective (Subtype.ext h))
              have hsub : ({(eR.symm j₁).1, (eR.symm j₂).1} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i ∈ b := fun b hb => by
                rcases mem_insert.mp hb with rfl | hb
                · have hm : (eR.symm j₁).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm j₁).2).2).2).2).2
                  exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he1.symm ▸ hxb1⟩
                · rw [mem_singleton.mp hb]
                  have hm : (eR.symm j₂).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm j₂).2).2).2).2).2
                  exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he2.symm ▸ hxb2⟩
              have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
              have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
            have hgood3 : 2 ≤ (Finset.univ.filter fun j : Fin 3 => (⟨j.1, by have := j.2; omega⟩ : Fin 7) ∉ forbid i).card := by
              have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3))) (p := fun j => (⟨j.1, by have := j.2; omega⟩ : Fin 7) ∈ forbid i)
              simp only [card_univ, Fintype.card_fin] at hsp; omega
            obtain ⟨G2, hG2sub, hG2c⟩ := Finset.exists_subset_card_eq hgood3
            obtain ⟨j₀, j₁, hj01, rfl⟩ := Finset.card_eq_two.mp hG2c
            have hj₀ : (⟨j₀.1, by have := j₀.2; omega⟩ : Fin 7) ∉ forbid i := (mem_filter.mp (hG2sub (mem_insert_self j₀ {j₁}))).2
            have hj₁ : (⟨j₁.1, by have := j₁.2; omega⟩ : Fin 7) ∉ forbid i := (mem_filter.mp (hG2sub (mem_insert_of_mem (mem_singleton_self j₁)))).2
            let T4 : Finset (Fin 7) := {⟨j₀.1, by have := j₀.2; omega⟩, ⟨j₁.1, by have := j₁.2; omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
            have hT4_c : T4.card = 4 := by
              have hne01 : (⟨j₀.1, by have := j₀.2; omega⟩ : Fin 7) ≠ ⟨j₁.1, by have := j₁.2; omega⟩ := fun h => hj01 (Fin.ext (congrArg (fun z : Fin 7 => z.1) h))
              have hne03 : (⟨j₀.1, by have := j₀.2; omega⟩ : Fin 7) ≠ ⟨3, by omega⟩ := fun h => by have hv := congrArg Fin.val h; have hj := j₀.2; dsimp only at hv; omega
              have hne04 : (⟨j₀.1, by have := j₀.2; omega⟩ : Fin 7) ≠ ⟨4, by omega⟩ := fun h => by have hv := congrArg Fin.val h; have hj := j₀.2; dsimp only at hv; omega
              have hne13 : (⟨j₁.1, by have := j₁.2; omega⟩ : Fin 7) ≠ ⟨3, by omega⟩ := fun h => by have hv := congrArg Fin.val h; have hj := j₁.2; dsimp only at hv; omega
              have hne14 : (⟨j₁.1, by have := j₁.2; omega⟩ : Fin 7) ≠ ⟨4, by omega⟩ := fun h => by have hv := congrArg Fin.val h; have hj := j₁.2; dsimp only at hv; omega
              have hne34 : (⟨3, by omega⟩ : Fin 7) ≠ ⟨4, by omega⟩ := fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne01, hne03, hne04⟩),
                card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne13, hne14⟩),
                card_insert_of_notMem (by simp only [mem_singleton]; exact hne34), card_singleton]
            have hT4_sub : T4 ⊆ Finset.univ.filter fun t : Fin 7 => i ∈ A_idx t := fun t ht => by
              simp only [T4, mem_insert, mem_singleton] at ht
              have hpos_i : 0 < need_i i := by dsimp only [need_i]; split_ifs <;> omega
              rcases ht with rfl | rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_pos (show j₀.1 < 5 by have := j₀.2; omega), mem_filter, mem_univ, true_and]; exact ⟨hpos_i, hj₀⟩⟩
              · exact mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_pos (show j₁.1 < 5 by have := j₁.2; omega), mem_filter, mem_univ, true_and]; exact ⟨hpos_i, hj₁⟩⟩
              · exact mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_pos (show 3 < 5 by omega), mem_filter, mem_univ, true_and]; exact ⟨hpos_i, h3_ok⟩⟩
              · exact mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_pos (show 4 < 5 by omega), mem_filter, mem_univ, true_and]; exact ⟨hpos_i, h4_ok⟩⟩
            exact hni.trans (hT4_c.symm.trans_le (card_le_card hT4_sub))
          · by_cases hd31 : d3 (xs i) = 1
            · have hni : need_i i ≤ 2 := by dsimp only [need_i]; split_ifs <;> omega
              have hpos_i : 0 < need_i i := by dsimp only [need_i]; split_ifs <;> omega
              have hforb3 : (Finset.univ.filter fun j : Fin 3 => (⟨j.1, by have := j.2; omega⟩ : Fin 7) ∈ forbid i).card ≤ 1 := by
                by_contra hgt1
                have h2 : 2 ≤ (Finset.univ.filter fun j : Fin 3 => (⟨j.1, by have := j.2; omega⟩ : Fin 7) ∈ forbid i).card := by omega
                obtain ⟨S2, hS2sub, hS2c⟩ := Finset.exists_subset_card_eq h2
                obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp hS2c
                obtain ⟨b₁, hb1c, hxb1⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_self j₁ {j₂}))).2).2
                obtain ⟨b₂, hb2c, hxb2⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_of_mem (mem_singleton_self j₂)))).2).2
                have he1 := h1blkR j₁ b₁ hb1c; have he2 := h1blkR j₂ b₂ hb2c
                have hne : (eR.symm j₁).1 ≠ (eR.symm j₂).1 := fun h => hj12 (eR.symm.injective (Subtype.ext h))
                have hsub : ({(eR.symm j₁).1, (eR.symm j₂).1} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i ∈ b := fun b hb => by
                  rcases mem_insert.mp hb with rfl | hb
                  · have hm : (eR.symm j₁).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm j₁).2).2).2).2).2
                    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he1.symm ▸ hxb1⟩
                  · rw [mem_singleton.mp hb]
                    have hm : (eR.symm j₂).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm j₂).2).2).2).2).2
                    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he2.symm ▸ hxb2⟩
                have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
                have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
              have hgood3 : 2 ≤ (Finset.univ.filter fun j : Fin 3 => (⟨j.1, by have := j.2; omega⟩ : Fin 7) ∉ forbid i).card := by
                have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3))) (p := fun j => (⟨j.1, by have := j.2; omega⟩ : Fin 7) ∈ forbid i)
                simp only [card_univ, Fintype.card_fin] at hsp; omega
              obtain ⟨G2, hG2sub, hG2c⟩ := Finset.exists_subset_card_eq hgood3
              obtain ⟨j₀, j₁, hj01, rfl⟩ := Finset.card_eq_two.mp hG2c
              have hj₀ : (⟨j₀.1, by have := j₀.2; omega⟩ : Fin 7) ∉ forbid i := (mem_filter.mp (hG2sub (mem_insert_self j₀ {j₁}))).2
              have hj₁ : (⟨j₁.1, by have := j₁.2; omega⟩ : Fin 7) ∉ forbid i := (mem_filter.mp (hG2sub (mem_insert_of_mem (mem_singleton_self j₁)))).2
              let T2 : Finset (Fin 7) := {⟨j₀.1, by have := j₀.2; omega⟩, ⟨j₁.1, by have := j₁.2; omega⟩}
              have hT2_c : T2.card = 2 := card_pair (fun h => hj01 (Fin.ext (congrArg (fun z : Fin 7 => z.1) h)))
              have hT2_sub : T2 ⊆ Finset.univ.filter fun t : Fin 7 => i ∈ A_idx t := fun t ht => by
                simp only [T2, mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_pos (show j₀.1 < 5 by have := j₀.2; omega), mem_filter, mem_univ, true_and]; exact ⟨hpos_i, hj₀⟩⟩
                · exact mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_pos (show j₁.1 < 5 by have := j₁.2; omega), mem_filter, mem_univ, true_and]; exact ⟨hpos_i, hj₁⟩⟩
              exact hni.trans (hT2_c.symm.trans_le (card_le_card hT2_sub))
            · have hni : need_i i = 0 := by dsimp only [need_i]; split_ifs <;> omega
              rw [hni]; exact Nat.zero_le _)
        (fun t i hi => by
          have ht5 : t.1 < 5 := by by_contra hge; simp only [A_idx, if_neg hge] at hi; exact notMem_empty i hi
          have hi' : i ∈ Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i := by simp only [A_idx, if_pos ht5] at hi; exact hi
          have hnf : t ∉ forbid i := (mem_filter.mp hi').2.2
          have h12 : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 :=
            deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          have hd4i := hxs_d4 i
          by_cases ht3 : t.1 < 3
          · let j3 : Fin 3 := ⟨t.1, ht3⟩
            have hteq : t = ⟨j3.1, by have := j3.2; omega⟩ := Fin.ext rfl
            have hmemL4 : (eR.symm j3).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm j3).2).2).2).2).2
            have hjb4 : (eR.symm j3).1.card = 4 := (mem_filter.mp hmemL4).2
            have hnot : xs i ∉ (eR.symm j3).1 := fun hm => by
              have hmemL3 : (eR.symm j3).1 ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hmemL4).1, by omega⟩
              have hcb : c3 ⟨(eR.symm j3).1, hmemL3⟩ = t :=
                Fin.ext (by simp only [c3, dif_pos (eR.symm j3).2]; exact congrArg Fin.val (eR.apply_symm_apply j3))
              exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨(eR.symm j3).1, hmemL3⟩, hcb, hm⟩⟩)
            have hav := avail_L2_ge_1blk L hlin c3 (xs i) t (eR.symm j3).1 (fun b hb => h1blkR j3 b (hb.trans hteq)) hnot
            rw [hjb4] at hav
            have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 4 := by
              dsimp only [io]; simp only [if_pos ht3]; omega
            exact hle_io.trans hav
          · by_cases ht3e : t.1 = 3
            · have hteq : t = ⟨3, by omega⟩ := Fin.ext ht3e
              have hnot : xs i ∉ b3a := fun hm => by
                have hmemL3 : b3a ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3a).1, by have := (mem_filter.mp hb3a).2; omega⟩
                have hnr : b3a ∉ L4rem := fun h => by
                  have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2).2).2
                  have h3 := (mem_filter.mp hb3a).2; omega
                have hcb : c3 ⟨b3a, hmemL3⟩ = t := by simp only [c3, dif_neg hnr, if_pos rfl]; exact hteq.symm
                exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3a, hmemL3⟩, hcb, hm⟩⟩)
              have hav := avail_L2_ge_1blk L hlin c3 (xs i) t b3a (fun b hb => h1blk3 b (hb.trans hteq)) hnot
              have h3c := (mem_filter.mp hb3a).2
              rw [h3c] at hav
              have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by
                dsimp only [io]; simp only [if_neg ht3]; omega
              exact hle_io.trans hav
            · have hteq : t = ⟨4, by omega⟩ := Fin.ext (by change t.1 = 4; omega)
              have hnot : xs i ∉ b3b := fun hm => by
                have hmemL3 : b3b ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3b).1, by have := (mem_filter.mp hb3b).2; omega⟩
                have hnr : b3b ∉ L4rem := fun h => by
                  have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2).2).2
                  have h3 := (mem_filter.mp hb3b).2; omega
                have hcb : c3 ⟨b3b, hmemL3⟩ = t := by simp only [c3, dif_neg hnr, if_neg hab.symm, if_pos rfl]; exact hteq.symm
                exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3b, hmemL3⟩, hcb, hm⟩⟩)
              have hav := avail_L2_ge_1blk L hlin c3 (xs i) t b3b (fun b hb => h1blk4 b (hb.trans hteq)) hnot
              have h3c := (mem_filter.mp hb3b).2
              rw [h3c] at hav
              have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by
                dsimp only [io]; simp only [if_neg ht3]; omega
              exact hle_io.trans hav)
        (fun t i hi => by
          have ht5 : t.1 < 5 := by by_contra hge; simp only [A_idx, if_neg hge] at hi; exact notMem_empty i hi
          have hi' : i ∈ Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i := by simp only [A_idx, if_pos ht5] at hi; exact hi
          have hpos : 0 < need_i i := (mem_filter.mp hi').2.1
          have hP_le2 : P.card ≤ 2 := by rw [hP_eq]; exact hw1_le2
          have hAc : (A_idx t).card ≤ 2 := by
            have h1 : (A_idx t).card ≤ P.card := by simpa using card_le_card (subset_univ (A_idx t))
            omega
          have hmin : min (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1) ≤ min t.1 (need_i i - 1) := by
            refine min_le_min ?_ le_rfl
            have hsub : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 :=
              fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
            have hc := card_le_card hsub
            have hlt : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1).card ≤ t.1 := by
              have hbij : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1).card = (Finset.range t.1).card := by
                refine Finset.card_bij (fun x _ => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
                  (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := t.2; have := mem_range.mp hn; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩)
              rw [hbij, card_range]
            exact hc.trans hlt
          dsimp only [io, need_i] at hpos hmin ⊢
          split_ifs at hpos hmin ⊢ <;> omega)
    refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hP_pos c3 hc3 xs
      (fun v hv => ⟨eP.symm ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩, congrArg Subtype.val (eP.apply_symm_apply _)⟩)
      N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
      (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
    · have hc := hN0_cov ⟨0, hP_pos⟩
      let L2v := L.filter fun e => e.card = 2 ∧ xs ⟨0, hP_pos⟩ ∈ e
      have h12 : L2v.card + 3 * d4 (xs ⟨0, hP_pos⟩) + 2 * d3 (xs ⟨0, hP_pos⟩) = 12 :=
        deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hP_pos⟩)
      have hc' : need_i ⟨0, hP_pos⟩ ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
      change L2v.card - (13 - 7) ≤ (L2v ∩ Finset.univ.biUnion N0).card
      have hd4i := hxs_d4 ⟨0, hP_pos⟩; dsimp only [need_i] at hc'; simp only [↓reduceIte] at hc'; omega
    · intro i hi
      have hc := hN0_cov i
      let L2v := L.filter fun e => e.card = 2 ∧ xs i ∈ e
      have h12 : L2v.card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 :=
        deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
      have hc' : need_i i ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
      change L2v.card - (12 - 7) ≤ (L2v ∩ Finset.univ.biUnion N0).card
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      have hd4i := hxs_d4 i; dsimp only [need_i] at hc'; simp only [if_neg hi0] at hc'; omega

/- ## Closure Case B: `k = 7` with one disjoint pair `{bA, bB}` and `{bC, b3a}` (`c2 <= 40`) -/

set_option maxHeartbeats 1000000 in
private lemma close_k7_pair_and_3 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (mkL4 L).card = 7)
    {b3a b3b : Block13} (hab : b3a ≠ b3b)
    (hb3a : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b : b3b ∈ L.filter fun b => b.card = 3)
    (hL3_sp : L.filter (fun b => 3 ≤ b.card) = mkL4 L ∪ {b3a, b3b})
    (hd3_eq : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    {bA bB bC : Block13}
    (hbA : bA ∈ mkL4 L) (hbB : bB ∈ mkL4 L) (hbC : bC ∈ mkL4 L)
    (hAB : Disjoint bA bB) (hCA : bC ≠ bA) (hCB : bC ≠ bB) (hC3a : Disjoint bC b3a) : False := by
  dsimp only [mkL4, mkD3] at hn4 hL3_sp hd3_eq hbA hbB hbC
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hAB_ne : bA ≠ bB := fun h => by
    have h0 : bA = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp (h ▸ hAB); have := (mem_filter.mp hbA).2; rw [h0, card_empty] at this; omega
  have hc2_le40 : ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 40 := by
    let D2 : Finset (Block13 × Block13) := {(bA, bB), (bB, bA)}
    have hD2_sub : D2 ⊆ L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty := fun p hp => by
      simp only [D2, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbA, hbB, hAB_ne⟩, by rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]; exact hAB⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbB, hbA, hAB_ne.symm⟩, by rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]; exact hAB.symm⟩
    have hD2_c : D2.card = 2 := by rw [card_pair]; intro h; exact hAB_ne (congrArg Prod.fst h)
    have hsp := card_filter_add_card_filter_not (s := L4.offDiag) (p := fun p => (p.1 ∩ p.2).Nonempty)
    have hoff : L4.offDiag.card = 42 := by rw [Finset.offDiag_card, hn4]
    have hle := card_le_card hD2_sub; omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, _⟩ := hmag
  rw [hn4] at hmag_eq0
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card + 16 * 7 =
      78 + ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hP_card_le : 3 * W0.card + W1.card ≤ 3 := by omega
  have hP_eq_un : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_c : P.card = W0.card + W1.card := by rw [hP_eq_un, card_union_of_disjoint hdisjW]
  let L4rem := ((L4.erase bA).erase bB).erase bC
  have hcard4 : L4rem.card = 4 := by
    dsimp only [L4rem]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hCB, mem_erase.mpr ⟨hCA, hbC⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hAB_ne.symm, hbB⟩), card_erase_of_mem hbA, hn4]
  let eR : ↑L4rem ≃ Fin 4 := L4rem.equivFinOfCardEq hcard4
  -- Colors: `0` = `{bA, bB}`, `1` = `{bC, b3a}`, `2..5` = `4` solo 4-blocks (`L4rem`), `6` = `{b3b}`.
  let c3 : ↑L3 → Fin 7 := fun A =>
    if h : A.1 ∈ L4rem then ⟨2 + (eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
    else if A.1 = bA ∨ A.1 = bB then ⟨0, by omega⟩
    else if A.1 = bC ∨ A.1 = b3a then ⟨1, by omega⟩
    else ⟨6, by omega⟩
  have hclass : ∀ A : ↑L3, A.1 ∉ L4rem → A.1 = bA ∨ A.1 = bB ∨ A.1 = bC ∨ A.1 = b3a ∨ A.1 = b3b := fun A hnr => by
    have hmem : A.1 ∈ L4 ∪ {b3a, b3b} := hL3_sp ▸ A.2
    rcases mem_union.mp hmem with h4 | h3
    · by_cases hA : A.1 = bA; exact Or.inl hA
      by_cases hB : A.1 = bB; exact Or.inr (Or.inl hB)
      by_cases hC : A.1 = bC; exact Or.inr (Or.inr (Or.inl hC))
      exact absurd (mem_erase.mpr ⟨hC, mem_erase.mpr ⟨hB, mem_erase.mpr ⟨hA, h4⟩⟩⟩) hnr
    · rcases mem_insert.mp h3 with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp h2))))
  have hne_34 : ∀ a ∈ L4, a ≠ b3a ∧ a ≠ b3b := fun a ha =>
    ⟨fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hb3a).2] at this; omega,
     fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hb3b).2] at this; omega⟩
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hint heq
    by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
    · simp only [c3, dif_pos hA, dif_pos hB] at heq
      have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB⟩ := Fin.ext (by have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; omega)
      exact hne (Subtype.ext (congrArg (Subtype.val : ↑L4rem → Block13) (eR.injective h1)))
    · simp only [c3, dif_pos hA, dif_neg hB] at heq
      have := (eR ⟨A.1, hA⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; try omega)
    · simp only [c3, dif_neg hA, dif_pos hB] at heq
      have := (eR ⟨B.1, hB⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; try omega)
    · simp only [c3, dif_neg hA, dif_neg hB] at heq
      rcases hclass A hA with hA' | hA' | hA' | hA' | hA' <;>
        rcases hclass B hB with hB' | hB' | hB' | hB' | hB'
      all_goals try exact hne (Subtype.ext (hA'.trans hB'.symm))
      all_goals try (rw [hA', hB'] at hint; obtain ⟨z, hz⟩ := hint; first
        | exact Finset.disjoint_left.mp hAB (mem_inter.mp hz).1 (mem_inter.mp hz).2
        | exact Finset.disjoint_right.mp hAB (mem_inter.mp hz).1 (mem_inter.mp hz).2
        | exact Finset.disjoint_left.mp hC3a (mem_inter.mp hz).1 (mem_inter.mp hz).2
        | exact Finset.disjoint_right.mp hC3a (mem_inter.mp hz).1 (mem_inter.mp hz).2)
      all_goals (
        simp only [hA', hB', hab, hab.symm, hCA, hCA.symm, hCB, hCB.symm,
          (hne_34 bA hbA).1, (hne_34 bA hbA).2, (hne_34 bB hbB).1, (hne_34 bB hbB).2,
          (hne_34 bC hbC).1, (hne_34 bC hbC).2,
          (hne_34 bA hbA).1.symm, (hne_34 bA hbA).2.symm, (hne_34 bB hbB).1.symm, (hne_34 bB hbB).2.symm,
          (hne_34 bC hbC).1.symm, (hne_34 bC hbC).2.symm,
          ↓reduceIte, or_self, or_true, true_or, or_false, false_or, not_true_eq_false] at heq;
        have := congrArg (fun z : Fin 7 => z.1) heq; simp at this)
  have h2blk0 : ∀ b : ↑L3, c3 b = ⟨0, by omega⟩ → b.1 = bA ∨ b.1 = bB := fun b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb; have := congrArg (fun z : Fin 7 => z.1) hb; simp at this
    · simp only [c3, dif_neg hm] at hb; split_ifs at hb with h1 h2
      · exact h1
      · have := congrArg (fun z : Fin 7 => z.1) hb; simp at this
      · have := congrArg (fun z : Fin 7 => z.1) hb; simp at this
  have h2blk1 : ∀ b : ↑L3, c3 b = ⟨1, by omega⟩ → b.1 = bC ∨ b.1 = b3a := fun b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb; have := congrArg (fun z : Fin 7 => z.1) hb; simp at this; try omega
    · simp only [c3, dif_neg hm] at hb; split_ifs at hb with h1 h2
      · have := congrArg (fun z : Fin 7 => z.1) hb; simp at this
      · exact h2
      · have := congrArg (fun z : Fin 7 => z.1) hb; simp at this
  have h1blkR : ∀ j : Fin 4, ∀ b : ↑L3, c3 b = ⟨2 + j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := fun j b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb
      have h1 : eR ⟨b.1, hm⟩ = j := Fin.ext (by have := congrArg (fun z : Fin 7 => z.1) hb; simp at this; omega)
      exact congrArg Subtype.val (show (⟨b.1, hm⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
    · simp only [c3, dif_neg hm] at hb; have := j.2; split_ifs at hb <;> (have := congrArg (fun z : Fin 7 => z.1) hb; simp at this; omega)
  have h1blk6 : ∀ b : ↑L3, c3 b = ⟨6, by omega⟩ → b.1 = b3b := fun b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 7 => z.1) hb; simp at this; omega
    · simp only [c3, dif_neg hm] at hb; split_ifs at hb with h1 h2
      · have := congrArg (fun z : Fin 7 => z.1) hb; simp at this
      · have := congrArg (fun z : Fin 7 => z.1) hb; simp at this
      · rcases hclass b hm with h | h | h | h | h
        · exact absurd (Or.inl h) h1
        · exact absurd (Or.inr h) h1
        · exact absurd (Or.inl h) h2
        · exact absurd (Or.inr h) h2
        · exact h
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
      (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
  · by_cases hw0_pos : W0.card = 1
    · -- `w0 = 1, w1 = 0`, so `P = {v0}` with `d4 v0 = 0`, `need(v0) = 6 - 2*d3(v0)`!
      have hw1_0 : W1.card = 0 := by omega
      have hP1 : P.card = 1 := by omega
      obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hP1
      have hv0_W0 : v0 ∈ W0 := by
        have hv0_P : v0 ∈ P := hv0_eq ▸ mem_singleton_self v0
        rcases mem_union.mp (hP_eq_un ▸ hv0_P) with h0 | h1
        · exact h0
        · exfalso; have := Finset.card_pos.mpr ⟨v0, h1⟩; omega
      have hv0_d4 : d4 v0 = 0 := (mem_filter.mp hv0_W0).2
      have hv0_n4 : ∀ a ∈ L4, v0 ∉ a := fun a ha hm => by
        have hpos : 0 < d4 v0 := Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hm⟩⟩; omega
      let xs : Fin 1 → Fin 13 := fun _ => v0
      have hxs_inj : Function.Injective xs := fun a b _ => Subsingleton.elim a b
      let need_i : Fin 1 → ℕ := fun _ => 6 - 2 * d3 v0
      let forbid : Fin 1 → Finset (Fin 7) := fun _ => Finset.univ.filter fun t : Fin 7 => ∃ b : ↑L3, c3 b = t ∧ v0 ∈ b.1
      let A_idx : Fin 7 → Finset (Fin 1) := fun t =>
        if 2 ≤ t.1 then (if t ∉ forbid 0 then Finset.univ else ∅)
        else if d3 v0 = 0 then Finset.univ else ∅
      let io : Fin 7 → Fin 1 → ℕ := fun t _ =>
        if t.1 = 0 then 4 else if t.1 = 1 then 5 else if t.1 < 6 then 8 - 2 * d3 v0 else 9 - 2 * d3 v0
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        exists_explicit_precover L c3 (Equiv.refl (Fin 7)) xs hxs_inj need_i A_idx forbid io
          (fun t i hi b hb hmem => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            by_cases ht2 : 2 ≤ t.1
            · simp only [A_idx, if_pos ht2] at hi
              by_cases hf : t ∉ forbid 0
              · exact hf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩)
              · simp only [if_neg hf] at hi; exact notMem_empty 0 hi
            · simp only [A_idx, if_neg ht2] at hi
              have hd30 : d3 v0 = 0 := by by_contra h; simp only [if_neg h] at hi; exact notMem_empty 0 hi
              by_cases ht0 : t.1 = 0
              · rcases h2blk0 b (hb.trans (Fin.ext ht0)) with h1 | h2
                · exact hv0_n4 bA hbA (h1 ▸ hmem)
                · exact hv0_n4 bB hbB (h2 ▸ hmem)
              · rcases h2blk1 b (hb.trans (Fin.ext (by change t.1 = 1; omega))) with h1 | h2
                · exact hv0_n4 bC hbC (h1 ▸ hmem)
                · have : 1 ≤ d3 v0 := by
                    change 1 ≤ (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card
                    rw [hd3_eq v0, if_pos (h2 ▸ hmem)]; omega
                  omega)
          (fun t i hav hmem => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2; exact hav b hb hxb)
          (fun i => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            have hgood25 : ∀ j : Fin 4, (⟨2 + j.1, by have := j.2; omega⟩ : Fin 7) ∉ forbid 0 := fun j hm => by
              obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
              rw [h1blkR j b hb] at hxb
              exact hv0_n4 _ (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2).2 hxb
            by_cases hd30 : d3 v0 = 0
            · have hni : need_i 0 = 6 := by dsimp only [need_i]; omega
              rw [hni]
              have hsub : (Finset.univ.erase (⟨6, by omega⟩ : Fin 7)) ⊆ Finset.univ.filter fun t : Fin 7 => 0 ∈ A_idx t := fun t ht => by
                have ht6 : t ≠ ⟨6, by omega⟩ := (mem_erase.mp ht).1
                have htlt6 : t.1 < 6 := by have := t.2; by_contra hge; exact ht6 (Fin.ext (by simp; omega))
                refine mem_filter.mpr ⟨mem_univ t, ?_⟩
                by_cases ht2 : 2 ≤ t.1
                · have hnf := hgood25 ⟨t.1 - 2, by omega⟩
                  have hteq : (⟨2 + (t.1 - 2), by omega⟩ : Fin 7) = t := Fin.ext (by simp; omega)
                  rw [hteq] at hnf
                  simp only [A_idx, if_pos ht2, if_pos hnf, mem_univ]
                · simp only [A_idx, if_neg ht2, if_pos hd30, mem_univ]
              have hc := card_le_card hsub
              rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc; exact hc
            · have hni : need_i 0 ≤ 4 := by dsimp only [need_i]; omega
              have hsub : (Finset.univ.image fun j : Fin 4 => (⟨2 + j.1, by have := j.2; omega⟩ : Fin 7)) ⊆
                  Finset.univ.filter fun t : Fin 7 => 0 ∈ A_idx t := fun t ht => by
                obtain ⟨j, _, rfl⟩ := mem_image.mp ht
                exact mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_pos (show 2 ≤ 2 + j.1 by omega), if_pos (hgood25 j), mem_univ]⟩
              have hc := card_le_card hsub
              rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
                card_univ, Fintype.card_fin] at hc; omega)
          (fun t i hi => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            have h12 : (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card + 3 * d4 v0 + 2 * d3 v0 = 12 :=
              deg_eq_12_gen L hsize hlin hcov hb4 v0
            by_cases ht0 : t.1 = 0
            · have hd30 : d3 v0 = 0 := by by_contra h; simp only [A_idx, if_neg (show ¬ 2 ≤ t.1 by omega), if_neg h] at hi; exact notMem_empty 0 hi
              have hteq : t = ⟨0, by omega⟩ := Fin.ext ht0
              have hav := avail_L2_ge_2blk L hlin c3 v0 t bA bB (fun b hb => h2blk0 b (hb.trans hteq)) (hv0_n4 bA hbA) (hv0_n4 bB hbB)
              have hAc := (mem_filter.mp hbA).2; have hBc := (mem_filter.mp hbB).2
              rw [hAc, hBc] at hav
              have hle_io : io t 0 ≤ (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - (4 + 4) := by
                dsimp only [io]; simp only [if_pos ht0]; omega
              exact hle_io.trans hav
            · by_cases ht1 : t.1 = 1
              · have hd30 : d3 v0 = 0 := by by_contra h; simp only [A_idx, if_neg (show ¬ 2 ≤ t.1 by omega), if_neg h] at hi; exact notMem_empty 0 hi
                have hteq : t = ⟨1, by omega⟩ := Fin.ext ht1
                have hv0_nb3a : v0 ∉ b3a := fun hm => by
                  have : 1 ≤ d3 v0 := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card; rw [hd3_eq v0, if_pos hm]; omega
                  omega
                have hav := avail_L2_ge_2blk L hlin c3 v0 t bC b3a (fun b hb => h2blk1 b (hb.trans hteq)) (hv0_n4 bC hbC) hv0_nb3a
                have hCc := (mem_filter.mp hbC).2; have h3c := (mem_filter.mp hb3a).2
                rw [hCc, h3c] at hav
                have hle_io : io t 0 ≤ (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - (4 + 3) := by
                  dsimp only [io]; simp only [if_neg ht0, if_pos ht1]; omega
                exact hle_io.trans hav
              · by_cases ht6 : t.1 < 6
                · let j4 : Fin 4 := ⟨t.1 - 2, by omega⟩
                  have hteq : t = ⟨2 + j4.1, by have := j4.2; omega⟩ := Fin.ext (by simp [j4]; omega)
                  have hm4 : (eR.symm j4).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm j4).2).2).2).2
                  have h4c := (mem_filter.mp hm4).2
                  have hav := avail_L2_ge_1blk L hlin c3 v0 t (eR.symm j4).1 (fun b hb => h1blkR j4 b (hb.trans hteq)) (hv0_n4 _ hm4)
                  rw [h4c] at hav
                  have hle_io : io t 0 ≤ (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - 4 := by
                    dsimp only [io]; simp only [if_neg ht0, if_neg ht1, if_pos ht6]; omega
                  exact hle_io.trans hav
                · have hteq : t = ⟨6, by omega⟩ := Fin.ext (by have := t.2; change t.1 = 6; omega)
                  have hnf : t ∉ forbid 0 := by
                    simp only [A_idx, if_pos (show 2 ≤ t.1 by omega)] at hi
                    by_contra hf; rw [if_neg (not_not.mpr hf)] at hi; exact notMem_empty 0 hi
                  have hnot : v0 ∉ b3b := fun hm => by
                    have hmemL3 : b3b ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3b).1, by have := (mem_filter.mp hb3b).2; omega⟩
                    have hnr : b3b ∉ L4rem := fun h => by
                      have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2).2
                      have h3 := (mem_filter.mp hb3b).2; omega
                    have hcb : c3 ⟨b3b, hmemL3⟩ = t := by
                      simp only [c3, dif_neg hnr, (hne_34 bA hbA).2.symm, (hne_34 bB hbB).2.symm, (hne_34 bC hbC).2.symm, hab.symm, or_self, ↓reduceIte]
                      exact hteq.symm
                    exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3b, hmemL3⟩, hcb, hm⟩⟩)
                  have hav := avail_L2_ge_1blk L hlin c3 v0 t b3b (fun b hb => h1blk6 b (hb.trans hteq)) hnot
                  have h3c := (mem_filter.mp hb3b).2
                  rw [h3c] at hav
                  have hle_io : io t 0 ≤ (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - 3 := by
                    dsimp only [io]; simp only [if_neg ht0, if_neg ht1, if_neg ht6]; omega
                  exact hle_io.trans hav)
          (fun t i hi => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            have hAc : (A_idx t).card ≤ 1 := by
              have := card_le_card (subset_univ (A_idx t)); simp only [card_univ, Fintype.card_fin] at this; exact this
            have hlt : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ t' ∉ forbid 0).card ≤ t.1 := by
              have hsub : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ t' ∉ forbid 0) ⊆ Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 :=
                fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
              have hle := card_le_card hsub
              have hc : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1).card ≤ t.1 := by
                have hinj : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1).card ≤ (Finset.range t.1).card :=
                  Finset.card_le_card_of_injOn (fun x : Fin 7 => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
                    (fun a _ b _ h => Fin.ext h)
                rw [card_range] at hinj; exact hinj
              exact hle.trans hc
            have hmin : min (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ t' ∉ forbid 0).card (need_i 0 - 1) ≤ min t.1 (need_i 0 - 1) :=
              min_le_min hlt le_rfl
            have hd3_le2 : d3 v0 ≤ 2 := by
              change (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card ≤ 2; rw [hd3_eq v0]; split_ifs <;> omega
            by_cases ht0 : t.1 = 0
            · have hd30 : d3 v0 = 0 := by by_contra h; simp only [A_idx, if_neg (show ¬ 2 ≤ t.1 by omega), if_neg h] at hi; exact notMem_empty 0 hi
              dsimp only [io, need_i] at hmin ⊢; simp only [if_pos ht0]; omega
            · by_cases ht1 : t.1 = 1
              · have hd30 : d3 v0 = 0 := by by_contra h; simp only [A_idx, if_neg (show ¬ 2 ≤ t.1 by omega), if_neg h] at hi; exact notMem_empty 0 hi
                dsimp only [io, need_i] at hmin ⊢; simp only [if_neg ht0, if_pos ht1]; omega
              · by_cases ht6 : t.1 < 6
                · dsimp only [io, need_i] at hmin ⊢; simp only [if_neg ht0, if_neg ht1, if_pos ht6]; omega
                · dsimp only [io, need_i] at hmin ⊢; simp only [if_neg ht0, if_neg ht1, if_neg ht6]; omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
        (fun v hv => by
          have hm : v ∈ ({v0} : Finset (Fin 13)) := hv0_eq ▸ mem_filter.mpr ⟨mem_univ v, hv⟩
          exact ⟨0, (mem_singleton.mp hm).symm⟩)
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ (fun i hi => absurd (Subsingleton.elim i 0) hi)
        (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
      have hc := hN0_cov 0
      let L2v := L.filter fun e => e.card = 2 ∧ v0 ∈ e
      have h12 : L2v.card + 3 * d4 v0 + 2 * d3 v0 = 12 := deg_eq_12_gen L hsize hlin hcov hb4 v0
      have hc' : need_i 0 ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
      change L2v.card - (13 - 7) ≤ (L2v ∩ Finset.univ.biUnion N0).card
      dsimp only [need_i] at hc'; omega
    · -- `w0 = 0, 1 <= w1 <= 3`: use `precover_from_parts` (`f = 0, d = 5, l = 0`) on the 5 solo colors `2..6`!
      have hw0_0 : W0.card = 0 := by omega
      have hw1_le3 : W1.card ≤ 3 := by omega
      have hP_pos : 0 < P.card := by omega
      have hP_eq : P = W1 := by
        ext v; simp only [P, W1, mem_filter, mem_univ, true_and]
        constructor
        · intro hle
          have hne0 : d4 v ≠ 0 := fun h0 => by
            have hpos : 0 < W0.card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩; omega
          omega
        · intro h1; omega
      let need_base : Fin 13 → ℕ := fun v => if d3 v = 0 then 4 else if d3 v = 1 then 2 else 0
      let P_act := P.filter fun v => 0 < need_base v
      let Aset := P_act
      let Bset := P \ Aset
      have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
      have hAB_un : Aset ∪ Bset = P := union_sdiff_of_subset (filter_subset _ _)
      obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, _hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
      have hm_pos : 0 < Aset.card + Bset.card := by rw [← card_union_of_disjoint hAB_disj, hAB_un]; omega
      have hcard_m : Aset.card + Bset.card = W1.card := by rw [← card_union_of_disjoint hAB_disj, hAB_un, hP_eq]
      have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
      have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hxs_P i)).2
      let bSolo5 : Fin 5 → Block13 := fun j =>
        if hj4 : j.1 < 4 then (eR.symm ⟨j.1, hj4⟩).1 else b3b
      have hbSolo5_c : ∀ j : Fin 5, (bSolo5 j).card = if j.1 < 4 then 4 else 3 := fun j => by
        dsimp only [bSolo5]; by_cases hj4 : j.1 < 4
        · rw [dif_pos hj4, if_pos hj4]
          exact (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm ⟨j.1, hj4⟩).2).2).2).2).2
        · rw [dif_neg hj4, if_neg hj4]; exact (mem_filter.mp hb3b).2
      have hbSolo5_inj : Function.Injective bSolo5 := fun j1 j2 heq => by
        by_cases h1 : j1.1 < 4 <;> by_cases h2 : j2.1 < 4
        · dsimp only [bSolo5] at heq; rw [dif_pos h1, dif_pos h2] at heq
          have h := congrArg Fin.val (eR.symm.injective (Subtype.ext heq)); exact Fin.ext h
        · have hc1 := hbSolo5_c j1; have hc2 := hbSolo5_c j2; rw [if_pos h1] at hc1; rw [if_neg h2] at hc2; rw [heq] at hc1; omega
        · have hc1 := hbSolo5_c j1; have hc2 := hbSolo5_c j2; rw [if_neg h1] at hc1; rw [if_pos h2] at hc2; rw [heq] at hc1; omega
        · exact Fin.ext (by have := j1.2; have := j2.2; omega)
      let f7 : Fin 7 → Fin 7 := fun t =>
        if h : t.1 < 5 then ⟨2 + t.1, by omega⟩ else ⟨t.1 - 5, by have := t.2; omega⟩
      have hf7_inj : Function.Injective f7 := fun a b h => by
        dsimp only [f7] at h; by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5
        · rw [dif_pos ha, dif_pos hb] at h; have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
        · rw [dif_pos ha, dif_neg hb] at h; have hv := congrArg Fin.val h; dsimp only at hv; have := b.2; omega
        · rw [dif_neg ha, dif_pos hb] at h; have hv := congrArg Fin.val h; dsimp only at hv; have := a.2; omega
        · rw [dif_neg ha, dif_neg hb] at h; have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      let ord0 : Fin 7 ≃ Fin 7 := Equiv.ofBijective f7 (Finite.injective_iff_bijective.mp hf7_inj)
      have hord_mid : ∀ j : Fin 5, ord0 ⟨0 + j.1, by have := j.2; omega⟩ = ⟨2 + j.1, by have := j.2; omega⟩ := fun j => by
        dsimp only [ord0]; rw [Equiv.ofBijective_apply]; dsimp only [f7]; rw [dif_pos (by have := j.2; omega)]; exact Fin.ext (by simp)
      have h1blk_mid : ∀ j : Fin 5, ∀ b : ↑L3, c3 b = ord0 ⟨0 + j.1, by have := j.2; omega⟩ → b.1 = bSolo5 j := fun j b hb => by
        rw [hord_mid j] at hb; dsimp only [bSolo5]
        by_cases hj4 : j.1 < 4
        · rw [dif_pos hj4]; exact h1blkR ⟨j.1, hj4⟩ b hb
        · rw [dif_neg hj4]; have hj4e : j.1 = 4 := by have := j.2; omega
          exact h1blk6 b (hb.trans (Fin.ext (by dsimp only; omega)))
      let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 5) := fun i =>
        Finset.univ.filter fun j : Fin 5 => xs i ∈ bSolo5 j
      have hforb_le : ∀ i, (forbid_mid i).card ≤ 1 + (if xs i ∈ b3b then 1 else 0) := fun i => by
        let F4 := (forbid_mid i).filter fun j : Fin 5 => j.1 < 4
        let F5 := (forbid_mid i).filter fun j : Fin 5 => ¬ j.1 < 4
        have hsp := card_filter_add_card_filter_not (s := forbid_mid i) (p := fun j : Fin 5 => j.1 < 4)
        have hF4_le : F4.card ≤ 1 := by
          have h1 : F4.card ≤ (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card := by
            refine Finset.card_le_card_of_injOn bSolo5 (fun j hj => ?_) (fun a _ b _ h => hbSolo5_inj h)
            have hj4 : j.1 < 4 := (mem_filter.mp hj).2
            have hxm : xs i ∈ bSolo5 j := (mem_filter.mp (mem_filter.mp hj).1).2
            have hm4 : bSolo5 j ∈ L4 := by
              dsimp only [bSolo5]; rw [dif_pos hj4]
              exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (eR.symm ⟨j.1, hj4⟩).2).2).2).2
            exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hxm⟩)
          have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
        have hF5_le : F5.card ≤ (if xs i ∈ b3b then 1 else 0) := by
          by_cases hxb : xs i ∈ b3b
          · rw [if_pos hxb]
            have hsub : F5 ⊆ {⟨4, by omega⟩} := fun j hj => by
              dsimp only [F5] at hj; rw [mem_singleton]; exact Fin.ext (by have hlt := j.2; have hge := (mem_filter.mp hj).2; change j.1 = 4; omega)
            exact (card_le_card hsub).trans (by simp)
          · rw [if_neg hxb]
            have he : F5 = ∅ := eq_empty_of_forall_notMem fun j hj => by
              have hj4 : ¬ j.1 < 4 := (mem_filter.mp hj).2
              have hxm : xs i ∈ bSolo5 j := (mem_filter.mp (mem_filter.mp hj).1).2
              dsimp only [bSolo5] at hxm; rw [dif_neg hj4] at hxm; exact hxb hxm
            rw [he]; simp
        dsimp only [F4, F5] at hF4_le hF5_le; omega
      let need_tot : Fin (Aset.card + Bset.card) → ℕ := fun i => need_base (xs i) - (if i.1 = 0 then 1 else 0)
      let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
        if d3 (xs i) = 0 then 5 else if d3 (xs i) = 1 then 3 else 0
      have hfeas : ∀ i, need_tot i + (forbid_mid i).card ≤ 5 := fun i => by
        have hf := hforb_le i
        by_cases hxb : xs i ∈ b3b
        · have h3p : 1 ≤ d3 (xs i) := by
            change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card; rw [hd3_eq (xs i), if_pos hxb]; omega
          dsimp only [need_tot, need_base]; split_ifs at hf ⊢ <;> omega
        · dsimp only [need_tot, need_base]; split_ifs at hf ⊢ <;> omega
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        precover_from_parts L (f := 0) (d := 5) (l := 0) (by omega) (by omega)
          c3 ord0 xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
          need_tot forbid_mid hfeas
          (fun t => Fin.elim0 t)
          (fun j i hnf b hb => by
            rw [h1blk_mid j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
          (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
          io_mid
          (fun j i hnf => by
            have hnot : xs i ∉ bSolo5 j := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
            have hav := avail_L2_ge_1blk L hlin c3 (xs i) (ord0 ⟨0 + j.1, by have := j.2; omega⟩) (bSolo5 j) (h1blk_mid j) hnot
            have hbc := hbSolo5_c j
            have h12 : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 :=
              deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            have hd4i := hxs_d4 i
            have hle_io : io_mid i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (bSolo5 j).card := by
              dsimp only [io_mid]; split_ifs at hbc ⊢ <;> omega
            exact hle_io.trans hav)
          (fun _ => ∅) (fun _ u => Fin.elim0 u)
          (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i hnd_pos => by
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
            have hPact_ne : P_act.Nonempty := ⟨xs i, mem_filter.mpr ⟨hxs_P i, by dsimp only [need_tot] at hnd_pos; omega⟩⟩
            let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
            have h0_pos : 1 ≤ need_base (xs i0) := (mem_filter.mp ((hxs_A i0).mpr (Finset.card_pos.mpr hPact_ne))).2
            have hsp1 := add_sum_erase Finset.univ need_tot (mem_univ i0)
            have hsp2 := add_sum_erase Finset.univ (fun j => need_base (xs j)) (mem_univ i0)
            have hrest : ∑ j ∈ Finset.univ.erase i0, need_tot j = ∑ j ∈ Finset.univ.erase i0, need_base (xs j) :=
              sum_congr rfl fun j hj => by have hne : j.1 ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h); simp [need_tot, hne]
            have h0eq : need_tot i0 = need_base (xs i0) - 1 := by simp [need_tot, i0]
            have hsum_eq : (∑ j, need_tot j) + 1 = ∑ j, need_base (xs j) := by rw [← hsp1, ← hsp2, h0eq, hrest]; omega
            have hcomb : (∑ j, need_base (xs j)) + (∑ j, (forbid_mid j).card) ≤ 5 * W1.card := by
              rw [← sum_add_distrib]
              calc ∑ j, (need_base (xs j) + (forbid_mid j).card)
                  ≤ ∑ _j : Fin (Aset.card + Bset.card), 5 := sum_le_sum fun j _ => by
                    have hf := hforb_le j
                    by_cases hxb : xs j ∈ b3b
                    · have h3p : 1 ≤ d3 (xs j) := by
                        change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs j ∈ b).card; rw [hd3_eq (xs j), if_pos hxb]; omega
                      dsimp only [need_base]; split_ifs at hf ⊢ <;> omega
                    · dsimp only [need_base]; split_ifs at hf ⊢ <;> omega
                _ = 5 * (Aset.card + Bset.card) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
                _ = 5 * W1.card := by rw [hcard_m]
            have hbase_ub : (∑ j, need_base (xs j)) + (4 - need_base (xs i)) ≤ 4 * W1.card := by
              have hsp_i := add_sum_erase Finset.univ (fun j => need_base (xs j)) (mem_univ i)
              have her : ∑ j ∈ Finset.univ.erase i, need_base (xs j) ≤ 4 * (W1.card - 1) := by
                calc _ ≤ ∑ _j ∈ Finset.univ.erase i, 4 := sum_le_sum fun j _ => by dsimp only [need_base]; split_ifs <;> omega
                  _ = 4 * (Finset.univ.erase i).card := by rw [sum_const, smul_eq_mul]; ring
                  _ = 4 * (W1.card - 1) := by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hcard_m]
              have hnb4 : need_base (xs i) ≤ 4 := by dsimp only [need_base]; split_ifs <;> omega
              omega
            have hcomb2 : (∑ j, need_base (xs j)) + 2 * (∑ j, (forbid_mid j).card) ≤ 6 * W1.card := by
              rw [Finset.mul_sum, ← sum_add_distrib]
              calc ∑ j, (need_base (xs j) + 2 * (forbid_mid j).card)
                  ≤ ∑ _j : Fin (Aset.card + Bset.card), 6 := sum_le_sum fun j _ => by
                    have hf := hforb_le j
                    by_cases hxb : xs j ∈ b3b
                    · have h3p : 1 ≤ d3 (xs j) := by
                        change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs j ∈ b).card; rw [hd3_eq (xs j), if_pos hxb]; omega
                      dsimp only [need_base]; split_ifs at hf ⊢ <;> omega
                    · dsimp only [need_base]; split_ifs at hf ⊢ <;> omega
                _ = 6 * (Aset.card + Bset.card) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
                _ = 6 * W1.card := by rw [hcard_m]
            have hM_le3 : M ≤ W1.card := by omega
            have hDsM' : D ≤ 3 * s := by
              have h1 := hDsM.trans (Nat.mul_le_mul_left s (show M ≤ 3 by omega))
              omega
            have hsn_ub : (∑ j, need_tot j) + 1 + (4 - (if d3 (xs i) = 0 then 4 else if d3 (xs i) = 1 then 2 else 0)) ≤ 4 * W1.card := by
              simpa only [need_base] using (show (∑ j, need_tot j) + 1 + (4 - need_base (xs i)) ≤ 4 * W1.card by omega)
            have hsnD_ub : (∑ j, need_tot j) + 1 + D ≤ 5 * W1.card := by omega
            have hsnD2_ub : (∑ j, need_tot j) + 1 + 2 * D ≤ 6 * W1.card := by omega
            dsimp only [need_tot, need_base, io_mid] at hnd_pos ⊢
            split_ifs at hnd_pos hsn_ub ⊢ <;> omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
        (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
        (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
      · have hc := hN0_cov ⟨0, hm_pos⟩
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
        let L2v := L.filter fun e => e.card = 2 ∧ xs ⟨0, hm_pos⟩ ∈ e
        have h12 : L2v.card + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
        have hc' : need_tot ⟨0, hm_pos⟩ ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
        change L2v.card - (13 - 7) ≤ (L2v ∩ Finset.univ.biUnion N0).card
        have hd4i := hxs_d4 ⟨0, hm_pos⟩; dsimp only [need_tot, need_base] at hc'; split_ifs at hc' <;> omega
      · intro i hi
        have hc := hN0_cov i
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
        let L2v := L.filter fun e => e.card = 2 ∧ xs i ∈ e
        have h12 : L2v.card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        have hc' : need_tot i ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
        change L2v.card - (12 - 7) ≤ (L2v ∩ Finset.univ.biUnion N0).card
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hd4i := hxs_d4 i; dsimp only [need_tot, need_base] at hc'; simp only [if_neg hi0, Nat.sub_zero] at hc'; split_ifs at hc' <;> omega

private def liftPerm8 {d : ℕ} (hd : d ≤ 8) (p : Fin d ≃ Fin d) : Fin 8 ≃ Fin 8 where
  toFun t := if h : t.1 < d then ⟨(p ⟨t.1, h⟩).1, by have := (p ⟨t.1, h⟩).2; omega⟩ else t
  invFun t := if h : t.1 < d then ⟨(p.symm ⟨t.1, h⟩).1, by have := (p.symm ⟨t.1, h⟩).2; omega⟩ else t
  left_inv t := by
    by_cases h : t.1 < d
    · simp only [dif_pos h, (p ⟨t.1, h⟩).2, ↓reduceDIte]
      exact Fin.ext (congrArg (fun z : Fin d => z.1) (p.symm_apply_apply ⟨t.1, h⟩))
    · simp only [dif_neg h]
  right_inv t := by
    by_cases h : t.1 < d
    · simp only [dif_pos h, (p.symm ⟨t.1, h⟩).2, ↓reduceDIte]
      exact Fin.ext (congrArg (fun z : Fin d => z.1) (p.apply_symm_apply ⟨t.1, h⟩))
    · simp only [dif_neg h]

private def liftPerm7 {d : ℕ} (hd : d ≤ 7) (p : Fin d ≃ Fin d) : Fin 7 ≃ Fin 7 where
  toFun t := if h : t.1 < d then ⟨(p ⟨t.1, h⟩).1, by have := (p ⟨t.1, h⟩).2; omega⟩ else t
  invFun t := if h : t.1 < d then ⟨(p.symm ⟨t.1, h⟩).1, by have := (p.symm ⟨t.1, h⟩).2; omega⟩ else t
  left_inv t := by
    by_cases h : t.1 < d
    · simp only [dif_pos h, (p ⟨t.1, h⟩).2, ↓reduceDIte]
      exact Fin.ext (congrArg (fun z : Fin d => z.1) (p.symm_apply_apply ⟨t.1, h⟩))
    · simp only [dif_neg h]
  right_inv t := by
    by_cases h : t.1 < d
    · simp only [dif_pos h, (p.symm ⟨t.1, h⟩).2, ↓reduceDIte]
      exact Fin.ext (congrArg (fun z : Fin d => z.1) (p.apply_symm_apply ⟨t.1, h⟩))
    · simp only [dif_neg h]

/- ## Closure Case C: `k = 8` with one disjoint pair `{bA, bB}` (`k4 = 0`, `c2 <= 40`) -/

set_option maxHeartbeats 1200000 in
private lemma close_k8_disj_pair (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (mkL4 L).card = 7)
    {b3a b3b : Block13} (hab : b3a ≠ b3b)
    (hb3a : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b : b3b ∈ L.filter fun b => b.card = 3)
    (hL3_sp : L.filter (fun b => 3 ≤ b.card) = mkL4 L ∪ {b3a, b3b})
    (hd3_eq : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    {bA bB : Block13} (hbA : bA ∈ mkL4 L) (hbB : bB ∈ mkL4 L) (hAB : Disjoint bA bB)
    (hguard :
      ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∧
        38 ≤ ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card) ∨
      (∃ x : Fin 13, x ∈ b3a ∧ x ∈ b3b ∧ mkD4 L x = 2 ∧
        6 ≤ ∑ v ∈ b3a, mkD4 L v ∧ 6 ≤ ∑ v ∈ b3b, mkD4 L v ∧
        ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∨
          ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42))) : False := by
  have hguard_orig := hguard
  dsimp only [mkL4, mkD3, mkD4] at hn4 hL3_sp hd3_eq hbA hbB hguard
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hAB_ne : bA ≠ bB := fun h => by
    have h0 : bA = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp (h ▸ hAB); have := (mem_filter.mp hbA).2; rw [h0, card_empty] at this; omega
  have hc2_le40 : ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 40 := by
    let D2 : Finset (Block13 × Block13) := {(bA, bB), (bB, bA)}
    have hD2_sub : D2 ⊆ L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty := fun p hp => by
      simp only [D2, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbA, hbB, hAB_ne⟩, by rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]; exact hAB⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbB, hbA, hAB_ne.symm⟩, by rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]; exact hAB.symm⟩
    have hD2_c : D2.card = 2 := by rw [card_pair]; intro h; exact hAB_ne (congrArg Prod.fst h)
    have hsp := card_filter_add_card_filter_not (s := L4.offDiag) (p := fun p => (p.1 ∩ p.2).Nonempty)
    have hoff : L4.offDiag.card = 42 := by rw [Finset.offDiag_card, hn4]
    have hle := card_le_card hD2_sub; omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, _⟩ := hmag
  rw [hn4] at hmag_eq0
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card + 16 * 7 =
      78 + ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hP_card_le : 3 * W0.card + W1.card ≤ 3 := by omega
  have hP_eq_un : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_c : P.card = W0.card + W1.card := by rw [hP_eq_un, card_union_of_disjoint hdisjW]
  let L4rem := (L4.erase bA).erase bB
  have hcard5 : L4rem.card = 5 := by
    dsimp only [L4rem]; rw [card_erase_of_mem (mem_erase.mpr ⟨hAB_ne.symm, hbB⟩), card_erase_of_mem hbA, hn4]
  let eR : ↑L4rem ≃ Fin 5 := L4rem.equivFinOfCardEq hcard5
  -- Colors: `0..4` = 5 solo 4-blocks, `5` = `{b3a}`, `6` = `{b3b}`, `7` = `{bA, bB}`.
  let c3 : ↑L3 → Fin 8 := fun A =>
    if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
    else if A.1 = b3a then ⟨5, by omega⟩
    else if A.1 = b3b then ⟨6, by omega⟩
    else ⟨7, by omega⟩
  have hclass : ∀ A : ↑L3, A.1 ∉ L4rem → A.1 = b3a ∨ A.1 = b3b ∨ A.1 = bA ∨ A.1 = bB := fun A hnr => by
    have hmem : A.1 ∈ L4 ∪ {b3a, b3b} := hL3_sp ▸ A.2
    rcases mem_union.mp hmem with h4 | h3
    · by_cases hA : A.1 = bA; exact Or.inr (Or.inr (Or.inl hA))
      by_cases hB : A.1 = bB; exact Or.inr (Or.inr (Or.inr hB))
      exact absurd (mem_erase.mpr ⟨hB, mem_erase.mpr ⟨hA, h4⟩⟩) hnr
    · rcases mem_insert.mp h3 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl (mem_singleton.mp h2))
  have hne_34 : ∀ a ∈ L4, a ≠ b3a ∧ a ≠ b3b := fun a ha =>
    ⟨fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hb3a).2] at this; omega,
     fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hb3b).2] at this; omega⟩
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hint heq
    by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
    · simp only [c3, dif_pos hA, dif_pos hB] at heq
      have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 8 => z.1) heq)
      exact hne (Subtype.ext (congrArg (Subtype.val : ↑L4rem → Block13) (eR.injective h1)))
    · simp only [c3, dif_pos hA, dif_neg hB] at heq
      have := (eR ⟨A.1, hA⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 8 => z.1) heq; simp at this; omega)
    · simp only [c3, dif_neg hA, dif_pos hB] at heq
      have := (eR ⟨B.1, hB⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 8 => z.1) heq; simp at this; omega)
    · simp only [c3, dif_neg hA, dif_neg hB] at heq
      rcases hclass A hA with hA' | hA' | hA' | hA' <;> rcases hclass B hB with hB' | hB' | hB' | hB'
      all_goals try exact hne (Subtype.ext (hA'.trans hB'.symm))
      all_goals try (rw [hA', hB'] at hint; obtain ⟨z, hz⟩ := hint; first
        | exact Finset.disjoint_left.mp hAB (mem_inter.mp hz).1 (mem_inter.mp hz).2
        | exact Finset.disjoint_right.mp hAB (mem_inter.mp hz).1 (mem_inter.mp hz).2)
      all_goals (
        simp only [hA', hB', hab, hab.symm, (hne_34 bA hbA).1, (hne_34 bA hbA).2,
          (hne_34 bB hbB).1, (hne_34 bB hbB).2, ↓reduceIte] at heq;
        have := congrArg (fun z : Fin 8 => z.1) heq; simp at this)
  have h1blkR : ∀ j : Fin 5, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := fun j b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb
      have h1 : eR ⟨b.1, hm⟩ = j := Fin.ext (congrArg (fun z : Fin 8 => z.1) hb)
      exact congrArg Subtype.val (show (⟨b.1, hm⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
    · simp only [c3, dif_neg hm] at hb; have := j.2; split_ifs at hb <;> (have := congrArg (fun z : Fin 8 => z.1) hb; simp at this; omega)
  have h1blk5 : ∀ b : ↑L3, c3 b = ⟨5, by omega⟩ → b.1 = b3a := fun b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 8 => z.1) hb; simp at this; omega
    · simp only [c3, dif_neg hm] at hb; split_ifs at hb with h1 h2
      · exact h1
      · have := congrArg (fun z : Fin 8 => z.1) hb; simp at this
      · have := congrArg (fun z : Fin 8 => z.1) hb; simp at this
  have h1blk6 : ∀ b : ↑L3, c3 b = ⟨6, by omega⟩ → b.1 = b3b := fun b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 8 => z.1) hb; simp at this; omega
    · simp only [c3, dif_neg hm] at hb; split_ifs at hb with h1 h2
      · have := congrArg (fun z : Fin 8 => z.1) hb; simp at this
      · exact h2
      · have := congrArg (fun z : Fin 8 => z.1) hb; simp at this
  have h2blk7 : ∀ b : ↑L3, c3 b = ⟨7, by omega⟩ → b.1 = bA ∨ b.1 = bB := fun b hb => by
    by_cases hm : b.1 ∈ L4rem
    · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 8 => z.1) hb; simp at this; omega
    · simp only [c3, dif_neg hm] at hb; split_ifs at hb with h1 h2
      · have := congrArg (fun z : Fin 8 => z.1) hb; simp at this
      · have := congrArg (fun z : Fin 8 => z.1) hb; simp at this
      · rcases hclass b hm with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact Or.inl h
        · exact Or.inr h
  have hno_over_fn := no_over_n4_eq_7_n3_eq_2_k8 L hsize hlin hcov hb4 hn4 hab hb3a hb3b hd3_eq hguard_orig c3 hc3
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe) (hno_over_fn (fun _ => ∅))
  · by_cases hw0_pos : W0.card = 1
    · -- `w0 = 1, w1 = 0`: `P = {v0}`, put `{bA, bB}` at `t = 0` via `ord`!
      have hw1_0 : W1.card = 0 := by omega
      have hP1 : P.card = 1 := by omega
      obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hP1
      have hv0_W0 : v0 ∈ W0 := by
        rcases mem_union.mp (hP_eq_un ▸ (hv0_eq ▸ mem_singleton_self v0)) with h0 | h1
        · exact h0
        · exfalso; have := Finset.card_pos.mpr ⟨v0, h1⟩; omega
      have hv0_d4 : d4 v0 = 0 := (mem_filter.mp hv0_W0).2
      have hv0_n4 : ∀ a ∈ L4, v0 ∉ a := fun a ha hm => by
        have hpos : 0 < d4 v0 := Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hm⟩⟩; omega
      let ord : Fin 8 ≃ Fin 8 :=
        { toFun := fun t => if h : t.1 = 0 then ⟨7, by omega⟩ else ⟨t.1 - 1, by have := t.2; omega⟩
          invFun := fun t => if h : t.1 = 7 then ⟨0, by omega⟩ else ⟨t.1 + 1, by have := t.2; omega⟩
          left_inv := fun t => by fin_cases t <;> simp
          right_inv := fun t => by fin_cases t <;> simp }
      let xs : Fin 1 → Fin 13 := fun _ => v0
      have hxs_inj : Function.Injective xs := fun a b _ => Subsingleton.elim a b
      let need_i : Fin 1 → ℕ := fun _ => 7 - 2 * d3 v0
      let forbid : Fin 1 → Finset (Fin 8) := fun _ => Finset.univ.filter fun t : Fin 8 => ∃ b : ↑L3, c3 b = ord t ∧ v0 ∈ b.1
      let A_idx : Fin 8 → Finset (Fin 1) := fun t =>
        if t.1 = 0 then (if d3 v0 ≤ 1 then Finset.univ else ∅)
        else if t ∉ forbid 0 then Finset.univ else ∅
      let io : Fin 8 → Fin 1 → ℕ := fun t _ =>
        if t.1 = 0 then 4 - 2 * d3 v0 else if t.1 < 6 then 8 - 2 * d3 v0 else 9 - 2 * d3 v0
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
          (fun t i hi b hb hmem => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            by_cases ht0 : t.1 = 0
            · have hord0 : ord t = ⟨7, by omega⟩ := by simp only [ord, Equiv.coe_fn_mk, dif_pos ht0]
              rcases h2blk7 b (hb.trans hord0) with h1 | h2
              · exact hv0_n4 bA hbA (h1 ▸ hmem)
              · exact hv0_n4 bB hbB (h2 ▸ hmem)
            · simp only [A_idx, if_neg ht0] at hi
              by_cases hf : t ∉ forbid 0
              · exact hf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩)
              · simp only [if_neg hf] at hi; exact notMem_empty 0 hi)
          (fun t i hav hmem => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2; exact hav b hb hxb)
          (fun i => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            have hgood15 : ∀ j : Fin 5, (⟨1 + j.1, by have := j.2; omega⟩ : Fin 8) ∉ forbid 0 := fun j hm => by
              obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
              have hordj : ord ⟨1 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := by
                apply Fin.ext; simp only [ord, Equiv.coe_fn_mk, dif_neg (show ¬ (1 + j.1 = 0) by omega)]; omega
              rw [h1blkR j b (hb.trans hordj)] at hxb
              exact hv0_n4 _ (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2 hxb
            have hd3_le2 : d3 v0 ≤ 2 := by
              change (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card ≤ 2; rw [hd3_eq v0]; split_ifs <;> omega
            by_cases hd30 : d3 v0 = 0
            · have hni : need_i 0 = 7 := by dsimp only [need_i]; omega
              rw [hni]
              have h6ok : (⟨6, by omega⟩ : Fin 8) ∉ forbid 0 := fun hm => by
                obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
                rw [h1blk5 b (hb.trans (by apply Fin.ext; simp [ord]))] at hxb
                have : 1 ≤ d3 v0 := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card; rw [hd3_eq v0, if_pos hxb]; omega
                omega
              have h7ok : (⟨7, by omega⟩ : Fin 8) ∉ forbid 0 := fun hm => by
                obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
                rw [h1blk6 b (hb.trans (by apply Fin.ext; simp [ord]))] at hxb
                have : 1 ≤ d3 v0 := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card; rw [hd3_eq v0, if_pos hxb]; omega
                omega
              have hall : (Finset.univ.filter fun t : Fin 8 => 0 ∈ A_idx t) = Finset.univ := by
                ext t; simp only [mem_filter, mem_univ, true_and, iff_true]
                by_cases ht0 : t.1 = 0
                · simp only [A_idx, if_pos ht0, if_pos (by omega : d3 v0 ≤ 1), mem_univ]
                · by_cases ht6 : t.1 < 6
                  · have hnf := hgood15 ⟨t.1 - 1, by omega⟩
                    have hteq : (⟨1 + (t.1 - 1), by omega⟩ : Fin 8) = t := Fin.ext (by simp; omega)
                    rw [hteq] at hnf; simp only [A_idx, if_neg ht0, if_pos hnf, mem_univ]
                  · by_cases ht6e : t.1 = 6
                    · have hteq : t = ⟨6, by omega⟩ := Fin.ext ht6e
                      rw [hteq]; simp only [A_idx, if_neg (show ¬ (6 : ℕ) = 0 by omega), if_pos h6ok, mem_univ]
                    · have hteq : t = ⟨7, by omega⟩ := Fin.ext (by have := t.2; change t.1 = 7; omega)
                      rw [hteq]; simp only [A_idx, if_neg (show ¬ (7 : ℕ) = 0 by omega), if_pos h7ok, mem_univ]
              rw [hall, card_univ, Fintype.card_fin]; omega
            · have hni : need_i 0 ≤ 5 := by dsimp only [need_i]; omega
              have hsub : (Finset.univ.image fun j : Fin 5 => (⟨1 + j.1, by have := j.2; omega⟩ : Fin 8)) ⊆
                  Finset.univ.filter fun t : Fin 8 => 0 ∈ A_idx t := fun t ht => by
                obtain ⟨j, _, rfl⟩ := mem_image.mp ht
                exact mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_neg (show ¬ 1 + j.1 = 0 by omega), if_pos (hgood15 j), mem_univ]⟩
              have hc := card_le_card hsub
              rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
                card_univ, Fintype.card_fin] at hc; omega)
          (fun t i hi => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            have h12 : (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card + 3 * d4 v0 + 2 * d3 v0 = 12 :=
              deg_eq_12_gen L hsize hlin hcov hb4 v0
            by_cases ht0 : t.1 = 0
            · have hord0 : ord t = ⟨7, by omega⟩ := by simp only [ord, Equiv.coe_fn_mk, dif_pos ht0]
              have hav := avail_L2_ge_2blk L hlin c3 v0 (ord t) bA bB (fun b hb => h2blk7 b (hb.trans hord0)) (hv0_n4 bA hbA) (hv0_n4 bB hbB)
              have hAc := (mem_filter.mp hbA).2; have hBc := (mem_filter.mp hbB).2
              rw [hAc, hBc] at hav
              have hle_io : io t 0 ≤ (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - (4 + 4) := by
                dsimp only [io]; simp only [if_pos ht0]; omega
              exact hle_io.trans hav
            · by_cases ht6 : t.1 < 6
              · let j5 : Fin 5 := ⟨t.1 - 1, by omega⟩
                have hordj : ord t = ⟨j5.1, by have := j5.2; omega⟩ := by apply Fin.ext; simp only [ord, j5, Equiv.coe_fn_mk, dif_neg ht0]
                have hm4 : (eR.symm j5).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (eR.symm j5).2).2).2
                have h4c := (mem_filter.mp hm4).2
                have hav := avail_L2_ge_1blk L hlin c3 v0 (ord t) (eR.symm j5).1 (fun b hb => h1blkR j5 b (hb.trans hordj)) (hv0_n4 _ hm4)
                rw [h4c] at hav
                have hle_io : io t 0 ≤ (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - 4 := by
                  dsimp only [io]; simp only [if_neg ht0, if_pos ht6]; omega
                exact hle_io.trans hav
              · have hnf : t ∉ forbid 0 := by
                  simp only [A_idx, if_neg ht0] at hi
                  by_contra hf; simp only [if_neg (not_not.mpr hf)] at hi; exact notMem_empty 0 hi
                by_cases ht6e : t.1 = 6
                · have hord6 : ord t = ⟨5, by omega⟩ := by apply Fin.ext; simp only [ord, Equiv.coe_fn_mk, dif_neg ht0]; omega
                  have hnot : v0 ∉ b3a := fun hm => by
                    have hmemL3 : b3a ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3a).1, by have := (mem_filter.mp hb3a).2; omega⟩
                    have hnr : b3a ∉ L4rem := fun h => by
                      have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).2
                      have h3 := (mem_filter.mp hb3a).2; omega
                    have hcb : c3 ⟨b3a, hmemL3⟩ = ord t := by simp only [c3, dif_neg hnr, if_pos rfl]; exact hord6.symm
                    exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3a, hmemL3⟩, hcb, hm⟩⟩)
                  have hav := avail_L2_ge_1blk L hlin c3 v0 (ord t) b3a (fun b hb => h1blk5 b (hb.trans hord6)) hnot
                  have h3c := (mem_filter.mp hb3a).2
                  rw [h3c] at hav
                  have hle_io : io t 0 ≤ (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - 3 := by
                    dsimp only [io]; simp only [if_neg ht0, if_neg ht6]; omega
                  exact hle_io.trans hav
                · have hord7 : ord t = ⟨6, by omega⟩ := by apply Fin.ext; simp only [ord, Equiv.coe_fn_mk, dif_neg ht0]; have := t.2; omega
                  have hnot : v0 ∉ b3b := fun hm => by
                    have hmemL3 : b3b ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3b).1, by have := (mem_filter.mp hb3b).2; omega⟩
                    have hnr : b3b ∉ L4rem := fun h => by
                      have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).2
                      have h3 := (mem_filter.mp hb3b).2; omega
                    have hcb : c3 ⟨b3b, hmemL3⟩ = ord t := by simp only [c3, dif_neg hnr, if_neg hab.symm, if_pos rfl]; exact hord7.symm
                    exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3b, hmemL3⟩, hcb, hm⟩⟩)
                  have hav := avail_L2_ge_1blk L hlin c3 v0 (ord t) b3b (fun b hb => h1blk6 b (hb.trans hord7)) hnot
                  have h3c := (mem_filter.mp hb3b).2
                  rw [h3c] at hav
                  have hle_io : io t 0 ≤ (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - 3 := by
                    dsimp only [io]; simp only [if_neg ht0, if_neg ht6]; omega
                  exact hle_io.trans hav)
          (fun t i hi => by
            have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
            have hAc : (A_idx t).card ≤ 1 := by
              have := card_le_card (subset_univ (A_idx t)); simp only [card_univ, Fintype.card_fin] at this; exact this
            have hlt : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid 0).card ≤ t.1 := by
              have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid 0) ⊆ Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 :=
                fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
              have hle := card_le_card hsub
              have hc : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ t.1 := by
                have hinj : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ (Finset.range t.1).card :=
                  Finset.card_le_card_of_injOn (fun x : Fin 8 => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
                    (fun a _ b _ h => Fin.ext h)
                rw [card_range] at hinj; exact hinj
              omega
            have hmin1 := Nat.min_le_left (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid 0).card (need_i 0 - 1)
            have hmin2 := Nat.min_le_right (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid 0).card (need_i 0 - 1)
            have hd3_le2 : d3 v0 ≤ 2 := by
              change (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card ≤ 2; rw [hd3_eq v0]; split_ifs <;> omega
            by_cases ht0 : t.1 = 0
            · have hd3le1 : d3 v0 ≤ 1 := by by_contra h; simp only [A_idx, if_pos ht0, if_neg h] at hi; exact notMem_empty 0 hi
              dsimp only [io, need_i] at hmin1 hmin2 ⊢; simp only [if_pos ht0]; omega
            · dsimp only [io, need_i] at hmin1 hmin2 ⊢; simp only [if_neg ht0]; split_ifs <;> omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
        (fun v hv => by
          have hm : v ∈ ({v0} : Finset (Fin 13)) := hv0_eq ▸ mem_filter.mpr ⟨mem_univ v, hv⟩
          exact ⟨0, (mem_singleton.mp hm).symm⟩)
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ (fun i hi => absurd (Subsingleton.elim i 0) hi) (hno_over_fn N0)
      have hc := hN0_cov 0
      let L2v := L.filter fun e => e.card = 2 ∧ v0 ∈ e
      have h12 : L2v.card + 3 * d4 v0 + 2 * d3 v0 = 12 := deg_eq_12_gen L hsize hlin hcov hb4 v0
      have hc' : need_i 0 ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
      change L2v.card - (13 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
      dsimp only [need_i] at hc'; omega
    · -- `w0 = 0, 1 <= w1 <= 3`: split `P.card <= 2` vs `P.card = 3` (putting any `d3 = 2` vertex at `xs 0`)!
      have hw0_0 : W0.card = 0 := by omega
      have hP_le3 : P.card ≤ 3 := by omega
      have hP_pos : 0 < P.card := by omega
      have hP_eq : P = W1 := by
        ext v; simp only [P, W1, mem_filter, mem_univ, true_and]
        constructor
        · intro hle
          have hne0 : d4 v ≠ 0 := fun h0 => by
            have : 0 < W0.card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩; omega
          omega
        · intro h1; omega
      let P_hi := P.filter fun v => d3 v = 2
      let P_lo := P \ P_hi
      have hPhi_le1 : P_hi.card ≤ 1 := by
        have hsub : P_hi ⊆ b3a ∩ b3b := fun v hv => by
          have hd2 : d3 v = 2 := (mem_filter.mp hv).2
          have heq := hd3_eq v; dsimp only [d3] at hd2
          by_cases ha : v ∈ b3a <;> by_cases hb : v ∈ b3b
          · exact mem_inter.mpr ⟨ha, hb⟩
          · rw [if_pos ha, if_neg hb] at heq; omega
          · rw [if_neg ha, if_pos hb] at heq; omega
          · rw [if_neg ha, if_neg hb] at heq; omega
        exact (card_le_card hsub).trans (hlin b3a (mem_filter.mp hb3a).1 b3b (mem_filter.mp hb3b).1 hab)
      have hPlo_disj : Disjoint P_hi P_lo := disjoint_sdiff_self_right
      have hPlo_un : P_hi ∪ P_lo = P := union_sdiff_of_subset (filter_subset _ _)
      obtain ⟨xs, hxs_inj, hxs_ran, hxs_hi, _⟩ := enum_partition_2 P_hi P_lo hPlo_disj
      have hm_eq : P_hi.card + P_lo.card = P.card := by rw [← card_union_of_disjoint hPlo_disj, hPlo_un]
      have hm_pos : 0 < P_hi.card + P_lo.card := by omega
      have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hPlo_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
      have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hxs_P i)).2
      have hxs_d3_le2 : ∀ i, d3 (xs i) ≤ 2 := fun i => by
        change (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card ≤ 2; rw [hd3_eq (xs i)]; split_ifs <;> omega
      have hxs_d3_gt0 : ∀ i, i.1 ≠ 0 → d3 (xs i) ≤ 1 := fun i hi0 => by
        have hlt : ¬ i.1 < P_hi.card := by omega
        have hnhi : xs i ∉ P_hi := fun hm => hlt ((hxs_hi i).mp hm)
        have hne2 : d3 (xs i) ≠ 2 := fun h2 => hnhi (mem_filter.mpr ⟨hxs_P i, h2⟩)
        have := hxs_d3_le2 i; omega
      let need_i : Fin (P_hi.card + P_lo.card) → ℕ := fun i => (if i.1 = 0 then 4 else 5) - 2 * d3 (xs i)
      by_cases hP_le2 : P.card ≤ 2
      · let forbid : Fin (P_hi.card + P_lo.card) → Finset (Fin 8) := fun i =>
          Finset.univ.filter fun t : Fin 8 => ∃ b : ↑L3, c3 b = t ∧ xs i ∈ b.1
        let A_idx : Fin 8 → Finset (Fin (P_hi.card + P_lo.card)) := fun t =>
          if t.1 = 0 ∨ t.1 = 1 then Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i
          else if t.1 = 2 then Finset.univ.filter fun i =>
            (d3 (xs i) = 0 ∨ (d3 (xs i) = 1 ∧ ((0 : Fin 8) ∈ forbid i ∨ (1 : Fin 8) ∈ forbid i))) ∧ t ∉ forbid i
          else if t.1 = 3 then Finset.univ.filter fun i => d3 (xs i) = 0 ∧ t ∉ forbid i
          else if t.1 = 5 ∨ t.1 = 6 then Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i
          else ∅
        let io : Fin 8 → Fin (P_hi.card + P_lo.card) → ℕ := fun t i =>
          if t.1 < 5 then 5 - 2 * d3 (xs i) else 6 - 2 * d3 (xs i)
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          exists_explicit_precover L c3 (Equiv.refl (Fin 8)) xs hxs_inj need_i A_idx forbid io
            (fun t i hi b hb hmem => by
              have hnf : t ∉ forbid i := by
                dsimp only [A_idx] at hi; split_ifs at hi
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact absurd hi (notMem_empty i)
              exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩))
            (fun t i hav hmem => by obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2; exact hav b hb hxb)
            (fun i => by
              have hforb5 : (Finset.univ.filter fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤ 1 := by
                by_contra hgt1
                have h2 : 2 ≤ (Finset.univ.filter fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card := by omega
                obtain ⟨S2, hS2sub, hS2c⟩ := Finset.exists_subset_card_eq h2
                obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp hS2c
                obtain ⟨b₁, hb1c, hxb1⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_self j₁ {j₂}))).2).2
                obtain ⟨b₂, hb2c, hxb2⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_of_mem (mem_singleton_self j₂)))).2).2
                have he1 := h1blkR j₁ b₁ hb1c; have he2 := h1blkR j₂ b₂ hb2c
                have hne : (eR.symm j₁).1 ≠ (eR.symm j₂).1 := fun h => hj12 (eR.symm.injective (Subtype.ext h))
                have hsub : ({(eR.symm j₁).1, (eR.symm j₂).1} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i ∈ b := fun b hb => by
                  rcases mem_insert.mp hb with rfl | hb
                  · have hm := (mem_erase.mp (mem_erase.mp (eR.symm j₁).2).2).2
                    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he1 ▸ hxb1⟩
                  · rw [mem_singleton.mp hb]
                    have hm := (mem_erase.mp (mem_erase.mp (eR.symm j₂).2).2).2
                    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he2 ▸ hxb2⟩
                have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
                have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
              by_cases hd30 : d3 (xs i) = 0
              · have hni : need_i i ≤ 5 := by dsimp only [need_i]; split_ifs <;> omega
                have hpos_i : 0 < need_i i := by dsimp only [need_i]; split_ifs <;> omega
                have h5ok : (⟨5, by omega⟩ : Fin 8) ∉ forbid i := fun hm => by
                  obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2; rw [h1blk5 b hb] at hxb
                  have : 1 ≤ d3 (xs i) := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card; rw [hd3_eq (xs i), if_pos hxb]; omega
                  omega
                have h6ok : (⟨6, by omega⟩ : Fin 8) ∉ forbid i := fun hm => by
                  obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2; rw [h1blk6 b hb] at hxb
                  have : 1 ≤ d3 (xs i) := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card; rw [hd3_eq (xs i), if_pos hxb]; omega
                  omega
                have hforb4 : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤ 1 := by
                  have hle : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤
                      (Finset.univ.filter fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card :=
                    Finset.card_le_card_of_injOn (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 5))
                      (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
                      (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin 5 => z.1) h))
                  omega
                have hgood4 : 3 ≤ (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∉ forbid i).card := by
                  have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) (p := fun j => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i)
                  simp only [card_univ, Fintype.card_fin] at hsp; omega
                let G4 : Finset (Fin 8) := (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∉ forbid i).image (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8))
                have hG4c : 3 ≤ G4.card := by
                  dsimp only [G4]; rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8)) from fun a b h => Fin.ext (congrArg (fun z : Fin 8 => z.1) h))]; exact hgood4
                let T : Finset (Fin 8) := insert ⟨5, by omega⟩ (insert ⟨6, by omega⟩ G4)
                have h5n : (⟨5, by omega⟩ : Fin 8) ∉ G4 := fun hm => by obtain ⟨j, _, hj⟩ := mem_image.mp hm; have hv := congrArg Fin.val hj; have := j.2; dsimp only at hv; omega
                have h6n : (⟨6, by omega⟩ : Fin 8) ∉ G4 := fun hm => by obtain ⟨j, _, hj⟩ := mem_image.mp hm; have hv := congrArg Fin.val hj; have := j.2; dsimp only at hv; omega
                have hTc : 5 ≤ T.card := by
                  rw [card_insert_of_notMem (by intro hm; rcases mem_insert.mp hm with h | h; have hv := congrArg Fin.val h; dsimp only at hv; omega; exact h5n h),
                    card_insert_of_notMem h6n]; omega
                have hTsub : T ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                  refine mem_filter.mpr ⟨mem_univ t, ?_⟩
                  rcases mem_insert.mp ht with rfl | ht
                  · dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inl rfl)]
                    exact mem_filter.mpr ⟨mem_univ i, hpos_i, h5ok⟩
                  · rcases mem_insert.mp ht with rfl | ht
                    · dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inr rfl)]
                      exact mem_filter.mpr ⟨mem_univ i, hpos_i, h6ok⟩
                    · obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
                      have hnf := (mem_filter.mp hj).2
                      by_cases h01 : j.1 = 0 ∨ j.1 = 1
                      · dsimp only [A_idx]; rw [if_pos h01]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, hnf⟩
                      · by_cases h2 : j.1 = 2
                        · dsimp only [A_idx]; rw [if_neg h01, if_pos h2]; exact mem_filter.mpr ⟨mem_univ i, Or.inl hd30, hnf⟩
                        · have h3 : j.1 = 3 := by have := j.2; omega
                          dsimp only [A_idx]; rw [if_neg h01, if_neg h2, if_pos h3]; exact mem_filter.mpr ⟨mem_univ i, hd30, hnf⟩
                exact hni.trans (hTc.trans (card_le_card hTsub))
              · by_cases hd31 : d3 (xs i) = 1
                · have hni : need_i i ≤ 3 := by dsimp only [need_i]; split_ifs <;> omega
                  have hpos_i : 0 < need_i i := by dsimp only [need_i]; split_ifs <;> omega
                  have hex56 : (⟨5, by omega⟩ : Fin 8) ∉ forbid i ∨ (⟨6, by omega⟩ : Fin 8) ∉ forbid i := by
                    by_contra hboth; push Not at hboth
                    obtain ⟨b₁, hb1c, hxb1⟩ := (mem_filter.mp hboth.1).2
                    obtain ⟨b₂, hb2c, hxb2⟩ := (mem_filter.mp hboth.2).2
                    rw [h1blk5 b₁ hb1c] at hxb1; rw [h1blk6 b₂ hb2c] at hxb2
                    have h2 : d3 (xs i) = 2 := by change (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card = 2; rw [hd3_eq (xs i), if_pos hxb1, if_pos hxb2]
                    omega
                  obtain ⟨t56, ht56_ge5, ht56_in⟩ : ∃ t56 : Fin 8, 5 ≤ t56.1 ∧ i ∈ A_idx t56 := by
                    rcases hex56 with h5 | h6
                    · refine ⟨⟨5, by omega⟩, by simp, ?_⟩
                      dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inl rfl)]
                      exact mem_filter.mpr ⟨mem_univ i, hpos_i, h5⟩
                    · refine ⟨⟨6, by omega⟩, by simp, ?_⟩
                      dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inr rfl)]
                      exact mem_filter.mpr ⟨mem_univ i, hpos_i, h6⟩
                  have h2_of_3 : ∃ tA tB : Fin 8, tA ≠ tB ∧ tA.1 ≤ 2 ∧ tB.1 ≤ 2 ∧ i ∈ A_idx tA ∧ i ∈ A_idx tB := by
                    have hnot_both : ∀ a b : Fin 5, a ≠ b → (⟨a.1, by have := a.2; omega⟩ : Fin 8) ∈ forbid i → (⟨b.1, by have := b.2; omega⟩ : Fin 8) ∉ forbid i := by
                      intro a b hab' ha hb
                      have hsub : ({a, b} : Finset (Fin 5)) ⊆ Finset.univ.filter fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i := fun j hj => by
                        rcases mem_insert.mp hj with rfl | hj
                        · exact mem_filter.mpr ⟨mem_univ _, ha⟩
                        · rw [mem_singleton.mp hj]; exact mem_filter.mpr ⟨mem_univ _, hb⟩
                      have hc := (card_pair hab').symm.trans_le (card_le_card hsub); omega
                    by_cases h0 : (0 : Fin 8) ∈ forbid i
                    · have h1n : (1 : Fin 8) ∉ forbid i := hnot_both 0 1 (by decide) h0
                      have h2n : (2 : Fin 8) ∉ forbid i := hnot_both 0 2 (by decide) h0
                      refine ⟨1, 2, by decide, by simp, by simp, ?_, ?_⟩
                      · dsimp only [A_idx]; rw [if_pos (Or.inr (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h1n⟩
                      · dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]; exact mem_filter.mpr ⟨mem_univ i, Or.inr ⟨hd31, Or.inl h0⟩, h2n⟩
                    · by_cases h1 : (1 : Fin 8) ∈ forbid i
                      · have h2n : (2 : Fin 8) ∉ forbid i := hnot_both 1 2 (by decide) h1
                        refine ⟨0, 2, by decide, by simp, by simp, ?_, ?_⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inl (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h0⟩
                        · dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]; exact mem_filter.mpr ⟨mem_univ i, Or.inr ⟨hd31, Or.inr h1⟩, h2n⟩
                      · refine ⟨0, 1, by decide, by simp, by simp, ?_, ?_⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inl (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h0⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inr (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h1⟩
                  obtain ⟨tA, tB, hAB', htA2, htB2, htA_in, htB_in⟩ := h2_of_3
                  have hAt56 : tA ≠ t56 := fun h => by rw [h] at htA2; omega
                  have hBt56 : tB ≠ t56 := fun h => by rw [h] at htB2; omega
                  let T3 : Finset (Fin 8) := {tA, tB, t56}
                  have hT3c : T3.card = 3 := by
                    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hAB', hAt56⟩),
                      card_insert_of_notMem (by simp only [mem_singleton]; exact hBt56), card_singleton]
                  have hT3sub : T3 ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                    rcases mem_insert.mp ht with rfl | ht
                    · exact mem_filter.mpr ⟨mem_univ _, htA_in⟩
                    · rcases mem_insert.mp ht with rfl | ht
                      · exact mem_filter.mpr ⟨mem_univ _, htB_in⟩
                      · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨mem_univ _, ht56_in⟩
                  exact hni.trans (hT3c.symm.trans_le (card_le_card hT3sub))
                · have hd2 : d3 (xs i) = 2 := by have := hxs_d3_le2 i; omega
                  have hi0 : i.1 = 0 := by by_contra hne; have := hxs_d3_gt0 i hne; omega
                  have hni : need_i i = 0 := by dsimp only [need_i]; rw [if_pos hi0]; omega
                  rw [hni]; exact Nat.zero_le _)
            (fun t i hi => by
              have hnf : t ∉ forbid i := by
                dsimp only [A_idx] at hi; split_ifs at hi
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact absurd hi (notMem_empty i)
              have ht7 : t.1 ≠ 7 := by
                dsimp only [A_idx] at hi; split_ifs at hi <;> first | omega | exact absurd hi (notMem_empty i)
              have h12 : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 :=
                deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
              have hd4i := hxs_d4 i
              by_cases ht5 : t.1 < 5
              · let j5 : Fin 5 := ⟨t.1, ht5⟩
                have hteq : t = ⟨j5.1, by have := j5.2; omega⟩ := Fin.ext rfl
                have hm4 : (eR.symm j5).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (eR.symm j5).2).2).2
                have h4c := (mem_filter.mp hm4).2
                have hnot : xs i ∉ (eR.symm j5).1 := fun hm => by
                  have hmemL3 : (eR.symm j5).1 ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hm4).1, by omega⟩
                  have hcb : c3 ⟨(eR.symm j5).1, hmemL3⟩ = t :=
                    Fin.ext (by simp only [c3, dif_pos (eR.symm j5).2]; exact congrArg Fin.val (eR.apply_symm_apply j5))
                  exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨(eR.symm j5).1, hmemL3⟩, hcb, hm⟩⟩)
                have hav := avail_L2_ge_1blk L hlin c3 (xs i) t (eR.symm j5).1 (fun b hb => h1blkR j5 b (hb.trans hteq)) hnot
                rw [h4c] at hav
                have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 4 := by
                  dsimp only [io]; simp only [if_pos ht5]; omega
                exact hle_io.trans hav
              · by_cases ht5e : t.1 = 5
                · have hteq : t = ⟨5, by omega⟩ := Fin.ext ht5e
                  have hnot : xs i ∉ b3a := fun hm => by
                    have hmemL3 : b3a ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3a).1, by have := (mem_filter.mp hb3a).2; omega⟩
                    have hnr : b3a ∉ L4rem := fun h => by have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).2; have h3 := (mem_filter.mp hb3a).2; omega
                    have hcb : c3 ⟨b3a, hmemL3⟩ = t := by simp only [c3, dif_neg hnr, if_pos rfl]; exact hteq.symm
                    exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3a, hmemL3⟩, hcb, hm⟩⟩)
                  have hav := avail_L2_ge_1blk L hlin c3 (xs i) t b3a (fun b hb => h1blk5 b (hb.trans hteq)) hnot
                  have h3c := (mem_filter.mp hb3a).2; rw [h3c] at hav
                  have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by dsimp only [io]; simp only [if_neg ht5]; omega
                  exact hle_io.trans hav
                · have hteq : t = ⟨6, by omega⟩ := Fin.ext (by have := t.2; change t.1 = 6; omega)
                  have hnot : xs i ∉ b3b := fun hm => by
                    have hmemL3 : b3b ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3b).1, by have := (mem_filter.mp hb3b).2; omega⟩
                    have hnr : b3b ∉ L4rem := fun h => by have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).2; have h3 := (mem_filter.mp hb3b).2; omega
                    have hcb : c3 ⟨b3b, hmemL3⟩ = t := by simp only [c3, dif_neg hnr, if_neg hab.symm, if_pos rfl]; exact hteq.symm
                    exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3b, hmemL3⟩, hcb, hm⟩⟩)
                  have hav := avail_L2_ge_1blk L hlin c3 (xs i) t b3b (fun b hb => h1blk6 b (hb.trans hteq)) hnot
                  have h3c := (mem_filter.mp hb3b).2; rw [h3c] at hav
                  have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by dsimp only [io]; simp only [if_neg ht5]; omega
                  exact hle_io.trans hav)
            (fun t i hi => by
              have hAc : (A_idx t).card ≤ 2 := by
                have h1 := card_le_card (subset_univ (A_idx t)); rw [card_univ, Fintype.card_fin] at h1; omega
              have hlt : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ t.1 := by
                have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 :=
                  fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
                have hle := card_le_card hsub
                have hc : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ t.1 := by
                  have hinj : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ (Finset.range t.1).card :=
                    Finset.card_le_card_of_injOn (fun x : Fin 8 => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2) (fun a _ b _ h => Fin.ext h)
                  rw [card_range] at hinj; exact hinj
                omega
              have hmin1 := Nat.min_le_left (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
              have hmin2 := Nat.min_le_right (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
              have hd3_le2 := hxs_d3_le2 i
              dsimp only [A_idx] at hi
              split_ifs at hi with ht01 ht2 ht3 ht56
              · have hpos : 0 < need_i i := (mem_filter.mp hi).2.1
                have hd3_le1 : d3 (xs i) ≤ 1 := by
                  by_contra hgt
                  have hd2 : d3 (xs i) = 2 := by omega
                  have hi0 : i.1 = 0 := by by_contra hne; have := hxs_d3_gt0 i hne; omega
                  dsimp only [need_i] at hpos; rw [if_pos hi0] at hpos; omega
                dsimp only [io, need_i] at hpos hmin1 hmin2 ⊢; simp only [if_pos (show t.1 < 5 by omega)]; split_ifs at hpos hmin1 hmin2 ⊢ <;> omega
              · rcases (mem_filter.mp hi).2.1 with hd0 | ⟨hd1, h01f⟩
                · dsimp only [io, need_i] at hmin1 hmin2 ⊢; simp only [if_pos (show t.1 < 5 by omega)]; split_ifs at hmin1 hmin2 ⊢ <;> omega
                · have hcnt1 : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ 1 := by
                    rcases h01f with h0f | h1f
                    · have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ {(1 : Fin 8)} := fun t' ht' => by
                        have hlt' := (mem_filter.mp ht').2.1; have hnf' := (mem_filter.mp ht').2.2
                        rw [mem_singleton]; apply Fin.ext; by_contra hne; exact hnf' ((Fin.ext (by change t'.1 = 0; omega) : t' = 0) ▸ h0f)
                      exact (card_le_card hsub).trans (by simp)
                    · have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ {(0 : Fin 8)} := fun t' ht' => by
                        have hlt' := (mem_filter.mp ht').2.1; have hnf' := (mem_filter.mp ht').2.2
                        rw [mem_singleton]; apply Fin.ext; by_contra hne; exact hnf' ((Fin.ext (by change t'.1 = 1; omega) : t' = 1) ▸ h1f)
                      exact (card_le_card hsub).trans (by simp)
                  dsimp only [io, need_i] at hmin1 hmin2 ⊢; simp only [if_pos (show t.1 < 5 by omega)]; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have hd0 : d3 (xs i) = 0 := (mem_filter.mp hi).2.1
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; simp only [if_pos (show t.1 < 5 by omega)]; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have hpos : 0 < need_i i := (mem_filter.mp hi).2.1
                have hd3_le1 : d3 (xs i) ≤ 1 := by
                  by_contra hgt
                  have hd2 : d3 (xs i) = 2 := by omega
                  have hi0 : i.1 = 0 := by by_contra hne; have := hxs_d3_gt0 i hne; omega
                  dsimp only [need_i] at hpos; rw [if_pos hi0] at hpos; omega
                dsimp only [io, need_i] at hpos hmin1 hmin2 ⊢; simp only [if_neg (show ¬ t.1 < 5 by omega)]; split_ifs at hpos hmin1 hmin2 ⊢ <;> omega
              · exact absurd hi (notMem_empty i))
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
          (fun v hv => (hxs_ran v).mp (by rw [hPlo_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
        · have hc := hN0_cov ⟨0, hm_pos⟩
          let L2v := L.filter fun e => e.card = 2 ∧ xs ⟨0, hm_pos⟩ ∈ e
          have h12 : L2v.card + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
          have hc' : need_i ⟨0, hm_pos⟩ ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
          change L2v.card - (13 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
          have hd4i := hxs_d4 ⟨0, hm_pos⟩; dsimp only [need_i] at hc'; simp only [↓reduceIte] at hc'; omega
        · intro i hi
          have hc := hN0_cov i
          let L2v := L.filter fun e => e.card = 2 ∧ xs i ∈ e
          have h12 : L2v.card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          have hc' : need_i i ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
          change L2v.card - (12 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          have hd4i := hxs_d4 i; dsimp only [need_i] at hc'; simp only [if_neg hi0] at hc'; omega
      · -- `P.card = 3`: `c2 = 40` is forced, so EVERY `b ∈ L4rem` intersects EVERY `bv ∈ L4`, giving `io = 6 - 2*d3` on ALL `0..6`!
        have hP3 : P.card = 3 := by omega
        have hc2_eq40 : ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card = 40 := by omega
        have hinter_rem : ∀ a ∈ L4rem, ∀ b ∈ L4, (a ∩ b).Nonempty := by
          intro a ha b hb
          by_cases hab' : a = b
          · rw [hab', inter_self]; exact Finset.card_pos.mp (by have := (mem_filter.mp hb).2; omega)
          · let D2 : Finset (Block13 × Block13) := {(bA, bB), (bB, bA)}
            have hD2_sub : D2 ⊆ L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty := fun p hp => by
              simp only [D2, mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl
              · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbA, hbB, hAB_ne⟩, by rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]; exact hAB⟩
              · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbB, hbA, hAB_ne.symm⟩, by rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]; exact hAB.symm⟩
            have hD2_c : D2.card = 2 := by rw [card_pair]; intro h; exact hAB_ne (congrArg Prod.fst h)
            have hnd_c : (L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty).card = 2 := by
              have hsp := card_filter_add_card_filter_not (s := L4.offDiag) (p := fun p => (p.1 ∩ p.2).Nonempty)
              have hoff : L4.offDiag.card = 42 := by rw [Finset.offDiag_card, hn4]
              omega
            have hD2_eq : D2 = L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty := Finset.eq_of_subset_of_card_le hD2_sub (by omega)
            by_contra hne
            have hmem : (a, b) ∈ D2 := hD2_eq.symm ▸ mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_erase.mp (mem_erase.mp ha).2).2, hb, hab'⟩, hne⟩
            simp only [D2, mem_insert, mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (mem_erase.mp (mem_erase.mp ha).2).1 h1
            · exact (mem_erase.mp ha).1 h1
        -- Permute `Fin 5` so `xs 1` and `xs 2` are unblocked at `t = 4` (map their 4-blocks, if in `L4rem`, into `{0, 1}`)!
        let i1 : Fin (P_hi.card + P_lo.card) := ⟨1, by omega⟩
        let i2 : Fin (P_hi.card + P_lo.card) := ⟨2, by omega⟩
        let p1 : Fin 5 ≃ Fin 5 :=
          if h1 : ∃ j : Fin 5, xs i1 ∈ (eR.symm j).1 then Equiv.swap (0 : Fin 5) h1.choose else Equiv.refl _
        let p2 : Fin 5 ≃ Fin 5 :=
          if h2 : ∃ j : Fin 5, j ≠ 0 ∧ xs i2 ∈ (eR.symm (p1 j)).1 then (Equiv.swap (1 : Fin 5) h2.choose).trans p1 else p1
        have hp2_i1 : ∀ j : Fin 5, j ≠ 0 → xs i1 ∉ (eR.symm (p2 j)).1 := fun j hj hm => by
          have hp1_i1 : ∀ u : Fin 5, u ≠ 0 → xs i1 ∉ (eR.symm (p1 u)).1 := fun u hu hmu => by
            have hex : ∃ j' : Fin 5, xs i1 ∈ (eR.symm j').1 := ⟨p1 u, hmu⟩
            have h1eq : p1 0 = hex.choose := by dsimp only [p1]; rw [dif_pos hex, Equiv.swap_apply_left]
            have hpu : p1 u ≠ hex.choose := fun heq => hu (p1.injective (heq.trans h1eq.symm))
            have hne : (eR.symm (p1 u)).1 ≠ (eR.symm hex.choose).1 := fun h => hpu (eR.symm.injective (Subtype.ext h))
            have hsub : ({(eR.symm (p1 u)).1, (eR.symm hex.choose).1} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i1 ∈ b := fun b hb => by
              rcases mem_insert.mp hb with rfl | hb
              · have hm4 := (mem_erase.mp (mem_erase.mp (eR.symm (p1 u)).2).2).2; exact mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hmu⟩
              · rw [mem_singleton.mp hb]; have hm4 := (mem_erase.mp (mem_erase.mp (eR.symm hex.choose).2).2).2; exact mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hex.choose_spec⟩
            have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
            have hd1 := hxs_d4 i1; dsimp only [d4] at hd1; omega
          by_cases h2 : ∃ j' : Fin 5, j' ≠ 0 ∧ xs i2 ∈ (eR.symm (p1 j')).1
          · dsimp only [p2] at hm; rw [dif_pos h2, Equiv.trans_apply] at hm
            have hsw0 : Equiv.swap (1 : Fin 5) h2.choose j ≠ 0 := fun h0 => by
              have hsw_zero : Equiv.swap (1 : Fin 5) h2.choose 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) h2.choose_spec.1.symm
              exact hj ((Equiv.swap (1 : Fin 5) h2.choose).injective (h0.trans hsw_zero.symm))
            exact hp1_i1 _ hsw0 hm
          · dsimp only [p2] at hm; rw [dif_neg h2] at hm; exact hp1_i1 j hj hm
        have hp2_i2 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → xs i2 ∉ (eR.symm (p2 j)).1 := fun j hj0 hj1 hm => by
          by_cases h2 : ∃ j' : Fin 5, j' ≠ 0 ∧ xs i2 ∈ (eR.symm (p1 j')).1
          · dsimp only [p2] at hm; rw [dif_pos h2, Equiv.trans_apply] at hm
            have hne_ch : Equiv.swap (1 : Fin 5) h2.choose j ≠ h2.choose := fun heq => by
              have h1 := Equiv.swap_apply_left (1 : Fin 5) h2.choose
              exact hj1 ((Equiv.swap (1 : Fin 5) h2.choose).injective (heq.trans h1.symm))
            have hne : (eR.symm (p1 (Equiv.swap (1 : Fin 5) h2.choose j))).1 ≠ (eR.symm (p1 h2.choose)).1 :=
              fun h => hne_ch (p1.injective (eR.symm.injective (Subtype.ext h)))
            have hsub : ({(eR.symm (p1 (Equiv.swap (1 : Fin 5) h2.choose j))).1, (eR.symm (p1 h2.choose)).1} : Finset Block13) ⊆
                L.filter fun b => b.card = 4 ∧ xs i2 ∈ b := fun b hb => by
              rcases mem_insert.mp hb with rfl | hb
              · have hm4 := (mem_erase.mp (mem_erase.mp (eR.symm (p1 (Equiv.swap (1 : Fin 5) h2.choose j))).2).2).2
                exact mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hm⟩
              · rw [mem_singleton.mp hb]; have hm4 := (mem_erase.mp (mem_erase.mp (eR.symm (p1 h2.choose)).2).2).2
                exact mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, h2.choose_spec.2⟩
            have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
            have hd1 := hxs_d4 i2; dsimp only [d4] at hd1; omega
          · dsimp only [p2] at hm; rw [dif_neg h2] at hm; exact h2 ⟨j, hj0, hm⟩
        let ord : Fin 8 ≃ Fin 8 := liftPerm8 (by omega) p2
        let forbid : Fin (P_hi.card + P_lo.card) → Finset (Fin 8) := fun i =>
          Finset.univ.filter fun t : Fin 8 => ∃ b : ↑L3, c3 b = ord t ∧ xs i ∈ b.1
        have h4_unb_12 : ∀ i, (i.1 = 1 ∨ i.1 = 2) → (⟨4, by omega⟩ : Fin 8) ∉ forbid i := fun i hi hm => by
          obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
          have hord4 : ord ⟨4, by omega⟩ = ⟨(p2 4).1, by have := (p2 4).2; omega⟩ := by
            simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_pos (by omega)]; rfl
          rw [h1blkR (p2 4) b (hb.trans hord4)] at hxb
          rcases hi with h1 | h2
          · have : i = i1 := Fin.ext h1; rw [this] at hxb; exact hp2_i1 4 (by decide) hxb
          · have : i = i2 := Fin.ext h2; rw [this] at hxb; exact hp2_i2 4 (by decide) (by decide) hxb
        let A_idx : Fin 8 → Finset (Fin (P_hi.card + P_lo.card)) := fun t =>
          if t.1 = 0 ∨ t.1 = 1 then Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i
          else if t.1 = 2 then Finset.univ.filter fun i =>
            (d3 (xs i) = 0 ∨ (d3 (xs i) = 1 ∧ ((0 : Fin 8) ∈ forbid i ∨ (1 : Fin 8) ∈ forbid i))) ∧ t ∉ forbid i
          else if t.1 = 3 then Finset.univ.filter fun i => d3 (xs i) = 0 ∧ t ∉ forbid i
          else if t.1 = 4 then Finset.univ.filter fun i => i.1 = 1 ∨ i.1 = 2
          else if t.1 = 5 then Finset.univ.filter fun i => (i.1 = 0 ∨ i.1 = 1) ∧ d3 (xs i) = 0
          else if t.1 = 6 then Finset.univ.filter fun i => (i.1 = 0 ∨ i.1 = 2) ∧ d3 (xs i) = 0
          else ∅
        let io : Fin 8 → Fin (P_hi.card + P_lo.card) → ℕ := fun _ i => 6 - 2 * d3 (xs i)
        have h56_unb_d30 : ∀ i, d3 (xs i) = 0 → (⟨5, by omega⟩ : Fin 8) ∉ forbid i ∧ (⟨6, by omega⟩ : Fin 8) ∉ forbid i := fun i hd0 =>
          ⟨fun hm => by
            obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
            have hord5 : ord ⟨5, by omega⟩ = ⟨5, by omega⟩ := by simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_neg (by omega)]
            rw [h1blk5 b (hb.trans hord5)] at hxb
            have : 1 ≤ d3 (xs i) := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card; rw [hd3_eq (xs i), if_pos hxb]; omega
            omega,
           fun hm => by
            obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
            have hord6 : ord ⟨6, by omega⟩ = ⟨6, by omega⟩ := by simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_neg (by omega)]
            rw [h1blk6 b (hb.trans hord6)] at hxb
            have : 1 ≤ d3 (xs i) := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card; rw [hd3_eq (xs i), if_pos hxb]; omega
            omega⟩
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
            (fun t i hi b hb hmem => by
              have hnf : t ∉ forbid i := by
                dsimp only [A_idx] at hi; split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · have hteq : t = ⟨4, by omega⟩ := Fin.ext ht4; rw [hteq]; exact h4_unb_12 i (mem_filter.mp hi).2
                · have hteq : t = ⟨5, by omega⟩ := Fin.ext ht5; rw [hteq]; exact (h56_unb_d30 i (mem_filter.mp hi).2.2).1
                · have hteq : t = ⟨6, by omega⟩ := Fin.ext ht6; rw [hteq]; exact (h56_unb_d30 i (mem_filter.mp hi).2.2).2
                · exact absurd hi (notMem_empty i)
              exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩))
            (fun t i hav hmem => by obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2; exact hav b hb hxb)
            (fun i => by
              have hforb5 : (Finset.univ.filter fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤ 1 := by
                by_contra hgt1
                have h2 : 2 ≤ (Finset.univ.filter fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card := by omega
                obtain ⟨S2, hS2sub, hS2c⟩ := Finset.exists_subset_card_eq h2
                obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp hS2c
                obtain ⟨b₁, hb1c, hxb1⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_self j₁ {j₂}))).2).2
                obtain ⟨b₂, hb2c, hxb2⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_of_mem (mem_singleton_self j₂)))).2).2
                have ho1 : ord ⟨j₁.1, by have := j₁.2; omega⟩ = ⟨(p2 j₁).1, by have := (p2 j₁).2; omega⟩ := by
                  simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_pos j₁.2]
                have ho2 : ord ⟨j₂.1, by have := j₂.2; omega⟩ = ⟨(p2 j₂).1, by have := (p2 j₂).2; omega⟩ := by
                  simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_pos j₂.2]
                have he1 := h1blkR (p2 j₁) b₁ (hb1c.trans ho1); have he2 := h1blkR (p2 j₂) b₂ (hb2c.trans ho2)
                have hne : (eR.symm (p2 j₁)).1 ≠ (eR.symm (p2 j₂)).1 := fun h => hj12 (p2.injective (eR.symm.injective (Subtype.ext h)))
                have hsub : ({(eR.symm (p2 j₁)).1, (eR.symm (p2 j₂)).1} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i ∈ b := fun b hb => by
                  rcases mem_insert.mp hb with rfl | hb
                  · have hm := (mem_erase.mp (mem_erase.mp (eR.symm (p2 j₁)).2).2).2
                    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he1 ▸ hxb1⟩
                  · rw [mem_singleton.mp hb]
                    have hm := (mem_erase.mp (mem_erase.mp (eR.symm (p2 j₂)).2).2).2
                    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, he2 ▸ hxb2⟩
                have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
                have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
              by_cases hd30 : d3 (xs i) = 0
              · have hpos_i : 0 < need_i i := by dsimp only [need_i]; split_ifs <;> omega
                have hforb4 : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤ 1 := by
                  have hle : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤
                      (Finset.univ.filter fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card :=
                    Finset.card_le_card_of_injOn (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 5))
                      (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
                      (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin 5 => z.1) h))
                  omega
                have hgood4 : 3 ≤ (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∉ forbid i).card := by
                  have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) (p := fun j => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i)
                  simp only [card_univ, Fintype.card_fin] at hsp; omega
                let G4 : Finset (Fin 8) := (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∉ forbid i).image (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8))
                have hG4c : 3 ≤ G4.card := by
                  dsimp only [G4]; rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8)) from fun a b h => Fin.ext (congrArg (fun z : Fin 8 => z.1) h))]; exact hgood4
                have hG4sub : G4 ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                  obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
                  have hnf := (mem_filter.mp hj).2
                  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                  by_cases h01 : j.1 = 0 ∨ j.1 = 1
                  · dsimp only [A_idx]; rw [if_pos h01]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, hnf⟩
                  · by_cases h2 : j.1 = 2
                    · dsimp only [A_idx]; rw [if_neg h01, if_pos h2]; exact mem_filter.mpr ⟨mem_univ i, Or.inl hd30, hnf⟩
                    · have h3 : j.1 = 3 := by have := j.2; omega
                      dsimp only [A_idx]; rw [if_neg h01, if_neg h2, if_pos h3]; exact mem_filter.mpr ⟨mem_univ i, hd30, hnf⟩
                have hlt4 : ∀ t ∈ G4, t.1 < 4 := fun t ht => by obtain ⟨j, _, rfl⟩ := mem_image.mp ht; exact j.2
                by_cases hi0 : i.1 = 0
                · have hni : need_i i = 4 := by dsimp only [need_i]; rw [if_pos hi0]; omega
                  let T : Finset (Fin 8) := insert ⟨5, by omega⟩ G4
                  have h5n : (⟨5, by omega⟩ : Fin 8) ∉ G4 := fun hm => by have := hlt4 _ hm; dsimp only at this; omega
                  have hTc : 4 ≤ T.card := by rw [card_insert_of_notMem h5n]; omega
                  have hTsub : T ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                    rcases mem_insert.mp ht with rfl | ht
                    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                      dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                      exact mem_filter.mpr ⟨mem_univ i, Or.inl hi0, hd30⟩
                    · exact hG4sub ht
                  rw [hni]; exact hTc.trans (card_le_card hTsub)
                · have hni : need_i i = 5 := by dsimp only [need_i]; rw [if_neg hi0]; omega
                  have h12 : i.1 = 1 ∨ i.1 = 2 := by have := i.2; omega
                  rcases h12 with hi1 | hi2
                  · let T : Finset (Fin 8) := insert ⟨4, by omega⟩ (insert ⟨5, by omega⟩ G4)
                    have h4n : (⟨4, by omega⟩ : Fin 8) ∉ G4 := fun hm => by have := hlt4 _ hm; dsimp only at this; omega
                    have h5n : (⟨5, by omega⟩ : Fin 8) ∉ G4 := fun hm => by have := hlt4 _ hm; dsimp only at this; omega
                    have hTc : 5 ≤ T.card := by
                      rw [card_insert_of_notMem (by intro hm; rcases mem_insert.mp hm with h | h; have hv := congrArg Fin.val h; dsimp only at hv; omega; exact h4n h),
                        card_insert_of_notMem h5n]; omega
                    have hTsub : T ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht
                      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                        dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                        exact mem_filter.mpr ⟨mem_univ i, Or.inl hi1⟩
                      · rcases mem_insert.mp ht with rfl | ht
                        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                          dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                          exact mem_filter.mpr ⟨mem_univ i, Or.inr hi1, hd30⟩
                        · exact hG4sub ht
                    rw [hni]; exact hTc.trans (card_le_card hTsub)
                  · let T : Finset (Fin 8) := insert ⟨4, by omega⟩ (insert ⟨6, by omega⟩ G4)
                    have h4n : (⟨4, by omega⟩ : Fin 8) ∉ G4 := fun hm => by have := hlt4 _ hm; dsimp only at this; omega
                    have h6n : (⟨6, by omega⟩ : Fin 8) ∉ G4 := fun hm => by have := hlt4 _ hm; dsimp only at this; omega
                    have hTc : 5 ≤ T.card := by
                      rw [card_insert_of_notMem (by intro hm; rcases mem_insert.mp hm with h | h; have hv := congrArg Fin.val h; dsimp only at hv; omega; exact h4n h),
                        card_insert_of_notMem h6n]; omega
                    have hTsub : T ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht
                      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                        dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                        exact mem_filter.mpr ⟨mem_univ i, Or.inr hi2⟩
                      · rcases mem_insert.mp ht with rfl | ht
                        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                          dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                          exact mem_filter.mpr ⟨mem_univ i, Or.inr hi2, hd30⟩
                        · exact hG4sub ht
                    rw [hni]; exact hTc.trans (card_le_card hTsub)
              · by_cases hd31 : d3 (xs i) = 1
                · have hpos_i : 0 < need_i i := by dsimp only [need_i]; split_ifs <;> omega
                  have hnot_both : ∀ a b : Fin 5, a ≠ b → (⟨a.1, by have := a.2; omega⟩ : Fin 8) ∈ forbid i → (⟨b.1, by have := b.2; omega⟩ : Fin 8) ∉ forbid i := by
                    intro a b hab' ha hb
                    have hsub : ({a, b} : Finset (Fin 5)) ⊆ Finset.univ.filter fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i := fun j hj => by
                      rcases mem_insert.mp hj with rfl | hj
                      · exact mem_filter.mpr ⟨mem_univ _, ha⟩
                      · rw [mem_singleton.mp hj]; exact mem_filter.mpr ⟨mem_univ _, hb⟩
                    have hc := (card_pair hab').symm.trans_le (card_le_card hsub); omega
                  have h2_of_3 : ∃ tA tB : Fin 8, tA ≠ tB ∧ tA.1 ≤ 2 ∧ tB.1 ≤ 2 ∧ i ∈ A_idx tA ∧ i ∈ A_idx tB := by
                    by_cases h0 : (0 : Fin 8) ∈ forbid i
                    · have h1n : (1 : Fin 8) ∉ forbid i := hnot_both 0 1 (by decide) h0
                      have h2n : (2 : Fin 8) ∉ forbid i := hnot_both 0 2 (by decide) h0
                      refine ⟨1, 2, by decide, by simp, by simp, ?_, ?_⟩
                      · dsimp only [A_idx]; rw [if_pos (Or.inr (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h1n⟩
                      · dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]; exact mem_filter.mpr ⟨mem_univ i, Or.inr ⟨hd31, Or.inl h0⟩, h2n⟩
                    · by_cases h1 : (1 : Fin 8) ∈ forbid i
                      · have h2n : (2 : Fin 8) ∉ forbid i := hnot_both 1 2 (by decide) h1
                        refine ⟨0, 2, by decide, by simp, by simp, ?_, ?_⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inl (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h0⟩
                        · dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]; exact mem_filter.mpr ⟨mem_univ i, Or.inr ⟨hd31, Or.inr h1⟩, h2n⟩
                      · refine ⟨0, 1, by decide, by simp, by simp, ?_, ?_⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inl (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h0⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inr (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h1⟩
                  obtain ⟨tA, tB, hAB', htA2, htB2, htA_in, htB_in⟩ := h2_of_3
                  by_cases hi0 : i.1 = 0
                  · have hni : need_i i = 2 := by dsimp only [need_i]; rw [if_pos hi0]; omega
                    have hsub : ({tA, tB} : Finset (Fin 8)) ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht
                      · exact mem_filter.mpr ⟨mem_univ _, htA_in⟩
                      · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨mem_univ _, htB_in⟩
                    rw [hni]; exact (card_pair hAB').symm.trans_le (card_le_card hsub)
                  · have hni : need_i i = 3 := by dsimp only [need_i]; rw [if_neg hi0]; omega
                    have h12 : i.1 = 1 ∨ i.1 = 2 := by have := i.2; omega
                    have hAt4 : tA ≠ ⟨4, by omega⟩ := fun h => by rw [h] at htA2; dsimp only at htA2; omega
                    have hBt4 : tB ≠ ⟨4, by omega⟩ := fun h => by rw [h] at htB2; dsimp only at htB2; omega
                    let T3 : Finset (Fin 8) := {tA, tB, ⟨4, by omega⟩}
                    have hT3c : T3.card = 3 := by
                      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hAB', hAt4⟩),
                        card_insert_of_notMem (by simp only [mem_singleton]; exact hBt4), card_singleton]
                    have hT3sub : T3 ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht
                      · exact mem_filter.mpr ⟨mem_univ _, htA_in⟩
                      · rcases mem_insert.mp ht with rfl | ht
                        · exact mem_filter.mpr ⟨mem_univ _, htB_in⟩
                        · rw [mem_singleton.mp ht]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                          dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                          exact mem_filter.mpr ⟨mem_univ i, h12⟩
                    rw [hni]; exact hT3c.symm.trans_le (card_le_card hT3sub)
                · have hd2 : d3 (xs i) = 2 := by have := hxs_d3_le2 i; omega
                  have hi0 : i.1 = 0 := by by_contra hne; have := hxs_d3_gt0 i hne; omega
                  have hni : need_i i = 0 := by dsimp only [need_i]; rw [if_pos hi0]; omega
                  rw [hni]; exact Nat.zero_le _)
            (fun t i hi => by
              have hnf : t ∉ forbid i := by
                dsimp only [A_idx] at hi; split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · have hteq : t = ⟨4, by omega⟩ := Fin.ext ht4; rw [hteq]; exact h4_unb_12 i (mem_filter.mp hi).2
                · have hteq : t = ⟨5, by omega⟩ := Fin.ext ht5; rw [hteq]; exact (h56_unb_d30 i (mem_filter.mp hi).2.2).1
                · have hteq : t = ⟨6, by omega⟩ := Fin.ext ht6; rw [hteq]; exact (h56_unb_d30 i (mem_filter.mp hi).2.2).2
                · exact absurd hi (notMem_empty i)
              have ht7 : t.1 ≠ 7 := by
                dsimp only [A_idx] at hi; split_ifs at hi <;> first | omega | exact absurd hi (notMem_empty i)
              have h12 : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 :=
                deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
              have hd4i := hxs_d4 i
              by_cases ht5 : t.1 < 5
              · let j5 : Fin 5 := p2 ⟨t.1, ht5⟩
                have hordt : ord t = ⟨j5.1, by have := j5.2; omega⟩ := by simp only [ord, liftPerm8, Equiv.coe_fn_mk, j5]; rw [dif_pos ht5]
                have hm4 : (eR.symm j5).1 ∈ L4 := (mem_erase.mp (mem_erase.mp (eR.symm j5).2).2).2
                have h4c := (mem_filter.mp hm4).2
                have hnot : xs i ∉ (eR.symm j5).1 := fun hm => by
                  have hmemL3 : (eR.symm j5).1 ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hm4).1, by omega⟩
                  have hcb : c3 ⟨(eR.symm j5).1, hmemL3⟩ = ord t :=
                    Fin.ext (by simp only [c3, dif_pos (eR.symm j5).2]; rw [hordt]; exact congrArg Fin.val (eR.apply_symm_apply j5))
                  exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨(eR.symm j5).1, hmemL3⟩, hcb, hm⟩⟩)
                obtain ⟨bv, hbv⟩ := Finset.card_pos.mp (by dsimp only [d4] at hd4i; omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
                obtain ⟨hbvL, hbv4, hvbv⟩ := mem_filter.mp hbv
                have hint := hinter_rem (eR.symm j5).1 (eR.symm j5).2 bv (mem_filter.mpr ⟨hbvL, hbv4⟩)
                have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) (ord t) (eR.symm j5).1 bv (fun b hb => h1blkR j5 b (hb.trans hordt)) hnot hbvL (by omega) hvbv hint
                rw [h4c] at hav
                have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (4 - 1) := by dsimp only [io]; omega
                exact hle_io.trans hav
              · by_cases ht5e : t.1 = 5
                · have hord5 : ord t = ⟨5, by omega⟩ := by simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_neg ht5]; exact Fin.ext ht5e
                  have hnot : xs i ∉ b3a := fun hm => by
                    have hmemL3 : b3a ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3a).1, by have := (mem_filter.mp hb3a).2; omega⟩
                    have hnr : b3a ∉ L4rem := fun h => by have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).2; have h3 := (mem_filter.mp hb3a).2; omega
                    have hcb : c3 ⟨b3a, hmemL3⟩ = ord t := by simp only [c3, dif_neg hnr, if_pos rfl]; exact hord5.symm
                    exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3a, hmemL3⟩, hcb, hm⟩⟩)
                  have hav := avail_L2_ge_1blk L hlin c3 (xs i) (ord t) b3a (fun b hb => h1blk5 b (hb.trans hord5)) hnot
                  have h3c := (mem_filter.mp hb3a).2; rw [h3c] at hav
                  have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by dsimp only [io]; omega
                  exact hle_io.trans hav
                · have hord6 : ord t = ⟨6, by omega⟩ := by simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_neg ht5]; exact Fin.ext (by have := t.2; change t.1 = 6; omega)
                  have hnot : xs i ∉ b3b := fun hm => by
                    have hmemL3 : b3b ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hb3b).1, by have := (mem_filter.mp hb3b).2; omega⟩
                    have hnr : b3b ∉ L4rem := fun h => by have h4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp h).2).2).2; have h3 := (mem_filter.mp hb3b).2; omega
                    have hcb : c3 ⟨b3b, hmemL3⟩ = ord t := by simp only [c3, dif_neg hnr, if_neg hab.symm, if_pos rfl]; exact hord6.symm
                    exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨⟨b3b, hmemL3⟩, hcb, hm⟩⟩)
                  have hav := avail_L2_ge_1blk L hlin c3 (xs i) (ord t) b3b (fun b hb => h1blk6 b (hb.trans hord6)) hnot
                  have h3c := (mem_filter.mp hb3b).2; rw [h3c] at hav
                  have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by dsimp only [io]; omega
                  exact hle_io.trans hav)
            (fun t i hi => by
              have hAc3 : (A_idx t).card ≤ 3 := by
                have h1 := card_le_card (subset_univ (A_idx t)); rw [card_univ, Fintype.card_fin] at h1; omega
              have hlt : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ t.1 := by
                have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 :=
                  fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
                have hle := card_le_card hsub
                have hc : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ t.1 := by
                  have hinj : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ (Finset.range t.1).card :=
                    Finset.card_le_card_of_injOn (fun x : Fin 8 => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2) (fun a _ b _ h => Fin.ext h)
                  rw [card_range] at hinj; exact hinj
                omega
              have hmin1 := Nat.min_le_left (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
              have hmin2 := Nat.min_le_right (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
              have hd3_le2 := hxs_d3_le2 i
              dsimp only [A_idx] at hi
              split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
              · have hpos : 0 < need_i i := (mem_filter.mp hi).2.1
                have hd3_le1 : d3 (xs i) ≤ 1 := by
                  by_contra hgt
                  have hd2 : d3 (xs i) = 2 := by omega
                  have hi0 : i.1 = 0 := by by_contra hne; have := hxs_d3_gt0 i hne; omega
                  dsimp only [need_i] at hpos; rw [if_pos hi0] at hpos; omega
                dsimp only [io, need_i] at hpos hmin1 hmin2 ⊢; split_ifs at hpos hmin1 hmin2 ⊢ <;> omega
              · rcases (mem_filter.mp hi).2.1 with hd0 | ⟨hd1, h01f⟩
                · dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                · have hcnt1 : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ 1 := by
                    rcases h01f with h0f | h1f
                    · have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ {(1 : Fin 8)} := fun t' ht' => by
                        have hlt' := (mem_filter.mp ht').2.1; have hnf' := (mem_filter.mp ht').2.2
                        rw [mem_singleton]; apply Fin.ext; by_contra hne; exact hnf' ((Fin.ext (by change t'.1 = 0; omega) : t' = 0) ▸ h0f)
                      exact (card_le_card hsub).trans (by simp)
                    · have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ {(0 : Fin 8)} := fun t' ht' => by
                        have hlt' := (mem_filter.mp ht').2.1; have hnf' := (mem_filter.mp ht').2.2
                        rw [mem_singleton]; apply Fin.ext; by_contra hne; exact hnf' ((Fin.ext (by change t'.1 = 1; omega) : t' = 1) ▸ h1f)
                      exact (card_le_card hsub).trans (by simp)
                  dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have hd0 : d3 (xs i) = 0 := (mem_filter.mp hi).2.1
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have h12 := (mem_filter.mp hi).2
                have hd3_le1 : d3 (xs i) ≤ 1 := hxs_d3_gt0 i (by omega)
                have hAc2 : (A_idx t).card ≤ 2 := by
                  have hsub : A_idx t ⊆ {i1, i2} := fun j hj => by
                    dsimp only [A_idx] at hj; rw [if_neg ht01, if_neg ht2, if_neg ht3, if_pos ht4] at hj
                    rcases (mem_filter.mp hj).2 with h1 | h2
                    · exact mem_insert_self _ _ |> fun hm => (Fin.ext h1 : j = i1) ▸ hm
                    · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h2))
                  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have hd0 := (mem_filter.mp hi).2.2
                have hAc2 : (A_idx t).card ≤ 2 := by
                  have hsub : A_idx t ⊆ {⟨0, hm_pos⟩, i1} := fun j hj => by
                    dsimp only [A_idx] at hj; rw [if_neg ht01, if_neg ht2, if_neg ht3, if_neg ht4, if_pos ht5] at hj
                    rcases (mem_filter.mp hj).2.1 with h0 | h1
                    · exact mem_insert_self _ _ |> fun hm => (Fin.ext h0 : j = ⟨0, hm_pos⟩) ▸ hm
                    · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h1))
                  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have hd0 := (mem_filter.mp hi).2.2
                have hAc2 : (A_idx t).card ≤ 2 := by
                  have hsub : A_idx t ⊆ {⟨0, hm_pos⟩, i2} := fun j hj => by
                    dsimp only [A_idx] at hj; rw [if_neg ht01, if_neg ht2, if_neg ht3, if_neg ht4, if_neg ht5, if_pos ht6] at hj
                    rcases (mem_filter.mp hj).2.1 with h0 | h2
                    · exact mem_insert_self _ _ |> fun hm => (Fin.ext h0 : j = ⟨0, hm_pos⟩) ▸ hm
                    · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h2))
                  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · exact absurd hi (notMem_empty i))
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
          (fun v hv => (hxs_ran v).mp (by rw [hPlo_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
        · have hc := hN0_cov ⟨0, hm_pos⟩
          let L2v := L.filter fun e => e.card = 2 ∧ xs ⟨0, hm_pos⟩ ∈ e
          have h12 : L2v.card + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
          have hc' : need_i ⟨0, hm_pos⟩ ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
          change L2v.card - (13 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
          have hd4i := hxs_d4 ⟨0, hm_pos⟩; dsimp only [need_i] at hc'; simp only [↓reduceIte] at hc'; omega
        · intro i hi
          have hc := hN0_cov i
          let L2v := L.filter fun e => e.card = 2 ∧ xs i ∈ e
          have h12 : L2v.card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          have hc' : need_i i ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
          change L2v.card - (12 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          have hd4i := hxs_d4 i; dsimp only [need_i] at hc'; simp only [if_neg hi0] at hc'; omega

/- ## Closure Case D: `k = 8` on pairwise intersecting `L_4` (`c2 = 42`, `6` or `7` solo 4-blocks) -/

set_option maxHeartbeats 1200000 in
private lemma close_k8_clique_L4_P4_hi (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (mkL4 L).card = 7)
    (hinter4 : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, (a ∩ b).Nonempty)
    {b3a b3b : Block13} (hab : b3a ≠ b3b)
    (hb3a : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b : b3b ∈ L.filter fun b => b.card = 3)
    (hL3_sp : L.filter (fun b => 3 ≤ b.card) = mkL4 L ∪ {b3a, b3b})
    (hd3_eq : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsolo : ∀ t : Fin 7, ∃ blk : Block13, blk ∈ L.filter (fun b => 3 ≤ b.card) ∧
      (blk ∈ mkL4 L ∨ blk = b3a) ∧
      (∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → b.1 = blk) ∧
      (∃ b, b.1 = blk ∧ c3 b = ⟨t.1, by have := t.2; omega⟩))
    (hguard :
      ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∧
        38 ≤ ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card) ∨
      (∃ x : Fin 13, x ∈ b3a ∧ x ∈ b3b ∧ mkD4 L x = 2 ∧
        6 ≤ ∑ v ∈ b3a, mkD4 L v ∧ 6 ≤ ∑ v ∈ b3b, mkD4 L v ∧
        ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∨
          ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42)))
    (hP4 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card = 4)
    (hex2 : ∃ v ∈ Finset.univ.filter (fun v : Fin 13 => mkD4 L v ≤ 1), mkD3 L v = 2) : False := by
  have hguard_orig := hguard
  dsimp only [mkL4, mkD3, mkD4] at hn4 hinter4 hL3_sp hd3_eq hsolo hguard
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hc2_42 : ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card = 42 := by
    have heq : (L4.offDiag).filter (fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag := by
      ext p; simp only [mem_filter, and_iff_left_iff_imp]; intro hp
      exact hinter4 p.1 (mem_offDiag.mp hp).1 p.2 (mem_offDiag.mp hp).2.1
    rw [heq, Finset.offDiag_card, hn4]
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, _⟩ := hmag
  rw [hn4] at hmag_eq0
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card + 16 * 7 =
      78 + ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hP_card_le : 3 * W0.card + W1.card ≤ 4 := by omega
  have hP_eq_un : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_c : P.card = W0.card + W1.card := by rw [hP_eq_un, card_union_of_disjoint hdisjW]
  have hno_over_fn := no_over_n4_eq_7_n3_eq_2_k8 L hsize hlin hcov hb4 hn4 hab hb3a hb3b hd3_eq hguard_orig c3 hc3
  let soloBlk : Fin 7 → Block13 := fun t => (hsolo t).choose
  -- Notice: for EVERY `t : Fin 7`, `soloBlk t` is either a 4-block or `b3a`!
  -- And for ANY `v` with `d4 v = 1` not in `soloBlk t`, `avail(v, t) >= deg_L2(v) - 3` (by `avail_L2_ge_1blk_inter` if `soloBlk t ∈ L4`, or `card = 3` if `b3a`)!
  -- And for ANY `v` with `d4 v = 0` not in `soloBlk t`, `avail(v, t) >= deg_L2(v) - 4` (and `deg_L2(v) - 3` if `soloBlk t = b3a`)!
  have havail_solo : ∀ (t : Fin 7) (v : Fin 13), (∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → v ∉ b.1) →
      (d4 v = 1 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 3 ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → Disjoint e b.1).card) ∧
      (d4 v = 0 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (if soloBlk t = b3a then 3 else 4) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → Disjoint e b.1).card) := by
    intro t v hv
    obtain ⟨_, hblk_or, h1blk, ⟨b_wit, hbw_eq, hbw_c⟩⟩ := (hsolo t).choose_spec
    have hnot : v ∉ soloBlk t := by dsimp only [soloBlk]; rw [← hbw_eq]; exact hv b_wit hbw_c
    constructor
    · intro hd41
      rcases hblk_or with hblk4 | hblka
      · obtain ⟨bv, hbv⟩ := Finset.card_pos.mp (by dsimp only [d4] at hd41; omega : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card)
        obtain ⟨hbvL, hbv4, hvbv⟩ := mem_filter.mp hbv
        have hint := hinter4 (soloBlk t) hblk4 bv (mem_filter.mpr ⟨hbvL, hbv4⟩)
        have hav := avail_L2_ge_1blk_inter L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) bv h1blk hnot hbvL (by omega) hvbv hint
        have hbc := (mem_filter.mp hblk4).2
        rw [show (soloBlk t).card = 4 from hbc] at hav; exact hav
      · have hav := avail_L2_ge_1blk L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) h1blk hnot
        have hbc : (soloBlk t).card = 3 := by dsimp only [soloBlk]; rw [hblka]; exact (mem_filter.mp hb3a).2
        rw [hbc] at hav; exact hav
    · intro _
      have hav := avail_L2_ge_1blk L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) h1blk hnot
      by_cases ha : soloBlk t = b3a
      · rw [if_pos ha]
        have hbc : (soloBlk t).card = 3 := by rw [ha]; exact (mem_filter.mp hb3a).2
        rw [hbc] at hav; exact hav
      · rw [if_neg ha]
        have hbc : (soloBlk t).card = 4 := (mem_filter.mp (hblk_or.resolve_right ha)).2
        rw [hbc] at hav; exact hav
  -- Also distinct `t₁ ≠ t₂ : Fin 7` have distinct `soloBlk t₁ ≠ soloBlk t₂`!
  have hblk_inj : ∀ t₁ t₂ : Fin 7, soloBlk t₁ = soloBlk t₂ → t₁ = t₂ := fun t₁ t₂ heq => by
    obtain ⟨_, _, _, ⟨b1, h1eq, h1c⟩⟩ := (hsolo t₁).choose_spec
    obtain ⟨_, _, _, ⟨b2, h2eq, h2c⟩⟩ := (hsolo t₂).choose_spec
    have hbeq : b1 = b2 := Subtype.ext (h1eq.trans (heq.trans h2eq.symm))
    have hc : (⟨t₁.1, by have := t₁.2; omega⟩ : Fin 8) = ⟨t₂.1, by have := t₂.2; omega⟩ := by rw [← h1c, ← h2c, hbeq]
    exact Fin.ext (congrArg (fun z : Fin 8 => z.1) hc)
  -- Helper: put `b3a` (if present among `0..6`) at index `6` of `Fin 7`!
  let p_base : Fin 7 ≃ Fin 7 :=
    if h : ∃ t0 : Fin 7, soloBlk t0 = b3a then Equiv.swap (⟨6, by omega⟩ : Fin 7) h.choose else Equiv.refl (Fin 7)
  have hpbase_L4 : ∀ j : Fin 6, soloBlk (p_base ⟨j.1, by have := j.2; omega⟩) ∈ L4 := fun j => by
    have hspec := (hsolo (p_base ⟨j.1, by have := j.2; omega⟩)).choose_spec.2.1
    rcases hspec with h4 | ha
    · exact h4
    · exfalso
      have hex : ∃ t0 : Fin 7, soloBlk t0 = b3a := ⟨p_base ⟨j.1, by have := j.2; omega⟩, ha⟩
      have hp6 : p_base ⟨6, by omega⟩ = hex.choose := by dsimp only [p_base]; rw [dif_pos hex, Equiv.swap_apply_left]
      have heq := hblk_inj _ _ (ha.trans hex.choose_spec.symm)
      have hj6 := p_base.injective (heq.trans hp6.symm)
      have hv := congrArg Fin.val hj6; have := j.2; dsimp only at hv; omega
  have hpbase_b3a : ∀ t : Fin 7, soloBlk t = b3a → p_base ⟨6, by omega⟩ = t := fun t ht => by
    have hex : ∃ t0 : Fin 7, soloBlk t0 = b3a := ⟨t, ht⟩
    dsimp only [p_base]; rw [dif_pos hex, Equiv.swap_apply_left]; exact hblk_inj _ _ (hex.choose_spec.trans ht.symm)
  have hP4 : P.card = 4 := hP4
  have hex2 : ∃ v ∈ P, d3 v = 2 := hex2
  have hw0_0 : W0.card = 0 := by omega
  have hP_eq : P = W1 := by
    ext v; simp only [P, W1, mem_filter, mem_univ, true_and]
    constructor
    · intro hle
      have hne0 : d4 v ≠ 0 := fun h0 => by
        have : 0 < W0.card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩; omega
      omega
    · intro h1; omega
  have hP4 : P.card = 4 := by omega
  have hk4_0 : (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card = 0 := by omega
  have hd4_le3 : ∀ v : Fin 13, d4 v ≤ 3 := fun v => by
    by_contra hgt
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change _ + 3 * d4 v + 2 * d3 v = 12 at h12
    have h4 : d4 v = 4 := by omega
    have : 0 < (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4⟩⟩; omega
  have hblk_P_le1 : ∀ b ∈ L4, (b ∩ P).card ≤ 1 := fun b hb => by
    by_contra hgt1
    have h2 : 2 ≤ (b ∩ P).card := by omega
    have hsum : ∑ v ∈ b, (d4 v - 1) = 6 := by
      have hdisj : (b : Set (Fin 13)).PairwiseDisjoint (fun v => (L4.erase b).filter fun a => v ∈ a) :=
        fun x hx y hy hxy => by
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a hax hay
          have haL : a ∈ L := (mem_filter.mp (mem_erase.mp (mem_filter.mp hax).1).2).1
          have hne : a ≠ b := (mem_erase.mp (mem_filter.mp hax).1).1
          have hsub : ({x, y} : Block13) ⊆ a ∩ b := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
          have hc := (card_pair hxy).symm.trans_le (card_le_card hsub)
          have hl := hlin a haL b (mem_filter.mp hb).1 hne; omega
      have hun : b.biUnion (fun v => (L4.erase b).filter fun a => v ∈ a) = L4.erase b := by
        ext a; rw [mem_biUnion]; constructor
        · rintro ⟨_, _, ha⟩; exact (mem_filter.mp ha).1
        · intro ha
          obtain ⟨v, hv⟩ := hinter4 a (mem_erase.mp ha).2 b hb
          exact ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨ha, (mem_inter.mp hv).1⟩⟩
      have hc := card_biUnion hdisj; rw [hun, card_erase_of_mem hb, hn4] at hc
      have hterm : ∀ v ∈ b, ((L4.erase b).filter fun a => v ∈ a).card = d4 v - 1 := fun v hv => by
        have heq : (L4.erase b).filter (fun a => v ∈ a) = (L.filter fun a => a.card = 4 ∧ v ∈ a).erase b := by
          ext a; simp only [L4, mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hv⟩)]
      rw [sum_congr rfl hterm] at hc; omega
    have hsp := sum_filter_add_sum_filter_not b (fun v => v ∈ P) (fun v => d4 v - 1)
    have hpart1 : ∑ v ∈ b.filter (fun v => v ∈ P), (d4 v - 1) = 0 :=
      sum_eq_zero fun v hv => by have : d4 v ≤ 1 := (mem_filter.mp (mem_filter.mp hv).2).2; omega
    have hpart2 : ∑ v ∈ b.filter (fun v => v ∉ P), (d4 v - 1) ≤ 2 * (b.filter fun v => v ∉ P).card := by
      calc ∑ v ∈ b.filter (fun v => v ∉ P), (d4 v - 1)
          ≤ ∑ _v ∈ b.filter (fun v => v ∉ P), 2 := sum_le_sum fun v _ => by have := hd4_le3 v; omega
        _ = 2 * (b.filter fun v => v ∉ P).card := by rw [sum_const, smul_eq_mul]; omega
    have hfc : (b.filter fun v => v ∈ P).card + (b.filter fun v => v ∉ P).card = 4 := by
      rw [card_filter_add_card_filter_not, (mem_filter.mp hb).2]
    have hfeq : b.filter (fun v => v ∈ P) = b ∩ P := by ext v; simp [mem_filter, mem_inter]
    rw [hfeq] at hfc; omega
  -- Refine `p_base` into `p_top : Fin 7 ≃ Fin 7` so `p_top 6` is either `b3a` OR a 4-block DISJOINT from `P`!
  have hp_top_ex : ∃ p_top : Fin 7 ≃ Fin 7,
      (∀ j : Fin 6, soloBlk (p_top ⟨j.1, by have := j.2; omega⟩) ∈ L4) ∧
      (∀ v ∈ P, d3 v = 0 → v ∉ soloBlk (p_top ⟨6, by omega⟩)) := by
    by_cases hb3a_in : ∃ t0 : Fin 7, soloBlk t0 = b3a
    · refine ⟨p_base, hpbase_L4, fun v _ hd0 hvm => ?_⟩
      obtain ⟨t0, ht0⟩ := hb3a_in
      rw [hpbase_b3a t0 ht0, ht0] at hvm
      have : 1 ≤ d3 v := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card; rw [hd3_eq v, if_pos hvm]; omega
      omega
    · have hallL4 : ∀ t : Fin 7, soloBlk t ∈ L4 := fun t => (hsolo t).choose_spec.2.1.resolve_right (fun h => hb3a_in ⟨t, h⟩)
      have hex_free : ∃ tfree : Fin 7, Disjoint (soloBlk tfree) P := by
        by_contra hno; push Not at hno
        let φ : Fin 7 → Fin 13 := fun t => (Finset.not_disjoint_iff.mp (hno t)).choose
        have hφ_mem : ∀ t ∈ (Finset.univ : Finset (Fin 7)), φ t ∈ P := fun t _ => (Finset.not_disjoint_iff.mp (hno t)).choose_spec.2
        have hφ_inj : Set.InjOn φ ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)) := fun t₁ _ t₂ _ heq => by
          dsimp only [φ] at heq
          set v := (Finset.not_disjoint_iff.mp (hno t₁)).choose
          have hvP : v ∈ P := (Finset.not_disjoint_iff.mp (hno t₁)).choose_spec.2
          have hv1 : v ∈ soloBlk t₁ := (Finset.not_disjoint_iff.mp (hno t₁)).choose_spec.1
          have hv2 : v ∈ soloBlk t₂ := by rw [heq]; exact (Finset.not_disjoint_iff.mp (hno t₂)).choose_spec.1
          have hdv1 : d4 v = 1 := (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hvP)).2
          have hbeq : soloBlk t₁ = soloBlk t₂ := by
            by_contra hne
            have hsub : ({soloBlk t₁, soloBlk t₂} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ v ∈ b := fun b hb => by
              rcases mem_insert.mp hb with rfl | hb
              · exact mem_filter.mpr ⟨(mem_filter.mp (hallL4 t₁)).1, (mem_filter.mp (hallL4 t₁)).2, hv1⟩
              · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨(mem_filter.mp (hallL4 t₂)).1, (mem_filter.mp (hallL4 t₂)).2, hv2⟩
            have hc := (card_pair hne).symm.trans_le (card_le_card hsub); dsimp only [d4] at hdv1; omega
          exact hblk_inj t₁ t₂ hbeq
        have hle := Finset.card_le_card_of_injOn φ hφ_mem hφ_inj; rw [card_univ, Fintype.card_fin, hP4] at hle; omega
      obtain ⟨tfree, htfree⟩ := hex_free
      refine ⟨Equiv.swap (⟨6, by omega⟩ : Fin 7) tfree, fun j => hallL4 _, fun v hvP _ hvm => ?_⟩
      rw [Equiv.swap_apply_left] at hvm; exact Finset.disjoint_left.mp htfree hvm hvP
  obtain ⟨p_top, hptop_L4, hptop_6_unb⟩ := hp_top_ex
  let sb6 : Fin 6 → Block13 := fun j => soloBlk (p_top ⟨j.1, by have := j.2; omega⟩)
  have hsb6_L4 : ∀ j : Fin 6, sb6 j ∈ L4 := hptop_L4
  have hsb6_inj : Function.Injective sb6 := fun a b h => Fin.ext (congrArg (fun z : Fin 7 => z.1) (p_top.injective (hblk_inj _ _ h)))
  -- At most ONE vertex of `P` is NOT covered by `sb6 '' Fin 6`!
  have hout_le1 : (P.filter fun v => ¬ ∃ j : Fin 6, v ∈ sb6 j).card ≤ 1 := by
    let I6 : Finset Block13 := Finset.univ.image sb6
    have hI6_sub : I6 ⊆ L4 := fun b hb => by obtain ⟨j, _, rfl⟩ := mem_image.mp hb; exact hsb6_L4 j
    have hI6_c : I6.card = 6 := by dsimp only [I6]; rw [Finset.card_image_of_injOn (fun a _ b _ h => hsb6_inj h), card_univ, Fintype.card_fin]
    by_contra hgt1
    have h2 : 2 ≤ (P.filter fun v => ¬ ∃ j : Fin 6, v ∈ sb6 j).card := by omega
    obtain ⟨Q2, hQ2sub, hQ2c⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨v₁, v₂, hv12, rfl⟩ := Finset.card_eq_two.mp hQ2c
    have hv1 := mem_filter.mp (hQ2sub (mem_insert_self v₁ {v₂}))
    have hv2 := mem_filter.mp (hQ2sub (mem_insert_of_mem (mem_singleton_self v₂)))
    have hd1 : d4 v₁ = 1 := (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hv1.1)).2
    have hd2 : d4 v₂ = 1 := (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hv2.1)).2
    obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by omega : 0 < d4 v₁)
    obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by omega : 0 < d4 v₂)
    have hb1L4 : b1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp hb1).1, (mem_filter.mp hb1).2.1⟩
    have hb2L4 : b2 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp hb2).1, (mem_filter.mp hb2).2.1⟩
    have hb1n : b1 ∉ I6 := fun hm => by obtain ⟨j, _, hjeq⟩ := mem_image.mp hm; exact hv1.2 ⟨j, hjeq.symm ▸ (mem_filter.mp hb1).2.2⟩
    have hb2n : b2 ∉ I6 := fun hm => by obtain ⟨j, _, hjeq⟩ := mem_image.mp hm; exact hv2.2 ⟨j, hjeq.symm ▸ (mem_filter.mp hb2).2.2⟩
    have hsd : (L4 \ I6).card = 1 := by rw [card_sdiff_of_subset hI6_sub, hn4, hI6_c]
    obtain ⟨b0, hb0eq⟩ := Finset.card_eq_one.mp hsd
    have h1eq : b1 = b0 := mem_singleton.mp (hb0eq ▸ mem_sdiff.mpr ⟨hb1L4, hb1n⟩)
    have h2eq : b2 = b0 := mem_singleton.mp (hb0eq ▸ mem_sdiff.mpr ⟨hb2L4, hb2n⟩)
    have hsub : ({v₁, v₂} : Block13) ⊆ b0 ∩ P := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨h1eq ▸ (mem_filter.mp hb1).2.2, hv1.1⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h2eq ▸ (mem_filter.mp hb2).2.2, hv2.1⟩
    have hc := (card_pair hv12).symm.trans_le (card_le_card hsub)
    have hle1 := hblk_P_le1 b0 (h1eq ▸ hb1L4); omega
  -- Helper: lift `p6 : Fin 6 ≃ Fin 6` on top of `p_top` to `Fin 8 ≃ Fin 8`!
  let mkOrd : (Fin 6 ≃ Fin 6) → (Fin 8 ≃ Fin 8) := fun p6 =>
    liftPerm8 (by omega) ((liftPerm7 (by omega) p6).trans p_top)
  -- Split on whether `∃ v ∈ P, d3 v = 2`!
  let P_hi := P.filter fun v => d3 v = 2
  let P_lo := P \ P_hi
  have hPhi_eq1 : P_hi.card = 1 := by
    have hle1 : P_hi.card ≤ 1 := by
      have hsub : P_hi ⊆ b3a ∩ b3b := fun v hv => by
        have hd2 : d3 v = 2 := (mem_filter.mp hv).2; have heq := hd3_eq v; dsimp only [d3] at hd2
        by_cases ha : v ∈ b3a <;> by_cases hb : v ∈ b3b
        · exact mem_inter.mpr ⟨ha, hb⟩
        · rw [if_pos ha, if_neg hb] at heq; omega
        · rw [if_neg ha, if_pos hb] at heq; omega
        · rw [if_neg ha, if_neg hb] at heq; omega
      exact (card_le_card hsub).trans (hlin b3a (mem_filter.mp hb3a).1 b3b (mem_filter.mp hb3b).1 hab)
    obtain ⟨v, hvP, hvd2⟩ := hex2
    have hpos : 0 < P_hi.card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvP, hvd2⟩⟩
    omega
  have hPlo_disj : Disjoint P_hi P_lo := disjoint_sdiff_self_right
  have hPlo_un : P_hi ∪ P_lo = P := union_sdiff_of_subset (filter_subset _ _)
  obtain ⟨xs, hxs_inj, hxs_ran, hxs_hi, _⟩ := enum_partition_2 P_hi P_lo hPlo_disj
  have hm_eq : P_hi.card + P_lo.card = 4 := by rw [← card_union_of_disjoint hPlo_disj, hPlo_un, hP4]
  have hm_pos : 0 < P_hi.card + P_lo.card := by omega
  have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hPlo_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
  have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hxs_P i)).2
  have hxs_d3_0 : d3 (xs ⟨0, hm_pos⟩) = 2 := (mem_filter.mp ((hxs_hi ⟨0, hm_pos⟩).mpr (by dsimp only; omega))).2
  have hxs_d3_gt0 : ∀ i, i.1 ≠ 0 → d3 (xs i) ≤ 1 := fun i hi0 => by
    have hnhi : xs i ∉ P_hi := fun hm => by have := (hxs_hi i).mp hm; omega
    have hne2 : d3 (xs i) ≠ 2 := fun h2 => hnhi (mem_filter.mpr ⟨hxs_P i, h2⟩)
    have hle2 : d3 (xs i) ≤ 2 := by change (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card ≤ 2; rw [hd3_eq (xs i)]; split_ifs <;> omega
    omega
  let i1 : Fin (P_hi.card + P_lo.card) := ⟨1, by omega⟩
  let i2 : Fin (P_hi.card + P_lo.card) := ⟨2, by omega⟩
  let i3 : Fin (P_hi.card + P_lo.card) := ⟨3, by omega⟩
  -- Map the distinct 4-blocks of `xs 1, xs 2, xs 3` (whichever lie in `sb6`) into `{0, 1, 2}` so `4, 5` are ALWAYS unblocked!
  let p1 : Fin 6 ≃ Fin 6 := if h : ∃ j : Fin 6, xs i1 ∈ sb6 j then Equiv.swap 0 h.choose else Equiv.refl _
  let p2 : Fin 6 ≃ Fin 6 := if h : ∃ j : Fin 6, j ≠ 0 ∧ xs i2 ∈ sb6 (p1 j) then (Equiv.swap 1 h.choose).trans p1 else p1
  let p3 : Fin 6 ≃ Fin 6 := if h : ∃ j : Fin 6, j ≠ 0 ∧ j ≠ 1 ∧ xs i3 ∈ sb6 (p2 j) then (Equiv.swap 2 h.choose).trans p2 else p2
  have huniq_sb6 : ∀ i j₁ j₂, xs i ∈ sb6 j₁ → xs i ∈ sb6 j₂ → j₁ = j₂ := fun i j₁ j₂ h1 h2 => by
    by_contra hne
    have hsub : ({sb6 j₁, sb6 j₂} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i ∈ b := fun b hb => by
      rcases mem_insert.mp hb with rfl | hb
      · exact mem_filter.mpr ⟨(mem_filter.mp (hsb6_L4 j₁)).1, (mem_filter.mp (hsb6_L4 j₁)).2, h1⟩
      · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨(mem_filter.mp (hsb6_L4 j₂)).1, (mem_filter.mp (hsb6_L4 j₂)).2, h2⟩
    have hc := (card_pair (fun h => hne (hsb6_inj h))).symm.trans_le (card_le_card hsub)
    have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
  have hp3_unb45 : ∀ j : Fin 6, (j = 4 ∨ j = 5) → ∀ i, i.1 ≠ 0 → xs i ∉ sb6 (p3 j) := by
    have hp1_1 : ∀ u : Fin 6, u ≠ 0 → xs i1 ∉ sb6 (p1 u) := fun u hu hm => by
      have hex : ∃ j : Fin 6, xs i1 ∈ sb6 j := ⟨p1 u, hm⟩
      have h0 : p1 0 = hex.choose := by dsimp only [p1]; rw [dif_pos hex, Equiv.swap_apply_left]
      exact hu (p1.injective ((huniq_sb6 i1 _ _ hm hex.choose_spec).trans h0.symm))
    have hp2_1 : ∀ u : Fin 6, u ≠ 0 → xs i1 ∉ sb6 (p2 u) := fun u hu hm => by
      by_cases h2 : ∃ j : Fin 6, j ≠ 0 ∧ xs i2 ∈ sb6 (p1 j)
      · dsimp only [p2] at hm; rw [dif_pos h2, Equiv.trans_apply] at hm
        have hsw0 : Equiv.swap (1 : Fin 6) h2.choose 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) h2.choose_spec.1.symm
        exact hp1_1 _ (fun h0 => hu ((Equiv.swap (1 : Fin 6) h2.choose).injective (h0.trans hsw0.symm))) hm
      · dsimp only [p2] at hm; rw [dif_neg h2] at hm; exact hp1_1 u hu hm
    have hp2_2 : ∀ u : Fin 6, u ≠ 0 → u ≠ 1 → xs i2 ∉ sb6 (p2 u) := fun u hu0 hu1 hm => by
      by_cases h2 : ∃ j : Fin 6, j ≠ 0 ∧ xs i2 ∈ sb6 (p1 j)
      · dsimp only [p2] at hm; rw [dif_pos h2, Equiv.trans_apply] at hm
        have h1 : Equiv.swap (1 : Fin 6) h2.choose 1 = h2.choose := Equiv.swap_apply_left _ _
        exact hu1 ((Equiv.swap (1 : Fin 6) h2.choose).injective ((p1.injective (huniq_sb6 i2 _ _ hm h2.choose_spec.2)).trans h1.symm))
      · dsimp only [p2] at hm; rw [dif_neg h2] at hm; exact h2 ⟨u, hu0, hm⟩
    intro j hj i hi0 hm
    have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
    have hj1 : j ≠ 1 := by rcases hj with rfl | rfl <;> decide
    have hj2 : j ≠ 2 := by rcases hj with rfl | rfl <;> decide
    have h123 : i = i1 ∨ i = i2 ∨ i = i3 := by
      have hlt : i.1 < 4 := by have := i.2; omega
      rcases (show i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases h123 with rfl | rfl | rfl
    · by_cases h3 : ∃ j' : Fin 6, j' ≠ 0 ∧ j' ≠ 1 ∧ xs i3 ∈ sb6 (p2 j')
      · dsimp only [p3] at hm; rw [dif_pos h3, Equiv.trans_apply] at hm
        have hsw0 : Equiv.swap (2 : Fin 6) h3.choose 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) h3.choose_spec.1.symm
        exact hp2_1 _ (fun h0 => hj0 ((Equiv.swap (2 : Fin 6) h3.choose).injective (h0.trans hsw0.symm))) hm
      · dsimp only [p3] at hm; rw [dif_neg h3] at hm; exact hp2_1 j hj0 hm
    · by_cases h3 : ∃ j' : Fin 6, j' ≠ 0 ∧ j' ≠ 1 ∧ xs i3 ∈ sb6 (p2 j')
      · dsimp only [p3] at hm; rw [dif_pos h3, Equiv.trans_apply] at hm
        have hsw0 : Equiv.swap (2 : Fin 6) h3.choose 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) h3.choose_spec.1.symm
        have hsw1 : Equiv.swap (2 : Fin 6) h3.choose 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) h3.choose_spec.2.1.symm
        exact hp2_2 _ (fun h0 => hj0 ((Equiv.swap (2 : Fin 6) h3.choose).injective (h0.trans hsw0.symm)))
          (fun h1 => hj1 ((Equiv.swap (2 : Fin 6) h3.choose).injective (h1.trans hsw1.symm))) hm
      · dsimp only [p3] at hm; rw [dif_neg h3] at hm; exact hp2_2 j hj0 hj1 hm
    · by_cases h3 : ∃ j' : Fin 6, j' ≠ 0 ∧ j' ≠ 1 ∧ xs i3 ∈ sb6 (p2 j')
      · dsimp only [p3] at hm; rw [dif_pos h3, Equiv.trans_apply] at hm
        have h2 : Equiv.swap (2 : Fin 6) h3.choose 2 = h3.choose := Equiv.swap_apply_left _ _
        exact hj2 ((Equiv.swap (2 : Fin 6) h3.choose).injective ((p2.injective (huniq_sb6 i3 _ _ hm h3.choose_spec.2.2)).trans h2.symm))
      · dsimp only [p3] at hm; rw [dif_neg h3] at hm; exact h3 ⟨j, hj0, hj1, hm⟩
  let ord : Fin 8 ≃ Fin 8 := mkOrd p3
  let need_i : Fin (P_hi.card + P_lo.card) → ℕ := fun i => (if i.1 = 0 then 4 else 5) - 2 * d3 (xs i)
  let forbid : Fin (P_hi.card + P_lo.card) → Finset (Fin 8) := fun i =>
    Finset.univ.filter fun t : Fin 8 => ∃ b : ↑L3, c3 b = ord t ∧ xs i ∈ b.1
  have hord_lt6 : ∀ j : Fin 6, ord ⟨j.1, by have := j.2; omega⟩ = ⟨(p_top ⟨(p3 j).1, by have := (p3 j).2; omega⟩).1, by have := (p_top ⟨(p3 j).1, by have := (p3 j).2; omega⟩).2; omega⟩ := fun j => by
    simp only [ord, mkOrd, liftPerm8, liftPerm7, Equiv.trans_apply, Equiv.coe_fn_mk, dif_pos (show j.1 < 7 by have := j.2; omega), dif_pos j.2]
  have hord_6 : ord ⟨6, by omega⟩ = ⟨(p_top ⟨6, by omega⟩).1, by have := (p_top ⟨6, by omega⟩).2; omega⟩ := by
    simp only [ord, mkOrd, liftPerm8, liftPerm7, Equiv.trans_apply, Equiv.coe_fn_mk, dif_pos (show 6 < 7 by omega), dif_neg (show ¬ (6 < 6) by omega)]
  have h45_nf : ∀ t : Fin 8, (t.1 = 4 ∨ t.1 = 5) → ∀ i, i.1 ≠ 0 → t ∉ forbid i := fun t ht i hi0 hm => by
    obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
    let j6 : Fin 6 := ⟨t.1, by omega⟩
    have hteq : t = ⟨j6.1, by have := j6.2; omega⟩ := Fin.ext rfl
    have he := (hsolo _).choose_spec.2.2.1 b (hb.trans (hteq ▸ hord_lt6 j6))
    exact hp3_unb45 j6 (by rcases ht with h | h; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)) i hi0 (by dsimp only [sb6, soloBlk]; rw [← he]; exact hxb)
  have h6_nf : ∀ i, d3 (xs i) = 0 → (⟨6, by omega⟩ : Fin 8) ∉ forbid i := fun i hd0 hm => by
    obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
    have he := (hsolo _).choose_spec.2.2.1 b (hb.trans hord_6)
    exact hptop_6_unb (xs i) (hxs_P i) hd0 (by dsimp only [soloBlk]; rw [← he]; exact hxb)
  let A_idx : Fin 8 → Finset (Fin (P_hi.card + P_lo.card)) := fun t =>
    if t.1 = 0 ∨ t.1 = 1 then Finset.univ.filter fun i => i.1 ≠ 0 ∧ t ∉ forbid i
    else if t.1 = 2 then Finset.univ.filter fun i => i.1 ≠ 0 ∧ (d3 (xs i) = 0 ∨ (d3 (xs i) = 1 ∧ ((0 : Fin 8) ∈ forbid i ∨ (1 : Fin 8) ∈ forbid i))) ∧ t ∉ forbid i
    else if t.1 = 3 then Finset.univ.filter fun i => i.1 ≠ 0 ∧ d3 (xs i) = 0 ∧ t ∉ forbid i
    else if t.1 = 4 then Finset.univ.filter fun i => i.1 = 1 ∨ i.1 = 2
    else if t.1 = 5 then Finset.univ.filter fun i => i.1 = 1 ∨ i.1 = 3
    else if t.1 = 6 then Finset.univ.filter fun i => (i.1 = 2 ∨ i.1 = 3) ∧ d3 (xs i) = 0
    else ∅
  let io : Fin 8 → Fin (P_hi.card + P_lo.card) → ℕ := fun _ i => 6 - 2 * d3 (xs i)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
    exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
      (fun t i hi b hb hmem => by
        have hnf : t ∉ forbid i := by
          dsimp only [A_idx] at hi; split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
          · exact (mem_filter.mp hi).2.2
          · exact (mem_filter.mp hi).2.2.2
          · exact (mem_filter.mp hi).2.2.2
          · exact h45_nf t (Or.inl ht4) i (by rcases (mem_filter.mp hi).2 with h | h <;> omega)
          · exact h45_nf t (Or.inr ht5) i (by rcases (mem_filter.mp hi).2 with h | h <;> omega)
          · have hteq : t = ⟨6, by omega⟩ := Fin.ext ht6; rw [hteq]; exact h6_nf i (mem_filter.mp hi).2.2
          · exact absurd hi (notMem_empty i)
        exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩))
      (fun t i hav hmem => by obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2; exact hav b hb hxb)
      (fun i => by
        by_cases hi0 : i.1 = 0
        · have hni : need_i i = 0 := by have : i = ⟨0, hm_pos⟩ := Fin.ext hi0; rw [this]; dsimp only [need_i]; simp only [↓reduceIte]; omega
          rw [hni]; exact Nat.zero_le _
        · have hd3_le1 := hxs_d3_gt0 i hi0
          have hforb6 : (Finset.univ.filter fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤ 1 := by
            by_contra hgt1
            have h2 : 2 ≤ (Finset.univ.filter fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card := by omega
            obtain ⟨S2, hS2sub, hS2c⟩ := Finset.exists_subset_card_eq h2
            obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp hS2c
            obtain ⟨b₁, hb1c, hxb1⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_self j₁ {j₂}))).2).2
            obtain ⟨b₂, hb2c, hxb2⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_of_mem (mem_singleton_self j₂)))).2).2
            have he1 := (hsolo _).choose_spec.2.2.1 b₁ (hb1c.trans (hord_lt6 j₁))
            have he2 := (hsolo _).choose_spec.2.2.1 b₂ (hb2c.trans (hord_lt6 j₂))
            exact hj12 (p3.injective (huniq_sb6 i (p3 j₁) (p3 j₂) (by dsimp only [sb6, soloBlk]; rw [← he1]; exact hxb1) (by dsimp only [sb6, soloBlk]; rw [← he2]; exact hxb2)))
          by_cases hd30 : d3 (xs i) = 0
          · have hni : need_i i = 5 := by dsimp only [need_i]; rw [if_neg hi0]; omega
            have hforb4 : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤ 1 := by
              have hle : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤
                  (Finset.univ.filter fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card :=
                Finset.card_le_card_of_injOn (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 6))
                  (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩) (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin 6 => z.1) h))
              omega
            let G4 : Finset (Fin 8) := (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∉ forbid i).image (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8))
            have hG4c : 3 ≤ G4.card := by
              dsimp only [G4]; rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8)) from fun a b h => Fin.ext (congrArg (fun z : Fin 8 => z.1) h))]
              have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) (p := fun j => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i)
              simp only [card_univ, Fintype.card_fin] at hsp; omega
            have hG4sub : G4 ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
              obtain ⟨j, hj, rfl⟩ := mem_image.mp ht; have hnf := (mem_filter.mp hj).2
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              by_cases h01 : j.1 = 0 ∨ j.1 = 1
              · dsimp only [A_idx]; rw [if_pos h01]; exact mem_filter.mpr ⟨mem_univ i, hi0, hnf⟩
              · by_cases h2 : j.1 = 2
                · dsimp only [A_idx]; rw [if_neg h01, if_pos h2]; exact mem_filter.mpr ⟨mem_univ i, hi0, Or.inl hd30, hnf⟩
                · have h3 : j.1 = 3 := by have := j.2; omega
                  dsimp only [A_idx]; rw [if_neg h01, if_neg h2, if_pos h3]; exact mem_filter.mpr ⟨mem_univ i, hi0, hd30, hnf⟩
            have hlt4 : ∀ t ∈ G4, t.1 < 4 := fun t ht => by obtain ⟨j, _, rfl⟩ := mem_image.mp ht; exact j.2
            have h123 : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
            obtain ⟨tX, tY, hXY, htX4, htY4, htXin, htYin⟩ : ∃ tX tY : Fin 8, tX ≠ tY ∧ 4 ≤ tX.1 ∧ 4 ≤ tY.1 ∧ i ∈ A_idx tX ∧ i ∈ A_idx tY := by
              rcases h123 with h1 | h2 | h3
              · refine ⟨⟨4, by omega⟩, ⟨5, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega, by simp, by simp, ?_, ?_⟩
                · dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inl h1⟩
                · dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inl h1⟩
              · refine ⟨⟨4, by omega⟩, ⟨6, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega, by simp, by simp, ?_, ?_⟩
                · dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inr h2⟩
                · dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inl h2, hd30⟩
              · refine ⟨⟨5, by omega⟩, ⟨6, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega, by simp, by simp, ?_, ?_⟩
                · dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inr h3⟩
                · dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inr h3, hd30⟩
            let T : Finset (Fin 8) := insert tX (insert tY G4)
            have hTc : 5 ≤ T.card := by
              rw [card_insert_of_notMem (by intro hm; rcases mem_insert.mp hm with h | h; exact hXY h; have := hlt4 _ h; omega),
                card_insert_of_notMem (fun hm => by have := hlt4 _ hm; omega)]; omega
            have hTsub : T ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
              rcases mem_insert.mp ht with rfl | ht
              · exact mem_filter.mpr ⟨mem_univ _, htXin⟩
              · rcases mem_insert.mp ht with rfl | ht
                · exact mem_filter.mpr ⟨mem_univ _, htYin⟩
                · exact hG4sub ht
            rw [hni]; exact hTc.trans (card_le_card hTsub)
          · have hd31 : d3 (xs i) = 1 := by omega
            have hni : need_i i = 3 := by dsimp only [need_i]; rw [if_neg hi0]; omega
            have hnot_both : ∀ a b : Fin 6, a ≠ b → (⟨a.1, by have := a.2; omega⟩ : Fin 8) ∈ forbid i → (⟨b.1, by have := b.2; omega⟩ : Fin 8) ∉ forbid i := by
              intro a b hab' ha hb
              have hsub : ({a, b} : Finset (Fin 6)) ⊆ Finset.univ.filter fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i := fun j hj => by
                rcases mem_insert.mp hj with rfl | hj
                · exact mem_filter.mpr ⟨mem_univ _, ha⟩
                · rw [mem_singleton.mp hj]; exact mem_filter.mpr ⟨mem_univ _, hb⟩
              have hc := (card_pair hab').symm.trans_le (card_le_card hsub); omega
            have h2_of_3 : ∃ tA tB : Fin 8, tA ≠ tB ∧ tA.1 ≤ 2 ∧ tB.1 ≤ 2 ∧ i ∈ A_idx tA ∧ i ∈ A_idx tB := by
              by_cases h0 : (0 : Fin 8) ∈ forbid i
              · have h1n : (1 : Fin 8) ∉ forbid i := hnot_both 0 1 (by decide) h0
                have h2n : (2 : Fin 8) ∉ forbid i := hnot_both 0 2 (by decide) h0
                refine ⟨1, 2, by decide, by simp, by simp, ?_, ?_⟩
                · dsimp only [A_idx]; rw [if_pos (Or.inr (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hi0, h1n⟩
                · dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]; exact mem_filter.mpr ⟨mem_univ i, hi0, Or.inr ⟨hd31, Or.inl h0⟩, h2n⟩
              · by_cases h1 : (1 : Fin 8) ∈ forbid i
                · have h2n : (2 : Fin 8) ∉ forbid i := hnot_both 1 2 (by decide) h1
                  refine ⟨0, 2, by decide, by simp, by simp, ?_, ?_⟩
                  · dsimp only [A_idx]; rw [if_pos (Or.inl (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hi0, h0⟩
                  · dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]; exact mem_filter.mpr ⟨mem_univ i, hi0, Or.inr ⟨hd31, Or.inr h1⟩, h2n⟩
                · refine ⟨0, 1, by decide, by simp, by simp, ?_, ?_⟩
                  · dsimp only [A_idx]; rw [if_pos (Or.inl (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hi0, h0⟩
                  · dsimp only [A_idx]; rw [if_pos (Or.inr (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hi0, h1⟩
            obtain ⟨tA, tB, hAB', htA2, htB2, htA_in, htB_in⟩ := h2_of_3
            obtain ⟨tX, htX4, htXin⟩ : ∃ tX : Fin 8, 4 ≤ tX.1 ∧ i ∈ A_idx tX := by
              have h123 : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
              rcases h123 with h1 | h2 | h3
              · refine ⟨⟨4, by omega⟩, by simp, ?_⟩; dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inl h1⟩
              · refine ⟨⟨4, by omega⟩, by simp, ?_⟩; dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inr h2⟩
              · refine ⟨⟨5, by omega⟩, by simp, ?_⟩; dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact mem_filter.mpr ⟨mem_univ i, Or.inr h3⟩
            let T3 : Finset (Fin 8) := {tA, tB, tX}
            have hT3c : T3.card = 3 := by
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hAB', fun h => by rw [h] at htA2; omega⟩),
                card_insert_of_notMem (by simp only [mem_singleton]; exact fun h => by rw [h] at htB2; omega), card_singleton]
            have hT3sub : T3 ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
              rcases mem_insert.mp ht with rfl | ht
              · exact mem_filter.mpr ⟨mem_univ _, htA_in⟩
              · rcases mem_insert.mp ht with rfl | ht
                · exact mem_filter.mpr ⟨mem_univ _, htB_in⟩
                · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨mem_univ _, htXin⟩
            rw [hni]; exact hT3c.symm.trans_le (card_le_card hT3sub))
      (fun t i hi => by
        have ht7 : t.1 < 7 := by by_contra hge; have h7 : t.1 = 7 := (by have := t.2; omega); dsimp only [A_idx] at hi; simp only [h7, (by decide : ¬ (7 = 0)), (by decide : ¬ (7 = 1)), (by decide : ¬ (7 = 2)), (by decide : ¬ (7 = 3)), (by decide : ¬ (7 = 4)), (by decide : ¬ (7 = 5)), (by decide : ¬ (7 = 6)), or_self, ↓reduceIte] at hi; exact notMem_empty i hi
        have hnf : t ∉ forbid i := by
          dsimp only [A_idx] at hi; split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
          · exact (mem_filter.mp hi).2.2
          · exact (mem_filter.mp hi).2.2.2
          · exact (mem_filter.mp hi).2.2.2
          · exact h45_nf t (Or.inl ht4) i (by rcases (mem_filter.mp hi).2 with h | h <;> omega)
          · exact h45_nf t (Or.inr ht5) i (by rcases (mem_filter.mp hi).2 with h | h <;> omega)
          · have hteq : t = ⟨6, by omega⟩ := Fin.ext ht6; rw [hteq]; exact h6_nf i (mem_filter.mp hi).2.2
          · exact absurd hi (notMem_empty i)
        have hord_lt7 : (ord t).1 < 7 := by
          by_cases ht6 : t.1 < 6
          · have hteq : t = ⟨(⟨t.1, ht6⟩ : Fin 6).1, by omega⟩ := Fin.ext rfl
            rw [hteq, hord_lt6 ⟨t.1, ht6⟩]; exact (p_top _).2
          · have hteq : t = ⟨6, by omega⟩ := Fin.ext (show t.1 = 6 by omega)
            rw [hteq, hord_6]; exact (p_top _).2
        let j : Fin 7 := ⟨(ord t).1, hord_lt7⟩
        have hjeq : ord t = ⟨j.1, by have := j.2; omega⟩ := Fin.ext rfl
        have hv : ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → xs i ∉ b.1 := fun b hb hm =>
          hnf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb.trans hjeq.symm, hm⟩⟩)
        have h12 : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        have ha := (havail_solo j (xs i) hv).1 (hxs_d4 i)
        have hd4i := hxs_d4 i; rw [hjeq]
        have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by dsimp only [io]; omega
        exact hle_io.trans ha)
      (fun t i hi => by
        have hAc3 : (A_idx t).card ≤ 3 := by
          have hsub : A_idx t ⊆ Finset.univ.erase ⟨0, hm_pos⟩ := fun j hj => by
            rw [mem_erase]; refine ⟨?_, mem_univ j⟩
            dsimp only [A_idx] at hj; split_ifs at hj
            · exact fun h => (mem_filter.mp hj).2.1 (by rw [h])
            · exact fun h => (mem_filter.mp hj).2.1 (by rw [h])
            · exact fun h => (mem_filter.mp hj).2.1 (by rw [h])
            · rcases (mem_filter.mp hj).2 with h1 | h1 <;> exact fun h => by rw [h] at h1; simp at h1
            · rcases (mem_filter.mp hj).2 with h1 | h1 <;> exact fun h => by rw [h] at h1; simp at h1
            · rcases (mem_filter.mp hj).2.1 with h1 | h1 <;> exact fun h => by rw [h] at h1; simp at h1
            · exact absurd hj (notMem_empty j)
          have hle := card_le_card hsub; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle; omega
        have hlt : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ t.1 := by
          have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 :=
            fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
          have hle := card_le_card hsub
          have hc : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ t.1 := by
            have hinj : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ (Finset.range t.1).card :=
              Finset.card_le_card_of_injOn (fun x : Fin 8 => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2) (fun a _ b _ h => Fin.ext h)
            rw [card_range] at hinj; exact hinj
          omega
        have hmin1 := Nat.min_le_left (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
        have hmin2 := Nat.min_le_right (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
        dsimp only [A_idx] at hi
        split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
        · have hi0 := (mem_filter.mp hi).2.1; have hd3_le1 := hxs_d3_gt0 i hi0
          dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_neg hi0] at hmin1 hmin2 ⊢; omega
        · have hi0 := (mem_filter.mp hi).2.1
          rcases (mem_filter.mp hi).2.2.1 with hd0 | ⟨hd1, h01f⟩
          · dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_neg hi0] at hmin1 hmin2 ⊢; omega
          · have hcnt1 : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ 1 := by
              rcases h01f with h0f | h1f
              · have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ {(1 : Fin 8)} := fun t' ht' => by
                  have hlt' := (mem_filter.mp ht').2.1; have hnf' := (mem_filter.mp ht').2.2
                  rw [mem_singleton]; apply Fin.ext; by_contra hne; exact hnf' ((Fin.ext (by change t'.1 = 0; omega) : t' = 0) ▸ h0f)
                exact (card_le_card hsub).trans (by simp)
              · have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ {(0 : Fin 8)} := fun t' ht' => by
                  have hlt' := (mem_filter.mp ht').2.1; have hnf' := (mem_filter.mp ht').2.2
                  rw [mem_singleton]; apply Fin.ext; by_contra hne; exact hnf' ((Fin.ext (by change t'.1 = 1; omega) : t' = 1) ▸ h1f)
                exact (card_le_card hsub).trans (by simp)
            dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_neg hi0] at hmin1 hmin2 ⊢; omega
        · have hi0 := (mem_filter.mp hi).2.1; have hd0 := (mem_filter.mp hi).2.2.1
          dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_neg hi0] at hmin1 hmin2 ⊢; omega
        · have h12 := (mem_filter.mp hi).2; have hi0 : i.1 ≠ 0 := by omega
          have hd3_le1 := hxs_d3_gt0 i hi0
          have hAc2 : (A_idx t).card ≤ 2 := by
            have hsub : A_idx t ⊆ {i1, i2} := fun j hj => by
              dsimp only [A_idx] at hj; rw [if_neg ht01, if_neg ht2, if_neg ht3, if_pos ht4] at hj
              rcases (mem_filter.mp hj).2 with h1 | h2
              · exact mem_insert_self _ _ |> fun hm => (Fin.ext h1 : j = i1) ▸ hm
              · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h2))
            exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
          dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_neg hi0] at hmin1 hmin2 ⊢; omega
        · have h13 := (mem_filter.mp hi).2; have hi0 : i.1 ≠ 0 := by omega
          have hd3_le1 := hxs_d3_gt0 i hi0
          have hAc2 : (A_idx t).card ≤ 2 := by
            have hsub : A_idx t ⊆ {i1, i3} := fun j hj => by
              dsimp only [A_idx] at hj; rw [if_neg ht01, if_neg ht2, if_neg ht3, if_neg ht4, if_pos ht5] at hj
              rcases (mem_filter.mp hj).2 with h1 | h3
              · exact mem_insert_self _ _ |> fun hm => (Fin.ext h1 : j = i1) ▸ hm
              · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h3))
            exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
          dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_neg hi0] at hmin1 hmin2 ⊢; omega
        · have h23 := (mem_filter.mp hi).2.1; have hd0 := (mem_filter.mp hi).2.2; have hi0 : i.1 ≠ 0 := by omega
          have hAc2 : (A_idx t).card ≤ 2 := by
            have hsub : A_idx t ⊆ {i2, i3} := fun j hj => by
              dsimp only [A_idx] at hj; rw [if_neg ht01, if_neg ht2, if_neg ht3, if_neg ht4, if_neg ht5, if_pos ht6] at hj
              rcases (mem_filter.mp hj).2.1 with h2 | h3
              · exact mem_insert_self _ _ |> fun hm => (Fin.ext h2 : j = i2) ▸ hm
              · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h3))
            exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
          dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_neg hi0] at hmin1 hmin2 ⊢; omega
        · exact absurd hi (notMem_empty i))
  refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
    (fun v hv => (hxs_ran v).mp (by rw [hPlo_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
    N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
  · have hc := hN0_cov ⟨0, hm_pos⟩
    let L2v := L.filter fun e => e.card = 2 ∧ xs ⟨0, hm_pos⟩ ∈ e
    have h12 : L2v.card + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
    have hc' : need_i ⟨0, hm_pos⟩ ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
    change L2v.card - (13 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
    have hd4i := hxs_d4 ⟨0, hm_pos⟩; dsimp only [need_i] at hc'; simp only [↓reduceIte] at hc'; omega
  · intro i hi
    have hc := hN0_cov i
    let L2v := L.filter fun e => e.card = 2 ∧ xs i ∈ e
    have h12 : L2v.card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
    have hc' : need_i i ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
    change L2v.card - (12 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    have hd4i := hxs_d4 i; dsimp only [need_i] at hc'; simp only [if_neg hi0] at hc'; omega

set_option maxHeartbeats 1200000 in
private lemma close_k8_clique_L4_P4_lo (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (mkL4 L).card = 7)
    (hinter4 : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, (a ∩ b).Nonempty)
    {b3a b3b : Block13} (hab : b3a ≠ b3b)
    (hb3a : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b : b3b ∈ L.filter fun b => b.card = 3)
    (hL3_sp : L.filter (fun b => 3 ≤ b.card) = mkL4 L ∪ {b3a, b3b})
    (hd3_eq : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsolo : ∀ t : Fin 7, ∃ blk : Block13, blk ∈ L.filter (fun b => 3 ≤ b.card) ∧
      (blk ∈ mkL4 L ∨ blk = b3a) ∧
      (∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → b.1 = blk) ∧
      (∃ b, b.1 = blk ∧ c3 b = ⟨t.1, by have := t.2; omega⟩))
    (hguard :
      ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∧
        38 ≤ ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card) ∨
      (∃ x : Fin 13, x ∈ b3a ∧ x ∈ b3b ∧ mkD4 L x = 2 ∧
        6 ≤ ∑ v ∈ b3a, mkD4 L v ∧ 6 ≤ ∑ v ∈ b3b, mkD4 L v ∧
        ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∨
          ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42)))
    (hP4 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card = 4)
    (hno2 : ¬ ∃ v ∈ Finset.univ.filter (fun v : Fin 13 => mkD4 L v ≤ 1), mkD3 L v = 2) : False := by
  have hguard_orig := hguard
  dsimp only [mkL4, mkD3, mkD4] at hn4 hinter4 hL3_sp hd3_eq hsolo hguard
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hc2_42 : ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card = 42 := by
    have heq : (L4.offDiag).filter (fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag := by
      ext p; simp only [mem_filter, and_iff_left_iff_imp]; intro hp
      exact hinter4 p.1 (mem_offDiag.mp hp).1 p.2 (mem_offDiag.mp hp).2.1
    rw [heq, Finset.offDiag_card, hn4]
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, _⟩ := hmag
  rw [hn4] at hmag_eq0
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card + 16 * 7 =
      78 + ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hP_card_le : 3 * W0.card + W1.card ≤ 4 := by omega
  have hP_eq_un : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_c : P.card = W0.card + W1.card := by rw [hP_eq_un, card_union_of_disjoint hdisjW]
  have hno_over_fn := no_over_n4_eq_7_n3_eq_2_k8 L hsize hlin hcov hb4 hn4 hab hb3a hb3b hd3_eq hguard_orig c3 hc3
  let soloBlk : Fin 7 → Block13 := fun t => (hsolo t).choose
  -- Notice: for EVERY `t : Fin 7`, `soloBlk t` is either a 4-block or `b3a`!
  -- And for ANY `v` with `d4 v = 1` not in `soloBlk t`, `avail(v, t) >= deg_L2(v) - 3` (by `avail_L2_ge_1blk_inter` if `soloBlk t ∈ L4`, or `card = 3` if `b3a`)!
  -- And for ANY `v` with `d4 v = 0` not in `soloBlk t`, `avail(v, t) >= deg_L2(v) - 4` (and `deg_L2(v) - 3` if `soloBlk t = b3a`)!
  have havail_solo : ∀ (t : Fin 7) (v : Fin 13), (∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → v ∉ b.1) →
      (d4 v = 1 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 3 ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → Disjoint e b.1).card) ∧
      (d4 v = 0 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (if soloBlk t = b3a then 3 else 4) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → Disjoint e b.1).card) := by
    intro t v hv
    obtain ⟨_, hblk_or, h1blk, ⟨b_wit, hbw_eq, hbw_c⟩⟩ := (hsolo t).choose_spec
    have hnot : v ∉ soloBlk t := by dsimp only [soloBlk]; rw [← hbw_eq]; exact hv b_wit hbw_c
    constructor
    · intro hd41
      rcases hblk_or with hblk4 | hblka
      · obtain ⟨bv, hbv⟩ := Finset.card_pos.mp (by dsimp only [d4] at hd41; omega : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card)
        obtain ⟨hbvL, hbv4, hvbv⟩ := mem_filter.mp hbv
        have hint := hinter4 (soloBlk t) hblk4 bv (mem_filter.mpr ⟨hbvL, hbv4⟩)
        have hav := avail_L2_ge_1blk_inter L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) bv h1blk hnot hbvL (by omega) hvbv hint
        have hbc := (mem_filter.mp hblk4).2
        rw [show (soloBlk t).card = 4 from hbc] at hav; exact hav
      · have hav := avail_L2_ge_1blk L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) h1blk hnot
        have hbc : (soloBlk t).card = 3 := by dsimp only [soloBlk]; rw [hblka]; exact (mem_filter.mp hb3a).2
        rw [hbc] at hav; exact hav
    · intro _
      have hav := avail_L2_ge_1blk L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) h1blk hnot
      by_cases ha : soloBlk t = b3a
      · rw [if_pos ha]
        have hbc : (soloBlk t).card = 3 := by rw [ha]; exact (mem_filter.mp hb3a).2
        rw [hbc] at hav; exact hav
      · rw [if_neg ha]
        have hbc : (soloBlk t).card = 4 := (mem_filter.mp (hblk_or.resolve_right ha)).2
        rw [hbc] at hav; exact hav
  -- Also distinct `t₁ ≠ t₂ : Fin 7` have distinct `soloBlk t₁ ≠ soloBlk t₂`!
  have hblk_inj : ∀ t₁ t₂ : Fin 7, soloBlk t₁ = soloBlk t₂ → t₁ = t₂ := fun t₁ t₂ heq => by
    obtain ⟨_, _, _, ⟨b1, h1eq, h1c⟩⟩ := (hsolo t₁).choose_spec
    obtain ⟨_, _, _, ⟨b2, h2eq, h2c⟩⟩ := (hsolo t₂).choose_spec
    have hbeq : b1 = b2 := Subtype.ext (h1eq.trans (heq.trans h2eq.symm))
    have hc : (⟨t₁.1, by have := t₁.2; omega⟩ : Fin 8) = ⟨t₂.1, by have := t₂.2; omega⟩ := by rw [← h1c, ← h2c, hbeq]
    exact Fin.ext (congrArg (fun z : Fin 8 => z.1) hc)
  -- Helper: put `b3a` (if present among `0..6`) at index `6` of `Fin 7`!
  let p_base : Fin 7 ≃ Fin 7 :=
    if h : ∃ t0 : Fin 7, soloBlk t0 = b3a then Equiv.swap (⟨6, by omega⟩ : Fin 7) h.choose else Equiv.refl (Fin 7)
  have hpbase_L4 : ∀ j : Fin 6, soloBlk (p_base ⟨j.1, by have := j.2; omega⟩) ∈ L4 := fun j => by
    have hspec := (hsolo (p_base ⟨j.1, by have := j.2; omega⟩)).choose_spec.2.1
    rcases hspec with h4 | ha
    · exact h4
    · exfalso
      have hex : ∃ t0 : Fin 7, soloBlk t0 = b3a := ⟨p_base ⟨j.1, by have := j.2; omega⟩, ha⟩
      have hp6 : p_base ⟨6, by omega⟩ = hex.choose := by dsimp only [p_base]; rw [dif_pos hex, Equiv.swap_apply_left]
      have heq := hblk_inj _ _ (ha.trans hex.choose_spec.symm)
      have hj6 := p_base.injective (heq.trans hp6.symm)
      have hv := congrArg Fin.val hj6; have := j.2; dsimp only at hv; omega
  have hpbase_b3a : ∀ t : Fin 7, soloBlk t = b3a → p_base ⟨6, by omega⟩ = t := fun t ht => by
    have hex : ∃ t0 : Fin 7, soloBlk t0 = b3a := ⟨t, ht⟩
    dsimp only [p_base]; rw [dif_pos hex, Equiv.swap_apply_left]; exact hblk_inj _ _ (hex.choose_spec.trans ht.symm)
  have hP4 : P.card = 4 := hP4
  have hex2 : ¬ ∃ v ∈ P, d3 v = 2 := hno2
  have hw0_0 : W0.card = 0 := by omega
  have hP_eq : P = W1 := by
    ext v; simp only [P, W1, mem_filter, mem_univ, true_and]
    constructor
    · intro hle
      have hne0 : d4 v ≠ 0 := fun h0 => by
        have : 0 < W0.card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩; omega
      omega
    · intro h1; omega
  have hP4 : P.card = 4 := by omega
  have hk4_0 : (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card = 0 := by omega
  have hd4_le3 : ∀ v : Fin 13, d4 v ≤ 3 := fun v => by
    by_contra hgt
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change _ + 3 * d4 v + 2 * d3 v = 12 at h12
    have h4 : d4 v = 4 := by omega
    have : 0 < (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4⟩⟩; omega
  have hblk_P_le1 : ∀ b ∈ L4, (b ∩ P).card ≤ 1 := fun b hb => by
    by_contra hgt1
    have h2 : 2 ≤ (b ∩ P).card := by omega
    have hsum : ∑ v ∈ b, (d4 v - 1) = 6 := by
      have hdisj : (b : Set (Fin 13)).PairwiseDisjoint (fun v => (L4.erase b).filter fun a => v ∈ a) :=
        fun x hx y hy hxy => by
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a hax hay
          have haL : a ∈ L := (mem_filter.mp (mem_erase.mp (mem_filter.mp hax).1).2).1
          have hne : a ≠ b := (mem_erase.mp (mem_filter.mp hax).1).1
          have hsub : ({x, y} : Block13) ⊆ a ∩ b := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
          have hc := (card_pair hxy).symm.trans_le (card_le_card hsub)
          have hl := hlin a haL b (mem_filter.mp hb).1 hne; omega
      have hun : b.biUnion (fun v => (L4.erase b).filter fun a => v ∈ a) = L4.erase b := by
        ext a; rw [mem_biUnion]; constructor
        · rintro ⟨_, _, ha⟩; exact (mem_filter.mp ha).1
        · intro ha
          obtain ⟨v, hv⟩ := hinter4 a (mem_erase.mp ha).2 b hb
          exact ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨ha, (mem_inter.mp hv).1⟩⟩
      have hc := card_biUnion hdisj; rw [hun, card_erase_of_mem hb, hn4] at hc
      have hterm : ∀ v ∈ b, ((L4.erase b).filter fun a => v ∈ a).card = d4 v - 1 := fun v hv => by
        have heq : (L4.erase b).filter (fun a => v ∈ a) = (L.filter fun a => a.card = 4 ∧ v ∈ a).erase b := by
          ext a; simp only [L4, mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hv⟩)]
      rw [sum_congr rfl hterm] at hc; omega
    have hsp := sum_filter_add_sum_filter_not b (fun v => v ∈ P) (fun v => d4 v - 1)
    have hpart1 : ∑ v ∈ b.filter (fun v => v ∈ P), (d4 v - 1) = 0 :=
      sum_eq_zero fun v hv => by have : d4 v ≤ 1 := (mem_filter.mp (mem_filter.mp hv).2).2; omega
    have hpart2 : ∑ v ∈ b.filter (fun v => v ∉ P), (d4 v - 1) ≤ 2 * (b.filter fun v => v ∉ P).card := by
      calc ∑ v ∈ b.filter (fun v => v ∉ P), (d4 v - 1)
          ≤ ∑ _v ∈ b.filter (fun v => v ∉ P), 2 := sum_le_sum fun v _ => by have := hd4_le3 v; omega
        _ = 2 * (b.filter fun v => v ∉ P).card := by rw [sum_const, smul_eq_mul]; omega
    have hfc : (b.filter fun v => v ∈ P).card + (b.filter fun v => v ∉ P).card = 4 := by
      rw [card_filter_add_card_filter_not, (mem_filter.mp hb).2]
    have hfeq : b.filter (fun v => v ∈ P) = b ∩ P := by ext v; simp [mem_filter, mem_inter]
    rw [hfeq] at hfc; omega
  -- Refine `p_base` into `p_top : Fin 7 ≃ Fin 7` so `p_top 6` is either `b3a` OR a 4-block DISJOINT from `P`!
  have hp_top_ex : ∃ p_top : Fin 7 ≃ Fin 7,
      (∀ j : Fin 6, soloBlk (p_top ⟨j.1, by have := j.2; omega⟩) ∈ L4) ∧
      (∀ v ∈ P, d3 v = 0 → v ∉ soloBlk (p_top ⟨6, by omega⟩)) := by
    by_cases hb3a_in : ∃ t0 : Fin 7, soloBlk t0 = b3a
    · refine ⟨p_base, hpbase_L4, fun v _ hd0 hvm => ?_⟩
      obtain ⟨t0, ht0⟩ := hb3a_in
      rw [hpbase_b3a t0 ht0, ht0] at hvm
      have : 1 ≤ d3 v := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card; rw [hd3_eq v, if_pos hvm]; omega
      omega
    · have hallL4 : ∀ t : Fin 7, soloBlk t ∈ L4 := fun t => (hsolo t).choose_spec.2.1.resolve_right (fun h => hb3a_in ⟨t, h⟩)
      have hex_free : ∃ tfree : Fin 7, Disjoint (soloBlk tfree) P := by
        by_contra hno; push Not at hno
        let φ : Fin 7 → Fin 13 := fun t => (Finset.not_disjoint_iff.mp (hno t)).choose
        have hφ_mem : ∀ t ∈ (Finset.univ : Finset (Fin 7)), φ t ∈ P := fun t _ => (Finset.not_disjoint_iff.mp (hno t)).choose_spec.2
        have hφ_inj : Set.InjOn φ ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)) := fun t₁ _ t₂ _ heq => by
          dsimp only [φ] at heq
          set v := (Finset.not_disjoint_iff.mp (hno t₁)).choose
          have hvP : v ∈ P := (Finset.not_disjoint_iff.mp (hno t₁)).choose_spec.2
          have hv1 : v ∈ soloBlk t₁ := (Finset.not_disjoint_iff.mp (hno t₁)).choose_spec.1
          have hv2 : v ∈ soloBlk t₂ := by rw [heq]; exact (Finset.not_disjoint_iff.mp (hno t₂)).choose_spec.1
          have hdv1 : d4 v = 1 := (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hvP)).2
          have hbeq : soloBlk t₁ = soloBlk t₂ := by
            by_contra hne
            have hsub : ({soloBlk t₁, soloBlk t₂} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ v ∈ b := fun b hb => by
              rcases mem_insert.mp hb with rfl | hb
              · exact mem_filter.mpr ⟨(mem_filter.mp (hallL4 t₁)).1, (mem_filter.mp (hallL4 t₁)).2, hv1⟩
              · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨(mem_filter.mp (hallL4 t₂)).1, (mem_filter.mp (hallL4 t₂)).2, hv2⟩
            have hc := (card_pair hne).symm.trans_le (card_le_card hsub); dsimp only [d4] at hdv1; omega
          exact hblk_inj t₁ t₂ hbeq
        have hle := Finset.card_le_card_of_injOn φ hφ_mem hφ_inj; rw [card_univ, Fintype.card_fin, hP4] at hle; omega
      obtain ⟨tfree, htfree⟩ := hex_free
      refine ⟨Equiv.swap (⟨6, by omega⟩ : Fin 7) tfree, fun j => hallL4 _, fun v hvP _ hvm => ?_⟩
      rw [Equiv.swap_apply_left] at hvm; exact Finset.disjoint_left.mp htfree hvm hvP
  obtain ⟨p_top, hptop_L4, hptop_6_unb⟩ := hp_top_ex
  let sb6 : Fin 6 → Block13 := fun j => soloBlk (p_top ⟨j.1, by have := j.2; omega⟩)
  have hsb6_L4 : ∀ j : Fin 6, sb6 j ∈ L4 := hptop_L4
  have hsb6_inj : Function.Injective sb6 := fun a b h => Fin.ext (congrArg (fun z : Fin 7 => z.1) (p_top.injective (hblk_inj _ _ h)))
  -- At most ONE vertex of `P` is NOT covered by `sb6 '' Fin 6`!
  have hout_le1 : (P.filter fun v => ¬ ∃ j : Fin 6, v ∈ sb6 j).card ≤ 1 := by
    let I6 : Finset Block13 := Finset.univ.image sb6
    have hI6_sub : I6 ⊆ L4 := fun b hb => by obtain ⟨j, _, rfl⟩ := mem_image.mp hb; exact hsb6_L4 j
    have hI6_c : I6.card = 6 := by dsimp only [I6]; rw [Finset.card_image_of_injOn (fun a _ b _ h => hsb6_inj h), card_univ, Fintype.card_fin]
    by_contra hgt1
    have h2 : 2 ≤ (P.filter fun v => ¬ ∃ j : Fin 6, v ∈ sb6 j).card := by omega
    obtain ⟨Q2, hQ2sub, hQ2c⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨v₁, v₂, hv12, rfl⟩ := Finset.card_eq_two.mp hQ2c
    have hv1 := mem_filter.mp (hQ2sub (mem_insert_self v₁ {v₂}))
    have hv2 := mem_filter.mp (hQ2sub (mem_insert_of_mem (mem_singleton_self v₂)))
    have hd1 : d4 v₁ = 1 := (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hv1.1)).2
    have hd2 : d4 v₂ = 1 := (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hv2.1)).2
    obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by omega : 0 < d4 v₁)
    obtain ⟨b2, hb2⟩ := Finset.card_pos.mp (by omega : 0 < d4 v₂)
    have hb1L4 : b1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp hb1).1, (mem_filter.mp hb1).2.1⟩
    have hb2L4 : b2 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp hb2).1, (mem_filter.mp hb2).2.1⟩
    have hb1n : b1 ∉ I6 := fun hm => by obtain ⟨j, _, hjeq⟩ := mem_image.mp hm; exact hv1.2 ⟨j, hjeq.symm ▸ (mem_filter.mp hb1).2.2⟩
    have hb2n : b2 ∉ I6 := fun hm => by obtain ⟨j, _, hjeq⟩ := mem_image.mp hm; exact hv2.2 ⟨j, hjeq.symm ▸ (mem_filter.mp hb2).2.2⟩
    have hsd : (L4 \ I6).card = 1 := by rw [card_sdiff_of_subset hI6_sub, hn4, hI6_c]
    obtain ⟨b0, hb0eq⟩ := Finset.card_eq_one.mp hsd
    have h1eq : b1 = b0 := mem_singleton.mp (hb0eq ▸ mem_sdiff.mpr ⟨hb1L4, hb1n⟩)
    have h2eq : b2 = b0 := mem_singleton.mp (hb0eq ▸ mem_sdiff.mpr ⟨hb2L4, hb2n⟩)
    have hsub : ({v₁, v₂} : Block13) ⊆ b0 ∩ P := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨h1eq ▸ (mem_filter.mp hb1).2.2, hv1.1⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h2eq ▸ (mem_filter.mp hb2).2.2, hv2.1⟩
    have hc := (card_pair hv12).symm.trans_le (card_le_card hsub)
    have hle1 := hblk_P_le1 b0 (h1eq ▸ hb1L4); omega
  -- Helper: lift `p6 : Fin 6 ≃ Fin 6` on top of `p_top` to `Fin 8 ≃ Fin 8`!
  let mkOrd : (Fin 6 ≃ Fin 6) → (Fin 8 ≃ Fin 8) := fun p6 =>
    liftPerm8 (by omega) ((liftPerm7 (by omega) p6).trans p_top)
  -- Split on whether `∃ v ∈ P, d3 v = 2`!
  have hall_d3_le1 : ∀ v ∈ P, d3 v ≤ 1 := fun v hv => by
    have hne2 : d3 v ≠ 2 := fun h2 => hex2 ⟨v, hv, h2⟩
    have hle2 : d3 v ≤ 2 := by change (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 2; rw [hd3_eq v]; split_ifs <;> omega
    omega
  let P_out := P.filter fun v => ¬ ∃ j : Fin 6, v ∈ sb6 j
  let P_in := P \ P_out
  have hPout_disj : Disjoint P_out P_in := disjoint_sdiff_self_right
  have hPout_un : P_out ∪ P_in = P := union_sdiff_of_subset (filter_subset _ _)
  obtain ⟨xs, hxs_inj, hxs_ran, hxs_out, _⟩ := enum_partition_2 P_out P_in hPout_disj
  have hm_eq : P_out.card + P_in.card = 4 := by rw [← card_union_of_disjoint hPout_disj, hPout_un, hP4]
  have hm_pos : 0 < P_out.card + P_in.card := by omega
  have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hPout_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
  have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hxs_P i)).2
  have hxs_d3_le1 : ∀ i, d3 (xs i) ≤ 1 := fun i => hall_d3_le1 (xs i) (hxs_P i)
  have hxs_in_sb6 : ∀ i, i.1 ≠ 0 → ∃ j : Fin 6, xs i ∈ sb6 j := fun i hi0 => by
    have hnout : xs i ∉ P_out := fun hm => by have := (hxs_out i).mp hm; dsimp only [P_out] at this; omega
    by_contra hno; exact hnout (mem_filter.mpr ⟨hxs_P i, hno⟩)
  let i0 : Fin (P_out.card + P_in.card) := ⟨0, hm_pos⟩
  let i1 : Fin (P_out.card + P_in.card) := ⟨1, by omega⟩
  let i2 : Fin (P_out.card + P_in.card) := ⟨2, by omega⟩
  let i3 : Fin (P_out.card + P_in.card) := ⟨3, by omega⟩
  let j1 : Fin 6 := (hxs_in_sb6 i1 (by dsimp only [i1]; omega)).choose
  let j2 : Fin 6 := (hxs_in_sb6 i2 (by dsimp only [i2]; omega)).choose
  let j3 : Fin 6 := (hxs_in_sb6 i3 (by dsimp only [i3]; omega)).choose
  have hj1_in : xs i1 ∈ sb6 j1 := (hxs_in_sb6 i1 (by dsimp only [i1]; omega)).choose_spec
  have hj2_in : xs i2 ∈ sb6 j2 := (hxs_in_sb6 i2 (by dsimp only [i2]; omega)).choose_spec
  have hj3_in : xs i3 ∈ sb6 j3 := (hxs_in_sb6 i3 (by dsimp only [i3]; omega)).choose_spec
  have hsb6_disj_P : ∀ i₁ i₂ j, xs i₁ ∈ sb6 j → xs i₂ ∈ sb6 j → i₁ = i₂ := fun i₁ i₂ j h1 h2 => by
    by_contra hne
    have hsub : ({xs i₁, xs i₂} : Block13) ⊆ sb6 j ∩ P := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨h1, hxs_P i₁⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h2, hxs_P i₂⟩
    have hc := (card_pair (fun h => hne (hxs_inj h))).symm.trans_le (card_le_card hsub)
    have hle1 := hblk_P_le1 (sb6 j) (hsb6_L4 j); omega
  have huniq_sb6 : ∀ i j₁ j₂, xs i ∈ sb6 j₁ → xs i ∈ sb6 j₂ → j₁ = j₂ := fun i j₁ j₂ h1 h2 => by
    by_contra hne
    have hsub : ({sb6 j₁, sb6 j₂} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i ∈ b := fun b hb => by
      rcases mem_insert.mp hb with rfl | hb
      · exact mem_filter.mpr ⟨(mem_filter.mp (hsb6_L4 j₁)).1, (mem_filter.mp (hsb6_L4 j₁)).2, h1⟩
      · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨(mem_filter.mp (hsb6_L4 j₂)).1, (mem_filter.mp (hsb6_L4 j₂)).2, h2⟩
    have hc := (card_pair (fun h => hne (hsb6_inj h))).symm.trans_le (card_le_card hsub)
    have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
  have hp6_ex : ∃ p6 : Fin 6 ≃ Fin 6, p6 0 = j1 ∧ p6 1 = j2 ∧ p6 2 = j3 ∧ (∀ j : Fin 6, j ≠ 3 → xs i0 ∉ sb6 (p6 j)) := by
    by_cases h0 : ∃ j0 : Fin 6, xs i0 ∈ sb6 j0
    · obtain ⟨j0, hj0_in⟩ := h0
      let f4 : Fin 4 → Fin 6 := fun u => if u.1 = 0 then j1 else if u.1 = 1 then j2 else if u.1 = 2 then j3 else j0
      have hf4_inj : Function.Injective f4 := fun a b h => by
        fin_cases a <;> fin_cases b <;> simp [f4] at h <;> try rfl
        all_goals exfalso
        · exact (show i1 ≠ i2 by intro he; have := congrArg Fin.val he; dsimp only [i1, i2] at this; omega) (hsb6_disj_P i1 i2 j1 hj1_in (h ▸ hj2_in))
        · exact (show i1 ≠ i3 by intro he; have := congrArg Fin.val he; dsimp only [i1, i3] at this; omega) (hsb6_disj_P i1 i3 j1 hj1_in (h ▸ hj3_in))
        · exact (show i1 ≠ i0 by intro he; have := congrArg Fin.val he; dsimp only [i1, i0] at this; omega) (hsb6_disj_P i1 i0 j1 hj1_in (h ▸ hj0_in))
        · exact (show i2 ≠ i1 by intro he; have := congrArg Fin.val he; dsimp only [i2, i1] at this; omega) (hsb6_disj_P i2 i1 j2 hj2_in (h ▸ hj1_in))
        · exact (show i2 ≠ i3 by intro he; have := congrArg Fin.val he; dsimp only [i2, i3] at this; omega) (hsb6_disj_P i2 i3 j2 hj2_in (h ▸ hj3_in))
        · exact (show i2 ≠ i0 by intro he; have := congrArg Fin.val he; dsimp only [i2, i0] at this; omega) (hsb6_disj_P i2 i0 j2 hj2_in (h ▸ hj0_in))
        · exact (show i3 ≠ i1 by intro he; have := congrArg Fin.val he; dsimp only [i3, i1] at this; omega) (hsb6_disj_P i3 i1 j3 hj3_in (h ▸ hj1_in))
        · exact (show i3 ≠ i2 by intro he; have := congrArg Fin.val he; dsimp only [i3, i2] at this; omega) (hsb6_disj_P i3 i2 j3 hj3_in (h ▸ hj2_in))
        · exact (show i3 ≠ i0 by intro he; have := congrArg Fin.val he; dsimp only [i3, i0] at this; omega) (hsb6_disj_P i3 i0 j3 hj3_in (h ▸ hj0_in))
        · exact (show i0 ≠ i1 by intro he; have := congrArg Fin.val he; dsimp only [i0, i1] at this; omega) (hsb6_disj_P i0 i1 j0 hj0_in (h ▸ hj1_in))
        · exact (show i0 ≠ i2 by intro he; have := congrArg Fin.val he; dsimp only [i0, i2] at this; omega) (hsb6_disj_P i0 i2 j0 hj0_in (h ▸ hj2_in))
        · exact (show i0 ≠ i3 by intro he; have := congrArg Fin.val he; dsimp only [i0, i3] at this; omega) (hsb6_disj_P i0 i3 j0 hj0_in (h ▸ hj3_in))
      obtain ⟨p6, hp6⟩ := exists_perm_of_inj (by omega : 4 ≤ 6) f4 hf4_inj
      refine ⟨p6, hp6 0, hp6 1, hp6 2, fun j hj hm => hj (p6.injective ((huniq_sb6 i0 _ _ hm hj0_in).trans (hp6 3).symm))⟩
    · let f3 : Fin 3 → Fin 6 := fun u => if u.1 = 0 then j1 else if u.1 = 1 then j2 else j3
      have hf3_inj : Function.Injective f3 := fun a b h => by
        fin_cases a <;> fin_cases b <;> simp [f3] at h <;> try rfl
        all_goals exfalso
        · exact (show i1 ≠ i2 by intro he; have := congrArg Fin.val he; dsimp only [i1, i2] at this; omega) (hsb6_disj_P i1 i2 j1 hj1_in (h ▸ hj2_in))
        · exact (show i1 ≠ i3 by intro he; have := congrArg Fin.val he; dsimp only [i1, i3] at this; omega) (hsb6_disj_P i1 i3 j1 hj1_in (h ▸ hj3_in))
        · exact (show i2 ≠ i1 by intro he; have := congrArg Fin.val he; dsimp only [i2, i1] at this; omega) (hsb6_disj_P i2 i1 j2 hj2_in (h ▸ hj1_in))
        · exact (show i2 ≠ i3 by intro he; have := congrArg Fin.val he; dsimp only [i2, i3] at this; omega) (hsb6_disj_P i2 i3 j2 hj2_in (h ▸ hj3_in))
        · exact (show i3 ≠ i1 by intro he; have := congrArg Fin.val he; dsimp only [i3, i1] at this; omega) (hsb6_disj_P i3 i1 j3 hj3_in (h ▸ hj1_in))
        · exact (show i3 ≠ i2 by intro he; have := congrArg Fin.val he; dsimp only [i3, i2] at this; omega) (hsb6_disj_P i3 i2 j3 hj3_in (h ▸ hj2_in))
      obtain ⟨p6, hp6⟩ := exists_perm_of_inj (by omega : 3 ≤ 6) f3 hf3_inj
      exact ⟨p6, hp6 0, hp6 1, hp6 2, fun j _ hm => h0 ⟨p6 j, hm⟩⟩
  obtain ⟨p6, hp6_0, hp6_1, hp6_2, hp6_i0⟩ := hp6_ex
  let ord : Fin 8 ≃ Fin 8 := mkOrd p6
  let need_i : Fin (P_out.card + P_in.card) → ℕ := fun i => (if i.1 = 0 then 4 else 5) - 2 * d3 (xs i)
  let forbid : Fin (P_out.card + P_in.card) → Finset (Fin 8) := fun i =>
    Finset.univ.filter fun t : Fin 8 => ∃ b : ↑L3, c3 b = ord t ∧ xs i ∈ b.1
  have hord_lt6 : ∀ j : Fin 6, ord ⟨j.1, by have := j.2; omega⟩ = ⟨(p_top ⟨(p6 j).1, by have := (p6 j).2; omega⟩).1, by have := (p_top ⟨(p6 j).1, by have := (p6 j).2; omega⟩).2; omega⟩ := fun j => by
    simp only [ord, mkOrd, liftPerm8, liftPerm7, Equiv.trans_apply, Equiv.coe_fn_mk, dif_pos (show j.1 < 7 by have := j.2; omega), dif_pos j.2]
  have hord_6 : ord ⟨6, by omega⟩ = ⟨(p_top ⟨6, by omega⟩).1, by have := (p_top ⟨6, by omega⟩).2; omega⟩ := by
    simp only [ord, mkOrd, liftPerm8, liftPerm7, Equiv.trans_apply, Equiv.coe_fn_mk, dif_pos (show 6 < 7 by omega), dif_neg (show ¬ (6 < 6) by omega)]
  have hforb_0_i1 : (0 : Fin 8) ∈ forbid i1 := by
    obtain ⟨_, _, _, ⟨bw, hbw_eq, hbw_c⟩⟩ := (hsolo (p_top ⟨j1.1, by have := j1.2; omega⟩)).choose_spec
    refine mem_filter.mpr ⟨mem_univ _, ⟨bw, ?_, by rw [hbw_eq]; exact hj1_in⟩⟩
    have h0 : ord 0 = ⟨(p_top ⟨j1.1, by have := j1.2; omega⟩).1, by have := (p_top ⟨j1.1, by have := j1.2; omega⟩).2; omega⟩ := Fin.ext ((congrArg Fin.val (hord_lt6 0)).trans (congrArg (fun u : Fin 6 => (p_top ⟨u.1, by have := u.2; omega⟩).1) hp6_0)); exact hbw_c.trans h0.symm
  have hforb_1_i2 : (1 : Fin 8) ∈ forbid i2 := by
    obtain ⟨_, _, _, ⟨bw, hbw_eq, hbw_c⟩⟩ := (hsolo (p_top ⟨j2.1, by have := j2.2; omega⟩)).choose_spec
    refine mem_filter.mpr ⟨mem_univ _, ⟨bw, ?_, by rw [hbw_eq]; exact hj2_in⟩⟩
    have h1 : ord 1 = ⟨(p_top ⟨j2.1, by have := j2.2; omega⟩).1, by have := (p_top ⟨j2.1, by have := j2.2; omega⟩).2; omega⟩ := Fin.ext ((congrArg Fin.val (hord_lt6 1)).trans (congrArg (fun u : Fin 6 => (p_top ⟨u.1, by have := u.2; omega⟩).1) hp6_1)); exact hbw_c.trans h1.symm
  have hforb_2_i3 : (2 : Fin 8) ∈ forbid i3 := by
    obtain ⟨_, _, _, ⟨bw, hbw_eq, hbw_c⟩⟩ := (hsolo (p_top ⟨j3.1, by have := j3.2; omega⟩)).choose_spec
    refine mem_filter.mpr ⟨mem_univ _, ⟨bw, ?_, by rw [hbw_eq]; exact hj3_in⟩⟩
    have h2 : ord 2 = ⟨(p_top ⟨j3.1, by have := j3.2; omega⟩).1, by have := (p_top ⟨j3.1, by have := j3.2; omega⟩).2; omega⟩ := Fin.ext ((congrArg Fin.val (hord_lt6 2)).trans (congrArg (fun u : Fin 6 => (p_top ⟨u.1, by have := u.2; omega⟩).1) hp6_2)); exact hbw_c.trans h2.symm
  have hunb_6 : ∀ i, d3 (xs i) = 0 → (⟨6, by omega⟩ : Fin 8) ∉ forbid i := fun i hd0 hm => by
    obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
    have he := (hsolo _).choose_spec.2.2.1 b (hb.trans hord_6)
    exact hptop_6_unb (xs i) (hxs_P i) hd0 (by dsimp only [soloBlk]; rw [← he]; exact hxb)
  have hunb_lt6 : ∀ (j : Fin 6) (i : Fin (P_out.card + P_in.card)),
      ((i.1 = 0 ∧ j.1 ≠ 3) ∨ (i.1 = 1 ∧ j.1 ≠ 0) ∨ (i.1 = 2 ∧ j.1 ≠ 1) ∨ (i.1 = 3 ∧ j.1 ≠ 2)) →
      (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∉ forbid i := fun j i hcond hm => by
    obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
    have he := (hsolo _).choose_spec.2.2.1 b (hb.trans (hord_lt6 j))
    have hmem : xs i ∈ sb6 (p6 j) := by dsimp only [sb6, soloBlk]; rw [← he]; exact hxb
    rcases hcond with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have : i = i0 := Fin.ext hi; rw [this] at hmem; exact hp6_i0 j (fun h => hj (congrArg Fin.val h)) hmem
    · have : i = i1 := Fin.ext hi; rw [this] at hmem; exact hj (congrArg Fin.val (p6.injective ((huniq_sb6 i1 _ _ hmem hj1_in).trans hp6_0.symm)))
    · have : i = i2 := Fin.ext hi; rw [this] at hmem; exact hj (congrArg Fin.val (p6.injective ((huniq_sb6 i2 _ _ hmem hj2_in).trans hp6_1.symm)))
    · have : i = i3 := Fin.ext hi; rw [this] at hmem; exact hj (congrArg Fin.val (p6.injective ((huniq_sb6 i3 _ _ hmem hj3_in).trans hp6_2.symm)))
  -- Exact Case A/B/C/D `A_idx` on `0..6`!
  let A_idx : Fin 8 → Finset (Fin (P_out.card + P_in.card)) := fun t =>
    if t.1 = 0 then {i0, i2, i3}
    else if t.1 = 1 then {i0, i1, i3}
    else if t.1 = 2 then Finset.univ.filter fun i => (i.1 = 0 ∧ d3 (xs i) = 0) ∨ i.1 = 1 ∨ i.1 = 2
    else if t.1 = 3 then
      if d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1 then {i1, i2}
      else Finset.univ.filter fun i => i.1 ≠ 0 ∧ d3 (xs i) = 0
    else if t.1 = 4 then
      if d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1 then
        Finset.univ.filter fun i => i.1 = 3 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)
      else Finset.univ.filter fun i => i.1 ≠ 0 ∧ d3 (xs i) = 0
    else if t.1 = 5 then
      if d3 (xs i3) = 0 then {i1, i2}
      else if d3 (xs i2) = 0 then {i1, i3}
      else if d3 (xs i1) = 0 then {i2, i3}
      else ∅
    else if t.1 = 6 then
      if d3 (xs i3) = 0 then Finset.univ.filter fun i => i.1 = 3 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)
      else if d3 (xs i2) = 0 then Finset.univ.filter fun i => i.1 = 2 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)
      else if d3 (xs i1) = 0 then Finset.univ.filter fun i => i.1 = 1 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)
      else ∅
    else ∅
  let io : Fin 8 → Fin (P_out.card + P_in.card) → ℕ := fun _ i => 6 - 2 * d3 (xs i)
  have hA_unb : ∀ t : Fin 8, ∀ i ∈ A_idx t, t ∉ forbid i := fun t i hi => by
    dsimp only [A_idx] at hi
    by_cases ht0 : t.1 = 0
    · rw [if_pos ht0] at hi
      have hteq : t = ⟨(0 : Fin 6).1, by omega⟩ := Fin.ext ht0; rw [hteq]
      apply hunb_lt6 0 i; simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [i0, i2, i3]
    · rw [if_neg ht0] at hi
      by_cases ht1 : t.1 = 1
      · rw [if_pos ht1] at hi
        have hteq : t = ⟨(1 : Fin 6).1, by omega⟩ := Fin.ext ht1; rw [hteq]
        apply hunb_lt6 1 i; simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [i0, i1, i3]
      · rw [if_neg ht1] at hi
        by_cases ht2 : t.1 = 2
        · rw [if_pos ht2] at hi
          have hteq : t = ⟨(2 : Fin 6).1, by omega⟩ := Fin.ext ht2; rw [hteq]
          apply hunb_lt6 2 i; rcases (mem_filter.mp hi).2 with ⟨h, _⟩ | h | h <;> simp [h]
        · rw [if_neg ht2] at hi
          by_cases ht3 : t.1 = 3
          · rw [if_pos ht3] at hi
            have hteq : t = ⟨(3 : Fin 6).1, by omega⟩ := Fin.ext ht3; rw [hteq]
            apply hunb_lt6 3 i
            by_cases hD3 : d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1
            · rw [if_pos hD3] at hi; simp only [mem_insert, mem_singleton] at hi
              rcases hi with rfl | rfl <;> simp [i1, i2]
            · rw [if_neg hD3] at hi; have hi0 := (mem_filter.mp hi).2.1; have := i.2
              rcases (show i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 by omega) with h | h | h <;> simp [h]
          · rw [if_neg ht3] at hi
            by_cases ht4 : t.1 = 4
            · rw [if_pos ht4] at hi
              have hteq : t = ⟨(4 : Fin 6).1, by omega⟩ := Fin.ext ht4; rw [hteq]
              apply hunb_lt6 4 i
              by_cases hD4 : d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1
              · rw [if_pos hD4] at hi; rcases (mem_filter.mp hi).2 with h | ⟨h, _⟩ <;> simp [h]
              · rw [if_neg hD4] at hi; have hi0 := (mem_filter.mp hi).2.1; have := i.2
                rcases (show i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 by omega) with h | h | h <;> simp [h]
            · rw [if_neg ht4] at hi
              by_cases ht5 : t.1 = 5
              · rw [if_pos ht5] at hi
                have hteq : t = ⟨(5 : Fin 6).1, by omega⟩ := Fin.ext ht5; rw [hteq]
                apply hunb_lt6 5 i
                by_cases h3_0 : d3 (xs i3) = 0
                · rw [if_pos h3_0] at hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> simp [i1, i2]
                · rw [if_neg h3_0] at hi
                  by_cases h2_0 : d3 (xs i2) = 0
                  · rw [if_pos h2_0] at hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> simp [i1, i3]
                  · rw [if_neg h2_0] at hi
                    by_cases h1_0 : d3 (xs i1) = 0
                    · rw [if_pos h1_0] at hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> simp [i2, i3]
                    · rw [if_neg h1_0] at hi; exact absurd hi (notMem_empty i)
              · rw [if_neg ht5] at hi
                by_cases ht6 : t.1 = 6
                · rw [if_pos ht6] at hi
                  have hteq : t = ⟨6, by omega⟩ := Fin.ext ht6; rw [hteq]
                  apply hunb_6 i
                  by_cases h3_6 : d3 (xs i3) = 0
                  · rw [if_pos h3_6] at hi; rcases (mem_filter.mp hi).2 with h3 | ⟨_, hd0⟩
                    · have : i = i3 := Fin.ext h3; rw [this]; exact h3_6
                    · exact hd0
                  · rw [if_neg h3_6] at hi
                    by_cases h2_6 : d3 (xs i2) = 0
                    · rw [if_pos h2_6] at hi; rcases (mem_filter.mp hi).2 with h2 | ⟨_, hd0⟩
                      · have : i = i2 := Fin.ext h2; rw [this]; exact h2_6
                      · exact hd0
                    · rw [if_neg h2_6] at hi
                      by_cases h1_6 : d3 (xs i1) = 0
                      · rw [if_pos h1_6] at hi; rcases (mem_filter.mp hi).2 with h1 | ⟨_, hd0⟩
                        · have : i = i1 := Fin.ext h1; rw [this]; exact h1_6
                        · exact hd0
                      · rw [if_neg h1_6] at hi; exact absurd hi (notMem_empty i)
                · rw [if_neg ht6] at hi; exact absurd hi (notMem_empty i)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
    exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
      (fun t i hi b hb hmem => hA_unb t i hi (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩))
      (fun t i hav hmem => by obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2; exact hav b hb hxb)
      (fun i => by
        have hd01 := hxs_d3_le1 i
        have hd1_01 := hxs_d3_le1 i1; have hd2_01 := hxs_d3_le1 i2; have hd3_01 := hxs_d3_le1 i3
        have hcases : i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 := by
          have hlt : i.1 < 4 := by have := i.2; omega
          rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 by omega) with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        have hcnt_sub : ∀ (T : Finset (Fin 8)), (∀ t ∈ T, i ∈ A_idx t) → T.card ≤ (Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t).card :=
          fun T hT => card_le_card fun t ht => mem_filter.mpr ⟨mem_univ t, hT t ht⟩
        have hA0 : A_idx 0 = {i0, i2, i3} := by dsimp only [A_idx]; rw [if_pos (by decide)]
        have hA1 : A_idx 1 = {i0, i1, i3} := by dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]
        have hA2 : A_idx 2 = Finset.univ.filter fun i => (i.1 = 0 ∧ d3 (xs i) = 0) ∨ i.1 = 1 ∨ i.1 = 2 := by
          dsimp only [A_idx]; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        have hA3 : A_idx 3 = if d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1 then {i1, i2} else Finset.univ.filter fun i => i.1 ≠ 0 ∧ d3 (xs i) = 0 := by
          dsimp only [A_idx]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        have hA4 : A_idx 4 = if d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1 then Finset.univ.filter fun i => i.1 = 3 ∨ (i.1 = 0 ∧ d3 (xs i) = 0) else Finset.univ.filter fun i => i.1 ≠ 0 ∧ d3 (xs i) = 0 := by
          dsimp only [A_idx]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        have hA5 : A_idx 5 = if d3 (xs i3) = 0 then {i1, i2} else if d3 (xs i2) = 0 then {i1, i3} else if d3 (xs i1) = 0 then {i2, i3} else ∅ := by
          dsimp only [A_idx]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        have hA6 : A_idx 6 = if d3 (xs i3) = 0 then Finset.univ.filter fun i => i.1 = 3 ∨ (i.1 = 0 ∧ d3 (xs i) = 0) else if d3 (xs i2) = 0 then Finset.univ.filter fun i => i.1 = 2 ∨ (i.1 = 0 ∧ d3 (xs i) = 0) else if d3 (xs i1) = 0 then Finset.univ.filter fun i => i.1 = 1 ∨ (i.1 = 0 ∧ d3 (xs i) = 0) else ∅ := by
          dsimp only [A_idx]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        rcases hcases with rfl | rfl | rfl | rfl
        · by_cases h0 : d3 (xs i0) = 0
          · have hni : need_i i0 = 4 := by dsimp only [need_i]; rw [if_pos rfl, h0]
            rw [hni]
            by_cases hD : d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1
            · refine (show 4 = ({0, 1, 2, 4} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 1, 2, 4} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · rw [hA0]; exact mem_insert_self _ _
              · rw [hA1]; exact mem_insert_self _ _
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inl ⟨rfl, h0⟩⟩
              · rw [hA4, if_pos hD]; exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨rfl, h0⟩⟩
            · refine (show 4 = ({0, 1, 2, 6} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 1, 2, 6} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · rw [hA0]; exact mem_insert_self _ _
              · rw [hA1]; exact mem_insert_self _ _
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inl ⟨rfl, h0⟩⟩
              · rw [hA6]
                by_cases h3 : d3 (xs i3) = 0
                · rw [if_pos h3]; exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨rfl, h0⟩⟩
                · by_cases h2 : d3 (xs i2) = 0
                  · rw [if_neg h3, if_pos h2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨rfl, h0⟩⟩
                  · have h1 : d3 (xs i1) = 0 := by omega
                    rw [if_neg h3, if_neg h2, if_pos h1]; exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨rfl, h0⟩⟩
          · have hni : need_i i0 = 2 := by dsimp only [need_i]; rw [if_pos rfl]; omega
            rw [hni]
            refine (show 2 = ({0, 1} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 1} fun t ht => ?_)
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl
            · rw [hA0]; exact mem_insert_self _ _
            · rw [hA1]; exact mem_insert_self _ _
        · by_cases h1 : d3 (xs i1) = 0
          · have hni : need_i i1 = 5 := by dsimp only [need_i]; rw [if_neg (by dsimp only [i1]; omega), h1]
            rw [hni]
            have hnD : ¬ (d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1) := by omega
            by_cases h23 : d3 (xs i3) = 0 ∨ d3 (xs i2) = 0
            · refine (show 5 = ({1, 2, 3, 4, 5} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {1, 2, 3, 4, 5} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl
              · rw [hA1]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl rfl)⟩
              · rw [hA3, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i1]; omega, h1⟩
              · rw [hA4, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i1]; omega, h1⟩
              · rw [hA5]
                by_cases h3 : d3 (xs i3) = 0
                · rw [if_pos h3]; exact mem_insert_self _ _
                · have h2 : d3 (xs i2) = 0 := h23.resolve_left h3
                  rw [if_neg h3, if_pos h2]; exact mem_insert_self _ _
            · refine (show 5 = ({1, 2, 3, 4, 6} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {1, 2, 3, 4, 6} fun t ht => ?_)
              have h3ne : d3 (xs i3) ≠ 0 := by omega
              have h2ne : d3 (xs i2) ≠ 0 := by omega
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl
              · rw [hA1]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl rfl)⟩
              · rw [hA3, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i1]; omega, h1⟩
              · rw [hA4, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i1]; omega, h1⟩
              · rw [hA6, if_neg h3ne, if_neg h2ne, if_pos h1]; exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
          · have h1e : d3 (xs i1) = 1 := by omega
            have hni : need_i i1 = 3 := by dsimp only [need_i]; rw [if_neg (by dsimp only [i1]; omega), h1e]
            rw [hni]
            by_cases hD : d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1
            · refine (show 3 = ({1, 2, 3} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {1, 2, 3} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · rw [hA1]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl rfl)⟩
              · rw [hA3, if_pos hD]; exact mem_insert_self _ _
            · have h23 : d3 (xs i3) = 0 ∨ d3 (xs i2) = 0 := by omega
              refine (show 3 = ({1, 2, 5} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {1, 2, 5} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · rw [hA1]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl rfl)⟩
              · rw [hA5]
                by_cases h3 : d3 (xs i3) = 0
                · rw [if_pos h3]; exact mem_insert_self _ _
                · have h2 : d3 (xs i2) = 0 := h23.resolve_left h3
                  rw [if_neg h3, if_pos h2]; exact mem_insert_self _ _
        · by_cases h2 : d3 (xs i2) = 0
          · have hni : need_i i2 = 5 := by dsimp only [need_i]; rw [if_neg (by dsimp only [i2]; omega), h2]
            rw [hni]
            have hnD : ¬ (d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1) := by omega
            by_cases h3 : d3 (xs i3) = 0
            · refine (show 5 = ({0, 2, 3, 4, 5} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 2, 3, 4, 5} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl
              · rw [hA0]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr rfl)⟩
              · rw [hA3, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i2]; omega, h2⟩
              · rw [hA4, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i2]; omega, h2⟩
              · rw [hA5, if_pos h3]; exact mem_insert_of_mem (mem_singleton_self _)
            · refine (show 5 = ({0, 2, 3, 4, 6} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 2, 3, 4, 6} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl
              · rw [hA0]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr rfl)⟩
              · rw [hA3, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i2]; omega, h2⟩
              · rw [hA4, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i2]; omega, h2⟩
              · rw [hA6, if_neg h3, if_pos h2]; exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
          · have h2e : d3 (xs i2) = 1 := by omega
            have hni : need_i i2 = 3 := by dsimp only [need_i]; rw [if_neg (by dsimp only [i2]; omega), h2e]
            rw [hni]
            by_cases hD : d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1
            · refine (show 3 = ({0, 2, 3} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 2, 3} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · rw [hA0]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr rfl)⟩
              · rw [hA3, if_pos hD]; exact mem_insert_of_mem (mem_singleton_self _)
            · have h13 : d3 (xs i3) = 0 ∨ d3 (xs i1) = 0 := by omega
              refine (show 3 = ({0, 2, 5} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 2, 5} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · rw [hA0]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [hA2]; exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr rfl)⟩
              · rw [hA5]
                by_cases h3 : d3 (xs i3) = 0
                · rw [if_pos h3]; exact mem_insert_of_mem (mem_singleton_self _)
                · have h1 : d3 (xs i1) = 0 := h13.resolve_left h3
                  rw [if_neg h3, if_neg h2, if_pos h1]; exact mem_insert_self _ _
        · by_cases h3 : d3 (xs i3) = 0
          · have hni : need_i i3 = 5 := by dsimp only [need_i]; rw [if_neg (by dsimp only [i3]; omega), h3]
            rw [hni]
            have hnD : ¬ (d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1) := by omega
            refine (show 5 = ({0, 1, 3, 4, 6} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 1, 3, 4, 6} fun t ht => ?_)
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl
            · rw [hA0]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            · rw [hA1]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            · rw [hA3, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i3]; omega, h3⟩
            · rw [hA4, if_neg hnD]; exact mem_filter.mpr ⟨mem_univ _, by dsimp only [i3]; omega, h3⟩
            · rw [hA6, if_pos h3]; exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
          · have h3e : d3 (xs i3) = 1 := by omega
            have hni : need_i i3 = 3 := by dsimp only [need_i]; rw [if_neg (by dsimp only [i3]; omega), h3e]
            rw [hni]
            by_cases hD : d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1
            · refine (show 3 = ({0, 1, 4} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 1, 4} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · rw [hA0]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
              · rw [hA1]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
              · rw [hA4, if_pos hD]; exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
            · have h12 : d3 (xs i2) = 0 ∨ d3 (xs i1) = 0 := by omega
              refine (show 3 = ({0, 1, 5} : Finset (Fin 8)).card by decide).trans_le (hcnt_sub {0, 1, 5} fun t ht => ?_)
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · rw [hA0]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
              · rw [hA1]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
              · rw [hA5]
                by_cases h2 : d3 (xs i2) = 0
                · rw [if_neg h3, if_pos h2]; exact mem_insert_of_mem (mem_singleton_self _)
                · have h1 : d3 (xs i1) = 0 := h12.resolve_left h2
                  rw [if_neg h3, if_neg h2, if_pos h1]; exact mem_insert_of_mem (mem_singleton_self _))
      (fun t i hi => by
        have ht7 : t.1 < 7 := by by_contra hge; have h7 : t.1 = 7 := (by have := t.2; omega); dsimp only [A_idx] at hi; simp only [h7, (by decide : ¬ (7 = 0)), (by decide : ¬ (7 = 1)), (by decide : ¬ (7 = 2)), (by decide : ¬ (7 = 3)), (by decide : ¬ (7 = 4)), (by decide : ¬ (7 = 5)), (by decide : ¬ (7 = 6)), or_self, ↓reduceIte] at hi; exact notMem_empty i hi
        have hnf := hA_unb t i hi
        have hord_lt7 : (ord t).1 < 7 := by
          by_cases ht6 : t.1 < 6
          · have hteq : t = ⟨(⟨t.1, ht6⟩ : Fin 6).1, by omega⟩ := Fin.ext rfl
            rw [hteq, hord_lt6 ⟨t.1, ht6⟩]; exact (p_top _).2
          · have hteq : t = ⟨6, by omega⟩ := Fin.ext (show t.1 = 6 by omega)
            rw [hteq, hord_6]; exact (p_top _).2
        let j : Fin 7 := ⟨(ord t).1, hord_lt7⟩
        have hjeq : ord t = ⟨j.1, by have := j.2; omega⟩ := Fin.ext rfl
        have hv : ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → xs i ∉ b.1 := fun b hb hm =>
          hnf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb.trans hjeq.symm, hm⟩⟩)
        have h12 : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        have ha := (havail_solo j (xs i) hv).1 (hxs_d4 i)
        have hd4i := hxs_d4 i; rw [hjeq]
        have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by dsimp only [io]; omega
        exact hle_io.trans ha)
      (fun t i hi => by
        have hd01 := hxs_d3_le1 i
        have hlt : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ t.1 := by
          have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 :=
            fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
          have hle := card_le_card hsub
          have hc : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ t.1 := by
            have hinj : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ (Finset.range t.1).card :=
              Finset.card_le_card_of_injOn (fun x : Fin 8 => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2) (fun a _ b _ h => Fin.ext h)
            rw [card_range] at hinj; exact hinj
          omega
        have hmin1 := Nat.min_le_left (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
        have hmin2 := Nat.min_le_right (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
        have hforb_drop : ∀ t0 : Fin 8, t0.1 < t.1 → t0 ∈ forbid i →
            (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ t.1 - 1 := fun t0 ht0 h0f => by
          have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆
              (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).erase t0 := fun t' ht' =>
            mem_erase.mpr ⟨fun h => (mem_filter.mp ht').2.2 (h ▸ h0f), mem_filter.mpr ⟨mem_univ t', (mem_filter.mp ht').2.1⟩⟩
          have hle := card_le_card hsub
          have hc : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ t.1 := by
            have hinj : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ (Finset.range t.1).card :=
              Finset.card_le_card_of_injOn (fun x : Fin 8 => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2) (fun a _ b _ h => Fin.ext h)
            rw [card_range] at hinj; exact hinj
          rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ t0, ht0⟩)] at hle; omega
        have hpair_le2 : ∀ a b : Fin (P_out.card + P_in.card), ({a, b} : Finset _).card ≤ 2 := fun a b => (card_insert_le _ _).trans (by simp)
        have htri_le3 : ∀ a b c : Fin (P_out.card + P_in.card), ({a, b, c} : Finset _).card ≤ 3 := fun a b c => (card_insert_le _ _).trans (by have := hpair_le2 b c; omega)
        dsimp only [A_idx] at hi ⊢
        by_cases ht0 : t.1 = 0
        · rw [if_pos ht0] at hi ⊢
          have hAc := htri_le3 i0 i2 i3; dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
        · rw [if_neg ht0] at hi ⊢
          by_cases ht1 : t.1 = 1
          · rw [if_pos ht1] at hi ⊢
            have hAc := htri_le3 i0 i1 i3; dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
          · rw [if_neg ht1] at hi ⊢
            by_cases ht2 : t.1 = 2
            · rw [if_pos ht2] at hi ⊢
              have hAc : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => (i.1 = 0 ∧ d3 (xs i) = 0) ∨ i.1 = 1 ∨ i.1 = 2).card ≤ 3 := by
                have hsub : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => (i.1 = 0 ∧ d3 (xs i) = 0) ∨ i.1 = 1 ∨ i.1 = 2) ⊆ {i0, i1, i2} := fun j hj => by
                  rcases (mem_filter.mp hj).2 with ⟨h, _⟩ | h | h
                  · exact mem_insert_self _ _ |> fun hm => (Fin.ext h : j = i0) ▸ hm
                  · exact mem_insert_of_mem (mem_insert_self _ _ |> fun hm => (Fin.ext h : j = i1) ▸ hm)
                  · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (Fin.ext h)))
                exact (card_le_card hsub).trans (htri_le3 i0 i1 i2)
              rcases (mem_filter.mp hi).2 with ⟨hi0, hd0⟩ | hi1 | hi2
              · dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_pos hi0] at hmin1 hmin2 ⊢; omega
              · have : i = i1 := Fin.ext hi1; subst this
                have hdrop := hforb_drop 0 (by simp; omega) hforb_0_i1
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have : i = i2 := Fin.ext hi2; subst this
                have hdrop := hforb_drop 1 (by simp; omega) hforb_1_i2
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
            · rw [if_neg ht2] at hi ⊢
              by_cases ht3 : t.1 = 3
              · rw [if_pos ht3] at hi ⊢
                by_cases hD3 : d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1
                · rw [if_pos hD3] at hi ⊢
                  have hAc := hpair_le2 i1 i2; dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                · rw [if_neg hD3] at hi ⊢
                  have hAc : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 ≠ 0 ∧ d3 (xs i) = 0).card ≤ 3 := by
                    have hsub : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 ≠ 0 ∧ d3 (xs i) = 0) ⊆ Finset.univ.erase i0 := fun j hj =>
                      mem_erase.mpr ⟨fun h => (mem_filter.mp hj).2.1 (by rw [h]), mem_univ j⟩
                    have hle := card_le_card hsub; rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin] at hle; omega
                  have hd0 := (mem_filter.mp hi).2.2; dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · rw [if_neg ht3] at hi ⊢
                by_cases ht4 : t.1 = 4
                · rw [if_pos ht4] at hi ⊢
                  by_cases hD4 : d3 (xs i1) = 1 ∧ d3 (xs i2) = 1 ∧ d3 (xs i3) = 1
                  · rw [if_pos hD4] at hi ⊢
                    have hAc : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 = 3 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)).card ≤ 2 := by
                      have hsub : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 = 3 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)) ⊆ {i3, i0} := fun j hj => by
                        rcases (mem_filter.mp hj).2 with h | ⟨h, _⟩
                        · exact mem_insert_self _ _ |> fun hm => (Fin.ext h : j = i3) ▸ hm
                        · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h))
                      exact (card_le_card hsub).trans (hpair_le2 i3 i0)
                    dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                  · rw [if_neg hD4] at hi ⊢
                    have hAc : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 ≠ 0 ∧ d3 (xs i) = 0).card ≤ 3 := by
                      have hsub : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 ≠ 0 ∧ d3 (xs i) = 0) ⊆ Finset.univ.erase i0 := fun j hj =>
                        mem_erase.mpr ⟨fun h => (mem_filter.mp hj).2.1 (by rw [h]), mem_univ j⟩
                      have hle := card_le_card hsub; rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin] at hle; omega
                    have hi0 := (mem_filter.mp hi).2.1; have hd0 := (mem_filter.mp hi).2.2
                    have h123 : i = i1 ∨ i = i2 ∨ i = i3 := by
                      have := i.2; rcases (show i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 by omega) with h | h | h
                      · exact Or.inl (Fin.ext h)
                      · exact Or.inr (Or.inl (Fin.ext h))
                      · exact Or.inr (Or.inr (Fin.ext h))
                    have hdrop : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ 3 := by
                      rcases h123 with rfl | rfl | rfl
                      · exact (hforb_drop 0 (by simp; omega) hforb_0_i1).trans (by omega)
                      · exact (hforb_drop 1 (by simp; omega) hforb_1_i2).trans (by omega)
                      · exact (hforb_drop 2 (by simp; omega) hforb_2_i3).trans (by omega)
                    dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                · rw [if_neg ht4] at hi ⊢
                  by_cases ht5 : t.1 = 5
                  · rw [if_pos ht5] at hi ⊢
                    by_cases h3_5 : d3 (xs i3) = 0
                    · rw [if_pos h3_5] at hi ⊢; have hAc := hpair_le2 i1 i2; dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                    · rw [if_neg h3_5] at hi ⊢
                      by_cases h2_5 : d3 (xs i2) = 0
                      · rw [if_pos h2_5] at hi ⊢; have hAc := hpair_le2 i1 i3; dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                      · rw [if_neg h2_5] at hi ⊢
                        by_cases h1_5 : d3 (xs i1) = 0
                        · rw [if_pos h1_5] at hi ⊢; have hAc := hpair_le2 i2 i3; dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                        · rw [if_neg h1_5] at hi; exact absurd hi (notMem_empty i)
                  · rw [if_neg ht5] at hi ⊢
                    by_cases ht6 : t.1 = 6
                    · rw [if_pos ht6] at hi ⊢
                      by_cases h3_6 : d3 (xs i3) = 0
                      · rw [if_pos h3_6] at hi ⊢
                        have hAc : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 = 3 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)).card ≤ 2 := by
                          have hsub : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 = 3 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)) ⊆ {i3, i0} := fun j hj => by
                            rcases (mem_filter.mp hj).2 with h | ⟨h, _⟩
                            · exact mem_insert_self _ _ |> fun hm => (Fin.ext h : j = i3) ▸ hm
                            · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h))
                          exact (card_le_card hsub).trans (hpair_le2 i3 i0)
                        dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                      · rw [if_neg h3_6] at hi ⊢
                        by_cases h2_6 : d3 (xs i2) = 0
                        · rw [if_pos h2_6] at hi ⊢
                          have hAc : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 = 2 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)).card ≤ 2 := by
                            have hsub : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 = 2 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)) ⊆ {i2, i0} := fun j hj => by
                              rcases (mem_filter.mp hj).2 with h | ⟨h, _⟩
                              · exact mem_insert_self _ _ |> fun hm => (Fin.ext h : j = i2) ▸ hm
                              · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h))
                            exact (card_le_card hsub).trans (hpair_le2 i2 i0)
                          dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                        · rw [if_neg h2_6] at hi ⊢
                          by_cases h1_6 : d3 (xs i1) = 0
                          · rw [if_pos h1_6] at hi ⊢
                            have hAc : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 = 1 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)).card ≤ 2 := by
                              have hsub : (Finset.univ.filter fun i : Fin (P_out.card + P_in.card) => i.1 = 1 ∨ (i.1 = 0 ∧ d3 (xs i) = 0)) ⊆ {i1, i0} := fun j hj => by
                                rcases (mem_filter.mp hj).2 with h | ⟨h, _⟩
                                · exact mem_insert_self _ _ |> fun hm => (Fin.ext h : j = i1) ▸ hm
                                · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h))
                              exact (card_le_card hsub).trans (hpair_le2 i1 i0)
                            dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                          · rw [if_neg h1_6] at hi; exact absurd hi (notMem_empty i)
                    · rw [if_neg ht6] at hi; exact absurd hi (notMem_empty i))
  refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
    (fun v hv => (hxs_ran v).mp (by rw [hPout_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
    N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
  · have hc := hN0_cov ⟨0, hm_pos⟩
    let L2v := L.filter fun e => e.card = 2 ∧ xs ⟨0, hm_pos⟩ ∈ e
    have h12 : L2v.card + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
    have hc' : need_i ⟨0, hm_pos⟩ ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
    change L2v.card - (13 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
    have hd4i := hxs_d4 ⟨0, hm_pos⟩; dsimp only [need_i] at hc'; simp only [↓reduceIte] at hc'; omega
  · intro i hi
    have hc := hN0_cov i
    let L2v := L.filter fun e => e.card = 2 ∧ xs i ∈ e
    have h12 : L2v.card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
    have hc' : need_i i ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
    change L2v.card - (12 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    have hd4i := hxs_d4 i; dsimp only [need_i] at hc'; simp only [if_neg hi0] at hc'; omega


set_option maxHeartbeats 1200000 in
private lemma close_k8_clique_L4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hn4 : (mkL4 L).card = 7)
    (hinter4 : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, (a ∩ b).Nonempty)
    {b3a b3b : Block13} (hab : b3a ≠ b3b)
    (hb3a : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b : b3b ∈ L.filter fun b => b.card = 3)
    (hL3_sp : L.filter (fun b => 3 ≤ b.card) = mkL4 L ∪ {b3a, b3b})
    (hd3_eq : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsolo : ∀ t : Fin 7, ∃ blk : Block13, blk ∈ L.filter (fun b => 3 ≤ b.card) ∧
      (blk ∈ mkL4 L ∨ blk = b3a) ∧
      (∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → b.1 = blk) ∧
      (∃ b, b.1 = blk ∧ c3 b = ⟨t.1, by have := t.2; omega⟩))
    (hguard :
      ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∧
        38 ≤ ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card) ∨
      (∃ x : Fin 13, x ∈ b3a ∧ x ∈ b3b ∧ mkD4 L x = 2 ∧
        6 ≤ ∑ v ∈ b3a, mkD4 L v ∧ 6 ≤ ∑ v ∈ b3b, mkD4 L v ∧
        ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∨
          ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42))) : False := by
  have hguard_orig := hguard
  dsimp only [mkL4, mkD3, mkD4] at hn4 hinter4 hL3_sp hd3_eq hsolo hguard
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hc2_42 : ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card = 42 := by
    have heq : (L4.offDiag).filter (fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag := by
      ext p; simp only [mem_filter, and_iff_left_iff_imp]; intro hp
      exact hinter4 p.1 (mem_offDiag.mp hp).1 p.2 (mem_offDiag.mp hp).2.1
    rw [heq, Finset.offDiag_card, hn4]
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, _⟩ := hmag
  rw [hn4] at hmag_eq0
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card + 16 * 7 =
      78 + ((L4.offDiag).filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hP_card_le : 3 * W0.card + W1.card ≤ 4 := by omega
  have hP_eq_un : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_c : P.card = W0.card + W1.card := by rw [hP_eq_un, card_union_of_disjoint hdisjW]
  have hno_over_fn := no_over_n4_eq_7_n3_eq_2_k8 L hsize hlin hcov hb4 hn4 hab hb3a hb3b hd3_eq hguard_orig c3 hc3
  let soloBlk : Fin 7 → Block13 := fun t => (hsolo t).choose
  -- Notice: for EVERY `t : Fin 7`, `soloBlk t` is either a 4-block or `b3a`!
  -- And for ANY `v` with `d4 v = 1` not in `soloBlk t`, `avail(v, t) >= deg_L2(v) - 3` (by `avail_L2_ge_1blk_inter` if `soloBlk t ∈ L4`, or `card = 3` if `b3a`)!
  -- And for ANY `v` with `d4 v = 0` not in `soloBlk t`, `avail(v, t) >= deg_L2(v) - 4` (and `deg_L2(v) - 3` if `soloBlk t = b3a`)!
  have havail_solo : ∀ (t : Fin 7) (v : Fin 13), (∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → v ∉ b.1) →
      (d4 v = 1 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 3 ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → Disjoint e b.1).card) ∧
      (d4 v = 0 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (if soloBlk t = b3a then 3 else 4) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ∀ b, c3 b = ⟨t.1, by have := t.2; omega⟩ → Disjoint e b.1).card) := by
    intro t v hv
    obtain ⟨_, hblk_or, h1blk, ⟨b_wit, hbw_eq, hbw_c⟩⟩ := (hsolo t).choose_spec
    have hnot : v ∉ soloBlk t := by dsimp only [soloBlk]; rw [← hbw_eq]; exact hv b_wit hbw_c
    constructor
    · intro hd41
      rcases hblk_or with hblk4 | hblka
      · obtain ⟨bv, hbv⟩ := Finset.card_pos.mp (by dsimp only [d4] at hd41; omega : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card)
        obtain ⟨hbvL, hbv4, hvbv⟩ := mem_filter.mp hbv
        have hint := hinter4 (soloBlk t) hblk4 bv (mem_filter.mpr ⟨hbvL, hbv4⟩)
        have hav := avail_L2_ge_1blk_inter L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) bv h1blk hnot hbvL (by omega) hvbv hint
        have hbc := (mem_filter.mp hblk4).2
        rw [show (soloBlk t).card = 4 from hbc] at hav; exact hav
      · have hav := avail_L2_ge_1blk L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) h1blk hnot
        have hbc : (soloBlk t).card = 3 := by dsimp only [soloBlk]; rw [hblka]; exact (mem_filter.mp hb3a).2
        rw [hbc] at hav; exact hav
    · intro _
      have hav := avail_L2_ge_1blk L hlin c3 v ⟨t.1, by have := t.2; omega⟩ (soloBlk t) h1blk hnot
      by_cases ha : soloBlk t = b3a
      · rw [if_pos ha]
        have hbc : (soloBlk t).card = 3 := by rw [ha]; exact (mem_filter.mp hb3a).2
        rw [hbc] at hav; exact hav
      · rw [if_neg ha]
        have hbc : (soloBlk t).card = 4 := (mem_filter.mp (hblk_or.resolve_right ha)).2
        rw [hbc] at hav; exact hav
  -- Also distinct `t₁ ≠ t₂ : Fin 7` have distinct `soloBlk t₁ ≠ soloBlk t₂`!
  have hblk_inj : ∀ t₁ t₂ : Fin 7, soloBlk t₁ = soloBlk t₂ → t₁ = t₂ := fun t₁ t₂ heq => by
    obtain ⟨_, _, _, ⟨b1, h1eq, h1c⟩⟩ := (hsolo t₁).choose_spec
    obtain ⟨_, _, _, ⟨b2, h2eq, h2c⟩⟩ := (hsolo t₂).choose_spec
    have hbeq : b1 = b2 := Subtype.ext (h1eq.trans (heq.trans h2eq.symm))
    have hc : (⟨t₁.1, by have := t₁.2; omega⟩ : Fin 8) = ⟨t₂.1, by have := t₂.2; omega⟩ := by rw [← h1c, ← h2c, hbeq]
    exact Fin.ext (congrArg (fun z : Fin 8 => z.1) hc)
  -- Helper: put `b3a` (if present among `0..6`) at index `6` of `Fin 7`!
  let p_base : Fin 7 ≃ Fin 7 :=
    if h : ∃ t0 : Fin 7, soloBlk t0 = b3a then Equiv.swap (⟨6, by omega⟩ : Fin 7) h.choose else Equiv.refl (Fin 7)
  have hpbase_L4 : ∀ j : Fin 6, soloBlk (p_base ⟨j.1, by have := j.2; omega⟩) ∈ L4 := fun j => by
    have hspec := (hsolo (p_base ⟨j.1, by have := j.2; omega⟩)).choose_spec.2.1
    rcases hspec with h4 | ha
    · exact h4
    · exfalso
      have hex : ∃ t0 : Fin 7, soloBlk t0 = b3a := ⟨p_base ⟨j.1, by have := j.2; omega⟩, ha⟩
      have hp6 : p_base ⟨6, by omega⟩ = hex.choose := by dsimp only [p_base]; rw [dif_pos hex, Equiv.swap_apply_left]
      have heq := hblk_inj _ _ (ha.trans hex.choose_spec.symm)
      have hj6 := p_base.injective (heq.trans hp6.symm)
      have hv := congrArg Fin.val hj6; have := j.2; dsimp only at hv; omega
  have hpbase_b3a : ∀ t : Fin 7, soloBlk t = b3a → p_base ⟨6, by omega⟩ = t := fun t ht => by
    have hex : ∃ t0 : Fin 7, soloBlk t0 = b3a := ⟨t, ht⟩
    dsimp only [p_base]; rw [dif_pos hex, Equiv.swap_apply_left]; exact hblk_inj _ _ (hex.choose_spec.trans ht.symm)
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe) (hno_over_fn (fun _ => ∅))
  · have hP_pos : 0 < P.card := by omega
    by_cases hP_le2 : P.card ≤ 2
    · -- `|P| <= 2`: put `W0` (card <= 1) first via `enum_partition_2 W0 W1`; ALL `i != 0` have `d4 = 1`!
      obtain ⟨xs, hxs_inj, hxs_ran, hxs_W0, _⟩ := enum_partition_2 W0 W1 hdisjW
      have hm_eq : W0.card + W1.card = P.card := hP_c.symm
      have hm_pos : 0 < W0.card + W1.card := by omega
      have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [hP_eq_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
      have hxs_d4 : ∀ i, d4 (xs i) ≤ 1 := fun i => (mem_filter.mp (hxs_P i)).2
      have hxs_d4_gt0 : ∀ i, i.1 ≠ 0 → d4 (xs i) = 1 := fun i hi0 => by
        have hlt : ¬ i.1 < W0.card := by omega
        have hn0 : xs i ∉ W0 := fun hm => hlt ((hxs_W0 i).mp hm)
        have hne0 : d4 (xs i) ≠ 0 := fun h0 => hn0 (mem_filter.mpr ⟨mem_univ _, h0⟩)
        have := hxs_d4 i; omega
      let ord : Fin 8 ≃ Fin 8 := liftPerm8 (by omega) p_base
      let need_i : Fin (W0.card + W1.card) → ℕ := fun i => (if i.1 = 0 then 7 else 8) - 3 * d4 (xs i) - 2 * d3 (xs i)
      let forbid : Fin (W0.card + W1.card) → Finset (Fin 8) := fun i =>
        Finset.univ.filter fun t : Fin 8 => ∃ b : ↑L3, c3 b = ord t ∧ xs i ∈ b.1
      let A_idx : Fin 8 → Finset (Fin (W0.card + W1.card)) := fun t =>
        if t.1 < 7 then Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i else ∅
      let io : Fin 8 → Fin (W0.card + W1.card) → ℕ := fun t i =>
        if d4 (xs i) = 1 then 6 - 2 * d3 (xs i)
        else if t.1 = 6 ∧ ∃ t0 : Fin 7, soloBlk t0 = b3a then 9 - 2 * d3 (xs i)
        else 8 - 2 * d3 (xs i)
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
          (fun t i hi b hb hmem => by
            have ht7 : t.1 < 7 := by by_contra hge; simp only [A_idx, if_neg hge] at hi; exact notMem_empty i hi
            have hi' : i ∈ Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i := by simp only [A_idx, if_pos ht7] at hi; exact hi
            exact (mem_filter.mp hi').2.2 (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩))
          (fun t i hav hmem => by obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2; exact hav b hb hxb)
          (fun i => by
            by_cases hpos : 0 < need_i i
            · have hforb_le : (Finset.univ.filter fun t : Fin 7 => (⟨t.1, by have := t.2; omega⟩ : Fin 8) ∈ forbid i).card ≤
                  d4 (xs i) + (if xs i ∈ b3a then 1 else 0) := by
                let F := Finset.univ.filter fun t : Fin 7 => (⟨t.1, by have := t.2; omega⟩ : Fin 8) ∈ forbid i
                let g : Fin 7 → Block13 := fun t => soloBlk (p_base t)
                have hg_inj : Set.InjOn g (F : Set (Fin 7)) := fun t₁ _ t₂ _ heq => p_base.injective (hblk_inj _ _ heq)
                have hg_mem : ∀ t ∈ F, g t ∈ (L.filter fun b => b.card = 4 ∧ xs i ∈ b) ∪ (if xs i ∈ b3a then {b3a} else ∅) := fun t ht => by
                  obtain ⟨b, hbc, hxb⟩ := (mem_filter.mp (mem_filter.mp ht).2).2
                  have hordt : ord ⟨t.1, by have := t.2; omega⟩ = ⟨(p_base t).1, by have := (p_base t).2; omega⟩ := by
                    simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_pos t.2]
                  obtain ⟨_, hbor, h1b, _⟩ := (hsolo (p_base t)).choose_spec
                  have hbeq : b.1 = g t := h1b b (hbc.trans hordt)
                  rcases hbor with h4 | ha
                  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp h4).1, (mem_filter.mp h4).2, hbeq ▸ hxb⟩)
                  · have hxa : xs i ∈ b3a := by dsimp only [g, soloBlk] at hbeq; rw [← ha, ← hbeq]; exact hxb
                    exact mem_union_right _ (by rw [if_pos hxa, mem_singleton]; exact ha)
                have hle := Finset.card_le_card_of_injOn g hg_mem hg_inj
                have hun := card_union_le (L.filter fun b => b.card = 4 ∧ xs i ∈ b) (if xs i ∈ b3a then {b3a} else ∅)
                have hc2 : (if xs i ∈ b3a then ({b3a} : Finset Block13) else ∅).card = if xs i ∈ b3a then 1 else 0 := by split_ifs <;> simp
                have hd4e : (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card = d4 (xs i) := rfl
                exact hle.trans (hun.trans (by rw [hc2, hd4e]))
              have hgood : 7 - (d4 (xs i) + (if xs i ∈ b3a then 1 else 0)) ≤
                  (Finset.univ.filter fun t : Fin 7 => (⟨t.1, by have := t.2; omega⟩ : Fin 8) ∉ forbid i).card := by
                have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7))) (p := fun t => (⟨t.1, by have := t.2; omega⟩ : Fin 8) ∈ forbid i)
                simp only [card_univ, Fintype.card_fin] at hsp; omega
              have hle : (Finset.univ.filter fun t : Fin 7 => (⟨t.1, by have := t.2; omega⟩ : Fin 8) ∉ forbid i).card ≤
                  (Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t).card :=
                Finset.card_le_card_of_injOn (fun t : Fin 7 => (⟨t.1, by have := t.2; omega⟩ : Fin 8))
                  (fun t ht => mem_filter.mpr ⟨mem_univ _, by simp only [A_idx, if_pos t.2, mem_filter, mem_univ, true_and]; exact ⟨hpos, (mem_filter.mp ht).2⟩⟩)
                  (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin 8 => z.1) h))
              have hd3a_le : (if xs i ∈ b3a then 1 else 0) ≤ d3 (xs i) := by
                change _ ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card; rw [hd3_eq (xs i)]; split_ifs <;> omega
              have hd4i := hxs_d4 i
              by_cases hi0 : i.1 = 0
              · dsimp only [need_i] at hpos ⊢; rw [if_pos hi0] at hpos ⊢; omega
              · have hd41 := hxs_d4_gt0 i hi0; dsimp only [need_i] at hpos ⊢; rw [if_neg hi0] at hpos ⊢; omega
            · have : need_i i = 0 := by omega
              rw [this]; exact Nat.zero_le _)
          (fun t i hi => by
            have ht7 : t.1 < 7 := by by_contra hge; simp only [A_idx, if_neg hge] at hi; exact notMem_empty i hi
            have hi' : i ∈ Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i := by simp only [A_idx, if_pos ht7] at hi; exact hi
            have hnf : t ∉ forbid i := (mem_filter.mp hi').2.2
            let j : Fin 7 := p_base ⟨t.1, ht7⟩
            have hordt : ord t = ⟨j.1, by have := j.2; omega⟩ := by simp only [ord, liftPerm8, Equiv.coe_fn_mk, j]; rw [dif_pos ht7]
            have hv : ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → xs i ∉ b.1 := fun b hb hm =>
              hnf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb.trans hordt.symm, hm⟩⟩)
            have h12 : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 :=
              deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            obtain ⟨hav1, hav0⟩ := havail_solo j (xs i) hv
            have hd4i := hxs_d4 i
            rw [hordt]
            by_cases h1 : d4 (xs i) = 1
            · have ha := hav1 h1
              have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by dsimp only [io]; rw [if_pos h1]; omega
              exact hle_io.trans ha
            · have h0 : d4 (xs i) = 0 := by omega
              have ha := hav0 h0
              by_cases hcond : t.1 = 6 ∧ ∃ t0 : Fin 7, soloBlk t0 = b3a
              · obtain ⟨ht6, t0, ht0⟩ := hcond
                have hj_eq : j = t0 := by
                  have : (⟨t.1, ht7⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext ht6
                  dsimp only [j]; rw [this]; exact hpbase_b3a t0 ht0
                have hsolo_j : soloBlk j = b3a := hj_eq ▸ ht0
                rw [if_pos hsolo_j] at ha
                have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by
                  dsimp only [io]; rw [if_neg h1, if_pos ⟨ht6, t0, ht0⟩]; omega
                exact hle_io.trans ha
              · have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (if soloBlk j = b3a then 3 else 4) := by
                  dsimp only [io]; rw [if_neg h1, if_neg hcond]; split_ifs <;> omega
                exact hle_io.trans ha)
          (fun t i hi => by
            have ht7 : t.1 < 7 := by by_contra hge; simp only [A_idx, if_neg hge] at hi; exact notMem_empty i hi
            have hi' : i ∈ Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i := by simp only [A_idx, if_pos ht7] at hi; exact hi
            have hpos : 0 < need_i i := (mem_filter.mp hi').2.1
            have hAc : (A_idx t).card ≤ 2 := by
              have h1 := card_le_card (subset_univ (A_idx t)); rw [card_univ, Fintype.card_fin] at h1; omega
            have hmin2 := Nat.min_le_right (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
            have hd4i := hxs_d4 i
            have hd3_le2 : d3 (xs i) ≤ 2 := by change (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card ≤ 2; rw [hd3_eq (xs i)]; split_ifs <;> omega
            by_cases h1 : d4 (xs i) = 1
            · dsimp only [io, need_i] at hpos hmin2 ⊢; rw [if_pos h1]; split_ifs at hpos hmin2 ⊢ <;> omega
            · have hi0 : i.1 = 0 := by by_contra hne; have := hxs_d4_gt0 i hne; omega
              dsimp only [io, need_i] at hpos hmin2 ⊢; rw [if_pos hi0] at hpos hmin2 ⊢; rw [if_neg h1]; split_ifs <;> omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
        (fun v hv => (hxs_ran v).mp (by rw [← hP_eq_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
      · have hc := hN0_cov ⟨0, hm_pos⟩
        let L2v := L.filter fun e => e.card = 2 ∧ xs ⟨0, hm_pos⟩ ∈ e
        have h12 : L2v.card + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
        have hc' : need_i ⟨0, hm_pos⟩ ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
        change L2v.card - (13 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
        dsimp only [need_i] at hc'; simp only [↓reduceIte] at hc'; omega
      · intro i hi
        have hc := hN0_cov i
        let L2v := L.filter fun e => e.card = 2 ∧ xs i ∈ e
        have h12 : L2v.card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        have hc' : need_i i ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
        change L2v.card - (12 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        dsimp only [need_i] at hc'; simp only [if_neg hi0] at hc'; omega
    · -- `|P| ∈ {3, 4}`: `W0 = 0, P = W1`!
      have hw0_0 : W0.card = 0 := by omega
      have hP_eq : P = W1 := by
        ext v; simp only [P, W1, mem_filter, mem_univ, true_and]
        constructor
        · intro hle
          have hne0 : d4 v ≠ 0 := fun h0 => by
            have : 0 < W0.card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩; omega
          omega
        · intro h1; omega
      by_cases hP3 : P.card = 3
      · -- `|P| = 3`: put any `d3 = 2` vertex at `xs 0`, permute `Fin 6` so `xs 1, xs 2` are unblocked at `t = 4, 5`!
        let P_hi := P.filter fun v => d3 v = 2
        let P_lo := P \ P_hi
        have hPhi_le1 : P_hi.card ≤ 1 := by
          have hsub : P_hi ⊆ b3a ∩ b3b := fun v hv => by
            have hd2 : d3 v = 2 := (mem_filter.mp hv).2
            have heq := hd3_eq v; dsimp only [d3] at hd2
            by_cases ha : v ∈ b3a <;> by_cases hb : v ∈ b3b
            · exact mem_inter.mpr ⟨ha, hb⟩
            · rw [if_pos ha, if_neg hb] at heq; omega
            · rw [if_neg ha, if_pos hb] at heq; omega
            · rw [if_neg ha, if_neg hb] at heq; omega
          exact (card_le_card hsub).trans (hlin b3a (mem_filter.mp hb3a).1 b3b (mem_filter.mp hb3b).1 hab)
        have hPlo_disj : Disjoint P_hi P_lo := disjoint_sdiff_self_right
        have hPlo_un : P_hi ∪ P_lo = P := union_sdiff_of_subset (filter_subset _ _)
        obtain ⟨xs, hxs_inj, hxs_ran, hxs_hi, _⟩ := enum_partition_2 P_hi P_lo hPlo_disj
        have hm_eq : P_hi.card + P_lo.card = 3 := by rw [← card_union_of_disjoint hPlo_disj, hPlo_un, hP3]
        have hm_pos : 0 < P_hi.card + P_lo.card := by omega
        have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hPlo_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
        have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => (mem_filter.mp (show _ ∈ W1 from hP_eq ▸ hxs_P i)).2
        have hxs_d3_le2 : ∀ i, d3 (xs i) ≤ 2 := fun i => by
          change (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card ≤ 2; rw [hd3_eq (xs i)]; split_ifs <;> omega
        have hxs_d3_gt0 : ∀ i, i.1 ≠ 0 → d3 (xs i) ≤ 1 := fun i hi0 => by
          have hlt : ¬ i.1 < P_hi.card := by omega
          have hnhi : xs i ∉ P_hi := fun hm => hlt ((hxs_hi i).mp hm)
          have hne2 : d3 (xs i) ≠ 2 := fun h2 => hnhi (mem_filter.mpr ⟨hxs_P i, h2⟩)
          have := hxs_d3_le2 i; omega
        let i0 : Fin (P_hi.card + P_lo.card) := ⟨0, hm_pos⟩
        let i1 : Fin (P_hi.card + P_lo.card) := ⟨1, by omega⟩
        let i2 : Fin (P_hi.card + P_lo.card) := ⟨2, by omega⟩
        let sb6 : Fin 6 → Block13 := fun j => soloBlk (p_base ⟨j.1, by have := j.2; omega⟩)
        have hsb6_L4 : ∀ j : Fin 6, sb6 j ∈ L4 := hpbase_L4
        have hsb6_inj : Function.Injective sb6 := fun a b h => Fin.ext (congrArg (fun z : Fin 7 => z.1) (p_base.injective (hblk_inj _ _ h)))
        let p1 : Fin 6 ≃ Fin 6 :=
          if h1 : ∃ j : Fin 6, xs i1 ∈ sb6 j then Equiv.swap (0 : Fin 6) h1.choose else Equiv.refl _
        let p2 : Fin 6 ≃ Fin 6 :=
          if h2 : ∃ j : Fin 6, j ≠ 0 ∧ xs i2 ∈ sb6 (p1 j) then (Equiv.swap (1 : Fin 6) h2.choose).trans p1 else p1
        have hp2_i1 : ∀ j : Fin 6, j ≠ 0 → xs i1 ∉ sb6 (p2 j) := fun j hj hm => by
          have hp1_i1 : ∀ u : Fin 6, u ≠ 0 → xs i1 ∉ sb6 (p1 u) := fun u hu hmu => by
            have hex : ∃ j' : Fin 6, xs i1 ∈ sb6 j' := ⟨p1 u, hmu⟩
            have h1eq : p1 0 = hex.choose := by dsimp only [p1]; rw [dif_pos hex, Equiv.swap_apply_left]
            have hpu : p1 u ≠ hex.choose := fun heq => hu (p1.injective (heq.trans h1eq.symm))
            have hne : sb6 (p1 u) ≠ sb6 hex.choose := fun h => hpu (hsb6_inj h)
            have hsub : ({sb6 (p1 u), sb6 hex.choose} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i1 ∈ b := fun b hb => by
              rcases mem_insert.mp hb with rfl | hb
              · have hm4 := hsb6_L4 (p1 u); exact mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hmu⟩
              · rw [mem_singleton.mp hb]; have hm4 := hsb6_L4 hex.choose; exact mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hex.choose_spec⟩
            have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
            have hd1 := hxs_d4 i1; dsimp only [d4] at hd1; omega
          by_cases h2 : ∃ j' : Fin 6, j' ≠ 0 ∧ xs i2 ∈ sb6 (p1 j')
          · dsimp only [p2] at hm; rw [dif_pos h2, Equiv.trans_apply] at hm
            have hsw0 : Equiv.swap (1 : Fin 6) h2.choose j ≠ 0 := fun h0 => by
              have hsw_zero : Equiv.swap (1 : Fin 6) h2.choose 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) h2.choose_spec.1.symm
              exact hj ((Equiv.swap (1 : Fin 6) h2.choose).injective (h0.trans hsw_zero.symm))
            exact hp1_i1 _ hsw0 hm
          · dsimp only [p2] at hm; rw [dif_neg h2] at hm; exact hp1_i1 j hj hm
        have hp2_i2 : ∀ j : Fin 6, j ≠ 0 → j ≠ 1 → xs i2 ∉ sb6 (p2 j) := fun j hj0 hj1 hm => by
          by_cases h2 : ∃ j' : Fin 6, j' ≠ 0 ∧ xs i2 ∈ sb6 (p1 j')
          · dsimp only [p2] at hm; rw [dif_pos h2, Equiv.trans_apply] at hm
            have hne_ch : Equiv.swap (1 : Fin 6) h2.choose j ≠ h2.choose := fun heq => by
              have h1 := Equiv.swap_apply_left (1 : Fin 6) h2.choose
              exact hj1 ((Equiv.swap (1 : Fin 6) h2.choose).injective (heq.trans h1.symm))
            have hne : sb6 (p1 (Equiv.swap (1 : Fin 6) h2.choose j)) ≠ sb6 (p1 h2.choose) := fun h => hne_ch (p1.injective (hsb6_inj h))
            have hsub : ({sb6 (p1 (Equiv.swap (1 : Fin 6) h2.choose j)), sb6 (p1 h2.choose)} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i2 ∈ b := fun b hb => by
              rcases mem_insert.mp hb with rfl | hb
              · have hm4 := hsb6_L4 (p1 (Equiv.swap (1 : Fin 6) h2.choose j)); exact mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hm⟩
              · rw [mem_singleton.mp hb]; have hm4 := hsb6_L4 (p1 h2.choose); exact mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, h2.choose_spec.2⟩
            have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
            have hd1 := hxs_d4 i2; dsimp only [d4] at hd1; omega
          · dsimp only [p2] at hm; rw [dif_neg h2] at hm; exact h2 ⟨j, hj0, hm⟩
        let ord7 : Fin 7 ≃ Fin 7 := (liftPerm7 (by omega) p2).trans p_base
        let ord : Fin 8 ≃ Fin 8 := liftPerm8 (by omega) ord7
        let need_i : Fin (P_hi.card + P_lo.card) → ℕ := fun i => (if i.1 = 0 then 4 else 5) - 2 * d3 (xs i)
        let forbid : Fin (P_hi.card + P_lo.card) → Finset (Fin 8) := fun i =>
          Finset.univ.filter fun t : Fin 8 => ∃ b : ↑L3, c3 b = ord t ∧ xs i ∈ b.1
        have h45_unb_12 : ∀ (t : Fin 8), (t.1 = 4 ∨ t.1 = 5) → ∀ i, (i.1 = 1 ∨ i.1 = 2) → t ∉ forbid i := fun t ht i hi hm => by
          obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hm).2
          have ht6 : t.1 < 6 := by omega
          let j6 : Fin 6 := ⟨t.1, ht6⟩
          have hordt : ord t = ⟨(ord7 ⟨t.1, by omega⟩).1, by have := (ord7 ⟨t.1, by omega⟩).2; omega⟩ := by
            simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_pos (by omega)]
          have hord7_eq : ord7 ⟨t.1, by omega⟩ = p_base ⟨(p2 j6).1, by have := (p2 j6).2; omega⟩ := by
            simp only [ord7, Equiv.trans_apply, liftPerm7, Equiv.coe_fn_mk, dif_pos ht6, j6]
          have h1b := (hsolo (ord7 ⟨t.1, by omega⟩)).choose_spec.2.2.1 b (hb.trans hordt)
          have hmem_sb : xs i ∈ sb6 (p2 j6) := by dsimp only [sb6, soloBlk]; rw [← hord7_eq, ← h1b]; exact hxb
          have hj0 : j6 ≠ 0 := fun h => by have hv := congrArg Fin.val h; dsimp only [j6] at hv; omega
          have hj1 : j6 ≠ 1 := fun h => by have hv := congrArg Fin.val h; dsimp only [j6] at hv; omega
          rcases hi with h1 | h2
          · have : i = i1 := Fin.ext h1; rw [this] at hmem_sb; exact hp2_i1 j6 hj0 hmem_sb
          · have : i = i2 := Fin.ext h2; rw [this] at hmem_sb; exact hp2_i2 j6 hj0 hj1 hmem_sb
        let A_idx : Fin 8 → Finset (Fin (P_hi.card + P_lo.card)) := fun t =>
          if t.1 = 0 ∨ t.1 = 1 then Finset.univ.filter fun i => 0 < need_i i ∧ t ∉ forbid i
          else if t.1 = 2 then Finset.univ.filter fun i =>
            (d3 (xs i) = 0 ∨ (d3 (xs i) = 1 ∧ ((0 : Fin 8) ∈ forbid i ∨ (1 : Fin 8) ∈ forbid i))) ∧ t ∉ forbid i
          else if t.1 = 3 then Finset.univ.filter fun i => d3 (xs i) = 0 ∧ t ∉ forbid i
          else if t.1 = 4 then Finset.univ.filter fun i => i.1 = 1 ∨ i.1 = 2
          else if t.1 = 5 then Finset.univ.filter fun i => (i.1 = 1 ∨ i.1 = 2) ∧ d3 (xs i) = 0
          else if t.1 = 6 then Finset.univ.filter fun i => i.1 = 0 ∧ d3 (xs i) = 0 ∧ t ∉ forbid i
          else ∅
        let io : Fin 8 → Fin (P_hi.card + P_lo.card) → ℕ := fun _ i => 6 - 2 * d3 (xs i)
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
            (fun t i hi b hb hmem => by
              have hnf : t ∉ forbid i := by
                dsimp only [A_idx] at hi; split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact h45_unb_12 t (Or.inl ht4) i (mem_filter.mp hi).2
                · exact h45_unb_12 t (Or.inr ht5) i (mem_filter.mp hi).2.1
                · exact (mem_filter.mp hi).2.2.2
                · exact absurd hi (notMem_empty i)
              exact hnf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb, hmem⟩⟩))
            (fun t i hav hmem => by obtain ⟨b, hb, hxb⟩ := (mem_filter.mp hmem).2; exact hav b hb hxb)
            (fun i => by
              have hforb6 : (Finset.univ.filter fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤ 1 := by
                by_contra hgt1
                have h2 : 2 ≤ (Finset.univ.filter fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card := by omega
                obtain ⟨S2, hS2sub, hS2c⟩ := Finset.exists_subset_card_eq h2
                obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp hS2c
                obtain ⟨b₁, hb1c, hxb1⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_self j₁ {j₂}))).2).2
                obtain ⟨b₂, hb2c, hxb2⟩ := (mem_filter.mp (mem_filter.mp (hS2sub (mem_insert_of_mem (mem_singleton_self j₂)))).2).2
                have ho1 : ord ⟨j₁.1, by have := j₁.2; omega⟩ = ⟨(ord7 ⟨j₁.1, by have := j₁.2; omega⟩).1, by have := (ord7 ⟨j₁.1, by have := j₁.2; omega⟩).2; omega⟩ := by
                  simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_pos (by have := j₁.2; omega)]
                have ho2 : ord ⟨j₂.1, by have := j₂.2; omega⟩ = ⟨(ord7 ⟨j₂.1, by have := j₂.2; omega⟩).1, by have := (ord7 ⟨j₂.1, by have := j₂.2; omega⟩).2; omega⟩ := by
                  simp only [ord, liftPerm8, Equiv.coe_fn_mk]; rw [dif_pos (by have := j₂.2; omega)]
                have h71 : ord7 ⟨j₁.1, by have := j₁.2; omega⟩ = p_base ⟨(p2 j₁).1, by have := (p2 j₁).2; omega⟩ := by simp only [ord7, Equiv.trans_apply, liftPerm7, Equiv.coe_fn_mk, dif_pos j₁.2]
                have h72 : ord7 ⟨j₂.1, by have := j₂.2; omega⟩ = p_base ⟨(p2 j₂).1, by have := (p2 j₂).2; omega⟩ := by simp only [ord7, Equiv.trans_apply, liftPerm7, Equiv.coe_fn_mk, dif_pos j₂.2]
                have he1 := (hsolo _).choose_spec.2.2.1 b₁ (hb1c.trans ho1); have he2 := (hsolo _).choose_spec.2.2.1 b₂ (hb2c.trans ho2)
                have hne : sb6 (p2 j₁) ≠ sb6 (p2 j₂) := fun h => hj12 (p2.injective (hsb6_inj h))
                have hsub : ({sb6 (p2 j₁), sb6 (p2 j₂)} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i ∈ b := fun b hb => by
                  rcases mem_insert.mp hb with rfl | hb
                  · have hm := hsb6_L4 (p2 j₁); exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, by dsimp only [sb6, soloBlk]; rw [← h71, ← he1]; exact hxb1⟩
                  · rw [mem_singleton.mp hb]; have hm := hsb6_L4 (p2 j₂); exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, by dsimp only [sb6, soloBlk]; rw [← h72, ← he2]; exact hxb2⟩
                have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
                have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
              by_cases hd30 : d3 (xs i) = 0
              · have hpos_i : 0 < need_i i := by dsimp only [need_i]; split_ifs <;> omega
                have hforb4 : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤ 1 := by
                  have hle : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card ≤
                      (Finset.univ.filter fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i).card :=
                    Finset.card_le_card_of_injOn (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 6))
                      (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
                      (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin 6 => z.1) h))
                  omega
                let G4 : Finset (Fin 8) := (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∉ forbid i).image (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8))
                have hG4c : 3 ≤ G4.card := by
                  dsimp only [G4]; rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8)) from fun a b h => Fin.ext (congrArg (fun z : Fin 8 => z.1) h))]
                  have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) (p := fun j => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i)
                  simp only [card_univ, Fintype.card_fin] at hsp; omega
                have hG4sub : G4 ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                  obtain ⟨j, hj, rfl⟩ := mem_image.mp ht; have hnf := (mem_filter.mp hj).2
                  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                  by_cases h01 : j.1 = 0 ∨ j.1 = 1
                  · dsimp only [A_idx]; rw [if_pos h01]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, hnf⟩
                  · by_cases h2 : j.1 = 2
                    · dsimp only [A_idx]; rw [if_neg h01, if_pos h2]; exact mem_filter.mpr ⟨mem_univ i, Or.inl hd30, hnf⟩
                    · have h3 : j.1 = 3 := by have := j.2; omega
                      dsimp only [A_idx]; rw [if_neg h01, if_neg h2, if_pos h3]; exact mem_filter.mpr ⟨mem_univ i, hd30, hnf⟩
                have hlt4 : ∀ t ∈ G4, t.1 < 4 := fun t ht => by obtain ⟨j, _, rfl⟩ := mem_image.mp ht; exact j.2
                by_cases hi0 : i.1 = 0
                · have hni : need_i i = 4 := by dsimp only [need_i]; rw [if_pos hi0]; omega
                  by_cases h6f : (⟨6, by omega⟩ : Fin 8) ∈ forbid i
                  · have hall4 : G4.card = 4 := by
                      have h0f : (Finset.univ.filter fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i) = ∅ := by
                        rw [eq_empty_iff_forall_notMem]; intro j hj
                        obtain ⟨b₁, hb1c, hxb1⟩ := (mem_filter.mp h6f).2
                        obtain ⟨b₂, hb2c, hxb2⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
                        have ho6 : ord ⟨6, by omega⟩ = ⟨(p_base ⟨6, by omega⟩).1, by have := (p_base ⟨6, by omega⟩).2; omega⟩ := by
                          simp only [ord, liftPerm8, ord7, liftPerm7, Equiv.trans_apply, Equiv.coe_fn_mk, dif_pos (show 6 < 7 by omega), dif_neg (show ¬ (6 < 6) by omega)]
                        have hoj : ord ⟨j.1, by have := j.2; omega⟩ = ⟨(p_base ⟨(p2 ⟨j.1, by have := j.2; omega⟩).1, by have := (p2 ⟨j.1, by have := j.2; omega⟩).2; omega⟩).1, by have := (p_base ⟨(p2 ⟨j.1, by have := j.2; omega⟩).1, by have := (p2 ⟨j.1, by have := j.2; omega⟩).2; omega⟩).2; omega⟩ := by
                          simp only [ord, liftPerm8, ord7, liftPerm7, Equiv.trans_apply, Equiv.coe_fn_mk, dif_pos (show j.1 < 7 by have := j.2; omega), dif_pos (show j.1 < 6 by have := j.2; omega)]
                        have he1 := (hsolo (p_base ⟨6, by omega⟩)).choose_spec.2.2.1 b₁ (hb1c.trans ho6)
                        have he2 := (hsolo (p_base ⟨(p2 ⟨j.1, by have := j.2; omega⟩).1, by have := (p2 ⟨j.1, by have := j.2; omega⟩).2; omega⟩)).choose_spec.2.2.1 b₂ (hb2c.trans hoj)
                        have hm1 : soloBlk (p_base ⟨6, by omega⟩) ∈ L4 := by
                          rcases (hsolo (p_base ⟨6, by omega⟩)).choose_spec.2.1 with h4 | ha
                          · exact h4
                          · exfalso; have hxb3a : xs i ∈ b3a := by rw [← ha, ← he1]; exact hxb1
                            have : 1 ≤ d3 (xs i) := by change 1 ≤ (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card; rw [hd3_eq (xs i), if_pos hxb3a]; omega
                            omega
                        have hm2 : sb6 (p2 ⟨j.1, by have := j.2; omega⟩) ∈ L4 := hsb6_L4 _
                        have hne : soloBlk (p_base ⟨6, by omega⟩) ≠ sb6 (p2 ⟨j.1, by have := j.2; omega⟩) := fun h => by
                          have h1 := p_base.injective (hblk_inj _ _ h)
                          have hv := congrArg Fin.val h1; have := (p2 ⟨j.1, by have := j.2; omega⟩).2; dsimp only at hv; omega
                        have hsub : ({soloBlk (p_base ⟨6, by omega⟩), sb6 (p2 ⟨j.1, by have := j.2; omega⟩)} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ xs i ∈ b := fun b hb => by
                          rcases mem_insert.mp hb with rfl | hb
                          · exact mem_filter.mpr ⟨(mem_filter.mp hm1).1, (mem_filter.mp hm1).2, by dsimp only [soloBlk]; rw [← he1]; exact hxb1⟩
                          · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨(mem_filter.mp hm2).1, (mem_filter.mp hm2).2, by dsimp only [sb6, soloBlk]; rw [← he2]; exact hxb2⟩
                        have hc := (card_pair hne).symm.trans_le (card_le_card hsub)
                        have hd1 := hxs_d4 i; dsimp only [d4] at hd1; omega
                      dsimp only [G4]; rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : Fin 4 => (⟨j.1, by have := j.2; omega⟩ : Fin 8)) from fun a b h => Fin.ext (congrArg (fun z : Fin 8 => z.1) h))]
                      have hsp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) (p := fun j => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i)
                      rw [h0f, card_empty, card_univ, Fintype.card_fin] at hsp; omega
                    rw [hni, ← hall4]; exact card_le_card hG4sub
                  · let T : Finset (Fin 8) := insert ⟨6, by omega⟩ G4
                    have h6n : (⟨6, by omega⟩ : Fin 8) ∉ G4 := fun hm => by have := hlt4 _ hm; dsimp only at this; omega
                    have hTc : 4 ≤ T.card := by rw [card_insert_of_notMem h6n]; omega
                    have hTsub : T ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht
                      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                        dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                        exact mem_filter.mpr ⟨mem_univ i, hi0, hd30, h6f⟩
                      · exact hG4sub ht
                    rw [hni]; exact hTc.trans (card_le_card hTsub)
                · have hni : need_i i = 5 := by dsimp only [need_i]; rw [if_neg hi0]; omega
                  have h12 : i.1 = 1 ∨ i.1 = 2 := by have := i.2; omega
                  let T : Finset (Fin 8) := insert ⟨4, by omega⟩ (insert ⟨5, by omega⟩ G4)
                  have h4n : (⟨4, by omega⟩ : Fin 8) ∉ G4 := fun hm => by have := hlt4 _ hm; dsimp only at this; omega
                  have h5n : (⟨5, by omega⟩ : Fin 8) ∉ G4 := fun hm => by have := hlt4 _ hm; dsimp only at this; omega
                  have hTc : 5 ≤ T.card := by
                    rw [card_insert_of_notMem (by intro hm; rcases mem_insert.mp hm with h | h; have hv := congrArg Fin.val h; dsimp only at hv; omega; exact h4n h),
                      card_insert_of_notMem h5n]; omega
                  have hTsub : T ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                    rcases mem_insert.mp ht with rfl | ht
                    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                      dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                      exact mem_filter.mpr ⟨mem_univ i, h12⟩
                    · rcases mem_insert.mp ht with rfl | ht
                      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                        dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                        exact mem_filter.mpr ⟨mem_univ i, h12, hd30⟩
                      · exact hG4sub ht
                  rw [hni]; exact hTc.trans (card_le_card hTsub)
              · by_cases hd31 : d3 (xs i) = 1
                · have hpos_i : 0 < need_i i := by dsimp only [need_i]; split_ifs <;> omega
                  have hnot_both : ∀ a b : Fin 6, a ≠ b → (⟨a.1, by have := a.2; omega⟩ : Fin 8) ∈ forbid i → (⟨b.1, by have := b.2; omega⟩ : Fin 8) ∉ forbid i := by
                    intro a b hab' ha hb
                    have hsub : ({a, b} : Finset (Fin 6)) ⊆ Finset.univ.filter fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 8) ∈ forbid i := fun j hj => by
                      rcases mem_insert.mp hj with rfl | hj
                      · exact mem_filter.mpr ⟨mem_univ _, ha⟩
                      · rw [mem_singleton.mp hj]; exact mem_filter.mpr ⟨mem_univ _, hb⟩
                    have hc := (card_pair hab').symm.trans_le (card_le_card hsub); omega
                  have h2_of_3 : ∃ tA tB : Fin 8, tA ≠ tB ∧ tA.1 ≤ 2 ∧ tB.1 ≤ 2 ∧ i ∈ A_idx tA ∧ i ∈ A_idx tB := by
                    by_cases h0 : (0 : Fin 8) ∈ forbid i
                    · have h1n : (1 : Fin 8) ∉ forbid i := hnot_both 0 1 (by decide) h0
                      have h2n : (2 : Fin 8) ∉ forbid i := hnot_both 0 2 (by decide) h0
                      refine ⟨1, 2, by decide, by simp, by simp, ?_, ?_⟩
                      · dsimp only [A_idx]; rw [if_pos (Or.inr (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h1n⟩
                      · dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]; exact mem_filter.mpr ⟨mem_univ i, Or.inr ⟨hd31, Or.inl h0⟩, h2n⟩
                    · by_cases h1 : (1 : Fin 8) ∈ forbid i
                      · have h2n : (2 : Fin 8) ∉ forbid i := hnot_both 1 2 (by decide) h1
                        refine ⟨0, 2, by decide, by simp, by simp, ?_, ?_⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inl (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h0⟩
                        · dsimp only [A_idx]; rw [if_neg (by decide), if_pos (by decide)]; exact mem_filter.mpr ⟨mem_univ i, Or.inr ⟨hd31, Or.inr h1⟩, h2n⟩
                      · refine ⟨0, 1, by decide, by simp, by simp, ?_, ?_⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inl (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h0⟩
                        · dsimp only [A_idx]; rw [if_pos (Or.inr (by decide))]; exact mem_filter.mpr ⟨mem_univ i, hpos_i, h1⟩
                  obtain ⟨tA, tB, hAB', htA2, htB2, htA_in, htB_in⟩ := h2_of_3
                  by_cases hi0 : i.1 = 0
                  · have hni : need_i i = 2 := by dsimp only [need_i]; rw [if_pos hi0]; omega
                    have hsub : ({tA, tB} : Finset (Fin 8)) ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht
                      · exact mem_filter.mpr ⟨mem_univ _, htA_in⟩
                      · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨mem_univ _, htB_in⟩
                    rw [hni]; exact (card_pair hAB').symm.trans_le (card_le_card hsub)
                  · have hni : need_i i = 3 := by dsimp only [need_i]; rw [if_neg hi0]; omega
                    have h12 : i.1 = 1 ∨ i.1 = 2 := by have := i.2; omega
                    have hAt4 : tA ≠ ⟨4, by omega⟩ := fun h => by rw [h] at htA2; dsimp only at htA2; omega
                    have hBt4 : tB ≠ ⟨4, by omega⟩ := fun h => by rw [h] at htB2; dsimp only at htB2; omega
                    let T3 : Finset (Fin 8) := {tA, tB, ⟨4, by omega⟩}
                    have hT3c : T3.card = 3 := by
                      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hAB', hAt4⟩),
                        card_insert_of_notMem (by simp only [mem_singleton]; exact hBt4), card_singleton]
                    have hT3sub : T3 ⊆ Finset.univ.filter fun t : Fin 8 => i ∈ A_idx t := fun t ht => by
                      rcases mem_insert.mp ht with rfl | ht
                      · exact mem_filter.mpr ⟨mem_univ _, htA_in⟩
                      · rcases mem_insert.mp ht with rfl | ht
                        · exact mem_filter.mpr ⟨mem_univ _, htB_in⟩
                        · rw [mem_singleton.mp ht]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                          dsimp only [A_idx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                          exact mem_filter.mpr ⟨mem_univ i, h12⟩
                    rw [hni]; exact hT3c.symm.trans_le (card_le_card hT3sub)
                · have hd2 : d3 (xs i) = 2 := by have := hxs_d3_le2 i; omega
                  have hi0 : i.1 = 0 := by by_contra hne; have := hxs_d3_gt0 i hne; omega
                  have hni : need_i i = 0 := by dsimp only [need_i]; rw [if_pos hi0]; omega
                  rw [hni]; exact Nat.zero_le _)
            (fun t i hi => by
              have ht7 : t.1 < 7 := by by_contra hge; have h7 : t.1 = 7 := (by have := t.2; omega); dsimp only [A_idx] at hi; simp only [h7, (by decide : ¬ (7 = 0)), (by decide : ¬ (7 = 1)), (by decide : ¬ (7 = 2)), (by decide : ¬ (7 = 3)), (by decide : ¬ (7 = 4)), (by decide : ¬ (7 = 5)), (by decide : ¬ (7 = 6)), or_self, ↓reduceIte] at hi; exact notMem_empty i hi
              have hnf : t ∉ forbid i := by
                dsimp only [A_idx] at hi; split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact (mem_filter.mp hi).2.2
                · exact h45_unb_12 t (Or.inl ht4) i (mem_filter.mp hi).2
                · exact h45_unb_12 t (Or.inr ht5) i (mem_filter.mp hi).2.1
                · exact (mem_filter.mp hi).2.2.2
                · exact absurd hi (notMem_empty i)
              let j : Fin 7 := ord7 ⟨t.1, ht7⟩
              have hordt : ord t = ⟨j.1, by have := j.2; omega⟩ := by simp only [ord, liftPerm8, Equiv.coe_fn_mk, j]; rw [dif_pos ht7]
              have hv : ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → xs i ∉ b.1 := fun b hb hm =>
                hnf (mem_filter.mpr ⟨mem_univ t, ⟨b, hb.trans hordt.symm, hm⟩⟩)
              have h12 : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 :=
                deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
              have ha := (havail_solo j (xs i) hv).1 (hxs_d4 i)
              have hd4i := hxs_d4 i
              rw [hordt]
              have hle_io : io t i ≤ (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - 3 := by dsimp only [io]; omega
              exact hle_io.trans ha)
            (fun t i hi => by
              have hAc3 : (A_idx t).card ≤ 3 := by
                have h1 := card_le_card (subset_univ (A_idx t)); rw [card_univ, Fintype.card_fin] at h1; omega
              have hlt : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ t.1 := by
                have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 :=
                  fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
                have hle := card_le_card hsub
                have hc : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ t.1 := by
                  have hinj : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1).card ≤ (Finset.range t.1).card :=
                    Finset.card_le_card_of_injOn (fun x : Fin 8 => x.1) (fun x hx => mem_range.mpr (mem_filter.mp hx).2) (fun a _ b _ h => Fin.ext h)
                  rw [card_range] at hinj; exact hinj
                omega
              have hmin1 := Nat.min_le_left (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
              have hmin2 := Nat.min_le_right (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card (need_i i - 1)
              have hd3_le2 := hxs_d3_le2 i
              dsimp only [A_idx] at hi
              split_ifs at hi with ht01 ht2 ht3 ht4 ht5 ht6
              · have hpos : 0 < need_i i := (mem_filter.mp hi).2.1
                have hd3_le1 : d3 (xs i) ≤ 1 := by
                  by_contra hgt
                  have hd2 : d3 (xs i) = 2 := by omega
                  have hi0 : i.1 = 0 := by by_contra hne; have := hxs_d3_gt0 i hne; omega
                  dsimp only [need_i] at hpos; rw [if_pos hi0] at hpos; omega
                dsimp only [io, need_i] at hpos hmin1 hmin2 ⊢; split_ifs at hpos hmin1 hmin2 ⊢ <;> omega
              · rcases (mem_filter.mp hi).2.1 with hd0 | ⟨hd1, h01f⟩
                · dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
                · have hcnt1 : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i).card ≤ 1 := by
                    rcases h01f with h0f | h1f
                    · have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ {(1 : Fin 8)} := fun t' ht' => by
                        have hlt' := (mem_filter.mp ht').2.1; have hnf' := (mem_filter.mp ht').2.2
                        rw [mem_singleton]; apply Fin.ext; by_contra hne; exact hnf' ((Fin.ext (by change t'.1 = 0; omega) : t' = 0) ▸ h0f)
                      exact (card_le_card hsub).trans (by simp)
                    · have hsub : (Finset.univ.filter fun t' : Fin 8 => t'.1 < t.1 ∧ t' ∉ forbid i) ⊆ {(0 : Fin 8)} := fun t' ht' => by
                        have hlt' := (mem_filter.mp ht').2.1; have hnf' := (mem_filter.mp ht').2.2
                        rw [mem_singleton]; apply Fin.ext; by_contra hne; exact hnf' ((Fin.ext (by change t'.1 = 1; omega) : t' = 1) ▸ h1f)
                      exact (card_le_card hsub).trans (by simp)
                  dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have hd0 : d3 (xs i) = 0 := (mem_filter.mp hi).2.1
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have h12 := (mem_filter.mp hi).2
                have hd3_le1 : d3 (xs i) ≤ 1 := hxs_d3_gt0 i (by omega)
                have hAc2 : (A_idx t).card ≤ 2 := by
                  have hsub : A_idx t ⊆ {i1, i2} := fun j hj => by
                    dsimp only [A_idx] at hj; rw [if_neg ht01, if_neg ht2, if_neg ht3, if_pos ht4] at hj
                    rcases (mem_filter.mp hj).2 with h1 | h2
                    · exact mem_insert_self _ _ |> fun hm => (Fin.ext h1 : j = i1) ▸ hm
                    · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h2))
                  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have hd0 := (mem_filter.mp hi).2.2
                have hAc2 : (A_idx t).card ≤ 2 := by
                  have hsub : A_idx t ⊆ {i1, i2} := fun j hj => by
                    dsimp only [A_idx] at hj; rw [if_neg ht01, if_neg ht2, if_neg ht3, if_neg ht4, if_pos ht5] at hj
                    rcases (mem_filter.mp hj).2.1 with h1 | h2
                    · exact mem_insert_self _ _ |> fun hm => (Fin.ext h1 : j = i1) ▸ hm
                    · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h2))
                  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; split_ifs at hmin1 hmin2 ⊢ <;> omega
              · have hi0 := (mem_filter.mp hi).2.1; have hd0 := (mem_filter.mp hi).2.2.1
                dsimp only [io, need_i] at hmin1 hmin2 ⊢; rw [if_pos hi0] at hmin1 hmin2 ⊢; omega
              · exact absurd hi (notMem_empty i))
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
          (fun v hv => (hxs_ran v).mp (by rw [hPlo_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
        · have hc := hN0_cov ⟨0, hm_pos⟩
          let L2v := L.filter fun e => e.card = 2 ∧ xs ⟨0, hm_pos⟩ ∈ e
          have h12 : L2v.card + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
          have hc' : need_i ⟨0, hm_pos⟩ ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
          change L2v.card - (13 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
          have hd4i := hxs_d4 ⟨0, hm_pos⟩; dsimp only [need_i] at hc'; simp only [↓reduceIte] at hc'; omega
        · intro i hi
          have hc := hN0_cov i
          let L2v := L.filter fun e => e.card = 2 ∧ xs i ∈ e
          have h12 : L2v.card + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          have hc' : need_i i ≤ (L2v ∩ Finset.univ.biUnion N0).card := hc
          change L2v.card - (12 - 8) ≤ (L2v ∩ Finset.univ.biUnion N0).card
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          have hd4i := hxs_d4 i; dsimp only [need_i] at hc'; simp only [if_neg hi0] at hc'; omega
      · have hP4 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card = 4 := by change P.card = 4; omega
        by_cases hex2 : ∃ v ∈ Finset.univ.filter (fun v : Fin 13 => mkD4 L v ≤ 1), mkD3 L v = 2
        · exact close_k8_clique_L4_P4_hi L hsize hlin hcov hb4 hMcore hn4 hinter4 hab hb3a hb3b hL3_sp hd3_eq c3 hc3 hsolo hguard_orig hP4 hex2
        · exact close_k8_clique_L4_P4_lo L hsize hlin hcov hb4 hMcore hn4 hinter4 hab hb3a hb3b hL3_sp hd3_eq c3 hc3 hsolo hguard_orig hP4 hex2

/- ## Top-level Dispatch for `n_4 = 7, n_3 = 2` -/

set_option maxHeartbeats 1200000 in
lemma close_n4_eq_7_n3_eq_2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_9 : (L.filter fun b => 3 ≤ b.card).card = 9)
    (hn4 : (L.filter fun b => b.card = 4).card = 7)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hk7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      5 ≤ (Finset.univ.filter fun j : Fin 7 =>
        ∃ b ∈ L.filter (fun a => a.card = 4), (∃ A, c3 A = j) ∧
          ∀ A, c3 A = j → A.1 = b).card) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let L3o := L.filter fun b => b.card = 3
  have hL3_un : L3 = L4 ∪ L3o := by
    ext b; simp only [L3, L4, L3o, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hge⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj43 : Disjoint L4 L3o := by
    rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hL3o_c : L3o.card = 2 := by
    have := card_union_of_disjoint hdisj43; rw [← hL3_un, hL3_9, hn4] at this; omega
  obtain ⟨b3a, b3b, hab, hL3o_eq⟩ := Finset.card_eq_two.mp hL3o_c
  have hb3a : b3a ∈ L3o := hL3o_eq ▸ mem_insert_self b3a {b3b}
  have hb3b : b3b ∈ L3o := hL3o_eq ▸ mem_insert_of_mem (mem_singleton_self b3b)
  have hL3_sp : L3 = mkL4 L ∪ {b3a, b3b} := by rw [hL3_un, hL3o_eq]; rfl
  have hd3_eq : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0) := fun v => by
    dsimp only [mkD3]
    have heq : (L.filter fun b => b.card = 3 ∧ v ∈ b) = L3o.filter fun b => v ∈ b := by
      ext b; simp only [L3o, mem_filter, and_assoc]
    rw [heq, hL3o_eq]
    by_cases ha : v ∈ b3a <;> by_cases hb : v ∈ b3b <;> simp [ha, hb, hab, filter_insert, filter_singleton]
  have hne_34 : ∀ a ∈ L4, a ≠ b3a ∧ a ≠ b3b := fun a ha =>
    ⟨fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hb3a).2] at this; omega,
     fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hb3b).2] at this; omega⟩
  -- Helper: if `∃ b1 ∈ L4, Disjoint b1 b3a` and `∃ b2 ∈ L4, Disjoint b2 b3b` with `b1 ≠ b2`, that gives a 7-coloring with 5 solo 4-blocks, contradicting `hk7`!
  have hkill_two_pair3 : ∀ b1 ∈ L4, ∀ b2 ∈ L4, b1 ≠ b2 → Disjoint b1 b3a → Disjoint b2 b3b → False := by
    intro b1 hb1 b2 hb2 h12 hd1a hd2b
    let L4rem := (L4.erase b1).erase b2
    have hcard5 : L4rem.card = 5 := by
      dsimp only [L4rem]; rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hb2⟩), card_erase_of_mem hb1, hn4]
    let eR : ↑L4rem ≃ Fin 5 := L4rem.equivFinOfCardEq hcard5
    let c3 : ↑L3 → Fin 7 := fun A =>
      if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
      else if A.1 = b1 ∨ A.1 = b3a then ⟨5, by omega⟩
      else ⟨6, by omega⟩
    have hcl : ∀ A : ↑L3, A.1 ∉ L4rem → A.1 = b1 ∨ A.1 = b3a ∨ A.1 = b2 ∨ A.1 = b3b := fun A hnr => by
      have hAm : A.1 ∈ mkL4 L ∪ {b3a, b3b} := hL3_sp ▸ A.2; rcases mem_union.mp hAm with h4 | h3
      · by_cases h1 : A.1 = b1; exact Or.inl h1
        by_cases h2 : A.1 = b2; exact Or.inr (Or.inr (Or.inl h2))
        exact absurd (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h4⟩⟩) hnr
      · rcases mem_insert.mp h3 with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h2)))
    have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
      intro A B hne hint heq
      by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
      · simp only [c3, dif_pos hA, dif_pos hB] at heq
        exact hne (Subtype.ext (congrArg (fun z : ↑L4rem => z.1) (eR.injective (Fin.ext (congrArg (fun z : Fin 7 => z.1) heq)))))
      · simp only [c3, dif_pos hA, dif_neg hB] at heq
        have := (eR ⟨A.1, hA⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; omega)
      · simp only [c3, dif_neg hA, dif_pos hB] at heq
        have := (eR ⟨B.1, hB⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; omega)
      · simp only [c3, dif_neg hA, dif_neg hB] at heq
        rcases hcl A hA with hA' | hA' | hA' | hA' <;> rcases hcl B hB with hB' | hB' | hB' | hB'
        all_goals try exact hne (Subtype.ext (hA'.trans hB'.symm))
        all_goals try (rw [hA', hB'] at hint; obtain ⟨z, hz⟩ := hint; first
          | exact Finset.disjoint_left.mp hd1a (mem_inter.mp hz).1 (mem_inter.mp hz).2
          | exact Finset.disjoint_right.mp hd1a (mem_inter.mp hz).1 (mem_inter.mp hz).2
          | exact Finset.disjoint_left.mp hd2b (mem_inter.mp hz).1 (mem_inter.mp hz).2
          | exact Finset.disjoint_right.mp hd2b (mem_inter.mp hz).1 (mem_inter.mp hz).2)
        all_goals (
          simp only [hA', hB', hab, hab.symm, h12, h12.symm, (hne_34 b1 hb1).1, (hne_34 b1 hb1).2,
            (hne_34 b2 hb2).1, (hne_34 b2 hb2).2, (hne_34 b1 hb1).1.symm, (hne_34 b1 hb1).2.symm,
            (hne_34 b2 hb2).1.symm, (hne_34 b2 hb2).2.symm, ↓reduceIte, or_self, or_true, true_or, or_false, false_or, not_true_eq_false] at heq;
          have := congrArg (fun z : Fin 7 => z.1) heq; simp at this)
    refine hk7 ⟨c3, hc3, ?_⟩
    have hle : (Finset.univ : Finset (Fin 5)).card ≤ (Finset.univ.filter fun j : Fin 7 =>
        ∃ b ∈ L4, (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card :=
      Finset.card_le_card_of_injOn (fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 7))
        (fun j _ => by
          refine mem_filter.mpr ⟨mem_univ _, (eR.symm j).1, (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2, ?_, ?_⟩
          · have hm4 := (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2
            have hm3 : (eR.symm j).1 ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hm4).1, by have := (mem_filter.mp hm4).2; omega⟩
            refine ⟨⟨(eR.symm j).1, hm3⟩, ?_⟩
            apply Fin.ext; simp only [c3, dif_pos (eR.symm j).2]; rw [Equiv.apply_symm_apply]
          · intro A hA
            by_cases hm : A.1 ∈ L4rem
            · simp only [c3, dif_pos hm] at hA
              have h1 : eR ⟨A.1, hm⟩ = j := Fin.ext (congrArg (fun z : Fin 7 => z.1) hA)
              exact congrArg Subtype.val (show (⟨A.1, hm⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
            · simp only [c3, dif_neg hm] at hA; have := j.2; split_ifs at hA <;> (have := congrArg (fun z : Fin 7 => z.1) hA; simp at this; omega))
        (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin 7 => z.1) h))
    rw [card_univ, Fintype.card_fin] at hle; exact hle
  -- Helper: sum of `d4` on a 3-block `b3` >= number of 4-blocks hit by `b3`!
  have hsum_ge_hits : ∀ b3 ∈ L3o, (L4.filter fun a => (a ∩ b3).Nonempty).card ≤ ∑ v ∈ b3, mkD4 L v := fun b3 hb3 => by
    have hdisj : (b3 : Set (Fin 13)).PairwiseDisjoint (fun v => L4.filter fun a => v ∈ a) := fun x hx y hy hxy => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a hax hay
      have haL : a ∈ L := (mem_filter.mp (mem_filter.mp hax).1).1
      have hne : a ≠ b3 := fun h => by have := (mem_filter.mp (mem_filter.mp hax).1).2; rw [h, (mem_filter.mp hb3).2] at this; omega
      have hsub : ({x, y} : Block13) ⊆ a ∩ b3 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
      have hc := (card_pair hxy).symm.trans_le (card_le_card hsub)
      have hl := hlin a haL b3 (mem_filter.mp hb3).1 hne; omega
    have hun : b3.biUnion (fun v => L4.filter fun a => v ∈ a) = L4.filter fun a => (a ∩ b3).Nonempty := by
      ext a; rw [mem_biUnion, mem_filter]; constructor
      · rintro ⟨v, hv, ha⟩; exact ⟨(mem_filter.mp ha).1, ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2, hv⟩⟩⟩
      · rintro ⟨ha, ⟨v, hv⟩⟩; exact ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨ha, (mem_inter.mp hv).1⟩⟩
    have hc := card_biUnion hdisj; rw [hun] at hc
    have hterm : ∀ v ∈ b3, (L4.filter fun a => v ∈ a).card = mkD4 L v := fun v _ => by
      dsimp only [L4, mkD4]; congr 1; ext a; simp [mem_filter, and_assoc]
    rw [sum_congr rfl hterm] at hc; exact hc.le
  -- Split on whether `L4` has a disjoint pair!
  by_cases hdisj4 : ∃ bA ∈ L4, ∃ bB ∈ L4, Disjoint bA bB
  · obtain ⟨bA, hbA, bB, hbB, hAB⟩ := hdisj4
    have hAB_ne : bA ≠ bB := fun h => by
      have h0 : bA = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp (h ▸ hAB); have := (mem_filter.mp hbA).2; rw [h0, card_empty] at this; omega
    -- Subcase 1: Two vertex-disjoint pairs in `L4` -> `close_k7_two_pairs`!
    by_cases h2p : ∃ a₁ ∈ L4, ∃ b₁ ∈ L4, ∃ a₂ ∈ L4, ∃ b₂ ∈ L4,
        Disjoint a₁ b₁ ∧ Disjoint a₂ b₂ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂
    · obtain ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, h1, h2, h12, h14, h32, h34⟩ := h2p
      exact close_k7_two_pairs L hsize hlin hcov hb4 hMcore hn4 hab hb3a hb3b hL3_sp hd3_eq
        ha₁ hb₁ ha₂ hb₂ h1 h2 h12 h14 h32 h34
    · -- No two vertex-disjoint pairs in `L4`!
      -- Check if `Disjoint b3a b3b`: `{bA, bB}` + `{b3a, b3b}` + 5 solo 4-blocks contradicts `hk7`!
      by_cases hdab : Disjoint b3a b3b
      · let L4rem := (L4.erase bA).erase bB
        have hcard5 : L4rem.card = 5 := by
          dsimp only [L4rem]; rw [card_erase_of_mem (mem_erase.mpr ⟨hAB_ne.symm, hbB⟩), card_erase_of_mem hbA, hn4]
        let eR : ↑L4rem ≃ Fin 5 := L4rem.equivFinOfCardEq hcard5
        let c3 : ↑L3 → Fin 7 := fun A =>
          if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
          else if A.1 = bA ∨ A.1 = bB then ⟨5, by omega⟩
          else ⟨6, by omega⟩
        have hcl : ∀ A : ↑L3, A.1 ∉ L4rem → A.1 = bA ∨ A.1 = bB ∨ A.1 = b3a ∨ A.1 = b3b := fun A hnr => by
          have hAm : A.1 ∈ mkL4 L ∪ {b3a, b3b} := hL3_sp ▸ A.2; rcases mem_union.mp hAm with h4 | h3
          · by_cases h1 : A.1 = bA; exact Or.inl h1
            by_cases h2 : A.1 = bB; exact Or.inr (Or.inl h2)
            exact absurd (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h4⟩⟩) hnr
          · rcases mem_insert.mp h3 with h1 | h2
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h2)))
        have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
          intro A B hne hint heq
          by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
          · simp only [c3, dif_pos hA, dif_pos hB] at heq
            exact hne (Subtype.ext (congrArg (fun z : ↑L4rem => z.1) (eR.injective (Fin.ext (congrArg (fun z : Fin 7 => z.1) heq)))))
          · simp only [c3, dif_pos hA, dif_neg hB] at heq
            have := (eR ⟨A.1, hA⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; omega)
          · simp only [c3, dif_neg hA, dif_pos hB] at heq
            have := (eR ⟨B.1, hB⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; omega)
          · simp only [c3, dif_neg hA, dif_neg hB] at heq
            rcases hcl A hA with hA' | hA' | hA' | hA' <;> rcases hcl B hB with hB' | hB' | hB' | hB'
            all_goals try exact hne (Subtype.ext (hA'.trans hB'.symm))
            all_goals try (rw [hA', hB'] at hint; obtain ⟨z, hz⟩ := hint; first
              | exact Finset.disjoint_left.mp hAB (mem_inter.mp hz).1 (mem_inter.mp hz).2
              | exact Finset.disjoint_right.mp hAB (mem_inter.mp hz).1 (mem_inter.mp hz).2
              | exact Finset.disjoint_left.mp hdab (mem_inter.mp hz).1 (mem_inter.mp hz).2
              | exact Finset.disjoint_right.mp hdab (mem_inter.mp hz).1 (mem_inter.mp hz).2)
            all_goals (
              simp only [hA', hB', (hne_34 bA hbA).1, (hne_34 bA hbA).2, (hne_34 bB hbB).1, (hne_34 bB hbB).2,
                (hne_34 bA hbA).1.symm, (hne_34 bA hbA).2.symm, (hne_34 bB hbB).1.symm, (hne_34 bB hbB).2.symm,
                ↓reduceIte, or_self, or_true, true_or, or_false, false_or, not_true_eq_false] at heq;
              have := congrArg (fun z : Fin 7 => z.1) heq; simp at this)
        refine hk7 ⟨c3, hc3, ?_⟩
        have hle : (Finset.univ : Finset (Fin 5)).card ≤ (Finset.univ.filter fun j : Fin 7 =>
            ∃ b ∈ L4, (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card :=
          Finset.card_le_card_of_injOn (fun j : Fin 5 => (⟨j.1, by have := j.2; omega⟩ : Fin 7))
            (fun j _ => by
              refine mem_filter.mpr ⟨mem_univ _, (eR.symm j).1, (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2, ?_, ?_⟩
              · have hm4 := (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2
                have hm3 : (eR.symm j).1 ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hm4).1, by have := (mem_filter.mp hm4).2; omega⟩
                refine ⟨⟨(eR.symm j).1, hm3⟩, ?_⟩
                apply Fin.ext; simp only [c3, dif_pos (eR.symm j).2]; rw [Equiv.apply_symm_apply]
              · intro A hA
                by_cases hm : A.1 ∈ L4rem
                · simp only [c3, dif_pos hm] at hA
                  have h1 : eR ⟨A.1, hm⟩ = j := Fin.ext (congrArg (fun z : Fin 7 => z.1) hA)
                  exact congrArg Subtype.val (show (⟨A.1, hm⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
                · simp only [c3, dif_neg hm] at hA; have := j.2; split_ifs at hA <;> (have := congrArg (fun z : Fin 7 => z.1) hA; simp at this; omega))
            (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin 7 => z.1) h))
        rw [card_univ, Fintype.card_fin] at hle; exact hle
      · -- `(b3a ∩ b3b).Nonempty`!
        obtain ⟨x, hxab⟩ := Finset.not_disjoint_iff.mp hdab
        have hxa : x ∈ b3a := hxab.1; have hxb : x ∈ b3b := hxab.2
        -- Check if there is ANY `bA', bB', bC' ∈ L4` with `Disjoint bA' bB'`, `bC' ∉ {bA', bB'}`, and `Disjoint bC' b3a ∨ Disjoint bC' b3b`!
        by_cases hpair3 : ∃ a ∈ L4, ∃ b ∈ L4, ∃ c ∈ L4, Disjoint a b ∧ c ≠ a ∧ c ≠ b ∧ (Disjoint c b3a ∨ Disjoint c b3b)
        · obtain ⟨a, ha, b, hb, c, hc, hdab', hca, hcb, hdisj3⟩ := hpair3
          rcases hdisj3 with hca3 | hcb3
          · exact close_k7_pair_and_3 L hsize hlin hcov hb4 hMcore hn4 hab hb3a hb3b hL3_sp hd3_eq ha hb hc hdab' hca hcb hca3
          · have hL3_sp' : L.filter (fun b => 3 ≤ b.card) = mkL4 L ∪ {b3b, b3a} := by
              change L3 = mkL4 L ∪ {b3b, b3a}; rw [hL3_sp]; congr 1; ext z; simp [or_comm]
            have hd3_eq' : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3b then 1 else 0) + (if v ∈ b3a then 1 else 0) := fun v => by
              rw [hd3_eq v]; omega
            exact close_k7_pair_and_3 L hsize hlin hcov hb4 hMcore hn4 hab.symm hb3b hb3a hL3_sp' hd3_eq' ha hb hc hdab' hca hcb hcb3
        · -- Then `k4 = 0` (since `k4 >= 1` gives `v0 ∉ bA, v0 ∉ bB` and `bC` through `v0` disjoint from `b3a`, hitting `hpair3`!)
          have hk4_0 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v0 hv0
            have hd4v0 : mkD4 L v0 = 4 := (mem_filter.mp hv0).2
            obtain ⟨_, hmiss, hnav⟩ := k4_ge1_props L hsize hlin hcov hb4 hd4v0
            obtain ⟨hnbA, hnbB⟩ := hnav bA hbA bB hbB hAB
            obtain ⟨bC, hbCL4, hv0C, hC3a⟩ := hmiss b3a hb3a
            exact hpair3 ⟨bA, hbA, bB, hbB, bC, hbCL4, hAB, fun h => hnbA (h ▸ hv0C), fun h => hnbB (h ▸ hv0C), Or.inl hC3a⟩
          -- Now check `c2 >= 38` vs `c2 <= 36`!
          by_cases hc2_38 : 38 ≤ ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
          · exact close_k8_disj_pair L hsize hlin hcov hb4 hMcore hn4 hab hb3a hb3b hL3_sp hd3_eq hbA hbB hAB
              (Or.inl ⟨hk4_0, hc2_38⟩)
          · -- `c2 <= 36`, so there are `>= 3` unordered disjoint pairs in `L4` (`>= 6` ordered pairs in `L4.offDiag`)!
            -- Since there is no 2-matching (`h2p`) and no triangle (`hno34`), all disjoint pairs form a star centered at `b0 ∈ {bA, bB}` with `>= 2` leaves!
            have hnd_ge6 : 5 ≤ (L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty).card := by
              have hsp := card_filter_add_card_filter_not (s := L4.offDiag) (p := fun p => (p.1 ∩ p.2).Nonempty)
              have hoff : L4.offDiag.card = 42 := by rw [Finset.offDiag_card, hn4]
              dsimp only [L4] at hsp hoff ⊢; dsimp only [mkL4] at hc2_38; omega
            -- Pick a star center `b0 ∈ {bA, bB}` with `>= 2` disjoint blocks in `L4`:
            have hex_star : ∃ b0 ∈ L4, ∃ b1 ∈ L4, ∃ b2 ∈ L4, b1 ≠ b2 ∧ Disjoint b0 b1 ∧ Disjoint b0 b2 := by
              -- Any ordered disjoint pair `p` not equal to `(bA, bB)` or `(bB, bA)` must share a vertex with `{bA, bB}` (else `h2p`!)
              have hgt2 : 2 < (L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty).card := by omega
              let D2 : Finset (Block13 × Block13) := {(bA, bB), (bB, bA)}
              have hD2_c : D2.card ≤ 2 := by exact (card_insert_le _ _).trans (by simp)
              have hne_sdiff : ((L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty) \ D2).Nonempty := by
                have h1 := card_sdiff_add_card_inter (L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty) D2
                have h2 : ((L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty) ∩ D2).card ≤ D2.card := card_le_card inter_subset_right
                exact Finset.card_pos.mp (by omega)
              obtain ⟨⟨c1, c2'⟩, hp⟩ := hne_sdiff
              obtain ⟨hpf, hpn⟩ := mem_sdiff.mp hp
              obtain ⟨hpo, hnd⟩ := mem_filter.mp hpf
              obtain ⟨hc1L4, hc2L4, hc12⟩ := mem_offDiag.mp hpo
              have hdisj_c : Disjoint c1 c2' := by rwa [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
              by_cases h1A : c1 = bA
              · have hc2nB : c2' ≠ bB := fun h => hpn (by simp [D2, h1A, h])
                exact ⟨bA, hbA, bB, hbB, c2', hc2L4, hc2nB.symm, hAB, h1A ▸ hdisj_c⟩
              · by_cases h1B : c1 = bB
                · have hc2nA : c2' ≠ bA := fun h => hpn (by simp [D2, h1B, h])
                  exact ⟨bB, hbB, bA, hbA, c2', hc2L4, hc2nA.symm, hAB.symm, h1B ▸ hdisj_c⟩
                · by_cases h2A : c2' = bA
                  · exact ⟨bA, hbA, bB, hbB, c1, hc1L4, fun h => h1B h.symm, hAB, (h2A ▸ hdisj_c).symm⟩
                  · by_cases h2B : c2' = bB
                    · exact ⟨bB, hbB, bA, hbA, c1, hc1L4, fun h => h1A h.symm, hAB.symm, (h2B ▸ hdisj_c).symm⟩
                    · exact absurd ⟨bA, hbA, bB, hbB, c1, hc1L4, c2', hc2L4, hAB, hdisj_c,
                        fun h => h1A h.symm, fun h => h2A h.symm, fun h => h1B h.symm, fun h => h2B h.symm⟩ h2p
            obtain ⟨b0, hb0, b1, hb1, b2, hb2, h12, hd01, hd02⟩ := hex_star
            -- Then BOTH `b3a` and `b3b` hit ALL 6 blocks of `L4.erase b0`!
            have hhits6 : ∀ c ∈ L4.erase b0, (c ∩ b3a).Nonempty ∧ (c ∩ b3b).Nonempty := fun c hc => by
              obtain ⟨hc0, hcL4⟩ := mem_erase.mp hc
              have hhit_both : ∀ b' ∈ L4, Disjoint b0 b' → c ≠ b' → (c ∩ b3a).Nonempty ∧ (c ∩ b3b).Nonempty := fun b' hb' hd0' hcb' =>
                ⟨by by_contra h; exact hpair3 ⟨b0, hb0, b', hb', c, hcL4, hd0', hc0, hcb', Or.inl (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))⟩,
                 by by_contra h; exact hpair3 ⟨b0, hb0, b', hb', c, hcL4, hd0', hc0, hcb', Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))⟩⟩
              by_cases hc1 : c = b1
              · exact hhit_both b2 hb2 hd02 (hc1 ▸ h12)
              · exact hhit_both b1 hb1 hd01 hc1
            have hcomm6 : 6 ≤ ((mkL4 L).filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty).card := by
              have hsub : L4.erase b0 ⊆ (mkL4 L).filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty := fun c hc =>
                mem_filter.mpr ⟨(mem_erase.mp hc).2, hhits6 c hc⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem hb0, hn4] at hc; exact hc
            have hcb := common_L4_hits_bound L hlin hab hb3a hb3b hxa hxb
            have hd4x_ge2 : 2 ≤ mkD4 L x := by have := hcomm6.trans hcb; omega
            have hd3x_ge2 : 2 ≤ mkD3 L x := by rw [hd3_eq x, if_pos hxa, if_pos hxb]
            have h12x : (L.filter fun b => b.card = 2 ∧ x ∈ b).card + 3 * mkD4 L x + 2 * mkD3 L x = 12 := deg_eq_12_gen L hsize hlin hcov hb4 x
            have hd4x_eq2 : mkD4 L x = 2 := by omega
            have hsum_a : 6 ≤ ∑ v ∈ b3a, mkD4 L v := by
              have hsub : L4.erase b0 ⊆ L4.filter fun a => (a ∩ b3a).Nonempty := fun c hc =>
                mem_filter.mpr ⟨(mem_erase.mp hc).2, (hhits6 c hc).1⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem hb0, hn4] at hc
              exact hc.trans (hsum_ge_hits b3a hb3a)
            have hsum_b : 6 ≤ ∑ v ∈ b3b, mkD4 L v := by
              have hsub : L4.erase b0 ⊆ L4.filter fun a => (a ∩ b3b).Nonempty := fun c hc =>
                mem_filter.mpr ⟨(mem_erase.mp hc).2, (hhits6 c hc).2⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem hb0, hn4] at hc
              exact hc.trans (hsum_ge_hits b3b hb3b)
            exact close_k8_disj_pair L hsize hlin hcov hb4 hMcore hn4 hab hb3a hb3b hL3_sp hd3_eq hbA hbB hAB
              (Or.inr ⟨x, hxa, hxb, hd4x_eq2, hsum_a, hsum_b, Or.inl hk4_0⟩)
  · -- `L4` is pairwise intersecting (`c2 = 42`)!
    have hinter4 : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, (a ∩ b).Nonempty := fun a ha b hb => by
      by_contra h; exact hdisj4 ⟨a, ha, b, hb, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)⟩
    have hc2_42 : ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42 := by
      have heq : ((mkL4 L).offDiag).filter (fun p => (p.1 ∩ p.2).Nonempty) = (mkL4 L).offDiag := by
        ext p; simp only [mem_filter, and_iff_left_iff_imp]; intro hp
        exact hinter4 p.1 (mem_offDiag.mp hp).1 p.2 (mem_offDiag.mp hp).2.1
      rw [heq, Finset.offDiag_card]; dsimp only [mkL4]; rw [hn4]
    by_cases hdab : Disjoint b3a b3b
    · -- `Disjoint b3a b3b`: at least one hits all 7 of `L4` (else `hk7`), so `k4 = 0`, color `0..6` = `L4`, `7` = `{b3a, b3b}`!
      have hex_hit7 : (∀ a ∈ L4, (a ∩ b3a).Nonempty) ∨ (∀ a ∈ L4, (a ∩ b3b).Nonempty) := by
        by_contra hno; push Not at hno
        obtain ⟨⟨b1, hb1, hnd1⟩, ⟨b2, hb2, hnd2⟩⟩ := hno
        have hd1 : Disjoint b1 b3a := Finset.disjoint_iff_inter_eq_empty.mpr hnd1
        have hd2 : Disjoint b2 b3b := Finset.disjoint_iff_inter_eq_empty.mpr hnd2
        by_cases h12 : b1 = b2
        · -- `{b1, b3a, b3b}` in color 6, 6 solo 4-blocks in colors `0..5` -> contradicts `hk7`!
          subst h12
          let L4rem := L4.erase b1
          have hcard6 : L4rem.card = 6 := by rw [card_erase_of_mem hb1, hn4]
          let eR : ↑L4rem ≃ Fin 6 := L4rem.equivFinOfCardEq hcard6
          let c3 : ↑L3 → Fin 7 := fun A =>
            if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩ else ⟨6, by omega⟩
          have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
            intro A B hne hint heq
            by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
            · simp only [c3, dif_pos hA, dif_pos hB] at heq
              exact hne (Subtype.ext (congrArg (fun z : ↑L4rem => z.1) (eR.injective (Fin.ext (congrArg (fun z : Fin 7 => z.1) heq)))))
            · simp only [c3, dif_pos hA, dif_neg hB] at heq; have := (eR ⟨A.1, hA⟩).2; have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; omega
            · simp only [c3, dif_neg hA, dif_pos hB] at heq; have := (eR ⟨B.1, hB⟩).2; have := congrArg (fun z : Fin 7 => z.1) heq; simp at this; omega
            · have hcl : ∀ C : ↑L3, C.1 ∉ L4rem → C.1 = b1 ∨ C.1 = b3a ∨ C.1 = b3b := fun C hnr => by
                have hCm : C.1 ∈ mkL4 L ∪ {b3a, b3b} := hL3_sp ▸ C.2; rcases mem_union.mp hCm with h4 | h3
                · by_cases h1 : C.1 = b1; exact Or.inl h1; exact absurd (mem_erase.mpr ⟨h1, h4⟩) hnr
                · rcases mem_insert.mp h3 with h1 | h2; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (mem_singleton.mp h2))
              rcases hcl A hA with hA' | hA' | hA' <;> rcases hcl B hB with hB' | hB' | hB'
              all_goals try exact hne (Subtype.ext (hA'.trans hB'.symm))
              all_goals (rw [hA', hB'] at hint; obtain ⟨z, hz⟩ := hint; first
                | exact Finset.disjoint_left.mp hd1 (mem_inter.mp hz).1 (mem_inter.mp hz).2
                | exact Finset.disjoint_right.mp hd1 (mem_inter.mp hz).1 (mem_inter.mp hz).2
                | exact Finset.disjoint_left.mp hd2 (mem_inter.mp hz).1 (mem_inter.mp hz).2
                | exact Finset.disjoint_right.mp hd2 (mem_inter.mp hz).1 (mem_inter.mp hz).2
                | exact Finset.disjoint_left.mp hdab (mem_inter.mp hz).1 (mem_inter.mp hz).2
                | exact Finset.disjoint_right.mp hdab (mem_inter.mp hz).1 (mem_inter.mp hz).2)
          refine hk7 ⟨c3, hc3, ?_⟩
          have hle : (Finset.univ : Finset (Fin 6)).card ≤ (Finset.univ.filter fun j : Fin 7 =>
              ∃ b ∈ L4, (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card :=
            Finset.card_le_card_of_injOn (fun j : Fin 6 => (⟨j.1, by have := j.2; omega⟩ : Fin 7))
              (fun j _ => by
                refine mem_filter.mpr ⟨mem_univ _, (eR.symm j).1, (mem_erase.mp (eR.symm j).2).2, ?_, ?_⟩
                · have hm4 := (mem_erase.mp (eR.symm j).2).2
                  have hm3 : (eR.symm j).1 ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hm4).1, by have := (mem_filter.mp hm4).2; omega⟩
                  refine ⟨⟨(eR.symm j).1, hm3⟩, ?_⟩
                  apply Fin.ext; simp only [c3, dif_pos (eR.symm j).2]; rw [Equiv.apply_symm_apply]
                · intro A hA
                  by_cases hm : A.1 ∈ L4rem
                  · simp only [c3, dif_pos hm] at hA
                    have h1 : eR ⟨A.1, hm⟩ = j := Fin.ext (congrArg (fun z : Fin 7 => z.1) hA)
                    exact congrArg Subtype.val (show (⟨A.1, hm⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
                  · simp only [c3, dif_neg hm] at hA; have := j.2; have := congrArg (fun z : Fin 7 => z.1) hA; simp at this; omega)
              (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin 7 => z.1) h))
          rw [card_univ, Fintype.card_fin] at hle; dsimp only [L4, L3] at hle; omega
        · exact hkill_two_pair3 b1 hb1 b2 hb2 h12 hd1 hd2
      have hk4_0 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v0 hv0
        obtain ⟨_, hmiss, _⟩ := k4_ge1_props L hsize hlin hcov hb4 (mem_filter.mp hv0).2
        rcases hex_hit7 with ha7 | hb7
        · obtain ⟨a, ha, _, hda⟩ := hmiss b3a hb3a
          obtain ⟨z, hz⟩ := ha7 a ha; exact Finset.disjoint_left.mp hda (mem_inter.mp hz).1 (mem_inter.mp hz).2
        · obtain ⟨a, ha, _, hdb⟩ := hmiss b3b hb3b
          obtain ⟨z, hz⟩ := hb7 a ha; exact Finset.disjoint_left.mp hdb (mem_inter.mp hz).1 (mem_inter.mp hz).2
      let eL4 : ↑L4 ≃ Fin 7 := L4.equivFinOfCardEq hn4
      let c3 : ↑L3 → Fin 8 := fun A =>
        if h : A.1 ∈ L4 then ⟨(eL4 ⟨A.1, h⟩).1, by have := (eL4 ⟨A.1, h⟩).2; omega⟩ else ⟨7, by omega⟩
      have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
        intro A B hne hint heq
        by_cases hA : A.1 ∈ L4 <;> by_cases hB : B.1 ∈ L4
        · simp only [c3, dif_pos hA, dif_pos hB] at heq
          exact hne (Subtype.ext (congrArg (fun z : ↑L4 => z.1) (eL4.injective (Fin.ext (congrArg (fun z : Fin 8 => z.1) heq)))))
        · simp only [c3, dif_pos hA, dif_neg hB] at heq; have := (eL4 ⟨A.1, hA⟩).2; have := congrArg (fun z : Fin 8 => z.1) heq; simp at this; omega
        · simp only [c3, dif_neg hA, dif_pos hB] at heq; have := (eL4 ⟨B.1, hB⟩).2; have := congrArg (fun z : Fin 8 => z.1) heq; simp at this; omega
        · have hcl : ∀ C : ↑L3, C.1 ∉ L4 → C.1 = b3a ∨ C.1 = b3b := fun C hnr => by
            have hCm : C.1 ∈ mkL4 L ∪ {b3a, b3b} := hL3_sp ▸ C.2; rcases mem_union.mp hCm with h4 | h3
            · exact absurd h4 hnr
            · rcases mem_insert.mp h3 with h1 | h2; exact Or.inl h1; exact Or.inr (mem_singleton.mp h2)
          rcases hcl A hA with hA' | hA' <;> rcases hcl B hB with hB' | hB'
          all_goals try exact hne (Subtype.ext (hA'.trans hB'.symm))
          all_goals (rw [hA', hB'] at hint; obtain ⟨z, hz⟩ := hint; first
            | exact Finset.disjoint_left.mp hdab (mem_inter.mp hz).1 (mem_inter.mp hz).2
            | exact Finset.disjoint_right.mp hdab (mem_inter.mp hz).1 (mem_inter.mp hz).2)
      refine close_k8_clique_L4 L hsize hlin hcov hb4 hMcore hn4 hinter4 hab hb3a hb3b hL3_sp hd3_eq c3 hc3 ?_
        (Or.inl ⟨hk4_0, by omega⟩)
      intro t
      have hm4 : (eL4.symm t).1 ∈ L4 := (eL4.symm t).2
      have hm3 : (eL4.symm t).1 ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hm4).1, by have := (mem_filter.mp hm4).2; omega⟩
      refine ⟨(eL4.symm t).1, hm3, Or.inl hm4, ?_, ⟨⟨(eL4.symm t).1, hm3⟩, rfl, by apply Fin.ext; simp only [c3, dif_pos hm4]; rw [Equiv.apply_symm_apply]⟩⟩
      intro b hb
      by_cases hm : b.1 ∈ L4
      · simp only [c3, dif_pos hm] at hb
        have h1 : eL4 ⟨b.1, hm⟩ = t := Fin.ext (congrArg (fun z : Fin 8 => z.1) hb)
        exact congrArg Subtype.val (show (⟨b.1, hm⟩ : ↑L4) = eL4.symm t by rw [← h1, Equiv.symm_apply_apply])
      · simp only [c3, dif_neg hm] at hb; have := t.2; have := congrArg (fun z : Fin 8 => z.1) hb; simp at this; omega
    · -- `(b3a ∩ b3b).Nonempty` on `c2 = 42`!
      obtain ⟨x, hxab⟩ := Finset.not_disjoint_iff.mp hdab
      have hxa : x ∈ b3a := hxab.1; have hxb : x ∈ b3b := hxab.2
      -- By `common_L4_hits_bound`, at least one of `b3a, b3b` misses some `b1 ∈ L4`!
      have hex_miss : (∃ b1 ∈ L4, Disjoint b1 b3b) ∨ (∃ b1 ∈ L4, Disjoint b1 b3a) := by
        by_contra hno; push Not at hno
        have h7 : ((mkL4 L).filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty).card = 7 := by
          have heq : ((mkL4 L).filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty) = L4 := by
            ext a; simp only [mkL4, L4, mem_filter, and_iff_left_iff_imp]; intro ha
            exact ⟨by by_contra h; exact hno.2 a (mem_filter.mpr ha) (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)), by by_contra h; exact hno.1 a (mem_filter.mpr ha) (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))⟩
          rw [heq]; exact hn4
        have hcb := common_L4_hits_bound L hlin hab hb3a hb3b hxa hxb
        have hd3x : mkD3 L x = 2 := by rw [hd3_eq x, if_pos hxa, if_pos hxb]
        have h12x : (L.filter fun b => b.card = 2 ∧ x ∈ b).card + 3 * mkD4 L x + 2 * mkD3 L x = 12 := deg_eq_12_gen L hsize hlin hcov hb4 x
        rw [h7] at hcb; omega
      have hclose_oriented : ∀ (ba bb : Block13) (hba_ne_bb : ba ≠ bb)
          (hba : ba ∈ L3o) (hbb : bb ∈ L3o)
          (hsp : L3 = mkL4 L ∪ {ba, bb})
          (hd3' : ∀ v : Fin 13, mkD3 L v = (if v ∈ ba then 1 else 0) + (if v ∈ bb then 1 else 0))
          (hx_a : x ∈ ba) (hx_b : x ∈ bb)
          (b1 : Block13) (hb1 : b1 ∈ L4) (hd1b : Disjoint b1 bb), False := by
        intro ba bb hne_ab hba hbb hsp hd3' hx_a hx_b b1 hb1 hd1b
        have hne_34' : ∀ a ∈ L4, a ≠ ba ∧ a ≠ bb := fun a ha =>
          ⟨fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hba).2] at this; omega,
           fun h => by have := (mem_filter.mp ha).2; rw [h, (mem_filter.mp hbb).2] at this; omega⟩
        let L4rem := L4.erase b1
        have hcard6 : L4rem.card = 6 := by rw [card_erase_of_mem hb1, hn4]
        let eR : ↑L4rem ≃ Fin 6 := L4rem.equivFinOfCardEq hcard6
        let c3 : ↑L3 → Fin 8 := fun A =>
          if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
          else if A.1 = ba then ⟨6, by omega⟩
          else ⟨7, by omega⟩
        have hcl : ∀ A : ↑L3, A.1 ∉ L4rem → A.1 = ba ∨ A.1 = b1 ∨ A.1 = bb := fun A hnr => by
          have hAm : A.1 ∈ mkL4 L ∪ {ba, bb} := hsp ▸ A.2; rcases mem_union.mp hAm with h4 | h3
          · by_cases h1 : A.1 = b1; exact Or.inr (Or.inl h1); exact absurd (mem_erase.mpr ⟨h1, h4⟩) hnr
          · rcases mem_insert.mp h3 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr (mem_singleton.mp h2))
        have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
          intro A B hne hint heq
          by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
          · simp only [c3, dif_pos hA, dif_pos hB] at heq
            exact hne (Subtype.ext (congrArg (fun z : ↑L4rem => z.1) (eR.injective (Fin.ext (congrArg (fun z : Fin 8 => z.1) heq)))))
          · simp only [c3, dif_pos hA, dif_neg hB] at heq; have := (eR ⟨A.1, hA⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 8 => z.1) heq; simp at this; omega)
          · simp only [c3, dif_neg hA, dif_pos hB] at heq; have := (eR ⟨B.1, hB⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 8 => z.1) heq; simp at this; omega)
          · simp only [c3, dif_neg hA, dif_neg hB] at heq
            rcases hcl A hA with hA' | hA' | hA' <;> rcases hcl B hB with hB' | hB' | hB'
            all_goals try exact hne (Subtype.ext (hA'.trans hB'.symm))
            all_goals try (rw [hA', hB'] at hint; obtain ⟨z, hz⟩ := hint; first
              | exact Finset.disjoint_left.mp hd1b (mem_inter.mp hz).1 (mem_inter.mp hz).2
              | exact Finset.disjoint_right.mp hd1b (mem_inter.mp hz).1 (mem_inter.mp hz).2)
            all_goals (
              simp only [hA', hB', hne_ab, hne_ab.symm, (hne_34' b1 hb1).1, (hne_34' b1 hb1).2, ↓reduceIte] at heq;
              have := congrArg (fun z : Fin 8 => z.1) heq; simp at this)
        have hguard : ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∧
              38 ≤ ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card) ∨
            (∃ x' : Fin 13, x' ∈ ba ∧ x' ∈ bb ∧ mkD4 L x' = 2 ∧
              6 ≤ ∑ v ∈ ba, mkD4 L v ∧ 6 ≤ ∑ v ∈ bb, mkD4 L v ∧
              ((Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0 ∨
                ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42)) := by
          by_cases hk4_0 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0
          · exact Or.inl ⟨hk4_0, by omega⟩
          · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card)
            obtain ⟨_, hmiss, _⟩ := k4_ge1_props L hsize hlin hcov hb4 (mem_filter.mp hv0).2
            obtain ⟨b2, hb2, _, hd2a⟩ := hmiss ba hba
            have hkill_pair' : ∀ c1 ∈ L4, ∀ c2 ∈ L4, c1 ≠ c2 → Disjoint c1 ba → Disjoint c2 bb → False := by
              intro c1 hc1 c2 hc2 h12 hd1 hd2
              have hcases : (ba = b3a ∧ bb = b3b) ∨ (ba = b3b ∧ bb = b3a) := by
                have ha' : ba ∈ ({b3a, b3b} : Finset Block13) := hL3o_eq ▸ hba
                have hb' : bb ∈ ({b3a, b3b} : Finset Block13) := hL3o_eq ▸ hbb
                rcases mem_insert.mp ha' with h1 | h1 <;> rcases mem_insert.mp hb' with h2 | h2
                · exact absurd (h1.trans h2.symm) hne_ab
                · exact Or.inl ⟨h1, mem_singleton.mp h2⟩
                · exact Or.inr ⟨mem_singleton.mp h1, h2⟩
                · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne_ab
              rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hkill_two_pair3 c1 hc1 c2 hc2 h12 hd1 hd2
              · exact hkill_two_pair3 c2 hc2 c1 hc1 h12.symm hd2 hd1
            have hb2_eq : b2 = b1 := by by_contra hne; exact hkill_pair' b2 hb2 b1 hb1 hne hd2a hd1b
            have hd1a : Disjoint b1 ba := hb2_eq ▸ hd2a
            have hhits6 : ∀ c ∈ L4.erase b1, (c ∩ ba).Nonempty ∧ (c ∩ bb).Nonempty := fun c hc => by
              obtain ⟨hc1, hcL4⟩ := mem_erase.mp hc
              exact ⟨by by_contra h; exact hkill_pair' c hcL4 b1 hb1 hc1 (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)) hd1b,
                by by_contra h; exact hkill_pair' b1 hb1 c hcL4 hc1.symm hd1a (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))⟩
            have hcomm6 : 6 ≤ ((mkL4 L).filter fun a => (a ∩ ba).Nonempty ∧ (a ∩ bb).Nonempty).card := by
              have hsub : L4.erase b1 ⊆ (mkL4 L).filter fun a => (a ∩ ba).Nonempty ∧ (a ∩ bb).Nonempty := fun c hc =>
                mem_filter.mpr ⟨(mem_erase.mp hc).2, hhits6 c hc⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem hb1, hn4] at hc; exact hc
            have hcb := common_L4_hits_bound L hlin hne_ab hba hbb hx_a hx_b
            have hd3x : mkD3 L x = 2 := by rw [hd3' x, if_pos hx_a, if_pos hx_b]
            have h12x : (L.filter fun b => b.card = 2 ∧ x ∈ b).card + 3 * mkD4 L x + 2 * mkD3 L x = 12 := deg_eq_12_gen L hsize hlin hcov hb4 x
            have hd4x_eq2 : mkD4 L x = 2 := by have hle := hcomm6.trans hcb; omega
            have hsum_a : 6 ≤ ∑ v ∈ ba, mkD4 L v := by
              have hsub : L4.erase b1 ⊆ L4.filter fun a => (a ∩ ba).Nonempty := fun c hc =>
                mem_filter.mpr ⟨(mem_erase.mp hc).2, (hhits6 c hc).1⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem hb1, hn4] at hc
              exact hc.trans (hsum_ge_hits ba hba)
            have hsum_b : 6 ≤ ∑ v ∈ bb, mkD4 L v := by
              have hsub : L4.erase b1 ⊆ L4.filter fun a => (a ∩ bb).Nonempty := fun c hc =>
                mem_filter.mpr ⟨(mem_erase.mp hc).2, (hhits6 c hc).2⟩
              have hc := card_le_card hsub; rw [card_erase_of_mem hb1, hn4] at hc
              exact hc.trans (hsum_ge_hits bb hbb)
            exact Or.inr ⟨x, hx_a, hx_b, hd4x_eq2, hsum_a, hsum_b, Or.inr hc2_42⟩
        refine close_k8_clique_L4 L hsize hlin hcov hb4 hMcore hn4 hinter4 hne_ab hba hbb hsp hd3' c3 hc3 ?_ hguard
        intro t
        by_cases ht6 : t.1 < 6
        · let j6 : Fin 6 := ⟨t.1, ht6⟩
          have hm4 : (eR.symm j6).1 ∈ L4 := (mem_erase.mp (eR.symm j6).2).2
          have hm3 : (eR.symm j6).1 ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hm4).1, by have := (mem_filter.mp hm4).2; omega⟩
          refine ⟨(eR.symm j6).1, hm3, Or.inl hm4, ?_, ⟨⟨(eR.symm j6).1, hm3⟩, rfl, ?_⟩⟩
          · intro b hb
            by_cases hm : b.1 ∈ L4rem
            · simp only [c3, dif_pos hm] at hb
              have h1 : eR ⟨b.1, hm⟩ = j6 := Fin.ext (congrArg (fun z : Fin 8 => z.1) hb)
              exact congrArg Subtype.val (show (⟨b.1, hm⟩ : ↑L4rem) = eR.symm j6 by rw [← h1, Equiv.symm_apply_apply])
            · simp only [c3, dif_neg hm] at hb; split_ifs at hb <;> (have := congrArg (fun z : Fin 8 => z.1) hb; simp at this; omega)
          · apply Fin.ext; simp only [c3, dif_pos (eR.symm j6).2]; rw [Equiv.apply_symm_apply]
        · have ht6e : t.1 = 6 := by have := t.2; omega
          have hm3 : ba ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hba).1, by have := (mem_filter.mp hba).2; omega⟩
          have hnr : ba ∉ L4rem := fun h => (hne_34' ba (mem_erase.mp h).2).1 rfl
          refine ⟨ba, hm3, Or.inr rfl, ?_, ⟨⟨ba, hm3⟩, rfl, by simp only [c3, dif_neg hnr, if_pos rfl]; exact Fin.ext (by simp; omega)⟩⟩
          intro b hb
          by_cases hm : b.1 ∈ L4rem
          · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 8 => z.1) hb; simp at this; omega
          · simp only [c3, dif_neg hm] at hb; by_cases hba' : b.1 = ba; exact hba'
            simp only [if_neg hba'] at hb; have := congrArg (fun z : Fin 8 => z.1) hb; simp at this; omega
      rcases hex_miss with ⟨b1, hb1, hd1b⟩ | ⟨b1, hb1, hd1a⟩
      · exact hclose_oriented b3a b3b hab hb3a hb3b hL3_sp hd3_eq hxa hxb b1 hb1 hd1b
      · have hL3_sp' : L3 = mkL4 L ∪ {b3b, b3a} := by rw [hL3_sp]; congr 1; ext z; simp [or_comm]
        have hd3_eq' : ∀ v : Fin 13, mkD3 L v = (if v ∈ b3b then 1 else 0) + (if v ∈ b3a then 1 else 0) := fun v => by
          rw [hd3_eq v]; omega
        exact hclose_oriented b3b b3a hab.symm hb3b hb3a hL3_sp' hd3_eq' hxb hxa b1 hb1 hd1a

end E19H44H2H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3_9 _hLlo _hLhi _hW12 hb4 hn4 hno34 hk7
  exact (E19H44H2H1.close_n4_eq_7_n3_eq_2 L hsize hlin hcov hb4 hMcore hL3_9 hn4 hno34 hk7).elim

end
