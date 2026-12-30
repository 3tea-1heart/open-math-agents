import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1
/-! Reduction 1: closes |P| >= 3 for n=13, n_4=7, 10 <= |L_3| <= 12. -/
section
open Finset
open scoped Classical
open E19H44Core
namespace E19H44H2R1Sec3
private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card
private abbrev mkD3 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 3 ∧ v ∈ b).card
private abbrev mkD2 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 2 ∧ v ∈ b).card
private abbrev mkU {k : ℕ} (L : Finset Block13) (c3 : ↑(mkL3 L) → Fin k) (c : Fin k) : Block13 :=
 (univ.filter fun b : ↑(mkL3 L) => c3 b = c).biUnion fun b => b.1
private abbrev mkRv (L : Finset Block13) (v : Fin 13) : Block13 :=
 univ.filter fun w : Fin 13 => ({v, w} : Block13) ∈ L.filter fun e => e.card = 2
private lemma P_ge_3_struct (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (hn4 : (mkL4 L).card = 7)
   (hP3 : 3 ≤ (univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card) :
   let P := univ.filter fun v : Fin 13 => mkD4 L v ≤ 1
   let c2 := ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
   (∀ v ∈ P, mkD4 L v = 1) ∧
   (P.card = 3 ∨ P.card = 4) ∧
   (c2 = 40 ∨ c2 = 42) ∧
   (P.card = 4 → c2 = 42 ∧ (univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0) ∧
   (c2 = 40 → P.card = 3 ∧ (univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0) ∧
   (∀ b ∈ mkL4 L, (b ∩ P).card ≤ 1) := by
 intro P c2
 have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
 obtain ⟨hmag_eq, hmag_le⟩ := hmag
 rw [hn4] at hmag_eq hmag_le
 let W0 := univ.filter fun v : Fin 13 => mkD4 L v = 0
 let W1 := univ.filter fun v : Fin 13 => mkD4 L v = 1
 let K4 := univ.filter fun v : Fin 13 => mkD4 L v = 4
 have hP_sp : P.card = W0.card + W1.card := by
   have hun : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
   have hdj : Disjoint W0 W1 := by
     rw [disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
   rw [hun, card_union_of_disjoint hdj]
 have hcf_eq : 34 + 6 * W0.card + 2 * W1.card + 2 * K4.card = c2 := by
   change 6 * W0.card + 2 * W1.card + 2 * K4.card + 16 * 7 = 78 + c2 at hmag_eq; omega
 have hc2_le : c2 ≤ 42 := by change c2 ≤ 7 * (7 - 1) at hmag_le; omega
 have hP3' : 3 ≤ P.card := hP3
 have hW0_0 : W0.card = 0 := by omega
 have hall1 : ∀ v ∈ P, mkD4 L v = 1 := fun v hv => by
   have hle := (mem_filter.mp hv).2
   by_contra hne1
   have h0 : mkD4 L v = 0 := by omega
   have : 1 ≤ W0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h0⟩⟩
   omega
 have hno2P : ∀ b ∈ mkL4 L, (b ∩ P).card ≤ 1 := by
   intro b hb; by_contra hgt1
   have hge2 : 2 ≤ (b ∩ P).card := by omega
   obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hge2
   obtain ⟨p1, p2, hp12, rfl⟩ := card_eq_two.mp hScard
   have hp1 := mem_inter.mp (hSsub (mem_insert_self p1 {p2}))
   have hp2 := mem_inter.mp (hSsub (mem_insert_of_mem (mem_singleton_self p2)))
   let R := b \ {p1, p2}
   have hR2 : R.card = 2 := by
     have hsub : ({p1, p2} : Block13) ⊆ b := insert_subset hp1.1 (singleton_subset_iff.mpr hp2.1)
     have hsp := card_sdiff_add_card_inter b {p1, p2}
     rw [inter_eq_right.mpr hsub, card_pair hp12, (mem_filter.mp hb).2] at hsp
     dsimp only [R]; omega
   obtain ⟨a, c, hac, hR_eq⟩ := card_eq_two.mp hR2
   have hhit_ac : ((mkL4 L).erase b).filter (fun b' => (b' ∩ b).Nonempty) ⊆
       (((mkL4 L).erase b).filter fun b' => a ∈ b') ∪ (((mkL4 L).erase b).filter fun b' => c ∈ b') := by
     intro b' hb'
     obtain ⟨hb'er, ⟨v, hv⟩⟩ := mem_filter.mp hb'
     obtain ⟨hvb', hvb⟩ := mem_inter.mp hv
     have hb'ne : b' ≠ b := (mem_erase.mp hb'er).1
     have hb'L4 : b' ∈ mkL4 L := (mem_erase.mp hb'er).2
     have hnp1 : v ≠ p1 := fun h => by
       subst h; have hd1 := hall1 v hp1.2
       have h2 : 2 ≤ mkD4 L v := (card_pair hb'ne).symm.trans_le (card_le_card fun x hx => by
         rcases mem_insert.mp hx with rfl | hx
         · exact mem_filter.mpr ⟨(mem_filter.mp hb'L4).1, (mem_filter.mp hb'L4).2, hvb'⟩
         · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hp1.1⟩)
       omega
     have hnp2 : v ≠ p2 := fun h => by
       subst h; have hd1 := hall1 v hp2.2
       have h2 : 2 ≤ mkD4 L v := (card_pair hb'ne).symm.trans_le (card_le_card fun x hx => by
         rcases mem_insert.mp hx with rfl | hx
         · exact mem_filter.mpr ⟨(mem_filter.mp hb'L4).1, (mem_filter.mp hb'L4).2, hvb'⟩
         · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hp2.1⟩)
       omega
     have hvR : v ∈ ({a, c} : Block13) := hR_eq ▸ mem_sdiff.mpr ⟨hvb, fun h => by
       rcases mem_insert.mp h with h1 | h2; exact hnp1 h1; exact hnp2 (mem_singleton.mp h2)⟩
     rcases mem_insert.mp hvR with rfl | hvc
     · exact mem_union_left _ (mem_filter.mpr ⟨hb'er, hvb'⟩)
     · rw [mem_singleton.mp hvc] at hvb'; exact mem_union_right _ (mem_filter.mpr ⟨hb'er, hvb'⟩)
   have hdisj_b : (((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).card ≤ (42 - c2) / 2 := by
     have hsub_off : (((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).image (fun b' => (b, b')) ∪
         (((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).image (fun b' => (b', b)) ⊆
         (mkL4 L).offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty := by
       intro p hp
       rcases mem_union.mp hp with h1 | h2
       · obtain ⟨b', hb', rfl⟩ := mem_image.mp h1
         obtain ⟨hb'er, hno⟩ := mem_filter.mp hb'
         exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb, (mem_erase.mp hb'er).2, (mem_erase.mp hb'er).1.symm⟩,
           fun h => hno (by rwa [Finset.inter_comm])⟩
       · obtain ⟨b', hb', rfl⟩ := mem_image.mp h2
         obtain ⟨hb'er, hno⟩ := mem_filter.mp hb'
         exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_erase.mp hb'er).2, hb, (mem_erase.mp hb'er).1⟩, hno⟩
     have hdj_lr : Disjoint
         ((((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).image fun b' => (b, b'))
         ((((mkL4 L).erase b).filter fun b' => ¬ (b' ∩ b).Nonempty).image fun b' => (b', b)) := by
       rw [disjoint_left]; intro p h1 h2
       obtain ⟨b1, hb1, rfl⟩ := mem_image.mp h1
       obtain ⟨b2, _, heq⟩ := mem_image.mp h2
       have h1' : b2 = b := congrArg Prod.fst heq
       have h2' : b = b1 := congrArg Prod.snd heq
       exact (mem_erase.mp (mem_filter.mp hb1).1).1 h2'.symm
     have hsp_off := card_filter_add_card_filter_not (s := (mkL4 L).offDiag)
       (p := fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty)
     rw [offDiag_card, hn4] at hsp_off
     have hle := card_le_card hsub_off
     rw [card_union_of_disjoint hdj_lr,
         card_image_of_injective _ (fun x y h => congrArg Prod.snd h),
         card_image_of_injective _ (fun x y h => congrArg Prod.fst h)] at hle
     omega
   have hhit_ge : 6 - (42 - c2) / 2 ≤ (((mkL4 L).erase b).filter fun b' => (b' ∩ b).Nonempty).card := by
     have hsp := card_filter_add_card_filter_not (s := (mkL4 L).erase b) (p := fun b' => (b' ∩ b).Nonempty)
     rw [card_erase_of_mem hb, hn4] at hsp; omega
   have ha_b : a ∈ b := (mem_sdiff.mp (hR_eq ▸ mem_insert_self a {c})).1
   have hc_b : c ∈ b := (mem_sdiff.mp (hR_eq ▸ mem_insert_of_mem (mem_singleton_self c))).1
   have hcnt_a : (((mkL4 L).erase b).filter fun b' => a ∈ b').card = mkD4 L a - 1 := by
     have heq : (mkL4 L).filter (fun b' => a ∈ b') = insert b (((mkL4 L).erase b).filter fun b' => a ∈ b') := by
       ext x; simp only [mem_filter, mem_insert, mem_erase]
       by_cases hxb : x = b
       · subst hxb; simp [ha_b]; exact mem_filter.mp hb
       · simp [hxb]
     have hd4a : ((mkL4 L).filter fun b' => a ∈ b').card = mkD4 L a := by
       congr 1; ext x; simp only [mkL4, mem_filter]; tauto
     rw [← hd4a, heq, card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]; omega
   have hcnt_c : (((mkL4 L).erase b).filter fun b' => c ∈ b').card = mkD4 L c - 1 := by
     have heq : (mkL4 L).filter (fun b' => c ∈ b') = insert b (((mkL4 L).erase b).filter fun b' => c ∈ b') := by
       ext x; simp only [mem_filter, mem_insert, mem_erase]
       by_cases hxb : x = b
       · subst hxb; simp [hc_b]; exact mem_filter.mp hb
       · simp [hxb]
     have hd4c : ((mkL4 L).filter fun b' => c ∈ b').card = mkD4 L c := by
       congr 1; ext x; simp only [mkL4, mem_filter]; tauto
     rw [← hd4c, heq, card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]; omega
   have hsum_ac : 6 - (42 - c2) / 2 ≤ (mkD4 L a - 1) + (mkD4 L c - 1) := by
     have := (card_le_card hhit_ac).trans (card_union_le _ _)
     rw [hcnt_a, hcnt_c] at this; omega
   have hda4 : mkD4 L a ≤ 4 := by have := deg_eq_12_gen L hsize hlin hcov hb4 a; change mkD2 L a + 3 * mkD4 L a + 2 * mkD3 L a = 12 at this; omega
   have hdc4 : mkD4 L c ≤ 4 := by have := deg_eq_12_gen L hsize hlin hcov hb4 c; change mkD2 L c + 3 * mkD4 L c + 2 * mkD3 L c = 12 at this; omega
   by_cases hc42 : c2 = 42
   ·
     have ha4 : mkD4 L a = 4 := by omega
     have hc4' : mkD4 L c = 4 := by omega
     have hK2 : 2 ≤ K4.card := (card_pair hac).symm.trans_le (card_le_card fun x hx => by
       rcases mem_insert.mp hx with rfl | hx
       · exact mem_filter.mpr ⟨mem_univ _, ha4⟩
       · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hc4'⟩)
     have hW1_ge3 : 3 ≤ W1.card := by omega
     omega
   ·
     have hW1_ge3 : 3 ≤ W1.card := by omega
     have hc40 : c2 = 40 := by omega
     have hK0 : K4.card = 0 := by omega
     have hda3 : mkD4 L a ≤ 3 := by
       by_contra hgt; have : 1 ≤ K4.card := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, by omega⟩⟩; omega
     have hdc3 : mkD4 L c ≤ 3 := by
       by_contra hgt; have : 1 ≤ K4.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, by omega⟩⟩; omega
     omega
 refine ⟨hall1, by omega, by omega,
   fun h4 => ⟨by omega, by change K4.card = 0; omega⟩,
   fun h40 => ⟨by omega, by change K4.card = 0; omega⟩, hno2P⟩
private lemma P4_all_3blocks_hit_P (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (hn4 : (mkL4 L).card = 7)
   (hP4 : (univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card = 4) :
   ∀ t ∈ L.filter (fun b => b.card = 3),
     (t ∩ univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).Nonempty := by
 let P := univ.filter fun v : Fin 13 => mkD4 L v ≤ 1
 have hst := P_ge_3_struct L hsize hlin hcov hb4 hn4 (by omega)
 dsimp only at hst
 obtain ⟨hall1, _, _, h4info, _, hno2P⟩ := hst
 obtain ⟨hc2_42, hK4_0⟩ := h4info hP4
 have hall_inter := all_L4_inter_of_c2_eq L (by
   change ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = (mkL4 L).card * ((mkL4 L).card - 1)
   rw [hn4]; exact hc2_42)
 have hd4_le3 : ∀ v : Fin 13, mkD4 L v ≤ 3 := fun v => by
   have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
   change mkD2 L v + 3 * mkD4 L v + 2 * mkD3 L v = 12 at h12
   by_contra hgt; have : 1 ≤ (univ.filter fun v : Fin 13 => mkD4 L v = 4).card :=
     card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, by omega⟩⟩; omega
 have hBp_all3 : ∀ p ∈ P, ∀ b ∈ mkL4 L, p ∈ b → ∀ z ∈ b.erase p, mkD4 L z = 3 := by
   intro p hp b hb hpb z hz
   have hsum : ∑ w ∈ b.erase p, (mkD4 L w - 1) = 6 := by
     have hbij : ∀ w ∈ b.erase p, mkD4 L w - 1 = (((mkL4 L).erase b).filter fun b' => w ∈ b').card := fun w hw => by
       have heq : (mkL4 L).filter (fun b' => w ∈ b') = insert b (((mkL4 L).erase b).filter fun b' => w ∈ b') := by
         ext x; simp only [mem_filter, mem_insert, mem_erase]
         by_cases hxb : x = b
         · subst hxb; simp [(mem_erase.mp hw).2]; exact mem_filter.mp hb
         · simp [hxb]
       have hd4w : ((mkL4 L).filter fun b' => w ∈ b').card = mkD4 L w := by congr 1; ext x; simp only [mkL4, mem_filter]; tauto
       rw [← hd4w, heq, card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]; omega
     rw [sum_congr rfl hbij]
     have hdj : ((b.erase p : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint (fun w => ((mkL4 L).erase b).filter fun b' => w ∈ b') := by
       intro w1 hw1 w2 hw2 hne; rw [Function.onFun, disjoint_left]; intro b' h1 h2
       have hsub : ({w1, w2} : Block13) ⊆ b' ∩ b := fun x hx => by
         rcases mem_insert.mp hx with rfl | hx
         · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_erase.mp hw1).2⟩
         · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨(mem_filter.mp h2).2, (mem_erase.mp hw2).2⟩
       have := (card_pair hne).symm.trans_le (card_le_card hsub)
       have := hlin b' (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).1 b (mem_filter.mp hb).1 (mem_erase.mp (mem_filter.mp h1).1).1
       omega
     have hun : (b.erase p).biUnion (fun w => ((mkL4 L).erase b).filter fun b' => w ∈ b') = (mkL4 L).erase b := by
       ext b'; simp only [mem_biUnion, mem_filter, mem_erase]
       constructor
       · rintro ⟨_, _, ⟨hne, hL4⟩, _⟩; exact ⟨hne, hL4⟩
       · rintro ⟨hne, hL4⟩
         obtain ⟨w, hw⟩ := hall_inter b' (mem_filter.mpr hL4) b hb hne
         obtain ⟨hwb', hwb⟩ := mem_inter.mp hw
         have hwp : w ≠ p := fun h => by
           subst h; have hd1 := hall1 w hp
           have h2 : 2 ≤ mkD4 L w := (card_pair hne).symm.trans_le (card_le_card fun x hx => by
             rcases mem_insert.mp hx with rfl | hx
             · exact mem_filter.mpr ⟨hL4.1, hL4.2, hwb'⟩
             · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hpb⟩)
           omega
         exact ⟨w, ⟨hwp, hwb⟩, ⟨hne, hL4⟩, hwb'⟩
     rw [← card_biUnion hdj, hun, card_erase_of_mem hb, hn4]
   have h1 := add_sum_erase (b.erase p) (fun w => mkD4 L w - 1) hz
   have h2 : ∑ w ∈ (b.erase p).erase z, (mkD4 L w - 1) ≤ 4 := by
     have := sum_le_sum (s := (b.erase p).erase z) fun w _ => (show mkD4 L w - 1 ≤ 2 by have := hd4_le3 w; omega)
     rw [sum_const, smul_eq_mul, card_erase_of_mem hz, card_erase_of_mem hpb, (mem_filter.mp hb).2] at this; omega
   have := hd4_le3 z; omega
 let L4_P := (mkL4 L).filter fun b => (b ∩ P).Nonempty
 let L4_noP := (mkL4 L).filter fun b => ¬ (b ∩ P).Nonempty
 have hL4_P_card : L4_P.card = 4 := by
   have hex : ∀ p ∈ P, ∃ b ∈ L4_P, p ∈ b := fun p hp => by
     have hd1 : mkD4 L p = 1 := hall1 p hp
     obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (L.filter fun b => b.card = 4 ∧ p ∈ b).card by dsimp only [mkD4] at hd1; omega)
     obtain ⟨hbL, hb4c, hpb⟩ := mem_filter.mp hb
     exact ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hbL, hb4c⟩, ⟨p, mem_inter.mpr ⟨hpb, hp⟩⟩⟩, hpb⟩
   choose fp hfpL hfpv using hex
   have hbij : P.card = L4_P.card := card_bij (fun p hp => fp p hp) (fun p hp => hfpL p hp)
     (fun p1 hp1 p2 hp2 heq => by
       by_contra hne
       have h2 : 2 ≤ (fp p1 hp1 ∩ P).card := (card_pair hne).symm.trans_le (card_le_card fun z hz => by
         rcases mem_insert.mp hz with hzp1 | hz
         · rw [hzp1]; exact mem_inter.mpr ⟨hfpv p1 hp1, hp1⟩
         · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨heq ▸ hfpv p2 hp2, hp2⟩)
       have h1 : (fp p1 hp1 ∩ P).card ≤ 1 := hno2P (fp p1 hp1) (mem_filter.mp (hfpL p1 hp1)).1
       omega)
     (fun b hb => by
       obtain ⟨hbL4, ⟨p, hp⟩⟩ := mem_filter.mp hb
       obtain ⟨hpb, hpP⟩ := mem_inter.mp hp
       refine ⟨p, hpP, ?_⟩
       by_contra hne
       have hd1 := hall1 p hpP
       have h2 : 2 ≤ mkD4 L p := (card_pair hne).symm.trans_le (card_le_card fun x hx => by
         rcases mem_insert.mp hx with rfl | hx
         · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (hfpL p hpP)).1).1,
             (mem_filter.mp (mem_filter.mp (hfpL p hpP)).1).2, hfpv p hpP⟩
         · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨(mem_filter.mp hbL4).1, (mem_filter.mp hbL4).2, hpb⟩)
       omega)
   change P.card = 4 at hP4; omega
 have hL4_noP_3 : L4_noP.card = 3 := by
   have hsp := card_filter_add_card_filter_not (s := mkL4 L) (p := fun b => (b ∩ P).Nonempty)
   rw [hn4] at hsp; change L4_P.card + L4_noP.card = 7 at hsp; omega
 have hW2_share : ∀ x y : Fin 13, x ≠ y → mkD4 L x = 2 → mkD4 L y = 2 → ∃ b ∈ mkL4 L, x ∈ b ∧ y ∈ b := by
   intro x y _ hdx hdy
   have hsub_noP : ∀ v : Fin 13, mkD4 L v = 2 → (mkL4 L).filter (fun b => v ∈ b) ⊆ L4_noP := fun v hdv b hb => by
     obtain ⟨hbL4, hvb⟩ := mem_filter.mp hb
     refine mem_filter.mpr ⟨hbL4, fun ⟨p, hp⟩ => ?_⟩
     obtain ⟨hpb, hpP⟩ := mem_inter.mp hp
     have hvp : v ≠ p := fun h => by have := hall1 p hpP; rw [h] at hdv; omega
     have := hBp_all3 p hpP b hbL4 hpb v (mem_erase.mpr ⟨hvp, hvb⟩); omega
   have hx2 : ((mkL4 L).filter fun b => x ∈ b).card = 2 := by
     have heq : (mkL4 L).filter (fun b => x ∈ b) = L.filter fun b => b.card = 4 ∧ x ∈ b := by
       ext b; simp only [mkL4, mem_filter]; tauto
     rw [heq]; exact hdx
   have hy2 : ((mkL4 L).filter fun b => y ∈ b).card = 2 := by
     have heq : (mkL4 L).filter (fun b => y ∈ b) = L.filter fun b => b.card = 4 ∧ y ∈ b := by
       ext b; simp only [mkL4, mem_filter]; tauto
     rw [heq]; exact hdy
   have hpos : 0 < (((mkL4 L).filter fun b => x ∈ b) ∩ ((mkL4 L).filter fun b => y ∈ b)).card := by
     have h1 := card_union_add_card_inter ((mkL4 L).filter fun b => x ∈ b) ((mkL4 L).filter fun b => y ∈ b)
     have h2 := card_le_card (union_subset (hsub_noP x hdx) (hsub_noP y hdy))
     omega
   obtain ⟨b, hb⟩ := card_pos.mp hpos
   exact ⟨b, (mem_filter.mp (mem_inter.mp hb).1).1, (mem_filter.mp (mem_inter.mp hb).1).2, (mem_filter.mp (mem_inter.mp hb).2).2⟩
 intro t ht; by_contra hno
 obtain ⟨htL, ht3⟩ := mem_filter.mp ht
 have ht_ge2 : ∀ v ∈ t, 2 ≤ mkD4 L v := fun v hv => by
   by_contra hlt; exact hno ⟨v, mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ v, by omega⟩⟩⟩
 have ht_d42_le1 : (t.filter fun v => mkD4 L v = 2).card ≤ 1 := by
   by_contra hgt1
   obtain ⟨S, hSs, hSc⟩ := exists_subset_card_eq (show 2 ≤ (t.filter fun v => mkD4 L v = 2).card by omega)
   obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hSc
   have hx := mem_filter.mp (hSs (mem_insert_self x {y}))
   have hy := mem_filter.mp (hSs (mem_insert_of_mem (mem_singleton_self y)))
   obtain ⟨b, hbL4, hxb, hyb⟩ := hW2_share x y hxy hx.2 hy.2
   have hne : t ≠ b := fun h => by rw [h, (mem_filter.mp hbL4).2] at ht3; omega
   have h2 : 2 ≤ (t ∩ b).card := (card_pair hxy).symm.trans_le (card_le_card fun z hz => by
     rcases mem_insert.mp hz with rfl | hz
     · exact mem_inter.mpr ⟨hx.1, hxb⟩
     · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hy.1, hyb⟩)
   have := hlin t htL b (mem_filter.mp hbL4).1 hne; omega
 have hsum_ge8 : 8 ≤ ∑ v ∈ t, mkD4 L v := by
   have hsp : ∑ v ∈ t, mkD4 L v = ∑ v ∈ t.filter (fun v => mkD4 L v = 2), mkD4 L v +
       ∑ v ∈ t.filter (fun v => ¬ mkD4 L v = 2), mkD4 L v := (sum_filter_add_sum_filter_not _ _ _).symm
   have h1 : 2 * (t.filter fun v => mkD4 L v = 2).card ≤ ∑ v ∈ t.filter (fun v => mkD4 L v = 2), mkD4 L v := by
     have := sum_le_sum (s := t.filter fun v => mkD4 L v = 2) fun v hv => (show 2 ≤ mkD4 L v by have := (mem_filter.mp hv).2; omega)
     rw [sum_const, smul_eq_mul] at this; omega
   have h2 : 3 * (t.filter fun v => ¬ mkD4 L v = 2).card ≤ ∑ v ∈ t.filter (fun v => ¬ mkD4 L v = 2), mkD4 L v := by
     have := sum_le_sum (s := t.filter fun v => ¬ mkD4 L v = 2) fun v hv => (show 3 ≤ mkD4 L v by
       have := ht_ge2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega)
     rw [sum_const, smul_eq_mul] at this; omega
   have hcs := card_filter_add_card_filter_not (s := t) (p := fun v => mkD4 L v = 2)
   omega
 have hsum_le7 : ∑ v ∈ t, mkD4 L v ≤ 7 := by
   have hdj : (t : Set (Fin 13)).PairwiseDisjoint (fun v => (mkL4 L).filter fun b => v ∈ b) := fun x hx y hy hxy => by
     rw [Function.onFun, disjoint_left]; intro b hbx hby
     have hbL4 := (mem_filter.mp hbx).1
     have hne : t ≠ b := fun h => by rw [h, (mem_filter.mp hbL4).2] at ht3; omega
     have h2 : 2 ≤ (t ∩ b).card := (card_pair hxy).symm.trans_le (card_le_card fun z hz => by
       rcases mem_insert.mp hz with rfl | hz
       · exact mem_inter.mpr ⟨hx, (mem_filter.mp hbx).2⟩
       · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hy, (mem_filter.mp hby).2⟩)
     have := hlin t htL b (mem_filter.mp hbL4).1 hne; omega
   have h1 : ∑ v ∈ t, mkD4 L v = (t.biUnion fun v => (mkL4 L).filter fun b => v ∈ b).card := by
     rw [card_biUnion hdj]
     refine sum_congr rfl fun v _ => ?_
     change (L.filter fun b => b.card = 4 ∧ v ∈ b).card = ((mkL4 L).filter fun b => v ∈ b).card
     congr 1; ext b; simp only [mkL4, mem_filter]; tauto
   rw [h1]
   exact (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)).trans (le_of_eq hn4)
 omega
private lemma build_precover_0edge (L : Finset Block13)
   (c3 : ↑(mkL3 L) → Fin 7)
   (ord : Fin 7 ≃ Fin 7)
   (need : Fin 13 → ℕ)
   (A : Fin 7 → Finset (Fin 13))
   (hforb : ∀ t : Fin 7, ∀ v ∈ A t, v ∉ mkU L c3 (ord t))
   (hneed : ∀ v : Fin 13, need v ≤ (univ.filter fun t : Fin 7 => v ∈ A t).card)
   (hcap : ∀ t : Fin 7, ∀ v ∈ A t,
     (A t).card + min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ mkU L c3 (ord t')).card (need v - 1) ≤
     (mkRv L v \ mkU L c3 (ord t)).card) :
   ∃ N0 : Fin 7 → Finset Block13,
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     (∀ v : Fin 13, need v ≤
       ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
 refine build_precover_dynamic L c3 ord need A
   (fun t v hv b hb hvb => hforb t v hv (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, hvb⟩))
   hneed (fun t v hv => ?_)
 refine le_trans (Nat.add_le_add_left (min_le_min_right _ (card_le_card fun t' ht' => ?_)) _)
   (le_trans (hcap t v hv) (Finset.card_le_card_of_injOn (fun y => ({v, y} : Block13)) ?_ ?_))
 · obtain ⟨_, hlt, hno⟩ := mem_filter.mp ht'
   refine mem_filter.mpr ⟨mem_univ _, hlt, fun hm => ?_⟩
   obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hm
   exact hno b (mem_filter.mp hb).2 hvb
 · intro y hy
   obtain ⟨hyR, hyU⟩ := mem_sdiff.mp (mem_coe.mp hy)
   obtain ⟨heL, he2⟩ := mem_filter.mp (mem_filter.mp hyR).2
   refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, mem_insert_self v {y}⟩, fun b hb => ?_⟩)
   rw [disjoint_left]; intro z hz hzb
   rcases mem_insert.mp hz with hzv | hz'
   · rw [hzv] at hzb
     exact hforb t v hv (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, hzb⟩)
   · rw [mem_singleton.mp hz'] at hzb
     exact hyU (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, hzb⟩)
 · intro y1 _ y2 _ heq
   dsimp only at heq
   have h1 : y1 ∈ ({v, y2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
   have h2 : y2 ∈ ({v, y1} : Block13) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self y2)
   rcases mem_insert.mp h1 with rfl | h1'
   · rcases mem_insert.mp h2 with rfl | h2'; rfl; exact (mem_singleton.mp h2').symm
   · exact mem_singleton.mp h1'
private lemma build_precover_1edge (L : Finset Block13)
   (c3 : ↑(mkL3 L) → Fin 7)
   (e0 : Block13) (he0_L2 : e0 ∈ L.filter fun e => e.card = 2)
   (c_init : Fin 7) (he0_disj : ∀ b : ↑(mkL3 L), c3 b = c_init → Disjoint b.1 e0)
   (e6 : Fin 6 ≃ {c : Fin 7 // c ≠ c_init})
   (ord6 : Fin 6 ≃ Fin 6)
   (need' : Fin 13 → ℕ)
   (A6 : Fin 6 → Finset (Fin 13))
   (hforb : ∀ t : Fin 6, ∀ v ∈ A6 t, v ∉ mkU L c3 (e6 (ord6 t)).1)
   (hneed : ∀ v : Fin 13, need' v ≤ (univ.filter fun t : Fin 6 => v ∈ A6 t).card)
   (hcap : ∀ t : Fin 6, ∀ v ∈ A6 t,
     (A6 t).card + min
       (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∉ mkU L c3 (e6 (ord6 t')).1).card
       (need' v - 1) +
       (if v ∈ e0 ∧ ∃ y ∈ e0, y ≠ v ∧ y ∉ mkU L c3 (e6 (ord6 t)).1 then 1 else 0) ≤
     (mkRv L v \ mkU L c3 (e6 (ord6 t)).1).card) :
   ∃ N0 : Fin 7 → Finset Block13,
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     (∀ v : Fin 13, need' v + (if v ∈ e0 then 1 else 0) ≤
       ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
 obtain ⟨L', hL'_def⟩ : ∃ L' : Finset Block13, L' = L.filter (fun b =>
     (b.card = 2 ∧ b ≠ e0) ∨ (∃ hb : b ∈ mkL3 L, c3 ⟨b, hb⟩ ≠ c_init)) := ⟨_, rfl⟩
 have hL'_L2 : L'.filter (fun e => e.card = 2) = (L.filter fun e => e.card = 2).erase e0 := by
   rw [hL'_def]; ext e; simp only [mkL3, mem_filter, mem_erase]
   constructor
   · rintro ⟨⟨heL, (⟨he2, hne⟩ | ⟨⟨_, h3⟩, _⟩)⟩, he2'⟩
     · exact ⟨hne, heL, he2⟩
     · omega
   · rintro ⟨hne, heL, he2⟩
     exact ⟨⟨heL, Or.inl ⟨he2, hne⟩⟩, he2⟩
 have hL'_L3 : ∀ b : Block13, b ∈ mkL3 L' ↔
     b ∈ mkL3 L ∧ ∀ hb : b ∈ mkL3 L, c3 ⟨b, hb⟩ ≠ c_init := by
   rw [hL'_def]; intro b; simp only [mkL3, mem_filter]
   constructor
   · rintro ⟨⟨hbL, (⟨h2, _⟩ | ⟨hb3, hne⟩)⟩, h3⟩
     · omega
     · exact ⟨hb3, fun _ => hne⟩
   · rintro ⟨hb3, hne⟩
     exact ⟨⟨hb3.1, Or.inr ⟨hb3, hne hb3⟩⟩, hb3.2⟩
 have hc3'_ex : ∃ c3' : ↑(mkL3 L') → Fin 6,
     ∀ b, c3' b = e6.symm ⟨c3 ⟨b.1, ((hL'_L3 b.1).mp b.2).1⟩, ((hL'_L3 b.1).mp b.2).2 (((hL'_L3 b.1).mp b.2).1)⟩ :=
   ⟨fun b => e6.symm ⟨c3 ⟨b.1, ((hL'_L3 b.1).mp b.2).1⟩, ((hL'_L3 b.1).mp b.2).2 (((hL'_L3 b.1).mp b.2).1)⟩, fun _ => rfl⟩
 obtain ⟨c3', hc3'_def⟩ := hc3'_ex
 have hc3'_iff : ∀ (b : ↑(mkL3 L)) (j : Fin 6),
     c3 b = (e6 j).1 ↔ ∃ hb' : b.1 ∈ mkL3 L', c3' ⟨b.1, hb'⟩ = j := by
   intro b j; constructor
   · intro h
     have hne : c3 b ≠ c_init := h.symm ▸ (e6 j).2
     have hb' : b.1 ∈ mkL3 L' := (hL'_L3 b.1).mpr ⟨b.2, fun _ => hne⟩
     refine ⟨hb', ?_⟩
     rw [hc3'_def]; apply e6.injective; simp only [Equiv.apply_symm_apply]
     exact Subtype.ext h
   · rintro ⟨hb', h⟩
     rw [hc3'_def] at h
     have := congrArg (fun x : Fin 6 => (e6 x).1) h
     simpa only [Equiv.apply_symm_apply] using this
 obtain ⟨N6, hN6_sub, hN6_match, hN6_disjB, hN6_pdisj, hN6_cov⟩ :=
   build_precover_dynamic L' c3' ord6 need' A6
     (fun t v hv b hb hvb => hforb t v hv (mem_biUnion.mpr ⟨⟨b.1, ((hL'_L3 b.1).mp b.2).1⟩,
       mem_filter.mpr ⟨mem_univ _, (hc3'_iff _ _).mpr ⟨b.2, hb⟩⟩, hvb⟩))
     hneed
     (fun t v hv => by
       have hc := hcap t v hv
       let R := mkRv L v \ mkU L c3 (e6 (ord6 t)).1
       let R' := R.filter fun y => ({v, y} : Block13) ≠ e0
       have hR'_le : R.card - (if v ∈ e0 ∧ ∃ y ∈ e0, y ≠ v ∧ y ∉ mkU L c3 (e6 (ord6 t)).1 then 1 else 0) ≤ R'.card := by
         by_cases hve0 : v ∈ e0
         · have he0_card := (mem_filter.mp he0_L2).2
           obtain ⟨y0, hy0⟩ := card_eq_one.mp (show (e0.erase v).card = 1 by rw [card_erase_of_mem hve0, he0_card])
           have he0_eq : e0 = {v, y0} := by rw [← insert_erase hve0, hy0]
           have hsub : R.erase y0 ⊆ R' := fun y hy => by
             obtain ⟨hyne, hyR⟩ := mem_erase.mp hy
             refine mem_filter.mpr ⟨hyR, fun h => ?_⟩
             rw [he0_eq] at h
             have h1 : y ∈ ({v, y0} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self y)
             rcases mem_insert.mp h1 with rfl | h1'
             · have he2 := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hyR).1).2).2
               rw [pair_eq_singleton, card_singleton] at he2; omega
             · exact hyne (mem_singleton.mp h1')
           have hle := card_le_card hsub
           by_cases hm : y0 ∈ R
           · have hy0_m := mem_erase.mp (hy0 ▸ mem_singleton_self y0)
             have hcond : v ∈ e0 ∧ ∃ y ∈ e0, y ≠ v ∧ y ∉ mkU L c3 (e6 (ord6 t)).1 :=
               ⟨hve0, y0, hy0_m.2, hy0_m.1, (mem_sdiff.mp hm).2⟩
             rw [if_pos hcond]; rw [card_erase_of_mem hm] at hle; exact hle
           · rw [erase_eq_of_notMem hm] at hle; omega
         · rw [if_neg (fun h => hve0 h.1), Nat.sub_zero]
           have hsub : R ⊆ R' := fun y hy => mem_filter.mpr ⟨hy, fun h => hve0 (h ▸ mem_insert_self v {y})⟩
           exact card_le_card hsub
       have hmid : (A6 t).card + min
           (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∉ mkU L c3 (e6 (ord6 t')).1).card
           (need' v - 1) ≤ R'.card := by
         dsimp only [R] at hR'_le; omega
       refine le_trans (Nat.add_le_add_left (min_le_min_right _ (card_le_card fun t' ht' => ?_)) _)
         (le_trans hmid (Finset.card_le_card_of_injOn (fun y => ({v, y} : Block13)) ?_ ?_))
       · obtain ⟨_, hlt, hno⟩ := mem_filter.mp ht'
         refine mem_filter.mpr ⟨mem_univ _, hlt, fun hm => ?_⟩
         obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hm
         obtain ⟨hb', h'⟩ := (hc3'_iff b (ord6 t')).mp (mem_filter.mp hb).2
         exact hno ⟨b.1, hb'⟩ h' hvb
       · intro y hy
         obtain ⟨hyR, hne0⟩ := mem_filter.mp (mem_coe.mp hy)
         obtain ⟨hyRv, hyU⟩ := mem_sdiff.mp hyR
         have he2L := (mem_filter.mp hyRv).2
         have he2L' : ({v, y} : Block13) ∈ L'.filter fun e => e.card = 2 := by
           rw [hL'_L2]; exact mem_erase.mpr ⟨hne0, he2L⟩
         obtain ⟨heL', he2⟩ := mem_filter.mp he2L'
         refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨heL', he2, mem_insert_self v {y}⟩, fun b hb => ?_⟩)
         have hb_c3 : c3 ⟨b.1, ((hL'_L3 b.1).mp b.2).1⟩ = (e6 (ord6 t)).1 := (hc3'_iff _ _).mpr ⟨b.2, hb⟩
         rw [disjoint_left]; intro z hz hzb
         rcases mem_insert.mp hz with hzv | hz'
         · rw [hzv] at hzb
           exact hforb t v hv (mem_biUnion.mpr ⟨⟨b.1, ((hL'_L3 b.1).mp b.2).1⟩, mem_filter.mpr ⟨mem_univ _, hb_c3⟩, hzb⟩)
         · rw [mem_singleton.mp hz'] at hzb
           exact hyU (mem_biUnion.mpr ⟨⟨b.1, ((hL'_L3 b.1).mp b.2).1⟩, mem_filter.mpr ⟨mem_univ _, hb_c3⟩, hzb⟩)
       · intro y1 _ y2 _ heq
         dsimp only at heq
         have h1 : y1 ∈ ({v, y2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
         have h2 : y2 ∈ ({v, y1} : Block13) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self y2)
         rcases mem_insert.mp h1 with rfl | h1'
         · rcases mem_insert.mp h2 with rfl | h2'; rfl; exact (mem_singleton.mp h2').symm
         · exact mem_singleton.mp h1')
 let N0 : Fin 7 → Finset Block13 := fun c =>
   if h : c = c_init then {e0} else N6 (e6.symm ⟨c, h⟩)
 have hN6_not_e0 : ∀ j : Fin 6, e0 ∉ N6 j := fun j hj => by
   have hm := hN6_sub j hj; rw [hL'_L2] at hm; exact (mem_erase.mp hm).1 rfl
 refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
 · intro c e he; dsimp only [N0] at he; split_ifs at he with hc
   · rw [mem_singleton.mp he]; exact he0_L2
   · have hm := hN6_sub _ he; rw [hL'_L2] at hm; exact (mem_erase.mp hm).2
 · intro c e1 he1 e2 he2 hne; dsimp only [N0] at he1 he2; split_ifs at he1 he2 with hc
   · exact absurd ((mem_singleton.mp he1).trans (mem_singleton.mp he2).symm) hne
   · exact hN6_match _ e1 he1 e2 he2 hne
 · intro b e he; dsimp only [N0] at he; split_ifs at he with hc
   · rw [mem_singleton.mp he]; exact he0_disj b hc
   · have hb' : b.1 ∈ mkL3 L' := (hL'_L3 b.1).mpr ⟨b.2, fun _ => hc⟩
     have hceq : c3' ⟨b.1, hb'⟩ = e6.symm ⟨c3 b, hc⟩ := hc3'_def ⟨b.1, hb'⟩
     rw [← hceq] at he
     exact hN6_disjB ⟨b.1, hb'⟩ e he
 · intro c1 c2 hne; rw [disjoint_left]; intro e he1 he2
   dsimp only [N0] at he1 he2; split_ifs at he1 with h1 <;> split_ifs at he2 with h2
   · exact hne (h1.trans h2.symm)
   · exact hN6_not_e0 _ (mem_singleton.mp he1 ▸ he2)
   · exact hN6_not_e0 _ (mem_singleton.mp he2 ▸ he1)
   · exact disjoint_left.mp (hN6_pdisj _ _ (fun h => hne (congrArg Subtype.val (e6.symm.injective h)))) he1 he2
 · intro v
   have hcov' := hN6_cov v
   have hbiU_eq : univ.biUnion N0 = insert e0 (univ.biUnion N6) := by
     ext e; simp only [N0, mem_biUnion, mem_univ, true_and, mem_insert]
     constructor
     · rintro ⟨c, hc⟩; split_ifs at hc with h
       · exact Or.inl (mem_singleton.mp hc)
       · exact Or.inr ⟨e6.symm ⟨c, h⟩, hc⟩
     · rintro (rfl | ⟨j, hj⟩)
       · exact ⟨c_init, by simp⟩
       · exact ⟨(e6 j).1, by rw [dif_neg (e6 j).2]; simpa using hj⟩
   have hL'v_eq : L'.filter (fun e => e.card = 2 ∧ v ∈ e) = (L.filter fun e => e.card = 2 ∧ v ∈ e).erase e0 := by
     ext e; have := Finset.ext_iff.mp hL'_L2 e
     simp only [mem_filter, mem_erase] at this ⊢; tauto
   rw [hbiU_eq]
   have hnot_e0 : e0 ∉ univ.biUnion N6 := by
     intro hm; obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm; exact hN6_not_e0 j hj
   have hsub_er : (L'.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N6 =
       (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N6 := by
     rw [hL'v_eq]; ext e; simp only [mem_inter, mem_erase]
     exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hnot_e0 (h ▸ h2), h1⟩, h2⟩⟩
   rw [hsub_er] at hcov'
   by_cases hve0 : v ∈ e0
   · rw [if_pos hve0]
     have heq : (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ insert e0 (univ.biUnion N6) =
         insert e0 ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N6) := by
       ext e; simp only [mem_inter, mem_insert, mem_filter]
       constructor
       · rintro ⟨h1, rfl | h2⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2⟩
       · rintro (rfl | ⟨h1, h2⟩)
         · exact ⟨⟨(mem_filter.mp he0_L2).1, (mem_filter.mp he0_L2).2, hve0⟩, Or.inl rfl⟩
         · exact ⟨h1, Or.inr h2⟩
     rw [heq, card_insert_of_notMem (fun h => hnot_e0 (mem_inter.mp h).2)]; omega
   · rw [if_neg hve0, add_zero]
     exact hcov'.trans (card_le_card (Finset.inter_subset_inter_left (subset_insert _ _)))
private lemma unique_B4_of_d4_1 (L : Finset Block13) {v : Fin 13} (hd4 : mkD4 L v = 1) :
   ∃ B ∈ mkL4 L, v ∈ B ∧ ∀ b ∈ mkL4 L, v ∈ b → b = B := by
 have h1 : ((mkL4 L).filter fun b => v ∈ b).card = 1 := by
   have heq : (mkL4 L).filter (fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b := by
     ext b; simp only [mkL4, mem_filter]; tauto
   rw [heq]; exact hd4
 obtain ⟨B, hBeq⟩ := card_eq_one.mp h1
 have hBm := mem_filter.mp (hBeq ▸ mem_singleton_self B)
 exact ⟨B, hBm.1, hBm.2, fun b hb hvb => mem_singleton.mp (hBeq ▸ mem_filter.mpr ⟨hb, hvb⟩)⟩
private lemma mkRv_props_d4_1 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   {v : Fin 13} {B : Block13} (hBL4 : B ∈ mkL4 L) (hvB : v ∈ B) (hd4 : mkD4 L v = 1) :
   (mkRv L v).card = 9 - 2 * mkD3 L v ∧ Disjoint (mkRv L v) B := by
 have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
 change mkD2 L v + 3 * mkD4 L v + 2 * mkD3 L v = 12 at h12
 have hcard : (mkRv L v).card = mkD2 L v := by
   have hbij : Finset.card (mkRv L v) = Finset.card (L.filter fun e => e.card = 2 ∧ v ∈ e) := by
     refine card_bij (fun y _ => ({v, y} : Block13)) ?_ ?_ ?_
     · intro y hy
       obtain ⟨heL, he2⟩ := mem_filter.mp (mem_filter.mp hy).2
       exact mem_filter.mpr ⟨heL, he2, mem_insert_self v {y}⟩
     · intro y1 _ y2 _ heq
       have h1 : y1 ∈ ({v, y2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
       have h2 : y2 ∈ ({v, y1} : Block13) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self y2)
       rcases mem_insert.mp h1 with rfl | h1'
       · rcases mem_insert.mp h2 with rfl | h2'; rfl; exact (mem_singleton.mp h2').symm
       · exact mem_singleton.mp h1'
     · intro e he
       obtain ⟨heL, he2, hve⟩ := mem_filter.mp he
       obtain ⟨y, hy⟩ := card_eq_one.mp (show (e.erase v).card = 1 by rw [card_erase_of_mem hve, he2])
       have heq : e = {v, y} := by rw [← insert_erase hve, hy]
       exact ⟨y, mem_filter.mpr ⟨mem_univ y, heq ▸ mem_filter.mpr ⟨heL, he2⟩⟩, heq.symm⟩
   exact hbij
 refine ⟨by omega, ?_⟩
 rw [disjoint_left]; intro y hyR hyB
 obtain ⟨heL, he2⟩ := mem_filter.mp (mem_filter.mp hyR).2
 obtain ⟨hBL, hB4⟩ := mem_filter.mp hBL4
 have hvy : v ≠ y := fun h => by rw [h, pair_eq_singleton, card_singleton] at he2; omega
 have hne : ({v, y} : Block13) ≠ B := fun h => by rw [h, hB4] at he2; omega
 have hsub : ({v, y} : Block13) ⊆ ({v, y} : Block13) ∩ B := fun z hz => by
   rcases mem_insert.mp hz with rfl | hz'
   · exact mem_inter.mpr ⟨mem_insert_self _ _, hvB⟩
   · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hyB⟩
 have := (card_pair hvy).symm.trans_le (card_le_card hsub)
 have := hlin {v, y} heL B hBL hne; omega
set_option maxHeartbeats 800000 in
private lemma avail_lb_P (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
   (hP_ge3 : 3 ≤ (univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
   (hsurj : Function.Surjective c3) :
   let P := univ.filter fun v : Fin 13 => mkD4 L v ≤ 1
   ∃ (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7) (pen : Fin 13 → Fin 7 → ℕ),
     (∑ c : Fin 7, w c ≤ 5) ∧
     (∀ v ∈ P, bcol v ∈ univ ∧ v ∈ mkU L c3 (bcol v)) ∧
     (∀ v ∈ P, (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v) ∧
     (∀ v ∈ P, ∀ c : Fin 7, v ∉ mkU L c3 c →
       6 - 2 * mkD3 L v - 3 * w c - pen v c ≤ (mkRv L v \ mkU L c3 c).card) ∧
     (
       ((∀ v ∈ P, ∀ c, pen v c = 0) ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
        (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
        (P.card = 4 → ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v)) ∨
       (P.card = 3 ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
        (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
        ∃ c_a c_b : Fin 7, c_a ≠ c_b ∧
          ∀ v ∈ P, ∀ c : Fin 7, pen v c = if (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) then 1 else 0) ∨
       (P.card = 3 ∧
        (∀ v ∈ P, ∀ c, pen v c = 0) ∧
        ∃ c0 c_free : Fin 7, c0 ≠ c_free ∧ 1 ≤ w c0 ∧
          (∀ v ∈ P, bcol v ≠ c_free) ∧
          (P.filter fun v => bcol v = c0).card ≤ 2 ∧
          (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u = bcol v → bcol u = c0) ∧
          (∀ c : Fin 7, w c = 0 → c ≠ c_free → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
          (w c0 = 1 → ∀ v ∈ P, v ∈ mkU L c3 c0 ↔ bcol v = c0) ∧
          (w c_free = 0 → ∀ v ∈ P, v ∈ mkU L c3 c_free → 1 ≤ mkD3 L v) ∧
          (w c_free = 0 → (univ.filter fun c : Fin 7 => w c = 0).card = 2 →
           (∀ v ∈ P, v ∈ mkU L c3 c_free ∧ mkD3 L v = 1) →
           ∃ g1 : Fin 7, g1 ≠ c_free ∧ w g1 = 0 ∧
             (∀ c : Fin 7, w c = 0 ↔ c = c_free ∨ c = g1) ∧
             (∀ v ∈ P, bcol v ≠ c0 →
               ((∃ u ∈ P, bcol u = c0) → 2 ≤ (mkRv L v \ mkU L c3 c0).card) ∧
               ((univ.filter fun u : Fin 13 => u ∈ P ∧ bcol u = c0).card = 2 → 3 ≤ (mkRv L v \ mkU L c3 c0).card)) ∧
             (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ c0 → bcol u ≠ g1 → bcol u ≠ c_free →
               v ∉ mkU L c3 (bcol u) → 2 ≤ (mkRv L v \ mkU L c3 (bcol u)).card) ∧
             (∀ v0 v1 v2 : Fin 13, P = {v0, v1, v2} → v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 →
               bcol v0 = c0 → bcol v1 = c0 → bcol v2 = g1 →
               (∃ m : Fin 7, m ≠ c0 ∧ m ≠ g1 ∧ m ≠ c_free ∧
                 (2 ≤ (mkRv L v0 \ mkU L c3 m).card ∨ 2 ≤ (mkRv L v1 \ mkU L c3 m).card)) ∧
               ((∃ m : Fin 7, m ≠ c0 ∧ m ≠ g1 ∧ m ≠ c_free ∧ 2 ≤ (mkRv L v2 \ mkU L c3 m).card) ∨
                (∃ ma mb : Fin 7, ma ≠ mb ∧ ma ≠ c0 ∧ mb ≠ c0 ∧ ma ≠ g1 ∧ mb ≠ g1 ∧
                  ma ≠ c_free ∧ mb ≠ c_free ∧
                  2 ≤ (mkRv L v0 \ mkU L c3 ma).card ∧ 2 ≤ (mkRv L v1 \ mkU L c3 mb).card)))))) := by
 intro P
 have hst := P_ge_3_struct L hsize hlin hcov hb4 hn4 hP_ge3
 dsimp only at hst
 obtain ⟨hP_d4, hP_34, hc2_40_42, hP4_imp, hc2_40_imp, hL4_P_le1⟩ := hst
 let L3o := L.filter fun b => b.card = 3
 have hL3_part : mkL3 L = mkL4 L ∪ L3o := by
   ext b; simp only [mkL3, mkL4, L3o, mem_filter, mem_union]
   constructor
   · rintro ⟨hL, h3⟩; have := hb4 b hL; by_cases h4 : b.card = 4; exact Or.inl ⟨hL, h4⟩; exact Or.inr ⟨hL, by omega⟩
   · rintro (⟨hL, h4⟩ | ⟨hL, h3⟩) <;> exact ⟨hL, by omega⟩
 have hL3_dj : Disjoint (mkL4 L) L3o := by
   rw [disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
 have hL3o_le5 : L3o.card ≤ 5 := by
   rw [hL3_part, card_union_of_disjoint hL3_dj, hn4] at hL3_12; omega
 have hB4_ex : ∀ v ∈ P, ∃ B ∈ mkL4 L, v ∈ B ∧ ∀ b ∈ mkL4 L, v ∈ b → b = B :=
   fun v hv => unique_B4_of_d4_1 L (hP_d4 v hv)
 let B4_of : Fin 13 → Block13 := fun v => if hv : v ∈ P then (hB4_ex v hv).choose else ∅
 have hB4_spec : ∀ v ∈ P, B4_of v ∈ mkL4 L ∧ v ∈ B4_of v ∧ ∀ b ∈ mkL4 L, v ∈ b → b = B4_of v := fun v hv => by
   dsimp only [B4_of]; rw [dif_pos hv]; exact (hB4_ex v hv).choose_spec
 have hB4_inL3 : ∀ v ∈ P, B4_of v ∈ mkL3 L := fun v hv =>
   mem_filter.mpr ⟨(mem_filter.mp (hB4_spec v hv).1).1, by have := (mem_filter.mp (hB4_spec v hv).1).2; omega⟩
 let bcol : Fin 13 → Fin 7 := fun v => if hv : v ∈ P then c3 ⟨B4_of v, hB4_inL3 v hv⟩ else 0
 have hbcol_mem : ∀ v ∈ P, bcol v ∈ univ ∧ v ∈ mkU L c3 (bcol v) := fun v hv => by
   refine ⟨mem_univ _, mem_biUnion.mpr ⟨⟨B4_of v, hB4_inL3 v hv⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, (hB4_spec v hv).2.1⟩⟩
   dsimp only [bcol]; rw [dif_pos hv]
 have hforb_cnt : ∀ v ∈ P, (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v := fun v hv => by
   have hsub : (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c) ⊆
       (univ.filter fun b : ↑(mkL3 L) => v ∈ b.1).image c3 := by
     intro c hc; obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (mem_filter.mp hc).2
     exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hvb⟩, (mem_filter.mp hb).2⟩
   have hle1 := (card_le_card hsub).trans card_image_le
   have hcard_bv : (univ.filter fun b : ↑(mkL3 L) => v ∈ b.1).card = 1 + mkD3 L v := by
     have hbij : (univ.filter fun b : ↑(mkL3 L) => v ∈ b.1).card =
         ((mkL3 L).filter fun b => v ∈ b).card := by
       refine card_bij (fun b _ => b.1) (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
         (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
     rw [hbij, hL3_part, filter_union, card_union_of_disjoint (hL3_dj.mono (filter_subset _ _) (filter_subset _ _))]
     have h4 : ((mkL4 L).filter fun b => v ∈ b).card = 1 := by
       have heq : (mkL4 L).filter (fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b := by
         ext b; simp only [mkL4, mem_filter]; tauto
       rw [heq]; exact hP_d4 v hv
     have h3 : (L3o.filter fun b => v ∈ b).card = mkD3 L v := by
       congr 1; ext b; simp only [L3o, mem_filter]; tauto
     rw [h4, h3]
   omega
 let C4 : Fin 7 → Finset Block13 := fun c => (mkL4 L).filter fun b => ∃ hb : b ∈ mkL3 L, c3 ⟨b, hb⟩ = c
 let C3 : Fin 7 → Finset Block13 := fun c => L3o.filter fun b => ∃ hb : b ∈ mkL3 L, c3 ⟨b, hb⟩ = c
 have hsum_C4 : ∑ c : Fin 7, (C4 c).card = 7 := by
   have h1 : (univ : Finset (Fin 7)).biUnion C4 = mkL4 L := by
     ext b; simp only [C4, mem_biUnion, mem_univ, true_and, mem_filter]
     constructor
     · rintro ⟨_, hb, _⟩; exact hb
     · intro hb; have hb3 : b ∈ mkL3 L := mem_filter.mpr ⟨hb.1, by omega⟩
       exact ⟨c3 ⟨b, hb3⟩, hb, mem_filter.mp hb3, rfl⟩
   have hdj : ((univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint C4 := fun c1 _ c2 _ hne => by
     rw [Function.onFun, disjoint_left]; intro b h1 h2
     obtain ⟨_, hb1, hc1⟩ := mem_filter.mp h1; obtain ⟨_, hb2, hc2⟩ := mem_filter.mp h2
     exact hne (hc1.symm.trans hc2)
   rw [← card_biUnion hdj, h1, hn4]
 have hsum_C3 : ∑ c : Fin 7, (C3 c).card = L3o.card := by
   have h1 : (univ : Finset (Fin 7)).biUnion C3 = L3o := by
     ext b; simp only [C3, mem_biUnion, mem_univ, true_and, mem_filter]
     constructor
     · rintro ⟨_, hb, _⟩; exact hb
     · intro hb; have hb3 : b ∈ mkL3 L := mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩
       exact ⟨c3 ⟨b, hb3⟩, hb, mem_filter.mp hb3, rfl⟩
   have hdj : ((univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint C3 := fun c1 _ c2 _ hne => by
     rw [Function.onFun, disjoint_left]; intro b h1 h2
     obtain ⟨_, hb1, hc1⟩ := mem_filter.mp h1; obtain ⟨_, hb2, hc2⟩ := mem_filter.mp h2
     exact hne (hc1.symm.trans hc2)
   rw [← card_biUnion hdj, h1]
 have hb_part : ∀ b : ↑(mkL3 L), b.1 ∈ mkL4 L ∨ b.1 ∈ L3o := fun b => by
   have h : b.1 ∈ mkL4 L ∪ L3o := by rw [← hL3_part]; exact b.2
   exact mem_union.mp h
 have hU_inter_le : ∀ v ∈ P, ∀ c : Fin 7,
     (mkRv L v ∩ mkU L c3 c).card ≤ (∑ b ∈ C4 c, (b \ B4_of v).card) + 3 * (C3 c).card := fun v hv c => by
   have hR := mkRv_props_d4_1 L hsize hlin hcov hb4 (hB4_spec v hv).1 (hB4_spec v hv).2.1 (hP_d4 v hv)
   have hsub : mkRv L v ∩ mkU L c3 c ⊆ (C4 c).biUnion (fun b => b \ B4_of v) ∪ (C3 c).biUnion id := by
     intro y hy; obtain ⟨hyR, hyU⟩ := mem_inter.mp hy
     obtain ⟨b, hb, hyb⟩ := mem_biUnion.mp hyU
     have hbc : c3 b = c := (mem_filter.mp hb).2
     rcases hb_part b with hb4m | hb3m
     · refine mem_union_left _ (mem_biUnion.mpr ⟨b.1, mem_filter.mpr ⟨hb4m, b.2, hbc⟩, ?_⟩)
       exact mem_sdiff.mpr ⟨hyb, disjoint_left.mp hR.2 hyR⟩
     · exact mem_union_right _ (mem_biUnion.mpr ⟨b.1, mem_filter.mpr ⟨hb3m, b.2, hbc⟩, hyb⟩)
   have h1 := (card_le_card hsub).trans (card_union_le _ _)
   have h2 : ((C4 c).biUnion fun b => b \ B4_of v).card ≤ ∑ b ∈ C4 c, (b \ B4_of v).card := card_biUnion_le
   have h3 : ((C3 c).biUnion id).card ≤ 3 * (C3 c).card := by
     refine card_biUnion_le.trans ?_
     have hle3 : ∀ b ∈ C3 c, (id b).card ≤ 3 := fun b hb => by
       dsimp only [id]; have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
     exact (sum_le_sum hle3).trans (by rw [sum_const, smul_eq_mul]; omega)
   omega
 have havail_of_U : ∀ v ∈ P, ∀ c : Fin 7,
     (9 - 2 * mkD3 L v) - ((∑ b ∈ C4 c, (b \ B4_of v).card) + 3 * (C3 c).card) ≤
       (mkRv L v \ mkU L c3 c).card := fun v hv c => by
   have hR := (mkRv_props_d4_1 L hsize hlin hcov hb4 (hB4_spec v hv).1 (hB4_spec v hv).2.1 (hP_d4 v hv)).1
   have hsp := card_sdiff_add_card_inter (mkRv L v) (mkU L c3 c)
   have hle := hU_inter_le v hv c
   omega
 have hB4_ne_of_ne : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → B4_of u ≠ B4_of v := fun u hu v hv huv heq => by
   have hsub : ({u, v} : Block13) ⊆ B4_of u ∩ P := fun z hz => by
     rcases mem_insert.mp hz with hzu | hz'
     · rw [hzu]; exact mem_inter.mpr ⟨(hB4_spec u hu).2.1, hu⟩
     · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨heq ▸ (hB4_spec v hv).2.1, hv⟩
   have := (card_pair huv).symm.trans_le (card_le_card hsub)
   have hle1 := hL4_P_le1 (B4_of u) (hB4_spec u hu).1
   change (B4_of u ∩ P).card ≤ 1 at hle1; omega
 have hdiff_le3 : ∀ b1 ∈ mkL4 L, ∀ b2 ∈ mkL4 L, (b1 ∩ b2).Nonempty → (b1 \ b2).card ≤ 3 := fun b1 hb1 b2 _ hne => by
   have hsp := card_sdiff_add_card_inter b1 b2
   have h1 := card_pos.mpr hne
   have h4 := (mem_filter.mp hb1).2; omega
 have hdiff_le4 : ∀ b1 ∈ mkL4 L, ∀ b2 : Block13, (b1 \ b2).card ≤ 4 := fun b1 hb1 b2 =>
   (card_le_card sdiff_subset).trans (le_of_eq (mem_filter.mp hb1).2)
 have hC3_empty_iff : ∀ c : Fin 7, (C3 c).card = 0 → (C4 c).card = 1 → ∀ v ∈ P,
     v ∈ mkU L c3 c ↔ c = bcol v := fun c hC30 hC41 v hv => by
   constructor
   · intro hvU; obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvU
     have hbc : c3 b = c := (mem_filter.mp hb).2
     rcases hb_part b with hb4m | hb3m
     · have hbeq := (hB4_spec v hv).2.2 b.1 hb4m hvb
       dsimp only [bcol]; rw [dif_pos hv]
       have : b = ⟨B4_of v, hB4_inL3 v hv⟩ := Subtype.ext hbeq
       rw [← hbc, this]
     · exfalso
       have hpos : 0 < (C3 c).card := card_pos.mpr ⟨b.1, mem_filter.mpr ⟨hb3m, b.2, hbc⟩⟩
       omega
   · rintro rfl; exact (hbcol_mem v hv).2
 rcases hc2_40_42 with hc40 | hc42
 ·
   have hP3_eq : P.card = 3 := (hc2_40_imp hc40).1
   let D := (mkL4 L).offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty
   have hD_card : D.card = 2 := by
     have htot : (mkL4 L).offDiag.card = 42 := by rw [Finset.offDiag_card, hn4]
     have hsp := card_filter_add_card_filter_not (s := (mkL4 L).offDiag) (p := fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty)
     change ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card + D.card = (mkL4 L).offDiag.card at hsp
     rw [htot, hc40] at hsp; omega
   obtain ⟨p0, hp0⟩ := card_pos.mp (show 0 < D.card by omega)
   let Ba := p0.1; let Bb := p0.2
   have hBaBb_mem : Ba ∈ mkL4 L ∧ Bb ∈ mkL4 L ∧ Ba ≠ Bb ∧ ¬ (Ba ∩ Bb).Nonempty := by
     obtain ⟨hod, hno⟩ := mem_filter.mp hp0
     obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hod
     exact ⟨h1, h2, hne, hno⟩
   have hD_eq : D = {(Ba, Bb), (Bb, Ba)} := by
     symm; refine eq_of_subset_of_card_le (fun p hp => ?_) (by
       rw [card_pair (fun h => hBaBb_mem.2.2.1 (congrArg Prod.fst h)), hD_card])
     rcases mem_insert.mp hp with rfl | hp'
     · exact hp0
     · rw [mem_singleton.mp hp']
       refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hBaBb_mem.2.1, hBaBb_mem.1, hBaBb_mem.2.2.1.symm⟩, fun h => ?_⟩
       rw [inter_comm] at h; exact hBaBb_mem.2.2.2 h
   have hdisj_uniq : ∀ b1 ∈ mkL4 L, ∀ b2 ∈ mkL4 L, b1 ≠ b2 → ¬ (b1 ∩ b2).Nonempty →
       (b1 = Ba ∧ b2 = Bb) ∨ (b1 = Bb ∧ b2 = Ba) := fun b1 hb1 b2 hb2 hne hno => by
     have hm : (b1, b2) ∈ D := mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb1, hb2, hne⟩, hno⟩
     rw [hD_eq] at hm
     rcases mem_insert.mp hm with h | h
     · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
     · have h' := mem_singleton.mp h
       exact Or.inr ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
   have hBa3 : Ba ∈ mkL3 L := mem_filter.mpr ⟨(mem_filter.mp hBaBb_mem.1).1, by have := (mem_filter.mp hBaBb_mem.1).2; omega⟩
   have hBb3 : Bb ∈ mkL3 L := mem_filter.mpr ⟨(mem_filter.mp hBaBb_mem.2.1).1, by have := (mem_filter.mp hBaBb_mem.2.1).2; omega⟩
   let ca := c3 ⟨Ba, hBa3⟩; let cb := c3 ⟨Bb, hBb3⟩
   by_cases hcab : ca = cb
   ·
     have hC4_c0 : C4 ca = {Ba, Bb} := by
       refine eq_of_subset_of_card_le (fun b hb => ?_) (by
         have hsub : ({Ba, Bb} : Finset Block13) ⊆ C4 ca := insert_subset
           (mem_filter.mpr ⟨hBaBb_mem.1, hBa3, rfl⟩)
           (singleton_subset_iff.mpr (mem_filter.mpr ⟨hBaBb_mem.2.1, hBb3, hcab.symm⟩))
         exact card_le_card hsub)
       obtain ⟨hbL4, hb3, hbc⟩ := mem_filter.mp hb
       by_cases h1 : b = Ba; exact h1 ▸ mem_insert_self _ _
       by_cases h2 : b = Bb; exact h2 ▸ mem_insert_of_mem (mem_singleton_self _)
       exfalso
       have hno : ¬ (b ∩ Ba).Nonempty := fun hne => hc3 ⟨b, hb3⟩ ⟨Ba, hBa3⟩ (fun h => h1 (congrArg Subtype.val h)) hne hbc
       rcases hdisj_uniq b hbL4 Ba hBaBb_mem.1 h1 hno with ⟨rfl, _⟩ | ⟨rfl, _⟩
       · exact h1 rfl
       · exact h2 rfl
     have hC4_other_le1 : ∀ c : Fin 7, c ≠ ca → (C4 c).card ≤ 1 := fun c hne => by
       by_contra hgt1
       obtain ⟨S, hSs, hSc⟩ := exists_subset_card_eq (show 2 ≤ (C4 c).card by omega)
       obtain ⟨b1, b2, hb12, rfl⟩ := card_eq_two.mp hSc
       obtain ⟨hb1L4, hb13, hc1⟩ := mem_filter.mp (hSs (mem_insert_self b1 {b2}))
       obtain ⟨hb2L4, hb23, hc2⟩ := mem_filter.mp (hSs (mem_insert_of_mem (mem_singleton_self b2)))
       have hno : ¬ (b1 ∩ b2).Nonempty := fun hne' => hc3 ⟨b1, hb13⟩ ⟨b2, hb23⟩ (fun h => hb12 (congrArg Subtype.val h)) hne' (hc1.trans hc2.symm)
       rcases hdisj_uniq b1 hb1L4 b2 hb2L4 hb12 hno with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · exact hne hc1.symm
       · exact hne (hc1.symm.trans hcab.symm)
     have hC4_ca_card : (C4 ca).card = 2 := by rw [hC4_c0, card_pair hBaBb_mem.2.2.1]
     have hzero_ex : ∃ c_free : Fin 7, c_free ≠ ca ∧ (C4 c_free).card = 0 := by
       by_contra hno; push Not at hno
       have hge : ∀ c ∈ (univ : Finset (Fin 7)).erase ca, 1 ≤ (C4 c).card := fun c hc => by
         have := hno c (mem_erase.mp hc).1; omega
       have hsum_er := sum_le_sum hge
       rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ ca), card_univ, Fintype.card_fin] at hsum_er
       have hsplit := add_sum_erase (univ : Finset (Fin 7)) (fun c => (C4 c).card) (mem_univ ca)
       omega
     obtain ⟨c_free, hcf_ne, hC4_cf0⟩ := hzero_ex
     have hC4_rest1 : ∀ c : Fin 7, c ≠ ca → c ≠ c_free → (C4 c).card = 1 := fun c h1 h2 => by
       by_contra hne1
       have h0 : (C4 c).card = 0 := by have := hC4_other_le1 c h1; omega
       have hsum_le : ∑ x ∈ ((univ : Finset (Fin 7)).erase ca).erase c_free, (C4 x).card ≤ 4 := by
         have hsp := add_sum_erase (((univ : Finset (Fin 7)).erase ca).erase c_free)
           (fun x => (C4 x).card) (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩)
         have hle1 : ∀ x ∈ (((univ : Finset (Fin 7)).erase ca).erase c_free).erase c, (C4 x).card ≤ 1 := fun x hx =>
           hC4_other_le1 x (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1
         have hsum4 := sum_le_sum hle1
         rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩),
             card_erase_of_mem (mem_erase.mpr ⟨hcf_ne, mem_univ c_free⟩), card_erase_of_mem (mem_univ ca),
             card_univ, Fintype.card_fin] at hsum4
         omega
       have hsp1 := add_sum_erase (univ : Finset (Fin 7)) (fun x => (C4 x).card) (mem_univ ca)
       have hsp2 := add_sum_erase ((univ : Finset (Fin 7)).erase ca) (fun x => (C4 x).card)
         (mem_erase.mpr ⟨hcf_ne, mem_univ c_free⟩)
       omega
     have hC3_cf_ge1 : 1 ≤ (C3 c_free).card := by
       obtain ⟨b, hbc⟩ := hsurj c_free
       rcases hb_part b with hb4m | hb3m
       · exfalso
         have hpos : 0 < (C4 c_free).card := card_pos.mpr ⟨b.1, mem_filter.mpr ⟨hb4m, b.2, hbc⟩⟩
         omega
       · exact card_pos.mpr ⟨b.1, mem_filter.mpr ⟨hb3m, b.2, hbc⟩⟩
     let w : Fin 7 → ℕ := fun c => if c = ca then 1 + (C3 ca).card else if c = c_free then (C3 c_free).card - 1 else (C3 c).card
     have hsum_w : ∑ c : Fin 7, w c = L3o.card := by
       have hsp1 := add_sum_erase (univ : Finset (Fin 7)) w (mem_univ ca)
       have hsp2 := add_sum_erase ((univ : Finset (Fin 7)).erase ca) w (mem_erase.mpr ⟨hcf_ne, mem_univ c_free⟩)
       have hsp1' := add_sum_erase (univ : Finset (Fin 7)) (fun c => (C3 c).card) (mem_univ ca)
       have hsp2' := add_sum_erase ((univ : Finset (Fin 7)).erase ca) (fun c => (C3 c).card)
         (mem_erase.mpr ⟨hcf_ne, mem_univ c_free⟩)
       have hrest : ∑ c ∈ ((univ : Finset (Fin 7)).erase ca).erase c_free, w c =
           ∑ c ∈ ((univ : Finset (Fin 7)).erase ca).erase c_free, (C3 c).card := by
         refine sum_congr rfl fun c hc => ?_
         have h1 := (mem_erase.mp hc).1; have h2 := (mem_erase.mp (mem_erase.mp hc).2).1
         dsimp only [w]; rw [if_neg h2, if_neg h1]
       have hwa : w ca = 1 + (C3 ca).card := by dsimp only [w]; rw [if_pos rfl]
       have hwf : w c_free = (C3 c_free).card - 1 := by dsimp only [w]; rw [if_neg hcf_ne, if_pos rfl]
       omega
     refine ⟨w, bcol, fun _ _ => 0, by omega, hbcol_mem, hforb_cnt, ?_, Or.inr (Or.inr ⟨hP3_eq, fun _ _ _ => rfl, ca, c_free, hcf_ne.symm, by dsimp only [w]; rw [if_pos rfl]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
     ·
       intro v hv c hvU
       have hav := havail_of_U v hv c
       by_cases hca : c = ca
       · rw [hca] at hvU hav ⊢
         have hBv_ne : B4_of v ≠ Ba ∧ B4_of v ≠ Bb := ⟨fun h => hvU (mem_biUnion.mpr ⟨⟨Ba, hBa3⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, show v ∈ Ba from h ▸ (hB4_spec v hv).2.1⟩),
           fun h => hvU (mem_biUnion.mpr ⟨⟨Bb, hBb3⟩, mem_filter.mpr ⟨mem_univ _, hcab.symm⟩, show v ∈ Bb from h ▸ (hB4_spec v hv).2.1⟩)⟩
         have hia : (Ba ∩ B4_of v).Nonempty := by
           by_contra hno; rcases hdisj_uniq Ba hBaBb_mem.1 (B4_of v) (hB4_spec v hv).1 hBv_ne.1.symm hno with ⟨_, h⟩ | ⟨h, _⟩
           · exact hBv_ne.2 h
           · exact hBaBb_mem.2.2.1 h
         have hib : (Bb ∩ B4_of v).Nonempty := by
           by_contra hno; rcases hdisj_uniq Bb hBaBb_mem.2.1 (B4_of v) (hB4_spec v hv).1 hBv_ne.2.symm hno with ⟨h, _⟩ | ⟨_, h⟩
           · exact hBaBb_mem.2.2.1 h.symm
           · exact hBv_ne.1 h
         have hs6 : ∑ b ∈ C4 ca, (b \ B4_of v).card ≤ 6 := by
           rw [hC4_c0, sum_pair hBaBb_mem.2.2.1]
           have := hdiff_le3 Ba hBaBb_mem.1 (B4_of v) (hB4_spec v hv).1 hia
           have := hdiff_le3 Bb hBaBb_mem.2.1 (B4_of v) (hB4_spec v hv).1 hib; omega
         have hwa : w ca = 1 + (C3 ca).card := by dsimp only [w]; rw [if_pos rfl]
         omega
       · by_cases hcf : c = c_free
         · rw [hcf] at hav ⊢
           have hC4e : C4 c_free = ∅ := card_eq_zero.mp hC4_cf0
           rw [hC4e, sum_empty, zero_add] at hav
           have hwf : w c_free = (C3 c_free).card - 1 := by dsimp only [w]; rw [if_neg hcf_ne, if_pos rfl]
           omega
         · obtain ⟨Bc, hBc_eq⟩ := card_eq_one.mp (hC4_rest1 c hca hcf)
           have hBc_m := mem_filter.mp (hBc_eq ▸ mem_singleton_self Bc)
           have hBc_ne : Bc ≠ Ba ∧ Bc ≠ Bb := ⟨fun h => hca (by rw [← hBc_m.2.2]; exact congrArg c3 (Subtype.ext h)),
             fun h => hca (by rw [← hBc_m.2.2, hcab]; exact congrArg c3 (Subtype.ext h))⟩
           have hBc_ne_Bv : Bc ≠ B4_of v := fun h => hvU (mem_biUnion.mpr ⟨⟨Bc, hBc_m.2.1⟩, mem_filter.mpr ⟨mem_univ _, hBc_m.2.2⟩, h ▸ (hB4_spec v hv).2.1⟩)
           have hi : (Bc ∩ B4_of v).Nonempty := by
             by_contra hno; rcases hdisj_uniq Bc hBc_m.1 (B4_of v) (hB4_spec v hv).1 hBc_ne_Bv hno with ⟨h, _⟩ | ⟨h, _⟩
             · exact hBc_ne.1 h
             · exact hBc_ne.2 h
           have hs3 : ∑ b ∈ C4 c, (b \ B4_of v).card ≤ 3 := by
             rw [hBc_eq, sum_singleton]; exact hdiff_le3 Bc hBc_m.1 (B4_of v) (hB4_spec v hv).1 hi
           have hwc : w c = (C3 c).card := by dsimp only [w]; rw [if_neg hca, if_neg hcf]
           omega
     ·
       intro v hv hcf_eq
       have hpos : 0 < (C4 c_free).card := card_pos.mpr ⟨B4_of v, mem_filter.mpr ⟨(hB4_spec v hv).1, hB4_inL3 v hv, by dsimp only [bcol] at hcf_eq; rw [dif_pos hv] at hcf_eq; exact hcf_eq⟩⟩
       omega
     ·
       have hsub : P.filter (fun v => bcol v = ca) ⊆ (Ba ∩ P) ∪ (Bb ∩ P) := fun v hv => by
         obtain ⟨hvP, hbv⟩ := mem_filter.mp hv
         have hBm : B4_of v ∈ C4 ca := mem_filter.mpr ⟨(hB4_spec v hvP).1, hB4_inL3 v hvP, by dsimp only [bcol] at hbv; rw [dif_pos hvP] at hbv; exact hbv⟩
         rw [hC4_c0] at hBm
         rcases mem_insert.mp hBm with h1 | h2
         · exact mem_union_left _ (mem_inter.mpr ⟨h1 ▸ (hB4_spec v hvP).2.1, hvP⟩)
         · exact mem_union_right _ (mem_inter.mpr ⟨mem_singleton.mp h2 ▸ (hB4_spec v hvP).2.1, hvP⟩)
       have h1 := (card_le_card hsub).trans (card_union_le _ _)
       have ha1 := hL4_P_le1 Ba hBaBb_mem.1; have hb1 := hL4_P_le1 Bb hBaBb_mem.2.1
       change (Ba ∩ P).card ≤ 1 at ha1; change (Bb ∩ P).card ≤ 1 at hb1; omega
     ·
       intro u hu v hv huv hceq
       have hBne := hB4_ne_of_ne u hu v hv huv
       dsimp only [bcol] at hceq; rw [dif_pos hu, dif_pos hv] at hceq
       have hno : ¬ (B4_of u ∩ B4_of v).Nonempty := fun hi =>
         hc3 ⟨B4_of u, hB4_inL3 u hu⟩ ⟨B4_of v, hB4_inL3 v hv⟩ (fun h => hBne (congrArg Subtype.val h)) hi hceq
       rcases hdisj_uniq (B4_of u) (hB4_spec u hu).1 (B4_of v) (hB4_spec v hv).1 hBne hno with ⟨h1, _⟩ | ⟨h1, _⟩
       · dsimp only [bcol]; rw [dif_pos hu]; exact congrArg c3 (Subtype.ext h1)
       · dsimp only [bcol]; rw [dif_pos hu]; exact (congrArg c3 (Subtype.ext h1)).trans hcab.symm
     ·
       intro c hwc hncf v hv
       have hnca : c ≠ ca := fun h => by subst h; dsimp only [w] at hwc; rw [if_pos rfl] at hwc; omega
       have hC30 : (C3 c).card = 0 := by dsimp only [w] at hwc; rw [if_neg hnca, if_neg hncf] at hwc; exact hwc
       exact hC3_empty_iff c hC30 (hC4_rest1 c hnca hncf) v hv
     ·
       intro hwc0_1 v hv
       have hC30 : (C3 ca).card = 0 := by dsimp only [w] at hwc0_1; rw [if_pos rfl] at hwc0_1; omega
       constructor
       · intro hvU; obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvU
         have hbc : c3 b = ca := (mem_filter.mp hb).2
         rcases hb_part b with hb4m | hb3m
         · have hbeq : b.1 = B4_of v := (hB4_spec v hv).2.2 b.1 hb4m hvb
           dsimp only [bcol]; rw [dif_pos hv]
           have : (⟨B4_of v, hB4_inL3 v hv⟩ : ↑(mkL3 L)) = b := Subtype.ext hbeq.symm
           rw [this]; exact hbc
         · exfalso; have hpos : 0 < (C3 ca).card := card_pos.mpr ⟨b.1, mem_filter.mpr ⟨hb3m, b.2, hbc⟩⟩; omega
       · intro hbv; dsimp only [bcol] at hbv; rw [dif_pos hv] at hbv
         exact mem_biUnion.mpr ⟨⟨B4_of v, hB4_inL3 v hv⟩, mem_filter.mpr ⟨mem_univ _, hbv⟩, (hB4_spec v hv).2.1⟩
     ·
       intro hwf v hv hvU
       obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvU
       have hbc : c3 b = c_free := (mem_filter.mp hb).2
       rcases hb_part b with hb4m | hb3m
       · exfalso; have hpos : 0 < (C4 c_free).card := card_pos.mpr ⟨b.1, mem_filter.mpr ⟨hb4m, b.2, hbc⟩⟩; omega
       · exact card_pos.mpr ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp hb3m).1, (mem_filter.mp hb3m).2, hvb⟩⟩
     ·
       intro hwf hs2 hallP
       have hG_eq : ∃ g1 : Fin 7, g1 ≠ c_free ∧ w g1 = 0 ∧ ∀ c : Fin 7, w c = 0 ↔ c = c_free ∨ c = g1 := by
         let G := univ.filter fun c : Fin 7 => w c = 0
         have hcfG : c_free ∈ G := mem_filter.mpr ⟨mem_univ _, hwf⟩
         obtain ⟨g1, hg1⟩ := card_eq_one.mp (show (G.erase c_free).card = 1 by rw [card_erase_of_mem hcfG, hs2])
         have hg1m := mem_erase.mp (hg1 ▸ mem_singleton_self g1)
         refine ⟨g1, hg1m.1, (mem_filter.mp hg1m.2).2, fun c => ?_⟩
         have hG2 : G = {c_free, g1} := by rw [← insert_erase hcfG, hg1]
         have := Finset.ext_iff.mp hG2 c
         simp only [G, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at this
         exact this
       obtain ⟨g1, hg1_ne, hwg1, hG_iff⟩ := hG_eq
       have hC3_cf1 : (C3 c_free).card = 1 := by dsimp only [w] at hwf; rw [if_neg hcf_ne, if_pos rfl] at hwf; omega
       obtain ⟨b3cf, hb3cf_eq⟩ := card_eq_one.mp hC3_cf1
       have hb3cf_m := mem_filter.mp (hb3cf_eq ▸ mem_singleton_self b3cf)
       have hb3cf_P : b3cf = P := by
         symm; refine eq_of_subset_of_card_le (fun v hv => ?_) (by rw [(mem_filter.mp hb3cf_m.1).2, hP3_eq])
         obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (hallP v hv).1
         have hbc : c3 b = c_free := (mem_filter.mp hb).2
         rcases hb_part b with hb4m | hb3m
         · exfalso; have hpos : 0 < (C4 c_free).card := card_pos.mpr ⟨b.1, mem_filter.mpr ⟨hb4m, b.2, hbc⟩⟩; omega
         · have : b.1 ∈ C3 c_free := mem_filter.mpr ⟨hb3m, b.2, hbc⟩
           rw [hb3cf_eq] at this; exact (mem_singleton.mp this) ▸ hvb
       have hRv_disj_P : ∀ v ∈ P, Disjoint (mkRv L v) P := fun v hv => by
         rw [disjoint_left]; intro y hyR hyP
         obtain ⟨heL, he2⟩ := mem_filter.mp (mem_filter.mp hyR).2
         have hvy : v ≠ y := fun h => by rw [h, pair_eq_singleton, card_singleton] at he2; omega
         have hne : ({v, y} : Block13) ≠ b3cf := fun h => by rw [h, (mem_filter.mp hb3cf_m.1).2] at he2; omega
         have hsub : ({v, y} : Block13) ⊆ ({v, y} : Block13) ∩ b3cf := fun z hz => by
           rcases mem_insert.mp hz with rfl | hz'
           · exact mem_inter.mpr ⟨mem_insert_self _ _, hb3cf_P.symm ▸ hv⟩
           · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hb3cf_P.symm ▸ hyP⟩
         have := (card_pair hvy).symm.trans_le (card_le_card hsub)
         have := hlin {v, y} heL b3cf (mem_filter.mp hb3cf_m.1).1 hne; omega
       have hw_mid1 : ∀ c : Fin 7, c ≠ c_free → c ≠ g1 → w c = 1 := fun c h1 h2 => by
         have hpos : ∀ x ∈ ((univ : Finset (Fin 7)).erase c_free).erase g1, 1 ≤ w x := fun x hx => by
           have hx1 := (mem_erase.mp hx).1; have hx2 := (mem_erase.mp (mem_erase.mp hx).2).1
           by_contra h0; have : w x = 0 := by omega
           rcases (hG_iff x).mp this with rfl | rfl; exact hx2 rfl; exact hx1 rfl
         have hsum5 : ∑ x ∈ ((univ : Finset (Fin 7)).erase c_free).erase g1, w x = ∑ x : Fin 7, w x := by
           have hsp1 := add_sum_erase (univ : Finset (Fin 7)) w (mem_univ c_free)
           have hsp2 := add_sum_erase ((univ : Finset (Fin 7)).erase c_free) w (mem_erase.mpr ⟨hg1_ne, mem_univ g1⟩)
           omega
         have hge1 := hpos c (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩)
         by_contra hne1
         have hge2 : 2 ≤ w c := by omega
         have hsp := add_sum_erase (((univ : Finset (Fin 7)).erase c_free).erase g1) w
           (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩)
         have h4 := sum_le_sum (s := (((univ : Finset (Fin 7)).erase c_free).erase g1).erase c)
           (fun x hx => hpos x (erase_subset _ _ hx))
         rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩),
             card_erase_of_mem (mem_erase.mpr ⟨hg1_ne, mem_univ g1⟩), card_erase_of_mem (mem_univ c_free),
             card_univ, Fintype.card_fin] at h4
         omega
       have hC3_ca0 : (C3 ca).card = 0 := by
         have h1 := hw_mid1 ca hcf_ne.symm (fun h => by subst h; dsimp only [w] at hwg1; rw [if_pos rfl] at hwg1; omega)
         dsimp only [w] at h1; rw [if_pos rfl] at h1; omega
       have hdiff_le2_hitP : ∀ b ∈ mkL4 L, ∀ v ∈ P, (b ∩ B4_of v).Nonempty → (∃ u ∈ P, u ≠ v ∧ u ∈ b) →
           (b \ (B4_of v ∪ P)).card ≤ 2 := fun b hb v hv hne ⟨u, huP, huv, hub⟩ => by
         obtain ⟨z, hz⟩ := hne
         obtain ⟨hzb, hzBv⟩ := mem_inter.mp hz
         have huz : u ≠ z := fun h => hB4_ne_of_ne u huP v hv huv ((hB4_spec u huP).2.2 (B4_of v) (hB4_spec v hv).1 (h ▸ hzBv)).symm
         have hsub : ({u, z} : Block13) ⊆ b ∩ (B4_of v ∪ P) := fun y hy => by
           rcases mem_insert.mp hy with rfl | hy'
           · exact mem_inter.mpr ⟨hub, mem_union_right _ huP⟩
           · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hzb, mem_union_left _ hzBv⟩
         have h2 := (card_pair huz).symm.trans_le (card_le_card hsub)
         have hsp := card_sdiff_add_card_inter b (B4_of v ∪ P)
         have h4 := (mem_filter.mp hb).2; omega
       refine ⟨g1, hg1_ne, hwg1, hG_iff, ?_, ?_, ?_⟩
       ·
         intro v hv hbv_ne
         have hBv_ne : B4_of v ≠ Ba ∧ B4_of v ≠ Bb := ⟨fun h => hbv_ne (by dsimp only [bcol]; rw [dif_pos hv]; exact congrArg c3 (Subtype.ext h)),
           fun h => hbv_ne (by dsimp only [bcol]; rw [dif_pos hv]; exact (congrArg c3 (Subtype.ext h)).trans hcab.symm)⟩
         have hia : (Ba ∩ B4_of v).Nonempty := by
           by_contra hno; rcases hdisj_uniq Ba hBaBb_mem.1 (B4_of v) (hB4_spec v hv).1 hBv_ne.1.symm hno with ⟨_, h⟩ | ⟨h, _⟩
           · exact hBv_ne.2 h
           · exact hBaBb_mem.2.2.1 h
         have hib : (Bb ∩ B4_of v).Nonempty := by
           by_contra hno; rcases hdisj_uniq Bb hBaBb_mem.2.1 (B4_of v) (hB4_spec v hv).1 hBv_ne.2.symm hno with ⟨h, _⟩ | ⟨_, h⟩
           · exact hBaBb_mem.2.2.1 h.symm
           · exact hBv_ne.1 h
         have hU_c0_sub : mkRv L v ∩ mkU L c3 ca ⊆ (Ba \ (B4_of v ∪ P)) ∪ (Bb \ (B4_of v ∪ P)) := by
           intro y hy; obtain ⟨hyR, hyU⟩ := mem_inter.mp hy
           obtain ⟨b, hb, hyb⟩ := mem_biUnion.mp hyU
           have hbc : c3 b = ca := (mem_filter.mp hb).2
           rcases hb_part b with hb4m | hb3m
           · have hm : b.1 ∈ C4 ca := mem_filter.mpr ⟨hb4m, b.2, hbc⟩
             rw [hC4_c0] at hm
             have hnotU : y ∉ B4_of v ∪ P := fun h => by
               rcases mem_union.mp h with h1 | h2
               · exact disjoint_left.mp (mkRv_props_d4_1 L hsize hlin hcov hb4 (hB4_spec v hv).1 (hB4_spec v hv).2.1 (hP_d4 v hv)).2 hyR h1
               · exact disjoint_left.mp (hRv_disj_P v hv) hyR h2
             rcases mem_insert.mp hm with h1 | h2
             · exact mem_union_left _ (mem_sdiff.mpr ⟨h1 ▸ hyb, hnotU⟩)
             · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_singleton.mp h2 ▸ hyb, hnotU⟩)
           · exfalso; have hpos : 0 < (C3 ca).card := card_pos.mpr ⟨b.1, mem_filter.mpr ⟨hb3m, b.2, hbc⟩⟩; omega
         have hRcard : (mkRv L v).card = 7 := by
           have := (mkRv_props_d4_1 L hsize hlin hcov hb4 (hB4_spec v hv).1 (hB4_spec v hv).2.1 (hP_d4 v hv)).1
           have := (hallP v hv).2; omega
         have hsp := card_sdiff_add_card_inter (mkRv L v) (mkU L c3 ca)
         have hle_un := (card_le_card hU_c0_sub).trans (card_union_le _ _)
         have ha3 : (Ba \ (B4_of v ∪ P)).card ≤ 3 := (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans (hdiff_le3 Ba hBaBb_mem.1 (B4_of v) (hB4_spec v hv).1 hia)
         have hb3 : (Bb \ (B4_of v ∪ P)).card ≤ 3 := (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans (hdiff_le3 Bb hBaBb_mem.2.1 (B4_of v) (hB4_spec v hv).1 hib)
         constructor
         · rintro ⟨u, huP, hbu⟩
           have huv : u ≠ v := fun h => hbv_ne (h ▸ hbu)
           have hBu_m : B4_of u ∈ C4 ca := mem_filter.mpr ⟨(hB4_spec u huP).1, hB4_inL3 u huP, by dsimp only [bcol] at hbu; rw [dif_pos huP] at hbu; exact hbu⟩
           rw [hC4_c0] at hBu_m
           rcases mem_insert.mp hBu_m with h1 | h2
           · have ha2 := hdiff_le2_hitP Ba hBaBb_mem.1 v hv hia ⟨u, huP, huv, h1 ▸ (hB4_spec u huP).2.1⟩; omega
           · have hb2 := hdiff_le2_hitP Bb hBaBb_mem.2.1 v hv hib ⟨u, huP, huv, mem_singleton.mp h2 ▸ (hB4_spec u huP).2.1⟩; omega
         · intro h2c0
           obtain ⟨u1, u2, hu12, hEq⟩ := card_eq_two.mp h2c0
           have hu1 := (mem_filter.mp (hEq ▸ mem_insert_self u1 {u2})).2
           have hu2 := (mem_filter.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self u2))).2
           have hBu1 : B4_of u1 ∈ ({Ba, Bb} : Finset Block13) := hC4_c0 ▸ mem_filter.mpr ⟨(hB4_spec u1 hu1.1).1, hB4_inL3 u1 hu1.1, by dsimp only [bcol] at hu1; rw [dif_pos hu1.1] at hu1; exact hu1.2⟩
           have hBu2 : B4_of u2 ∈ ({Ba, Bb} : Finset Block13) := hC4_c0 ▸ mem_filter.mpr ⟨(hB4_spec u2 hu2.1).1, hB4_inL3 u2 hu2.1, by dsimp only [bcol] at hu2; rw [dif_pos hu2.1] at hu2; exact hu2.2⟩
           have hBne := hB4_ne_of_ne u1 hu1.1 u2 hu2.1 hu12
           have hu1v : u1 ≠ v := fun h => hbv_ne (h ▸ hu1.2)
           have hu2v : u2 ≠ v := fun h => hbv_ne (h ▸ hu2.2)
           rcases mem_insert.mp hBu1 with h1a | h1b <;> rcases mem_insert.mp hBu2 with h2a | h2b
           · exact absurd (h1a.trans h2a.symm) hBne
           · have ha2 := hdiff_le2_hitP Ba hBaBb_mem.1 v hv hia ⟨u1, hu1.1, hu1v, h1a ▸ (hB4_spec u1 hu1.1).2.1⟩
             have hb2 := hdiff_le2_hitP Bb hBaBb_mem.2.1 v hv hib ⟨u2, hu2.1, hu2v, mem_singleton.mp h2b ▸ (hB4_spec u2 hu2.1).2.1⟩; omega
           · have hb2 := hdiff_le2_hitP Bb hBaBb_mem.2.1 v hv hib ⟨u1, hu1.1, hu1v, mem_singleton.mp h1b ▸ (hB4_spec u1 hu1.1).2.1⟩
             have ha2 := hdiff_le2_hitP Ba hBaBb_mem.1 v hv hia ⟨u2, hu2.1, hu2v, h2a ▸ (hB4_spec u2 hu2.1).2.1⟩; omega
           · exact absurd ((mem_singleton.mp h1b).trans (mem_singleton.mp h2b).symm) hBne
       ·
         intro u hu v hv huv huc0 hug1 hucf hvU
         let m := bcol u
         have hm_w1 : w m = 1 := hw_mid1 m hucf hug1
         have hC3_m1 : (C3 m).card = 1 := by dsimp only [w] at hm_w1; rw [if_neg huc0, if_neg hucf] at hm_w1; exact hm_w1
         have hC4_m1 : (C4 m).card = 1 := hC4_rest1 m huc0 hucf
         have hBu_m : B4_of u ∈ C4 m := mem_filter.mpr ⟨(hB4_spec u hu).1, hB4_inL3 u hu, by dsimp only [m, bcol]; rw [dif_pos hu]⟩
         have hC4_meq : C4 m = {B4_of u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hBu_m) (by rw [card_singleton, hC4_m1])).symm
         have hBu_ne : B4_of u ≠ Ba ∧ B4_of u ≠ Bb := ⟨fun h => huc0 (by dsimp only [bcol]; rw [dif_pos hu]; exact congrArg c3 (Subtype.ext h)),
           fun h => huc0 (by dsimp only [bcol]; rw [dif_pos hu]; exact (congrArg c3 (Subtype.ext h)).trans hcab.symm)⟩
         have hi : (B4_of u ∩ B4_of v).Nonempty := by
           by_contra hno; rcases hdisj_uniq (B4_of u) (hB4_spec u hu).1 (B4_of v) (hB4_spec v hv).1 (hB4_ne_of_ne u hu v hv huv) hno with ⟨h, _⟩ | ⟨h, _⟩
           · exact hBu_ne.1 h
           · exact hBu_ne.2 h
         have hU_sub : mkRv L v ∩ mkU L c3 m ⊆ (B4_of u \ (B4_of v ∪ P)) ∪ (C3 m).biUnion id := by
           intro y hy; obtain ⟨hyR, hyU⟩ := mem_inter.mp hy
           obtain ⟨b, hb, hyb⟩ := mem_biUnion.mp hyU
           have hbc : c3 b = m := (mem_filter.mp hb).2
           rcases hb_part b with hb4m | hb3m
           · have hm' : b.1 ∈ C4 m := mem_filter.mpr ⟨hb4m, b.2, hbc⟩
             rw [hC4_meq] at hm'
             have hnotU : y ∉ B4_of v ∪ P := fun h => by
               rcases mem_union.mp h with h1 | h2
               · exact disjoint_left.mp (mkRv_props_d4_1 L hsize hlin hcov hb4 (hB4_spec v hv).1 (hB4_spec v hv).2.1 (hP_d4 v hv)).2 hyR h1
               · exact disjoint_left.mp (hRv_disj_P v hv) hyR h2
             exact mem_union_left _ (mem_sdiff.mpr ⟨mem_singleton.mp hm' ▸ hyb, hnotU⟩)
           · exact mem_union_right _ (mem_biUnion.mpr ⟨b.1, mem_filter.mpr ⟨hb3m, b.2, hbc⟩, hyb⟩)
         have hRcard : (mkRv L v).card = 7 := by
           have := (mkRv_props_d4_1 L hsize hlin hcov hb4 (hB4_spec v hv).1 (hB4_spec v hv).2.1 (hP_d4 v hv)).1
           have := (hallP v hv).2; omega
         have hsp := card_sdiff_add_card_inter (mkRv L v) (mkU L c3 m)
         have hle2 := hdiff_le2_hitP (B4_of u) (hB4_spec u hu).1 v hv hi ⟨u, hu, huv, (hB4_spec u hu).2.1⟩
         have hle3 : ((C3 m).biUnion id).card ≤ 3 := by
           refine card_biUnion_le.trans ?_
           have h3 : ∀ b ∈ C3 m, (id b).card ≤ 3 := fun b hb => by dsimp only [id]; have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
           exact (sum_le_sum h3).trans (by rw [sum_const, smul_eq_mul, hC3_m1])
         have hle := (card_le_card hU_sub).trans (card_union_le _ _)
         change 2 ≤ (mkRv L v \ mkU L c3 m).card; omega
       ·
         intro v0 v1 v2 hPeq hv01 hv02 hv12 hbv0 hbv1 hbv2
         have hv0P : v0 ∈ P := hPeq ▸ mem_insert_self v0 _
         have hv1P : v1 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_self v1 _)
         have hv2P : v2 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self v2))
         let M4 : Finset (Fin 7) := ((univ : Finset (Fin 7)).erase ca).erase g1 |>.erase c_free
         have hg1_ne_ca : g1 ≠ ca := fun h => by subst h; dsimp only [w] at hwg1; rw [if_pos rfl] at hwg1; omega
         have hM4_card : M4.card = 4 := by
           dsimp only [M4]
           rw [card_erase_of_mem (mem_erase.mpr ⟨hg1_ne.symm, mem_erase.mpr ⟨hcf_ne, mem_univ _⟩⟩),
               card_erase_of_mem (mem_erase.mpr ⟨hg1_ne_ca, mem_univ _⟩), card_erase_of_mem (mem_univ _),
               card_univ, Fintype.card_fin]
         have hM4_prop : ∀ m ∈ M4, m ≠ ca ∧ m ≠ g1 ∧ m ≠ c_free ∧ (C3 m).card = 1 ∧ (C4 m).card = 1 := fun m hm => by
           have h1 := (mem_erase.mp hm).1
           have h2 := (mem_erase.mp (mem_erase.mp hm).2).1
           have h3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1
           have hw1 := hw_mid1 m h1 h2
           have hc31 : (C3 m).card = 1 := by dsimp only [w] at hw1; rw [if_neg h3, if_neg h1] at hw1; exact hw1
           exact ⟨h3, h2, h1, hc31, hC4_rest1 m h3 h1⟩
         have htm_ex : ∀ m ∈ M4, ∃ t ∈ C3 m, C3 m = {t} ∧ Disjoint t P := fun m hm => by
           obtain ⟨t, ht⟩ := card_eq_one.mp (hM4_prop m hm).2.2.2.1
           have htm := mem_filter.mp (ht ▸ mem_singleton_self t)
           refine ⟨t, ht ▸ mem_singleton_self t, ht, ?_⟩
           rw [disjoint_left]; intro z hzt hzP
           have h1 := (hallP z hzP).2
           have hne : t ≠ b3cf := fun h => by
             have hc1 := htm.2.2; have hc2 := hb3cf_m.2.2
             have : m = c_free := hc1.symm.trans (by rw [← hc2]; exact congrArg c3 (Subtype.ext h))
             exact (hM4_prop m hm).2.2.1 this
           have h2 : 2 ≤ mkD3 L z := (card_pair hne).symm.trans_le (card_le_card (insert_subset
             (mem_filter.mpr ⟨(mem_filter.mp htm.1).1, (mem_filter.mp htm.1).2, hzt⟩)
             (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hb3cf_m.1).1, (mem_filter.mp hb3cf_m.1).2, hb3cf_P.symm ▸ hzP⟩))))
           omega
         have hhit_boost : ∀ m ∈ M4, ∀ t ∈ C3 m, ∀ v ∈ P, (t ∩ B4_of v).Nonempty →
             2 ≤ (mkRv L v \ mkU L c3 m).card := fun m hm t ht v hv hhit => by
           obtain ⟨h1, h2, h3, hC31, hC41⟩ := hM4_prop m hm
           obtain ⟨Bm, hBm_eq⟩ := card_eq_one.mp hC41
           have hBm_m := mem_filter.mp (hBm_eq ▸ mem_singleton_self Bm)
           have hC3_eq : C3 m = {t} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ht) (by rw [card_singleton, hC31])).symm
           have hBm_ne : Bm ≠ Ba ∧ Bm ≠ Bb := ⟨fun h => h1 (by rw [← hBm_m.2.2]; exact congrArg c3 (Subtype.ext h)),
             fun h => h1 (by rw [← hBm_m.2.2, hcab]; exact congrArg c3 (Subtype.ext h))⟩
           have hBm_ne_Bv : Bm ≠ B4_of v := fun h => by
             have hbv : bcol v = m := by dsimp only [bcol]; rw [dif_pos hv, ← hBm_m.2.2]; exact congrArg c3 (Subtype.ext h.symm)
             rw [hPeq] at hv
             rcases mem_insert.mp hv with rfl | hv'
             · exact h1 (hbv.symm.trans hbv0)
             · rcases mem_insert.mp hv' with rfl | hv''
               · exact h1 (hbv.symm.trans hbv1)
               · rw [mem_singleton.mp hv''] at hbv; exact h2 (hbv.symm.trans hbv2)
           have hi : (Bm ∩ B4_of v).Nonempty := by
             by_contra hno; rcases hdisj_uniq Bm hBm_m.1 (B4_of v) (hB4_spec v hv).1 hBm_ne_Bv hno with ⟨h, _⟩ | ⟨h, _⟩
             · exact hBm_ne.1 h
             · exact hBm_ne.2 h
           have hU_sub : mkRv L v ∩ mkU L c3 m ⊆ (Bm \ B4_of v) ∪ (t \ B4_of v) := by
             intro y hy; obtain ⟨hyR, hyU⟩ := mem_inter.mp hy
             obtain ⟨b, hb, hyb⟩ := mem_biUnion.mp hyU
             have hbc : c3 b = m := (mem_filter.mp hb).2
             have hy_notBv : y ∉ B4_of v := disjoint_left.mp (mkRv_props_d4_1 L hsize hlin hcov hb4 (hB4_spec v hv).1 (hB4_spec v hv).2.1 (hP_d4 v hv)).2 hyR
             rcases hb_part b with hb4m | hb3m
             · have hm' : b.1 ∈ C4 m := mem_filter.mpr ⟨hb4m, b.2, hbc⟩
               rw [hBm_eq] at hm'; exact mem_union_left _ (mem_sdiff.mpr ⟨mem_singleton.mp hm' ▸ hyb, hy_notBv⟩)
             · have hm' : b.1 ∈ C3 m := mem_filter.mpr ⟨hb3m, b.2, hbc⟩
               rw [hC3_eq] at hm'; exact mem_union_right _ (mem_sdiff.mpr ⟨mem_singleton.mp hm' ▸ hyb, hy_notBv⟩)
           have hRcard : (mkRv L v).card = 7 := by
             have := (mkRv_props_d4_1 L hsize hlin hcov hb4 (hB4_spec v hv).1 (hB4_spec v hv).2.1 (hP_d4 v hv)).1
             have := (hallP v hv).2; omega
           have hsp := card_sdiff_add_card_inter (mkRv L v) (mkU L c3 m)
           have hle3 := hdiff_le3 Bm hBm_m.1 (B4_of v) (hB4_spec v hv).1 hi
           have hle2 : (t \ B4_of v).card ≤ 2 := by
             have hsp' := card_sdiff_add_card_inter t (B4_of v)
             have hpos := card_pos.mpr hhit
             have ht3 := (mem_filter.mp (mem_filter.mp ht).1).2; omega
           have hle := (card_le_card hU_sub).trans (card_union_le _ _)
           omega
         have h3_in_set4 : ∀ S : Block13, S.card ≤ 4 → ∀ T : Finset Block13, T ⊆ L3o → (∀ t ∈ T, t ⊆ S) → T.card ≤ 1 := fun S hS4 T hTL hTS => by
           by_contra hgt1
           obtain ⟨U, hUs, hUc⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
           obtain ⟨t1, t2, ht12, rfl⟩ := card_eq_two.mp hUc
           have ht1 := hTL (hUs (mem_insert_self t1 {t2}))
           have ht2 := hTL (hUs (mem_insert_of_mem (mem_singleton_self t2)))
           have hsp := card_union_add_card_inter t1 t2
           have hun : (t1 ∪ t2).card ≤ 4 := (card_le_card (union_subset (hTS t1 (hUs (mem_insert_self _ _))) (hTS t2 (hUs (mem_insert_of_mem (mem_singleton_self _)))))).trans hS4
           have h1 := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 ht12
           have h3a := (mem_filter.mp ht1).2; have h3b := (mem_filter.mp ht2).2; omega
         have h3_in_set5 : ∀ S : Block13, S.card ≤ 5 → ∀ T : Finset Block13, T ⊆ L3o → (∀ t ∈ T, t ⊆ S) → T.card ≤ 2 := fun S hS5 T hTL hTS => by
           by_contra hgt2
           obtain ⟨U, hUs, hUc⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
           obtain ⟨t1, t2, t3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hUc
           have hm1 := hUs (mem_insert_self t1 _); have hm2 := hUs (mem_insert_of_mem (mem_insert_self t2 _)); have hm3 := hUs (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self t3)))
           have ht1 := hTL hm1; have ht2 := hTL hm2; have ht3 := hTL hm3
           have h12i := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 h12
           have h13i := hlin t1 (mem_filter.mp ht1).1 t3 (mem_filter.mp ht3).1 h13
           have h23i := hlin t2 (mem_filter.mp ht2).1 t3 (mem_filter.mp ht3).1 h23
           have h3a := (mem_filter.mp ht1).2; have h3b := (mem_filter.mp ht2).2; have h3c := (mem_filter.mp ht3).2
           have hsp1 := card_union_add_card_inter t1 t2
           have hsp2 := card_union_add_card_inter (t1 ∪ t2) t3
           have hdist : (t1 ∪ t2) ∩ t3 = (t1 ∩ t3) ∪ (t2 ∩ t3) := union_inter_distrib_right t1 t2 t3
           have hle_i : ((t1 ∪ t2) ∩ t3).card ≤ (t1 ∩ t3).card + (t2 ∩ t3).card := hdist ▸ card_union_le _ _
           have hun : ((t1 ∪ t2) ∪ t3).card ≤ 5 := (card_le_card (union_subset (union_subset (hTS t1 hm1) (hTS t2 hm2)) (hTS t3 hm3))).trans hS5
           omega
         have hB01_eq : B4_of v0 ∪ B4_of v1 = Ba ∪ Bb := by
           have h0 : B4_of v0 ∈ ({Ba, Bb} : Finset Block13) := hC4_c0 ▸ mem_filter.mpr ⟨(hB4_spec v0 hv0P).1, hB4_inL3 v0 hv0P, by dsimp only [bcol] at hbv0; rw [dif_pos hv0P] at hbv0; exact hbv0⟩
           have h1 : B4_of v1 ∈ ({Ba, Bb} : Finset Block13) := hC4_c0 ▸ mem_filter.mpr ⟨(hB4_spec v1 hv1P).1, hB4_inL3 v1 hv1P, by dsimp only [bcol] at hbv1; rw [dif_pos hv1P] at hbv1; exact hbv1⟩
           have hne := hB4_ne_of_ne v0 hv0P v1 hv1P hv01
           rcases mem_insert.mp h0 with h0a | h0b <;> rcases mem_insert.mp h1 with h1a | h1b
           · exact absurd (h0a.trans h1a.symm) hne
           · rw [h0a, mem_singleton.mp h1b]
           · rw [mem_singleton.mp h0b, h1a, union_comm]
           · exact absurd ((mem_singleton.mp h0b).trans (mem_singleton.mp h1b).symm) hne
         have htm_inj : ∀ m1 ∈ M4, ∀ m2 ∈ M4, m1 ≠ m2 → ∀ t1 ∈ C3 m1, ∀ t2 ∈ C3 m2, t1 ≠ t2 := fun m1 _ m2 _ hne t1 ht1 t2 ht2 heq => by
           subst heq; exact hne ((mem_filter.mp ht1).2.2.symm.trans (mem_filter.mp ht2).2.2)
         let T4 : Finset Block13 := M4.biUnion C3
         have hT4_card : T4.card = 4 := by
           have hdj : (M4 : Set (Fin 7)).PairwiseDisjoint C3 := fun m1 _ m2 _ hne => by
             rw [Function.onFun, disjoint_left]; intro t h1 h2; exact htm_inj m1 (by assumption) m2 (by assumption) hne t h1 t h2 rfl
           rw [card_biUnion hdj, sum_congr rfl (fun m hm => (hM4_prop m hm).2.2.2.1), sum_const, smul_eq_mul, hM4_card, mul_one]
         have hT4_L3o : T4 ⊆ L3o := biUnion_subset.mpr fun _ _ => filter_subset _ _
         have hT4_disjP : ∀ t ∈ T4, Disjoint t P := fun t ht => by
           obtain ⟨m, hm, htm⟩ := mem_biUnion.mp ht
           obtain ⟨t', _, hEq, hdj⟩ := htm_ex m hm
           rw [hEq] at htm; exact mem_singleton.mp htm ▸ hdj
         constructor
         ·
           let Z4 : Block13 := univ \ (B4_of v0 ∪ B4_of v1 ∪ {v2})
           have hZ4_card : Z4.card = 4 := by
             have hdj_ab : Disjoint Ba Bb := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hBaBb_mem.2.2.2)
             have h8 : (B4_of v0 ∪ B4_of v1).card = 8 := by
               rw [hB01_eq, card_union_of_disjoint hdj_ab, (mem_filter.mp hBaBb_mem.1).2, (mem_filter.mp hBaBb_mem.2.1).2]
             have hv2_not : v2 ∉ B4_of v0 ∪ B4_of v1 := fun hm => by
               rcases mem_union.mp hm with h0 | h1
               · exact hB4_ne_of_ne v2 hv2P v0 hv0P hv02.symm ((hB4_spec v2 hv2P).2.2 (B4_of v0) (hB4_spec v0 hv0P).1 h0).symm
               · exact hB4_ne_of_ne v2 hv2P v1 hv1P hv12.symm ((hB4_spec v2 hv2P).2.2 (B4_of v1) (hB4_spec v1 hv1P).1 h1).symm
             have h9 : (B4_of v0 ∪ B4_of v1 ∪ {v2}).card = 9 := by
               rw [union_singleton, card_insert_of_notMem hv2_not, h8]
             have hsp := card_sdiff_add_card_inter (univ : Block13) (B4_of v0 ∪ B4_of v1 ∪ {v2})
             rw [univ_inter, card_univ, Fintype.card_fin, h9] at hsp; dsimp only [Z4]; omega
           have hnot_all : ¬ ∀ t ∈ T4, t ⊆ Z4 := fun hall => by
             have := h3_in_set4 Z4 (le_of_eq hZ4_card) T4 hT4_L3o hall; omega
           push Not at hnot_all
           obtain ⟨t, htT, ht_nsub⟩ := hnot_all
           obtain ⟨z, hzt, hz_notZ⟩ := Finset.not_subset.mp ht_nsub
           obtain ⟨m, hm, htm⟩ := mem_biUnion.mp htT
           have hz_in : z ∈ B4_of v0 ∪ B4_of v1 ∪ {v2} := by
             by_contra hno; exact hz_notZ (mem_sdiff.mpr ⟨mem_univ z, hno⟩)
           have hz_ne_v2 : z ≠ v2 := fun h => disjoint_left.mp (hT4_disjP t htT) hzt (h ▸ hv2P)
           have hz_01 : z ∈ B4_of v0 ∨ z ∈ B4_of v1 := by
             rcases mem_union.mp hz_in with h01 | h2
             · exact mem_union.mp h01
             · exact absurd (mem_singleton.mp h2) hz_ne_v2
           refine ⟨m, (hM4_prop m hm).1, (hM4_prop m hm).2.1, (hM4_prop m hm).2.2.1, ?_⟩
           rcases hz_01 with h0 | h1
           · exact Or.inl (hhit_boost m hm t htm v0 hv0P ⟨z, mem_inter.mpr ⟨hzt, h0⟩⟩)
           · exact Or.inr (hhit_boost m hm t htm v1 hv1P ⟨z, mem_inter.mpr ⟨hzt, h1⟩⟩)
         ·
           by_cases hex2 : ∃ m ∈ M4, ∃ t ∈ C3 m, (t ∩ B4_of v2).Nonempty
           · obtain ⟨m, hm, t, htm, hhit⟩ := hex2
             exact Or.inl ⟨m, (hM4_prop m hm).1, (hM4_prop m hm).2.1, (hM4_prop m hm).2.2.1, hhit_boost m hm t htm v2 hv2P hhit⟩
           · push Not at hex2
             right
             have hT4_disj_B2 : ∀ t ∈ T4, Disjoint t (B4_of v2) := fun t ht => by
               obtain ⟨m, hm, htm⟩ := mem_biUnion.mp ht
               exact Finset.disjoint_iff_inter_eq_empty.mpr (hex2 m hm t htm)
             let S0 : Block13 := univ \ (B4_of v2 ∪ B4_of v0 ∪ {v1})
             let S1 : Block13 := univ \ (B4_of v2 ∪ B4_of v1 ∪ {v0})
             have hB2_ne : B4_of v2 ≠ Ba ∧ B4_of v2 ≠ Bb := ⟨fun h => hg1_ne_ca (by rw [← hbv2]; dsimp only [bcol]; rw [dif_pos hv2P]; exact congrArg c3 (Subtype.ext h)),
               fun h => hg1_ne_ca (by rw [← hbv2]; dsimp only [bcol]; rw [dif_pos hv2P]; exact (congrArg c3 (Subtype.ext h)).trans hcab.symm)⟩
             have hi20 : (B4_of v2 ∩ B4_of v0).card = 1 := by
               have hle := hlin (B4_of v2) (mem_filter.mp (hB4_spec v2 hv2P).1).1 (B4_of v0) (mem_filter.mp (hB4_spec v0 hv0P).1).1 (hB4_ne_of_ne v2 hv2P v0 hv0P hv02.symm)
               have hne : (B4_of v2 ∩ B4_of v0).Nonempty := by
                 by_contra hno; rcases hdisj_uniq (B4_of v2) (hB4_spec v2 hv2P).1 (B4_of v0) (hB4_spec v0 hv0P).1 (hB4_ne_of_ne v2 hv2P v0 hv0P hv02.symm) hno with ⟨h, _⟩ | ⟨h, _⟩
                 · exact hB2_ne.1 h
                 · exact hB2_ne.2 h
               have := card_pos.mpr hne; omega
             have hi21 : (B4_of v2 ∩ B4_of v1).card = 1 := by
               have hle := hlin (B4_of v2) (mem_filter.mp (hB4_spec v2 hv2P).1).1 (B4_of v1) (mem_filter.mp (hB4_spec v1 hv1P).1).1 (hB4_ne_of_ne v2 hv2P v1 hv1P hv12.symm)
               have hne : (B4_of v2 ∩ B4_of v1).Nonempty := by
                 by_contra hno; rcases hdisj_uniq (B4_of v2) (hB4_spec v2 hv2P).1 (B4_of v1) (hB4_spec v1 hv1P).1 (hB4_ne_of_ne v2 hv2P v1 hv1P hv12.symm) hno with ⟨h, _⟩ | ⟨h, _⟩
                 · exact hB2_ne.1 h
                 · exact hB2_ne.2 h
               have := card_pos.mpr hne; omega
             have hS0_5 : S0.card = 5 := by
               have h7 : (B4_of v2 ∪ B4_of v0).card = 7 := by
                 have hsp := card_union_add_card_inter (B4_of v2) (B4_of v0)
                 rw [(mem_filter.mp (hB4_spec v2 hv2P).1).2, (mem_filter.mp (hB4_spec v0 hv0P).1).2, hi20] at hsp; omega
               have hv1_not : v1 ∉ B4_of v2 ∪ B4_of v0 := fun hm => by
                 rcases mem_union.mp hm with h2 | h0
                 · exact hB4_ne_of_ne v1 hv1P v2 hv2P hv12 ((hB4_spec v1 hv1P).2.2 (B4_of v2) (hB4_spec v2 hv2P).1 h2).symm
                 · exact hB4_ne_of_ne v1 hv1P v0 hv0P hv01.symm ((hB4_spec v1 hv1P).2.2 (B4_of v0) (hB4_spec v0 hv0P).1 h0).symm
               have h8 : (B4_of v2 ∪ B4_of v0 ∪ {v1}).card = 8 := by rw [union_singleton, card_insert_of_notMem hv1_not, h7]
               have hsp := card_sdiff_add_card_inter (univ : Block13) (B4_of v2 ∪ B4_of v0 ∪ {v1})
               rw [univ_inter, card_univ, Fintype.card_fin, h8] at hsp; dsimp only [S0]; omega
             have hS1_5 : S1.card = 5 := by
               have h7 : (B4_of v2 ∪ B4_of v1).card = 7 := by
                 have hsp := card_union_add_card_inter (B4_of v2) (B4_of v1)
                 rw [(mem_filter.mp (hB4_spec v2 hv2P).1).2, (mem_filter.mp (hB4_spec v1 hv1P).1).2, hi21] at hsp; omega
               have hv0_not : v0 ∉ B4_of v2 ∪ B4_of v1 := fun hm => by
                 rcases mem_union.mp hm with h2 | h1
                 · exact hB4_ne_of_ne v0 hv0P v2 hv2P hv02 ((hB4_spec v0 hv0P).2.2 (B4_of v2) (hB4_spec v2 hv2P).1 h2).symm
                 · exact hB4_ne_of_ne v0 hv0P v1 hv1P hv01 ((hB4_spec v0 hv0P).2.2 (B4_of v1) (hB4_spec v1 hv1P).1 h1).symm
               have h8 : (B4_of v2 ∪ B4_of v1 ∪ {v0}).card = 8 := by rw [union_singleton, card_insert_of_notMem hv0_not, h7]
               have hsp := card_sdiff_add_card_inter (univ : Block13) (B4_of v2 ∪ B4_of v1 ∪ {v0})
               rw [univ_inter, card_univ, Fintype.card_fin, h8] at hsp; dsimp only [S1]; omega
             let H0 := M4.filter fun m => ∃ t ∈ C3 m, (t ∩ B4_of v0).Nonempty
             let H1 := M4.filter fun m => ∃ t ∈ C3 m, (t ∩ B4_of v1).Nonempty
             have hH0_ge2 : 2 ≤ H0.card := by
               have hcompl : (M4 \ H0).card ≤ 2 := by
                 let Tmiss := (M4 \ H0).biUnion C3
                 have hdj : ((M4 \ H0 : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint C3 := fun m1 hm1 m2 hm2 hne => by
                   rw [Function.onFun, disjoint_left]; intro t h1 h2
                   exact htm_inj m1 (mem_sdiff.mp (mem_coe.mp hm1)).1 m2 (mem_sdiff.mp (mem_coe.mp hm2)).1 hne t h1 t h2 rfl
                 have hTc : Tmiss.card = (M4 \ H0).card := by
                   rw [card_biUnion hdj, sum_congr rfl (fun m hm => (hM4_prop m (mem_sdiff.mp hm).1).2.2.2.1), sum_const, smul_eq_mul, mul_one]
                 have hTsub : ∀ t ∈ Tmiss, t ⊆ S0 := fun t ht z hzt => by
                   obtain ⟨m, hm, htm⟩ := mem_biUnion.mp ht
                   have hm4 := (mem_sdiff.mp hm).1
                   have hnot0 : ¬ (t ∩ B4_of v0).Nonempty := fun h => (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨hm4, t, htm, h⟩)
                   refine mem_sdiff.mpr ⟨mem_univ z, fun hbad => ?_⟩
                   rcases mem_union.mp hbad with h20 | h1
                   · rcases mem_union.mp h20 with h2 | h0
                     · exact disjoint_left.mp (hT4_disj_B2 t (mem_biUnion.mpr ⟨m, hm4, htm⟩)) hzt h2
                     · exact hnot0 ⟨z, mem_inter.mpr ⟨hzt, h0⟩⟩
                   · exact disjoint_left.mp (hT4_disjP t (mem_biUnion.mpr ⟨m, hm4, htm⟩)) hzt (mem_singleton.mp h1 ▸ hv1P)
                 exact hTc ▸ h3_in_set5 S0 (le_of_eq hS0_5) Tmiss (biUnion_subset.mpr fun _ _ => filter_subset _ _) hTsub
               have hsp := card_sdiff_add_card_inter M4 H0
               have hint : M4 ∩ H0 = H0 := inter_eq_right.mpr (filter_subset _ _)
               rw [hint, hM4_card] at hsp; omega
             have hH1_ge2 : 2 ≤ H1.card := by
               have hcompl : (M4 \ H1).card ≤ 2 := by
                 let Tmiss := (M4 \ H1).biUnion C3
                 have hdj : ((M4 \ H1 : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint C3 := fun m1 hm1 m2 hm2 hne => by
                   rw [Function.onFun, disjoint_left]; intro t h1 h2
                   exact htm_inj m1 (mem_sdiff.mp (mem_coe.mp hm1)).1 m2 (mem_sdiff.mp (mem_coe.mp hm2)).1 hne t h1 t h2 rfl
                 have hTc : Tmiss.card = (M4 \ H1).card := by
                   rw [card_biUnion hdj, sum_congr rfl (fun m hm => (hM4_prop m (mem_sdiff.mp hm).1).2.2.2.1), sum_const, smul_eq_mul, mul_one]
                 have hTsub : ∀ t ∈ Tmiss, t ⊆ S1 := fun t ht z hzt => by
                   obtain ⟨m, hm, htm⟩ := mem_biUnion.mp ht
                   have hm4 := (mem_sdiff.mp hm).1
                   have hnot1 : ¬ (t ∩ B4_of v1).Nonempty := fun h => (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨hm4, t, htm, h⟩)
                   refine mem_sdiff.mpr ⟨mem_univ z, fun hbad => ?_⟩
                   rcases mem_union.mp hbad with h21 | h0
                   · rcases mem_union.mp h21 with h2 | h1
                     · exact disjoint_left.mp (hT4_disj_B2 t (mem_biUnion.mpr ⟨m, hm4, htm⟩)) hzt h2
                     · exact hnot1 ⟨z, mem_inter.mpr ⟨hzt, h1⟩⟩
                   · exact disjoint_left.mp (hT4_disjP t (mem_biUnion.mpr ⟨m, hm4, htm⟩)) hzt (mem_singleton.mp h0 ▸ hv0P)
                 exact hTc ▸ h3_in_set5 S1 (le_of_eq hS1_5) Tmiss (biUnion_subset.mpr fun _ _ => filter_subset _ _) hTsub
               have hsp := card_sdiff_add_card_inter M4 H1
               have hint : M4 ∩ H1 = H1 := inter_eq_right.mpr (filter_subset _ _)
               rw [hint, hM4_card] at hsp; omega
             obtain ⟨ma, hma⟩ := card_pos.mp (show 0 < H0.card by omega)
             obtain ⟨mb, hmb⟩ := card_pos.mp (show 0 < (H1.erase ma).card by
               by_cases hm : ma ∈ H1; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega)
             obtain ⟨hma4, ta, hta, hhita⟩ := mem_filter.mp hma
             obtain ⟨hmb_ne, hmb_in⟩ := mem_erase.mp hmb
             obtain ⟨hmb4, tb, htb, hhitb⟩ := mem_filter.mp hmb_in
             exact ⟨ma, mb, hmb_ne.symm, (hM4_prop ma hma4).1, (hM4_prop mb hmb4).1,
               (hM4_prop ma hma4).2.1, (hM4_prop mb hmb4).2.1, (hM4_prop ma hma4).2.2.1, (hM4_prop mb hmb4).2.2.1,
               hhit_boost ma hma4 ta hta v0 hv0P hhita, hhit_boost mb hmb4 tb htb v1 hv1P hhitb⟩
   ·
     have hC4_all1 : ∀ c : Fin 7, (C4 c).card = 1 := by
       have hle1 : ∀ c : Fin 7, (C4 c).card ≤ 1 := fun c => by
         by_contra hgt1
         obtain ⟨S, hSs, hSc⟩ := exists_subset_card_eq (show 2 ≤ (C4 c).card by omega)
         obtain ⟨b1, b2, hb12, rfl⟩ := card_eq_two.mp hSc
         obtain ⟨hb1L4, hb13, hc1⟩ := mem_filter.mp (hSs (mem_insert_self b1 {b2}))
         obtain ⟨hb2L4, hb23, hc2⟩ := mem_filter.mp (hSs (mem_insert_of_mem (mem_singleton_self b2)))
         have hno : ¬ (b1 ∩ b2).Nonempty := fun hne => hc3 ⟨b1, hb13⟩ ⟨b2, hb23⟩ (fun h => hb12 (congrArg Subtype.val h)) hne (hc1.trans hc2.symm)
         rcases hdisj_uniq b1 hb1L4 b2 hb2L4 hb12 hno with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
         · exact hcab (hc1.trans hc2.symm)
         · exact hcab (hc2.trans hc1.symm)
       intro c; by_contra hne1
       have h0 : (C4 c).card = 0 := by have := hle1 c; omega
       have hsp := add_sum_erase (univ : Finset (Fin 7)) (fun x => (C4 x).card) (mem_univ c)
       have hle6 := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 7)).erase c) => hle1 x)
       rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin] at hle6; omega
     let pen : Fin 13 → Fin 7 → ℕ := fun v c =>
       if (bcol v = ca ∧ c = cb) ∨ (bcol v = cb ∧ c = ca) then 1 else 0
     refine ⟨fun c => (C3 c).card, bcol, pen, by dsimp only; omega, hbcol_mem, hforb_cnt, ?_, Or.inr (Or.inl ⟨hP3_eq, ?_, ?_, ca, cb, hcab, fun _ _ _ => rfl⟩)⟩
     · intro v hv c hvU
       have hav := havail_of_U v hv c
       obtain ⟨Bc, hBc_eq⟩ := card_eq_one.mp (hC4_all1 c)
       have hBc_m := mem_filter.mp (hBc_eq ▸ mem_singleton_self Bc)
       have hBc_ne : Bc ≠ B4_of v := fun h => hvU (mem_biUnion.mpr ⟨⟨Bc, hBc_m.2.1⟩, mem_filter.mpr ⟨mem_univ _, hBc_m.2.2⟩, h ▸ (hB4_spec v hv).2.1⟩)
       have hsum_eq : ∑ b ∈ C4 c, (b \ B4_of v).card = (Bc \ B4_of v).card := by rw [hBc_eq, sum_singleton]
       rw [hsum_eq] at hav
       dsimp only
       by_cases hi : (Bc ∩ B4_of v).Nonempty
       · have h3 := hdiff_le3 Bc hBc_m.1 (B4_of v) (hB4_spec v hv).1 hi; omega
       · have h4 := hdiff_le4 Bc hBc_m.1 (B4_of v)
         have hp1 : pen v c = 1 := by
           dsimp only [pen]; rw [if_pos]
           rcases hdisj_uniq Bc hBc_m.1 (B4_of v) (hB4_spec v hv).1 hBc_ne hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
           · right; refine ⟨by dsimp only [bcol]; rw [dif_pos hv]; exact congrArg c3 (Subtype.ext h2),
               by rw [← hBc_m.2.2]; exact congrArg c3 (Subtype.ext h1)⟩
           · left; refine ⟨by dsimp only [bcol]; rw [dif_pos hv]; exact congrArg c3 (Subtype.ext h2),
               by rw [← hBc_m.2.2]; exact congrArg c3 (Subtype.ext h1)⟩
         omega
     · intro u hu v hv huv hceq
       have hBne := hB4_ne_of_ne u hu v hv huv
       dsimp only [bcol] at hceq; rw [dif_pos hu, dif_pos hv] at hceq
       have hno : ¬ (B4_of u ∩ B4_of v).Nonempty := fun hi =>
         hc3 ⟨B4_of u, hB4_inL3 u hu⟩ ⟨B4_of v, hB4_inL3 v hv⟩ (fun h => hBne (congrArg Subtype.val h)) hi hceq
       rcases hdisj_uniq (B4_of u) (hB4_spec u hu).1 (B4_of v) (hB4_spec v hv).1 hBne hno with ⟨h1, h2⟩ | ⟨h1, h2⟩
       · exact hcab ((congrArg c3 (Subtype.ext h1.symm)).trans (hceq.trans (congrArg c3 (Subtype.ext h2))))
       · exact hcab ((congrArg c3 (Subtype.ext h2.symm)).trans (hceq.symm.trans (congrArg c3 (Subtype.ext h1))))
     · intro c hwc v hv; exact hC3_empty_iff c hwc (hC4_all1 c) v hv
 ·
   have hall_i : ∀ b1 ∈ mkL4 L, ∀ b2 ∈ mkL4 L, b1 ≠ b2 → (b1 ∩ b2).Nonempty :=
     all_L4_inter_of_c2_eq L (by rw [hc42, hn4])
   have hC4_all1 : ∀ c : Fin 7, (C4 c).card = 1 := by
     have hle1 : ∀ c : Fin 7, (C4 c).card ≤ 1 := fun c => by
       by_contra hgt1
       obtain ⟨S, hSs, hSc⟩ := exists_subset_card_eq (show 2 ≤ (C4 c).card by omega)
       obtain ⟨b1, b2, hb12, rfl⟩ := card_eq_two.mp hSc
       obtain ⟨hb1L4, hb13, hc1⟩ := mem_filter.mp (hSs (mem_insert_self b1 {b2}))
       obtain ⟨hb2L4, hb23, hc2⟩ := mem_filter.mp (hSs (mem_insert_of_mem (mem_singleton_self b2)))
       exact hc3 ⟨b1, hb13⟩ ⟨b2, hb23⟩ (fun h => hb12 (congrArg Subtype.val h)) (hall_i b1 hb1L4 b2 hb2L4 hb12) (hc1.trans hc2.symm)
     intro c; by_contra hne1
     have h0 : (C4 c).card = 0 := by have := hle1 c; omega
     have hsp := add_sum_erase (univ : Finset (Fin 7)) (fun x => (C4 x).card) (mem_univ c)
     have hle6 := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 7)).erase c) => hle1 x)
     rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin] at hle6; omega
   refine ⟨fun c => (C3 c).card, bcol, fun _ _ => 0, by dsimp only; omega, hbcol_mem, hforb_cnt, ?_, Or.inl ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩⟩
   · intro v hv c hvU
     have hav := havail_of_U v hv c
     obtain ⟨Bc, hBc_eq⟩ := card_eq_one.mp (hC4_all1 c)
     have hBc_m := mem_filter.mp (hBc_eq ▸ mem_singleton_self Bc)
     have hBc_ne : Bc ≠ B4_of v := fun h => hvU (mem_biUnion.mpr ⟨⟨Bc, hBc_m.2.1⟩, mem_filter.mpr ⟨mem_univ _, hBc_m.2.2⟩, h ▸ (hB4_spec v hv).2.1⟩)
     have hsum_eq : ∑ b ∈ C4 c, (b \ B4_of v).card = (Bc \ B4_of v).card := by rw [hBc_eq, sum_singleton]
     have h3 := hdiff_le3 Bc hBc_m.1 (B4_of v) (hB4_spec v hv).1 (hall_i Bc hBc_m.1 (B4_of v) (hB4_spec v hv).1 hBc_ne)
     rw [hsum_eq] at hav; dsimp only; omega
   · intro u hu v hv huv hceq
     have hBne := hB4_ne_of_ne u hu v hv huv
     dsimp only [bcol] at hceq; rw [dif_pos hu, dif_pos hv] at hceq
     exact hc3 ⟨B4_of u, hB4_inL3 u hu⟩ ⟨B4_of v, hB4_inL3 v hv⟩ (fun h => hBne (congrArg Subtype.val h))
       (hall_i (B4_of u) (hB4_spec u hu).1 (B4_of v) (hB4_spec v hv).1 hBne) hceq
   · intro c hwc v hv; exact hC3_empty_iff c hwc (hC4_all1 c) v hv
   · intro hP4
     rw [hsum_C3]
     have hhit := P4_all_3blocks_hit_P L hsize hlin hcov hb4 hn4 hP4
     have hsub : L3o ⊆ P.biUnion fun v => L.filter fun b => b.card = 3 ∧ v ∈ b := by
       intro t ht
       obtain ⟨v, hv⟩ := hhit t ht
       obtain ⟨hvt, hvP⟩ := mem_inter.mp hv
       exact mem_biUnion.mpr ⟨v, hvP, mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hvt⟩⟩
     exact (card_le_card hsub).trans card_biUnion_le
private lemma extend_inj_fin {k r : ℕ} (hr : r ≤ k) (f : Fin r → Fin k) (hf : Function.Injective f) :
   ∃ ord : Fin k ≃ Fin k, ∀ i : Fin r, ord ⟨i.1, lt_of_lt_of_le i.2 hr⟩ = f i := by
 let S : Finset (Fin k) := univ.image f
 have hSc : S.card = r := by rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
 have hrc : (univ \ S).card = k - r := by
   have hsp := card_sdiff_add_card_inter (univ : Finset (Fin k)) S
   rw [univ_inter, card_univ, Fintype.card_fin, hSc] at hsp; omega
 let e_rem : Fin (k - r) ≃ ↑(univ \ S) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrc])).symm
 let g : Fin k → Fin k := fun t => if ht : t.1 < r then f ⟨t.1, ht⟩ else (e_rem ⟨t.1 - r, by omega⟩).1
 have hg_inj : Function.Injective g := by
   intro a b hab; dsimp only [g] at hab
   by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
   · rw [dif_pos ha, dif_pos hb] at hab
     exact Fin.ext (by simpa using congrArg Fin.val (hf hab))
   · rw [dif_pos ha, dif_neg hb] at hab
     exfalso; exact (mem_sdiff.mp (e_rem ⟨b.1 - r, by omega⟩).2).2 (hab ▸ show f ⟨a.1, ha⟩ ∈ S from mem_image.mpr ⟨(⟨a.1, ha⟩ : Fin r), mem_univ _, rfl⟩)
   · rw [dif_neg ha, dif_pos hb] at hab
     exfalso; exact (mem_sdiff.mp (e_rem ⟨a.1 - r, by omega⟩).2).2 (hab.symm ▸ show f ⟨b.1, hb⟩ ∈ S from mem_image.mpr ⟨(⟨b.1, hb⟩ : Fin r), mem_univ _, rfl⟩)
   · rw [dif_neg ha, dif_neg hb] at hab
     have hv := congrArg Fin.val (e_rem.injective (Subtype.ext hab))
     dsimp only at hv; exact Fin.ext (by omega)
 exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), fun i => by
   simp only [Equiv.ofBijective_apply, g, dif_pos i.2]⟩
private lemma pair_L2_of_d3_0 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (hL4_P_le1 : ∀ b ∈ mkL4 L, (b ∩ univ.filter (fun v : Fin 13 => mkD4 L v ≤ 1)).card ≤ 1)
   {u v : Fin 13} (huP : u ∈ univ.filter fun w : Fin 13 => mkD4 L w ≤ 1)
   (hvP : v ∈ univ.filter fun w : Fin 13 => mkD4 L w ≤ 1)
   (huv : u ≠ v) (hdu0 : mkD3 L u = 0) :
   ({u, v} : Block13) ∈ L.filter fun e => e.card = 2 := by
 obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
 have he2 := hsize e heL; have he4 := hb4 e heL
 have hne4 : e.card ≠ 4 := fun h4 => by
   have hsub : ({u, v} : Block13) ⊆ e ∩ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1) := fun z hz => by
     rcases mem_insert.mp hz with rfl | hz'
     · exact mem_inter.mpr ⟨hue, huP⟩
     · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hve, hvP⟩
   have := (card_pair huv).symm.trans_le (card_le_card hsub)
   have := hL4_P_le1 e (mem_filter.mpr ⟨heL, h4⟩); omega
 have hne3 : e.card ≠ 3 := fun h3 => by
   have : 1 ≤ mkD3 L u := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h3, hue⟩⟩; omega
 have hec2 : e.card = 2 := by omega
 have heq : ({u, v} : Block13) = e := eq_of_subset_of_card_le
   (insert_subset hue (singleton_subset_iff.mpr hve)) (by rw [card_pair huv, hec2])
 exact heq ▸ mem_filter.mpr ⟨heL, hec2⟩
private lemma sched_prefix_G (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (x0 : Fin 13) (hx0P : x0 ∈ univ.filter fun w : Fin 13 => mkD4 L w ≤ 1)
   (G : Finset (Fin 7))
   {r : ℕ} (hrG : r + G.card ≤ 7)
   (pre_c : Fin r → Fin 7) (hpre_inj : Function.Injective pre_c)
   (hpre_notG : ∀ i : Fin r, pre_c i ∉ G)
   (pre_A : Fin r → Finset (Fin 13))
   (A_G : Fin 7 → Finset (Fin 13))
   (hpre_forb : ∀ i : Fin r, ∀ v ∈ pre_A i, v ∉ mkU L c3 (pre_c i))
   (hG_forb : ∀ c ∈ G, ∀ v ∈ A_G c, v ∉ mkU L c3 c)
   (hneed_cov : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) ≤
       (univ.filter fun i : Fin r => v ∈ pre_A i).card + (G.filter fun c => v ∈ A_G c).card)
   (hpre_cap : ∀ i : Fin r, ∀ v ∈ pre_A i,
     (pre_A i).card + min (univ.filter fun j : Fin r => j.1 < i.1 ∧ v ∉ mkU L c3 (pre_c j)).card
       ((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - 1) ≤
     (mkRv L v \ mkU L c3 (pre_c i)).card)
   (hG_cap : ∀ c ∈ G, ∀ v ∈ A_G c,
     (A_G c).card + ((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - 1) ≤
     (mkRv L v \ mkU L c3 c).card) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 have hPpos : 0 < P.card := card_pos.mpr ⟨x0, hx0P⟩
 let eG : Fin G.card ≃ ↑G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
 let f : Fin (r + G.card) → Fin 7 := fun idx =>
   if h : idx.1 < r then pre_c ⟨idx.1, h⟩ else (eG ⟨idx.1 - r, by omega⟩).1
 have hf_inj : Function.Injective f := by
   intro a b hab; dsimp only [f] at hab
   by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
   · rw [dif_pos ha, dif_pos hb] at hab; exact Fin.ext (by simpa using congrArg Fin.val (hpre_inj hab))
   · rw [dif_pos ha, dif_neg hb] at hab; exact absurd (hab ▸ (eG ⟨b.1 - r, by omega⟩).2) (hpre_notG _)
   · rw [dif_neg ha, dif_pos hb] at hab; exact absurd (hab.symm ▸ (eG ⟨a.1 - r, by omega⟩).2) (hpre_notG _)
   · rw [dif_neg ha, dif_neg hb] at hab
     have hv := congrArg Fin.val (eG.injective (Subtype.ext hab)); dsimp only at hv; exact Fin.ext (by omega)
 obtain ⟨ord, hord_f⟩ := extend_inj_fin hrG f hf_inj
 have hord_pre : ∀ i : Fin r, ord ⟨i.1, by omega⟩ = pre_c i := fun i => by
   have h := hord_f ⟨i.1, by omega⟩; dsimp only [f] at h; rwa [dif_pos i.2] at h
 have hord_G : ∀ j : Fin G.card, ord ⟨r + j.1, by omega⟩ = (eG j).1 := fun j => by
   have h := hord_f ⟨r + j.1, by omega⟩; dsimp only [f] at h
   rw [dif_neg (by omega)] at h
   have hj : (⟨r + j.1 - r, by omega⟩ : Fin G.card) = j := Fin.ext (by simp)
   rwa [hj] at h
 let need : Fin 13 → ℕ := fun v => if v ∈ P then (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) else 0
 let A : Fin 7 → Finset (Fin 13) := fun t =>
   if h1 : t.1 < r then pre_A ⟨t.1, h1⟩
   else if h2 : t.1 < r + G.card then A_G (ord t)
   else ∅
 obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ := build_precover_0edge L c3 ord need A
   (fun t v hv => by
     dsimp only [A] at hv; split_ifs at hv with h1 h2
     · have hord' := hord_pre ⟨t.1, h1⟩; have ht : (⟨t.1, by omega⟩ : Fin 7) = t := Fin.ext rfl
       rw [ht] at hord'; rw [hord']; exact hpre_forb _ v hv
     · have hord' := hord_G ⟨t.1 - r, by omega⟩; have ht : (⟨r + (t.1 - r), by omega⟩ : Fin 7) = t := Fin.ext (by simp; omega)
       rw [ht] at hord'; exact hG_forb (ord t) (hord' ▸ (eG ⟨t.1 - r, by omega⟩).2) v hv
     · exact absurd hv (notMem_empty _))
   (fun v => by
     dsimp only [need]; by_cases hvP : v ∈ P
     · rw [if_pos hvP]
       have hcov_v := hneed_cov v hvP
       let S1 := (univ.filter fun i : Fin r => v ∈ pre_A i).image fun i : Fin r => (⟨i.1, by omega⟩ : Fin 7)
       let S2 := (G.filter fun c => v ∈ A_G c).image fun c => ord.symm c
       have hS1c : S1.card = (univ.filter fun i : Fin r => v ∈ pre_A i).card :=
         card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
       have hS2c : S2.card = (G.filter fun c => v ∈ A_G c).card :=
         card_image_of_injective _ ord.symm.injective
       have hdj : Disjoint S1 S2 := by
         rw [disjoint_left]; intro t ht1 ht2
         obtain ⟨i, _, rfl⟩ := mem_image.mp ht1
         obtain ⟨c, hc, hct⟩ := mem_image.mp ht2
         have hceq : pre_c i = c := by rw [← hord_pre i, ← hct, Equiv.apply_symm_apply]
         exact hpre_notG i (hceq ▸ (mem_filter.mp hc).1)
       have hsub : S1 ∪ S2 ⊆ univ.filter fun t : Fin 7 => v ∈ A t := by
         intro t ht; refine mem_filter.mpr ⟨mem_univ t, ?_⟩
         rcases mem_union.mp ht with h1 | h2
         · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
           dsimp only [A]; rw [dif_pos i.2]; exact (mem_filter.mp hi).2
         · obtain ⟨c, hc, rfl⟩ := mem_image.mp h2
           obtain ⟨hcG, hvA⟩ := mem_filter.mp hc
           let j := eG.symm ⟨c, hcG⟩
           have htj : ord.symm c = ⟨r + j.1, by omega⟩ := by
             apply ord.injective; rw [Equiv.apply_symm_apply, hord_G j]; simp [j]
           rw [htj]; dsimp only [A]; rw [dif_neg (by simp), dif_pos (by simp), ← htj, Equiv.apply_symm_apply]; exact hvA
       have hle := card_le_card hsub; rw [card_union_of_disjoint hdj, hS1c, hS2c] at hle; omega
     · rw [if_neg hvP]; exact Nat.zero_le _)
   (fun t v hv => by
     dsimp only [A] at hv; split_ifs at hv with h1 h2
     · have ht_eq : (⟨t.1, by omega⟩ : Fin 7) = t := Fin.ext rfl
       have hord' : ord t = pre_c ⟨t.1, h1⟩ := by have h := hord_pre ⟨t.1, h1⟩; rwa [ht_eq] at h
       have hcp := hpre_cap ⟨t.1, h1⟩ v hv
       dsimp only at hcp
       have hAeq : A t = pre_A ⟨t.1, h1⟩ := by dsimp only [A]; rw [dif_pos h1]
       have hpf_le : (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ mkU L c3 (ord t')).card ≤
           (univ.filter fun j : Fin r => j.1 < t.1 ∧ v ∉ mkU L c3 (pre_c j)).card := by
         refine Finset.card_le_card_of_injOn (fun t' : Fin 7 => if h : t'.1 < r then (⟨t'.1, h⟩ : Fin r) else ⟨0, by omega⟩) ?_ ?_
         · intro t' ht'; obtain ⟨_, hlt, hnu⟩ := mem_filter.mp (mem_coe.mp ht')
           have ht'r : t'.1 < r := by omega
           rw [mem_coe]; dsimp only; rw [dif_pos ht'r]; refine mem_filter.mpr ⟨mem_univ _, hlt, ?_⟩
           have hord'' : ord t' = pre_c ⟨t'.1, ht'r⟩ := by
             have h := hord_pre ⟨t'.1, ht'r⟩; have : (⟨t'.1, by omega⟩ : Fin 7) = t' := Fin.ext rfl; rwa [this] at h
           rwa [← hord'']
         · intro a ha b hb heq
           have har : a.1 < r := by have := (mem_filter.mp (mem_coe.mp ha)).2.1; omega
           have hbr : b.1 < r := by have := (mem_filter.mp (mem_coe.mp hb)).2.1; omega
           dsimp only at heq; rw [dif_pos har, dif_pos hbr] at heq
           exact Fin.ext (by simpa using congrArg Fin.val heq)
       have hneed_le : need v ≤ if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v := by
         dsimp only [need]; split_ifs <;> omega
       rw [hAeq, hord']; omega
     · have hord' := hord_G ⟨t.1 - r, by omega⟩
       have ht : (⟨r + (t.1 - r), by omega⟩ : Fin 7) = t := Fin.ext (by simp; omega)
       rw [ht] at hord'
       have hcG : ord t ∈ G := hord' ▸ (eG ⟨t.1 - r, by omega⟩).2
       have hcp := hG_cap (ord t) hcG v hv
       have hAeq : A t = A_G (ord t) := by dsimp only [A]; rw [dif_neg h1, dif_pos h2]
       have hneed_le : need v ≤ if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v := by
         dsimp only [need]; split_ifs <;> omega
       rw [hAeq]; omega
     · exact absurd hv (notMem_empty _))
 let ePr : Fin (P.card - 1) ≃ ↑(P.erase x0) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_erase_of_mem hx0P])).symm
 let xs : Fin P.card → Fin 13 := fun i => if h : i.1 = 0 then x0 else (ePr ⟨i.1 - 1, by omega⟩).1
 refine ⟨P.card, hPpos, xs, N0, ?_, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, ?_, ?_⟩
 · intro v hv
   have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩
   by_cases hvx : v = x0
   · exact ⟨⟨0, hPpos⟩, by dsimp only [xs]; rw [dif_pos rfl, hvx]⟩
   · let j := ePr.symm ⟨v, mem_erase.mpr ⟨hvx, hvP⟩⟩
     refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
     dsimp only [xs]; rw [dif_neg (by omega)]
     have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin (P.card - 1)) = j := Fin.ext (by simp)
     rw [hj]; simp [j]
 · have hxs0 : xs ⟨0, hPpos⟩ = x0 := by dsimp only [xs]; rw [dif_pos rfl]
   rw [hxs0]
   have h12 := deg_eq_12_gen L hsize hlin hcov hb4 x0
   change mkD2 L x0 + 3 * mkD4 L x0 + 2 * mkD3 L x0 = 12 at h12
   have hd4 := hP_d4 x0 hx0P
   have hcov0 := hN0_cov x0
   have hne0 : need x0 = (L.filter fun e => e.card = 2 ∧ x0 ∈ e).card - (13 - 7) := by
     dsimp only [need]; rw [if_pos hx0P, if_pos rfl]
     change 3 - 2 * mkD3 L x0 = mkD2 L x0 - (13 - 7); omega
   rwa [hne0] at hcov0
 · intro i hi
   have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
   have hxsi_m : xs i ∈ P.erase x0 := by dsimp only [xs]; rw [dif_neg hi0]; exact (ePr ⟨i.1 - 1, by omega⟩).2
   have hxsiP : xs i ∈ P := (mem_erase.mp hxsi_m).2
   have hxsi_ne : xs i ≠ x0 := (mem_erase.mp hxsi_m).1
   have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
   change mkD2 L (xs i) + 3 * mkD4 L (xs i) + 2 * mkD3 L (xs i) = 12 at h12
   have hd4 := hP_d4 (xs i) hxsiP
   have hcovi := hN0_cov (xs i)
   have hnei : need (xs i) = (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) := by
     dsimp only [need]; rw [if_pos hxsiP, if_neg hxsi_ne]
     change 4 - 2 * mkD3 L (xs i) = mkD2 L (xs i) - (12 - 7); omega
   rwa [hnei] at hcovi
private lemma sched_1edge_prefix_G (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (x0 : Fin 13) (hx0P : x0 ∈ univ.filter fun w : Fin 13 => mkD4 L w ≤ 1)
   (u0 u1 : Fin 13) (he0_L2 : ({u0, u1} : Block13) ∈ L.filter fun e => e.card = 2)
   (c_init : Fin 7) (hu0_free : u0 ∉ mkU L c3 c_init) (hu1_free : u1 ∉ mkU L c3 c_init)
   (G : Finset (Fin 7)) (hcinit_notG : c_init ∉ G)
   {r : ℕ} (hrG : r + G.card ≤ 6)
   (pre_c : Fin r → Fin 7) (hpre_inj : Function.Injective pre_c)
   (hpre_notG : ∀ i : Fin r, pre_c i ∉ G) (hpre_nec : ∀ i : Fin r, pre_c i ≠ c_init)
   (pre_A : Fin r → Finset (Fin 13))
   (A_G : Fin 7 → Finset (Fin 13))
   (hpre_forb : ∀ i : Fin r, ∀ v ∈ pre_A i, v ∉ mkU L c3 (pre_c i))
   (hG_forb : ∀ c ∈ G, ∀ v ∈ A_G c, v ∉ mkU L c3 c)
   (hneed_cov : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ ({u0, u1} : Block13) then 1 else 0) ≤
       (univ.filter fun i : Fin r => v ∈ pre_A i).card + (G.filter fun c => v ∈ A_G c).card)
   (hpre_cap : ∀ i : Fin r, ∀ v ∈ pre_A i,
     (pre_A i).card + min (univ.filter fun j : Fin r => j.1 < i.1 ∧ v ∉ mkU L c3 (pre_c j)).card
       (((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ ({u0, u1} : Block13) then 1 else 0)) - 1) +
       (if (v = u0 ∧ u1 ∉ mkU L c3 (pre_c i)) ∨ (v = u1 ∧ u0 ∉ mkU L c3 (pre_c i)) then 1 else 0) ≤
     (mkRv L v \ mkU L c3 (pre_c i)).card)
   (hG_cap : ∀ c ∈ G, ∀ v ∈ A_G c,
     (A_G c).card + (((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ ({u0, u1} : Block13) then 1 else 0)) - 1) +
       (if (v = u0 ∧ u1 ∉ mkU L c3 c) ∨ (v = u1 ∧ u0 ∉ mkU L c3 c) then 1 else 0) ≤
     (mkRv L v \ mkU L c3 c).card) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 have hPpos : 0 < P.card := card_pos.mpr ⟨x0, hx0P⟩
 let e0 : Block13 := {u0, u1}
 have he0_disj : ∀ b : ↑(mkL3 L), c3 b = c_init → Disjoint b.1 e0 := fun b hb => by
   rw [Finset.disjoint_right]; intro z hz hzb
   rcases mem_insert.mp hz with rfl | hz'
   · exact hu0_free (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, hzb⟩)
   · rw [mem_singleton.mp hz'] at hzb
     exact hu1_free (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, hzb⟩)
 have hcard6 : Fintype.card {c : Fin 7 // c ≠ c_init} = 6 := by
   rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
 let e6 : Fin 6 ≃ {c : Fin 7 // c ≠ c_init} := (Fintype.equivFinOfCardEq hcard6).symm
 let eG : Fin G.card ≃ ↑G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
 let f6 : Fin (r + G.card) → Fin 6 := fun idx =>
   if h : idx.1 < r then e6.symm ⟨pre_c ⟨idx.1, h⟩, hpre_nec ⟨idx.1, h⟩⟩
   else e6.symm ⟨(eG ⟨idx.1 - r, by omega⟩).1, fun hc => hcinit_notG (hc ▸ (eG ⟨idx.1 - r, by omega⟩).2)⟩
 have hf6_inj : Function.Injective f6 := by
   intro a b hab; dsimp only [f6] at hab
   by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
   · rw [dif_pos ha, dif_pos hb] at hab
     exact Fin.ext (by simpa using congrArg Fin.val (hpre_inj (congrArg Subtype.val (e6.symm.injective hab))))
   · rw [dif_pos ha, dif_neg hb] at hab
     have h := congrArg Subtype.val (e6.symm.injective hab)
     exact absurd (h ▸ (eG ⟨b.1 - r, by omega⟩).2) (hpre_notG _)
   · rw [dif_neg ha, dif_pos hb] at hab
     have h := congrArg Subtype.val (e6.symm.injective hab)
     exact absurd (h.symm ▸ (eG ⟨a.1 - r, by omega⟩).2) (hpre_notG _)
   · rw [dif_neg ha, dif_neg hb] at hab
     have h := congrArg Subtype.val (e6.symm.injective hab)
     have hv := congrArg Fin.val (eG.injective (Subtype.ext h)); dsimp only at hv; exact Fin.ext (by omega)
 obtain ⟨ord6, hord6_f⟩ := extend_inj_fin hrG f6 hf6_inj
 have hord6_pre : ∀ i : Fin r, (e6 (ord6 ⟨i.1, by omega⟩)).1 = pre_c i := fun i => by
   have h := hord6_f ⟨i.1, by omega⟩; dsimp only [f6] at h; rw [dif_pos i.2] at h; rw [h]; simp
 have hord6_G : ∀ j : Fin G.card, (e6 (ord6 ⟨r + j.1, by omega⟩)).1 = (eG j).1 := fun j => by
   have h := hord6_f ⟨r + j.1, by omega⟩; dsimp only [f6] at h; rw [dif_neg (by omega)] at h
   have hj : (⟨r + j.1 - r, by omega⟩ : Fin G.card) = j := Fin.ext (by simp)
   rw [hj] at h; rw [h]; simp
 let need' : Fin 13 → ℕ := fun v =>
   if v ∈ P then (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ e0 then 1 else 0) else 0
 let A6 : Fin 6 → Finset (Fin 13) := fun t =>
   if h1 : t.1 < r then pre_A ⟨t.1, h1⟩
   else if h2 : t.1 < r + G.card then A_G (e6 (ord6 t)).1
   else ∅
 obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
   build_precover_1edge L c3 e0 he0_L2 c_init he0_disj e6 ord6 need' A6
     (fun t v hv => by
       dsimp only [A6] at hv; split_ifs at hv with h1 h2
       · have hord' := hord6_pre ⟨t.1, h1⟩; have ht : (⟨t.1, by omega⟩ : Fin 6) = t := Fin.ext rfl
         rw [ht] at hord'; rw [hord']; exact hpre_forb _ v hv
       · have hord' := hord6_G ⟨t.1 - r, by omega⟩; have ht : (⟨r + (t.1 - r), by omega⟩ : Fin 6) = t := Fin.ext (by simp; omega)
         rw [ht] at hord'; exact hG_forb _ (hord' ▸ (eG ⟨t.1 - r, by omega⟩).2) v hv
       · exact absurd hv (notMem_empty _))
     (fun v => by
       dsimp only [need']; by_cases hvP : v ∈ P
       · rw [if_pos hvP]
         have hcov_v := hneed_cov v hvP
         let S1 := (univ.filter fun i : Fin r => v ∈ pre_A i).image fun i : Fin r => (⟨i.1, by omega⟩ : Fin 6)
         let S2 := (G.filter fun c => v ∈ A_G c).image fun c =>
           if hc : c ≠ c_init then ord6.symm (e6.symm ⟨c, hc⟩) else ⟨0, by decide⟩
         have hS1c : S1.card = (univ.filter fun i : Fin r => v ∈ pre_A i).card :=
           card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
         have hS2c : S2.card = (G.filter fun c => v ∈ A_G c).card := by
           refine card_image_of_injOn fun c1 hc1 c2 hc2 heq => ?_
           have h1 : c1 ≠ c_init := fun h => hcinit_notG (h ▸ (mem_filter.mp (mem_coe.mp hc1)).1)
           have h2 : c2 ≠ c_init := fun h => hcinit_notG (h ▸ (mem_filter.mp (mem_coe.mp hc2)).1)
           rw [dif_pos h1, dif_pos h2] at heq
           exact congrArg Subtype.val (e6.symm.injective (ord6.symm.injective heq))
         have hdj : Disjoint S1 S2 := by
           rw [disjoint_left]; intro t ht1 ht2
           obtain ⟨i, _, rfl⟩ := mem_image.mp ht1
           obtain ⟨c, hc, hct⟩ := mem_image.mp ht2
           have hcne : c ≠ c_init := fun h => hcinit_notG (h ▸ (mem_filter.mp hc).1)
           rw [dif_pos hcne] at hct
           have hceq : pre_c i = c := by rw [← hord6_pre i, ← hct]; simp
           exact hpre_notG i (hceq ▸ (mem_filter.mp hc).1)
         have hsub : S1 ∪ S2 ⊆ univ.filter fun t : Fin 6 => v ∈ A6 t := by
           intro t ht; refine mem_filter.mpr ⟨mem_univ t, ?_⟩
           rcases mem_union.mp ht with h1 | h2
           · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
             dsimp only [A6]; rw [dif_pos i.2]; exact (mem_filter.mp hi).2
           · obtain ⟨c, hc, rfl⟩ := mem_image.mp h2
             obtain ⟨hcG, hvA⟩ := mem_filter.mp hc
             have hcne : c ≠ c_init := fun h => hcinit_notG (h ▸ hcG)
             rw [dif_pos hcne]
             let j := eG.symm ⟨c, hcG⟩
             have htj : ord6.symm (e6.symm ⟨c, hcne⟩) = ⟨r + j.1, by omega⟩ := by
               apply ord6.injective; apply e6.injective; apply Subtype.ext
               simp only [Equiv.apply_symm_apply]; rw [hord6_G j]; simp [j]
             rw [htj]; dsimp only [A6]; rw [dif_neg (by simp), dif_pos (by simp), ← htj]; simpa using hvA
         have hle := card_le_card hsub; rw [card_union_of_disjoint hdj, hS1c, hS2c] at hle; dsimp only [e0]; omega
       · rw [if_neg hvP]; exact Nat.zero_le _)
     (fun t v hv => by
       dsimp only [A6] at hv; split_ifs at hv with h1 h2
       · have ht_eq : (⟨t.1, by omega⟩ : Fin 6) = t := Fin.ext rfl
         have hord' : (e6 (ord6 t)).1 = pre_c ⟨t.1, h1⟩ := by have h := hord6_pre ⟨t.1, h1⟩; rwa [ht_eq] at h
         have hcp := hpre_cap ⟨t.1, h1⟩ v hv
         dsimp only at hcp
         have hAeq : A6 t = pre_A ⟨t.1, h1⟩ := by dsimp only [A6]; rw [dif_pos h1]
         have hpf_le : (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∉ mkU L c3 (e6 (ord6 t')).1).card ≤
             (univ.filter fun j : Fin r => j.1 < t.1 ∧ v ∉ mkU L c3 (pre_c j)).card := by
           refine Finset.card_le_card_of_injOn (fun t' : Fin 6 => if h : t'.1 < r then (⟨t'.1, h⟩ : Fin r) else ⟨0, by omega⟩) ?_ ?_
           · intro t' ht'; obtain ⟨_, hlt, hnu⟩ := mem_filter.mp (mem_coe.mp ht')
             have ht'r : t'.1 < r := by omega
             rw [mem_coe]; dsimp only; rw [dif_pos ht'r]; refine mem_filter.mpr ⟨mem_univ _, hlt, ?_⟩
             have hord'' : (e6 (ord6 t')).1 = pre_c ⟨t'.1, ht'r⟩ := by
               have h := hord6_pre ⟨t'.1, ht'r⟩; have : (⟨t'.1, by omega⟩ : Fin 6) = t' := Fin.ext rfl; rwa [this] at h
             rwa [← hord'']
           · intro a ha b hb heq
             have har : a.1 < r := by have := (mem_filter.mp (mem_coe.mp ha)).2.1; omega
             have hbr : b.1 < r := by have := (mem_filter.mp (mem_coe.mp hb)).2.1; omega
             dsimp only at heq; rw [dif_pos har, dif_pos hbr] at heq
             exact Fin.ext (by simpa using congrArg Fin.val heq)
         have hneed_le : need' v ≤ (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ e0 then 1 else 0) := by
           dsimp only [need']; split_ifs <;> omega
         have hloss : (if v ∈ e0 ∧ ∃ y ∈ e0, y ≠ v ∧ y ∉ mkU L c3 (pre_c ⟨t.1, h1⟩) then 1 else 0) ≤
             (if (v = u0 ∧ u1 ∉ mkU L c3 (pre_c ⟨t.1, h1⟩)) ∨ (v = u1 ∧ u0 ∉ mkU L c3 (pre_c ⟨t.1, h1⟩)) then 1 else 0) := by
           split_ifs with hL hR
           · exact le_rfl
           · exfalso; obtain ⟨hve, y, hye, hyv, hyU⟩ := hL
             rcases mem_insert.mp hve with rfl | hve'
             · rcases mem_insert.mp hye with rfl | hye'
               · exact hyv rfl
               · rw [mem_singleton.mp hye'] at hyU; exact hR (Or.inl ⟨rfl, hyU⟩)
             · rw [mem_singleton.mp hve'] at hyv hR
               rcases mem_insert.mp hye with rfl | hye'
               · exact hR (Or.inr ⟨rfl, hyU⟩)
               · exact hyv (mem_singleton.mp hye')
           · exact Nat.zero_le _
           · exact le_rfl
         rw [hAeq, hord']; dsimp only [e0] at hneed_le hloss ⊢; omega
       · have hord' := hord6_G ⟨t.1 - r, by omega⟩
         have ht : (⟨r + (t.1 - r), by omega⟩ : Fin 6) = t := Fin.ext (by simp; omega)
         rw [ht] at hord'
         have hcG : (e6 (ord6 t)).1 ∈ G := hord' ▸ (eG ⟨t.1 - r, by omega⟩).2
         have hcp := hG_cap _ hcG v hv
         have hAeq : A6 t = A_G (e6 (ord6 t)).1 := by dsimp only [A6]; rw [dif_neg h1, dif_pos h2]
         have hneed_le : need' v ≤ (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ e0 then 1 else 0) := by
           dsimp only [need']; split_ifs <;> omega
         have hloss : (if v ∈ e0 ∧ ∃ y ∈ e0, y ≠ v ∧ y ∉ mkU L c3 (e6 (ord6 t)).1 then 1 else 0) ≤
             (if (v = u0 ∧ u1 ∉ mkU L c3 (e6 (ord6 t)).1) ∨ (v = u1 ∧ u0 ∉ mkU L c3 (e6 (ord6 t)).1) then 1 else 0) := by
           split_ifs with hL hR
           · exact le_rfl
           · exfalso; obtain ⟨hve, y, hye, hyv, hyU⟩ := hL
             rcases mem_insert.mp hve with rfl | hve'
             · rcases mem_insert.mp hye with rfl | hye'
               · exact hyv rfl
               · rw [mem_singleton.mp hye'] at hyU; exact hR (Or.inl ⟨rfl, hyU⟩)
             · rw [mem_singleton.mp hve'] at hyv hR
               rcases mem_insert.mp hye with rfl | hye'
               · exact hR (Or.inr ⟨rfl, hyU⟩)
               · exact hyv (mem_singleton.mp hye')
           · exact Nat.zero_le _
           · exact le_rfl
         rw [hAeq]; dsimp only [e0] at hneed_le hloss ⊢; omega
       · exact absurd hv (notMem_empty _))
 let ePr : Fin (P.card - 1) ≃ ↑(P.erase x0) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_erase_of_mem hx0P])).symm
 let xs : Fin P.card → Fin 13 := fun i => if h : i.1 = 0 then x0 else (ePr ⟨i.1 - 1, by omega⟩).1
 refine ⟨P.card, hPpos, xs, N0, ?_, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, ?_, ?_⟩
 · intro v hv
   have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩
   by_cases hvx : v = x0
   · exact ⟨⟨0, hPpos⟩, by dsimp only [xs]; rw [dif_pos rfl, hvx]⟩
   · let j := ePr.symm ⟨v, mem_erase.mpr ⟨hvx, hvP⟩⟩
     refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
     dsimp only [xs]; rw [dif_neg (by omega)]
     have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin (P.card - 1)) = j := Fin.ext (by simp)
     rw [hj]; simp [j]
 · have hxs0 : xs ⟨0, hPpos⟩ = x0 := by dsimp only [xs]; rw [dif_pos rfl]
   rw [hxs0]
   have h12 := deg_eq_12_gen L hsize hlin hcov hb4 x0
   change mkD2 L x0 + 3 * mkD4 L x0 + 2 * mkD3 L x0 = 12 at h12
   have hd4 := hP_d4 x0 hx0P
   have hcov0 := hN0_cov x0
   have hne0 : (L.filter fun e => e.card = 2 ∧ x0 ∈ e).card - (13 - 7) ≤ need' x0 + (if x0 ∈ e0 then 1 else 0) := by
     dsimp only [need']; rw [if_pos hx0P, if_pos rfl]
     change mkD2 L x0 - (13 - 7) ≤ _
     split_ifs <;> omega
   exact hne0.trans hcov0
 · intro i hi
   have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
   have hxsi_m : xs i ∈ P.erase x0 := by dsimp only [xs]; rw [dif_neg hi0]; exact (ePr ⟨i.1 - 1, by omega⟩).2
   have hxsiP : xs i ∈ P := (mem_erase.mp hxsi_m).2
   have hxsi_ne : xs i ≠ x0 := (mem_erase.mp hxsi_m).1
   have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
   change mkD2 L (xs i) + 3 * mkD4 L (xs i) + 2 * mkD3 L (xs i) = 12 at h12
   have hd4 := hP_d4 (xs i) hxsiP
   have hcovi := hN0_cov (xs i)
   have hnei : (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤ need' (xs i) + (if xs i ∈ e0 then 1 else 0) := by
     dsimp only [need']; rw [if_pos hxsiP, if_neg hxsi_ne]
     change mkD2 L (xs i) - (12 - 7) ≤ _
     split_ifs <;> omega
   exact hnei.trans hcovi
private lemma exists_drop_fn {α β : Type*} [DecidableEq α] [DecidableEq β] [Inhabited β]
   (C : Finset α) (P : Finset β) :
   ∀ sl : β → ℕ, C.card ≤ ∑ v ∈ P, sl v →
     ∃ drop : α → β, (∀ c ∈ C, drop c ∈ P) ∧ ∀ v ∈ P, (C.filter fun c => drop c = v).card ≤ sl v := by
 refine Finset.induction_on C ?_ ?_
 · intro sl _; exact ⟨fun _ => default, fun _ h => absurd h (notMem_empty _), fun _ _ => by simp⟩
 · intro a S ha ih sl hle
   rw [card_insert_of_notMem ha] at hle
   have hex : ∃ v0 ∈ P, 1 ≤ sl v0 := by
     by_contra hno; push Not at hno
     have h0 : ∑ v ∈ P, sl v = 0 := sum_eq_zero fun v hv => by have := hno v hv; omega
     omega
   obtain ⟨v0, hv0P, hv0sl⟩ := hex
   let sl' : β → ℕ := fun v => if v = v0 then sl v - 1 else sl v
   have hsum' : ∑ v ∈ P, sl' v + 1 = ∑ v ∈ P, sl v := by
     have h1 := add_sum_erase P sl' hv0P
     have h2 := add_sum_erase P sl hv0P
     have heq : ∑ v ∈ P.erase v0, sl' v = ∑ v ∈ P.erase v0, sl v :=
       sum_congr rfl fun v hv => by dsimp only [sl']; rw [if_neg (mem_erase.mp hv).1]
     have hv0' : sl' v0 = sl v0 - 1 := by dsimp only [sl']; rw [if_pos rfl]
     omega
   obtain ⟨drop, hdropP, hdrop_le⟩ := ih sl' (by omega)
   refine ⟨fun c => if c = a then v0 else drop c, fun c hc => ?_, fun v hv => ?_⟩
   · dsimp only
     rcases mem_insert.mp hc with rfl | hc'
     · rw [if_pos rfl]; exact hv0P
     · rw [if_neg (ne_of_mem_of_not_mem hc' ha)]; exact hdropP c hc'
   · have hle' := hdrop_le v hv
     have hfil : (insert a S).filter (fun c => (if c = a then v0 else drop c) = v) =
         (if v0 = v then insert a (S.filter fun c => drop c = v) else S.filter fun c => drop c = v) := by
       ext c; by_cases hv0v : v0 = v
       · rw [if_pos hv0v]; simp only [mem_filter, mem_insert]
         constructor
         · rintro ⟨rfl | hcS, heq⟩; exact Or.inl rfl
           rw [if_neg (ne_of_mem_of_not_mem hcS ha)] at heq; exact Or.inr ⟨hcS, heq⟩
         · rintro (rfl | ⟨hcS, heq⟩); exact ⟨Or.inl rfl, by rw [if_pos rfl]; exact hv0v⟩
           exact ⟨Or.inr hcS, by rw [if_neg (ne_of_mem_of_not_mem hcS ha)]; exact heq⟩
       · rw [if_neg hv0v]; simp only [mem_filter, mem_insert]
         constructor
         · rintro ⟨rfl | hcS, heq⟩; rw [if_pos rfl] at heq; exact absurd heq hv0v
           rw [if_neg (ne_of_mem_of_not_mem hcS ha)] at heq; exact ⟨hcS, heq⟩
         · rintro ⟨hcS, heq⟩; exact ⟨Or.inr hcS, by rw [if_neg (ne_of_mem_of_not_mem hcS ha)]; exact heq⟩
     rw [hfil]
     by_cases hv0v : v0 = v
     · rw [if_pos hv0v, card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
       have : sl' v = sl v - 1 := by dsimp only [sl']; rw [if_pos hv0v.symm]
       subst hv0v; omega
     · rw [if_neg hv0v]
       have : sl' v = sl v := by dsimp only [sl']; rw [if_neg (Ne.symm hv0v)]
       omega
private lemma precover_P_ge_3_s_ge_4 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (hP_34 : (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 3 ∨
            (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 4)
   (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7) (pen : Fin 13 → Fin 7 → ℕ)
   (hsum_w : ∑ c : Fin 7, w c ≤ 5)
   (hforb_cnt : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v)
   (hav_lb : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), ∀ c : Fin 7, v ∉ mkU L c3 c →
     6 - 2 * mkD3 L v - 3 * w c - pen v c ≤ (mkRv L v \ mkU L c3 c).card)
   (hmode :
     let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
     ((∀ v ∈ P, ∀ c, pen v c = 0) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      (P.card = 4 → ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v)) ∨
     (P.card = 3 ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      ∃ c_a c_b : Fin 7, c_a ≠ c_b ∧
        ∀ v ∈ P, ∀ c : Fin 7, pen v c = if (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) then 1 else 0) ∨
     (P.card = 3 ∧
      (∀ v ∈ P, ∀ c, pen v c = 0) ∧
      ∃ c0 c_free : Fin 7, c0 ≠ c_free ∧ 1 ≤ w c0 ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u = bcol v → bcol u = c0) ∧
        (∀ c : Fin 7, w c = 0 → c ≠ c_free → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
        (w c_free = 0 → ∀ v ∈ P, v ∈ mkU L c3 c_free → 1 ≤ mkD3 L v)))
   (hs4 : 4 ≤ (univ.filter fun c : Fin 7 => w c = 0).card) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 let G := univ.filter fun c : Fin 7 => w c = 0
 have hG_ge4 : 4 ≤ G.card := hs4
 have hG_le7 : G.card ≤ 7 := (card_le_univ G).trans (by simp)
 have hPne : P.Nonempty := card_pos.mp (by rcases hP_34 with h | h <;> change P.card = _ at h <;> omega)
 have hpen_le1 : ∀ v ∈ P, ∀ c : Fin 7, pen v c ≤ 1 := fun v hv c => by
   rcases hmode with ⟨hp, _, _, _⟩ | ⟨_, _, _, ca, cb, _, hp⟩ | ⟨_, hp, _⟩
   · rw [hp v hv c]; omega
   · rw [hp v hv c]; split_ifs <;> omega
   · rw [hp v hv c]; omega
 have hgfree_lb : ∀ v ∈ P, G.card - (1 + mkD3 L v) ≤ (G.filter fun c => v ∉ mkU L c3 c).card := fun v hv => by
   have hsp := card_filter_add_card_filter_not (s := G) (p := fun c => v ∈ mkU L c3 c)
   have hle : (G.filter fun c => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v :=
     (card_le_card (filter_subset_filter _ (subset_univ G))).trans (hforb_cnt v hv)
   omega
 have hM_ex_s4 : G.card = 4 → ∃ m0 : Fin 7, w m0 = 1 := fun hs => by
   by_contra hno; push Not at hno
   let R := univ.filter fun c : Fin 7 => w c ≠ 0
   have hR3 : R.card = 3 := by
     have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun c => w c = 0)
     rw [card_univ, Fintype.card_fin] at hsp; change G.card + R.card = 7 at hsp; omega
   have hge2 : ∀ c ∈ R, 2 ≤ w c := fun c hc => by
     have h1 := (mem_filter.mp hc).2; have h2 := hno c; omega
   have h6 : 6 ≤ ∑ c ∈ R, w c := by
     have := sum_le_sum hge2; rw [sum_const, smul_eq_mul, hR3] at this; exact this
   have hle5 : ∑ c ∈ R, w c ≤ ∑ c : Fin 7, w c := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
   omega
 have hd30_free_offG : ∀ v ∈ P, mkD3 L v = 0 → (G.filter fun c => v ∉ mkU L c3 c).card < G.card →
     ∀ c : Fin 7, c ∉ G → v ∉ mkU L c3 c := fun v hv hd0 hlt c hcG hvU => by
   have hexG : (G.filter fun x => v ∈ mkU L c3 x).Nonempty := by
     have hsp := card_filter_add_card_filter_not (s := G) (p := fun x => v ∈ mkU L c3 x)
     exact card_pos.mp (by omega)
   obtain ⟨cg, hcg⟩ := hexG
   have hcgG : cg ∈ G := (mem_filter.mp hcg).1
   have hne : c ≠ cg := fun h => hcG (h ▸ hcgG)
   have h2 : 2 ≤ (univ.filter fun x : Fin 7 => v ∈ mkU L c3 x).card :=
     (card_pair hne).symm.trans_le (card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ c, hvU⟩)
       (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cg, (mem_filter.mp hcg).2⟩))))
   have := hforb_cnt v hv; omega
 rcases hP_34 with hP3 | hP4
 ·
   have hx0_ex : ∃ x0 ∈ P,
       ((∃ v ∈ P, mkD3 L v = 0 ∧ ∃ c ∈ G, pen v c = 1) → mkD3 L x0 = 0 ∧ ∃ c ∈ G, pen x0 c = 1) ∧
       ((∃ v ∈ P, mkD3 L v = 0) → mkD3 L x0 = 0) ∧
       ((¬ ∃ v ∈ P, mkD3 L v = 0) → (∃ v ∈ P, mkD3 L v = 1 ∧ ∃ c ∈ G, pen v c = 1) → mkD3 L x0 = 1 ∧ ∃ c ∈ G, pen x0 c = 1) := by
     by_cases h1 : ∃ v ∈ P, mkD3 L v = 0 ∧ ∃ c ∈ G, pen v c = 1
     · obtain ⟨v, hv, hd0, hp⟩ := h1; exact ⟨v, hv, fun _ => ⟨hd0, hp⟩, fun _ => hd0, fun hno => absurd ⟨v, hv, hd0⟩ hno⟩
     · by_cases h2 : ∃ v ∈ P, mkD3 L v = 0
       · obtain ⟨v, hv, hd0⟩ := h2; exact ⟨v, hv, fun h => absurd h h1, fun _ => hd0, fun hno => absurd ⟨v, hv, hd0⟩ hno⟩
       · by_cases h3 : ∃ v ∈ P, mkD3 L v = 1 ∧ ∃ c ∈ G, pen v c = 1
         · obtain ⟨v, hv, hd1, hp⟩ := h3; exact ⟨v, hv, fun h => absurd h h1, fun h => absurd h h2, fun _ _ => ⟨hd1, hp⟩⟩
         · obtain ⟨v, hv⟩ := hPne; exact ⟨v, hv, fun h => absurd h h1, fun h => absurd h h2, fun _ h => absurd h h3⟩
   obtain ⟨x0, hx0P, hx0_p0, hx0_d0, hx0_p1⟩ := hx0_ex
   let need : Fin 13 → ℕ := fun v => if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v
   let A_G : Fin 7 → Finset (Fin 13) := fun c =>
     let F0 := P.filter fun v => 0 < need v ∧ v ∉ mkU L c3 c
     if F0.card = 3 then F0.filter fun v => ¬ (v ≠ x0 ∧ pen v c = 1) else F0
   have hdrop_40a : ∀ v ∈ P, ∀ c ∈ G, v ∈ P.filter (fun u => 0 < need u ∧ u ∉ mkU L c3 c) → v ∉ A_G c →
       mkD3 L v = 1 ∧ (∀ c' ∈ G, c' ≠ c → pen v c' = 0) ∧ (G.filter fun x => v ∉ mkU L c3 x).card ≥ 3 := fun v hv c hcG hvF hvnot => by
     dsimp only [A_G] at hvnot
     have h3 : (P.filter fun u => 0 < need u ∧ u ∉ mkU L c3 c).card = 3 := by
       by_contra hne; rw [if_neg hne] at hvnot; exact hvnot hvF
     rw [if_pos h3] at hvnot
     have hvp : v ≠ x0 ∧ pen v c = 1 := by
       by_contra hno; exact hvnot (mem_filter.mpr ⟨hvF, hno⟩)
     rcases hmode with ⟨hp, _, _, _⟩ | ⟨_, hb_inj, hG_iff, ca, cb, hcab, hp⟩ | ⟨_, hp, _⟩
     · rw [hp v hv c] at hvp; omega
     ·
       have hall_ne_c : ∀ u ∈ P, bcol u ≠ c := fun u hu huc => by
         have hsub : P.filter (fun z => 0 < need z ∧ z ∉ mkU L c3 c) ⊆ P.erase u := fun z hz =>
           mem_erase.mpr ⟨fun h => (mem_filter.mp hz).2.2 (h ▸ (hG_iff c (mem_filter.mp hcG).2 u hu).mpr huc.symm), (mem_filter.mp hz).1⟩
         have := card_le_card hsub; rw [card_erase_of_mem hu, hP3] at this; omega
       have hvc_or : (bcol v = ca ∧ c = cb) ∨ (bcol v = cb ∧ c = ca) := by
         rw [hp v hv c] at hvp; by_contra hno; rw [if_neg hno] at hvp; omega
       have huniq_pen : ∀ u ∈ P, ∀ c' ∈ G, pen u c' = 1 → u = v ∧ c' = c := fun u hu c' hc'G hpu => by
         have hu_or : (bcol u = ca ∧ c' = cb) ∨ (bcol u = cb ∧ c' = ca) := by
           rw [hp u hu c'] at hpu; by_contra hno; rw [if_neg hno] at hpu; omega
         rcases hvc_or with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hu_or with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
         · exact ⟨by by_contra hne; exact hb_inj u hu v hv hne (h2.trans h1.symm), rfl⟩
         · exact absurd h2 (hall_ne_c u hu)
         · exact absurd h2 (hall_ne_c u hu)
         · exact ⟨by by_contra hne; exact hb_inj u hu v hv hne (h2.trans h1.symm), rfl⟩
       have hdv_le1 : mkD3 L v ≤ 1 := by
         have hpos := (mem_filter.mp hvF).2.1; dsimp only [need] at hpos; rw [if_neg hvp.1] at hpos; omega
       have hdv_ne0 : mkD3 L v ≠ 0 := fun hd0 => by
         obtain ⟨_, c', hc'G, hpx0⟩ := hx0_p0 ⟨v, hv, hd0, c, hcG, hvp.2⟩
         exact hvp.1 (huniq_pen x0 hx0P c' hc'G hpx0).1.symm
       have hdv1 : mkD3 L v = 1 := by omega
       refine ⟨hdv1, fun c' hc'G hne => ?_, ?_⟩
       · by_contra hpne
         have hp1 : pen v c' = 1 := by have := hpen_le1 v hv c'; omega
         exact hne (huniq_pen v hv c' hc'G hp1).2
       ·
         have hsub : G.erase (bcol v) ⊆ G.filter fun x => v ∉ mkU L c3 x := fun x hx =>
           mem_filter.mpr ⟨(mem_erase.mp hx).2, fun hm => (mem_erase.mp hx).1 ((hG_iff x (mem_filter.mp (mem_erase.mp hx).2).2 v hv).mp hm)⟩
         have hle := card_le_card hsub
         by_cases hbm : bcol v ∈ G
         · rw [card_erase_of_mem hbm] at hle; omega
         · rw [erase_eq_of_notMem hbm] at hle; omega
     · rw [hp v hv c] at hvp; omega
   have hG_cap : ∀ c ∈ G, ∀ v ∈ A_G c,
       (A_G c).card + (need v - 1) ≤ (mkRv L v \ mkU L c3 c).card := fun c hcG v hvA => by
     have hvF : v ∈ P.filter (fun u => 0 < need u ∧ u ∉ mkU L c3 c) := by
       dsimp only [A_G] at hvA; split_ifs at hvA; exact (mem_filter.mp hvA).1; exact hvA
     obtain ⟨hvP, hnpos, hvU⟩ := mem_filter.mp hvF
     have hav := hav_lb v hvP c hvU
     have hwc : w c = 0 := (mem_filter.mp hcG).2
     rw [hwc, mul_zero, Nat.sub_zero] at hav
     have hdv_le1 : mkD3 L v ≤ 1 := by dsimp only [need] at hnpos; split_ifs at hnpos <;> omega
     have hAc_le3 : (A_G c).card ≤ 3 := by
       have hsub : A_G c ⊆ P := fun u hu => by dsimp only [A_G] at hu; split_ifs at hu; exact (mem_filter.mp (mem_filter.mp hu).1).1; exact (mem_filter.mp hu).1
       exact (card_le_card hsub).trans (le_of_eq hP3)
     by_cases hp0 : pen v c = 0
     · rw [hp0, Nat.sub_zero] at hav
       dsimp only [need]; split_ifs <;> omega
     · have hp1 : pen v c = 1 := by have := hpen_le1 v hvP c; omega
       rw [hp1] at hav
       by_cases hvx0 : v = x0
       · dsimp only [need]; rw [if_pos hvx0]; omega
       ·
         have hF0_ne3 : (P.filter fun u => 0 < need u ∧ u ∉ mkU L c3 c).card ≠ 3 := fun h3 => by
           dsimp only [A_G] at hvA; rw [if_pos h3] at hvA; exact (mem_filter.mp hvA).2 ⟨hvx0, hp1⟩
         have hF0_le3 : (P.filter fun u => 0 < need u ∧ u ∉ mkU L c3 c).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (le_of_eq hP3)
         have hAc_le2 : (A_G c).card ≤ 2 := by dsimp only [A_G]; rw [if_neg hF0_ne3]; omega
         dsimp only [need]; rw [if_neg hvx0]; omega
   have hG_forb : ∀ c ∈ G, ∀ v ∈ A_G c, v ∉ mkU L c3 c := fun c _ v hvA => by
     dsimp only [A_G] at hvA; split_ifs at hvA; exact (mem_filter.mp (mem_filter.mp hvA).1).2.2; exact (mem_filter.mp hvA).2.2
   let def_vs := P.filter fun v => (G.filter fun c => v ∈ A_G c).card < need v
   have hdef_prop : ∀ v ∈ def_vs, mkD3 L v = 0 ∧ v ≠ x0 ∧ G.card = 4 ∧
       (G.filter fun c => v ∈ A_G c).card = 3 ∧ need v = 4 ∧
       (G.filter fun c => v ∉ mkU L c3 c).card = 3 := fun v hv => by
     obtain ⟨hvP, hlt⟩ := mem_filter.mp hv
     have hpos : 0 < need v := by omega
     have hdv_le1 : mkD3 L v ≤ 1 := by dsimp only [need] at hpos; split_ifs at hpos <;> omega
     by_cases hex_drop : ∃ c ∈ G, v ∈ P.filter (fun u => 0 < need u ∧ u ∉ mkU L c3 c) ∧ v ∉ A_G c
     · obtain ⟨c0, hc0G, hvF0, hvnot0⟩ := hex_drop
       obtain ⟨hdv1, hother0, hg3⟩ := hdrop_40a v hvP c0 hc0G hvF0 hvnot0
       have hsub : (G.filter fun x => v ∉ mkU L c3 x).erase c0 ⊆ G.filter fun x => v ∈ A_G x := fun x hx => by
         obtain ⟨hxne, hxF⟩ := mem_erase.mp hx
         obtain ⟨hxG, hxvU⟩ := mem_filter.mp hxF
         refine mem_filter.mpr ⟨hxG, ?_⟩
         have hvFx : v ∈ P.filter (fun u => 0 < need u ∧ u ∉ mkU L c3 x) := mem_filter.mpr ⟨hvP, hpos, hxvU⟩
         dsimp only [A_G]; split_ifs
         · refine mem_filter.mpr ⟨hvFx, fun h => by have := hother0 x hxG hxne; omega⟩
         · exact hvFx
       have hle := card_le_card hsub
       have hc0m : c0 ∈ G.filter fun x => v ∉ mkU L c3 x := mem_filter.mpr ⟨hc0G, (mem_filter.mp hvF0).2.2⟩
       rw [card_erase_of_mem hc0m] at hle
       have hneed_le2 : need v ≤ 2 := by dsimp only [need]; split_ifs <;> omega
       omega
     · push Not at hex_drop
       have heq_cnt : (G.filter fun c => v ∈ A_G c).card = (G.filter fun c => v ∉ mkU L c3 c).card := by
         congr 1; ext c; simp only [mem_filter]
         constructor
         · rintro ⟨hcG, hvA⟩; exact ⟨hcG, hG_forb c hcG v hvA⟩
         · rintro ⟨hcG, hvU⟩; exact ⟨hcG, hex_drop c hcG (mem_filter.mpr ⟨hvP, hpos, hvU⟩)⟩
       rw [heq_cnt] at hlt
       have hlb := hgfree_lb v hvP
       have hdv0 : mkD3 L v = 0 := by
         by_contra hne0; have h1 : mkD3 L v = 1 := by omega
         have hneed_le2 : need v ≤ 2 := by dsimp only [need]; split_ifs <;> omega
         omega
       have hv_nex0 : v ≠ x0 := fun h => by
         have : need v = 3 := by dsimp only [need]; rw [if_pos h, hdv0]
         omega
       have hn4v : need v = 4 := by dsimp only [need]; rw [if_neg hv_nex0, hdv0]
       have hle_G : (G.filter fun c => v ∉ mkU L c3 c).card ≤ G.card := card_le_card (filter_subset _ _)
       omega
   by_cases hdef_emp : def_vs = ∅
   ·
     refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (by omega)
       (fun i : Fin 0 => Fin.elim0 i) (fun a => Fin.elim0 a) (fun i => Fin.elim0 i)
       (fun i => Fin.elim0 i) A_G (fun i => Fin.elim0 i) hG_forb
       (fun v hv => by
         have hnot : v ∉ def_vs := by rw [hdef_emp]; exact notMem_empty v
         have hge : need v ≤ (G.filter fun c => v ∈ A_G c).card := by
           by_contra hlt; exact hnot (mem_filter.mpr ⟨hv, by omega⟩)
         simpa [need] using hge)
       (fun i => Fin.elim0 i) hG_cap
   ·
     obtain ⟨v_ex, hv_ex⟩ := nonempty_iff_ne_empty.mpr hdef_emp
     have hs_eq4 : G.card = 4 := (hdef_prop v_ex hv_ex).2.2.1
     obtain ⟨m0, hm0_w1⟩ := hM_ex_s4 hs_eq4
     have hm0_notG : m0 ∉ G := fun h => by have := (mem_filter.mp h).2; omega
     have hdef_le2 : def_vs.card ≤ 2 := by
       have hsub : def_vs ⊆ P.erase x0 := fun v hv => mem_erase.mpr ⟨(hdef_prop v hv).2.1, (mem_filter.mp hv).1⟩
       exact (card_le_card hsub).trans (by rw [card_erase_of_mem hx0P, hP3])
     refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (by omega)
       (fun _ : Fin 1 => m0) (fun a b _ => Subsingleton.elim a b) (fun _ => hm0_notG)
       (fun _ => def_vs) A_G
       (fun _ v hv => hd30_free_offG v (mem_filter.mp hv).1 (hdef_prop v hv).1 (by have := (hdef_prop v hv).2.2.2.2.2; omega) m0 hm0_notG)
       hG_forb
       (fun v hv => by
         by_cases hvd : v ∈ def_vs
         · have h1 : (univ.filter fun _ : Fin 1 => v ∈ def_vs).card = 1 := by simp [hvd]
           have h3 := (hdef_prop v hvd).2.2.2.1
           have h4 := (hdef_prop v hvd).2.2.2.2.1
           change need v ≤ _; rw [h1, h3, h4]
         · have hge : need v ≤ (G.filter fun c => v ∈ A_G c).card := by
             by_contra hlt; exact hvd (mem_filter.mpr ⟨hv, by omega⟩)
           change need v ≤ _; omega)
       (fun i v hv => by
         have hi0 : i.1 = 0 := by omega
         have hpf0 : (univ.filter fun j : Fin 1 => j.1 < i.1 ∧ v ∉ mkU L c3 m0).card = 0 :=
           card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => by have := (mem_filter.mp hj).2.1; omega)
         have hfree := hd30_free_offG v (mem_filter.mp hv).1 (hdef_prop v hv).1 (by have := (hdef_prop v hv).2.2.2.2.2; omega) m0 hm0_notG
         have hav := hav_lb v (mem_filter.mp hv).1 m0 hfree
         have hdv0 := (hdef_prop v hv).1
         have hp1 := hpen_le1 v (mem_filter.mp hv).1 m0
         rw [hdv0, hm0_w1] at hav; rw [hpf0]; omega)
       hG_cap
 ·
   have h42 : (∀ v ∈ P, ∀ c, pen v c = 0) ∧ (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
       (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
       ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v := by
     rcases hmode with ⟨h1, h2, h3, h4⟩ | ⟨h3, _⟩ | ⟨h3, _⟩
     · exact ⟨h1, h2, h3, h4 hP4⟩
     · omega
     · omega
   obtain ⟨hpen0, hb_inj, hG_iff, hsum_d3⟩ := h42
   have hx0_ex : ∃ x0 ∈ P,
       ((∃ v ∈ P, mkD3 L v = 0 ∧ bcol v ∈ G) → mkD3 L x0 = 0 ∧ bcol x0 ∈ G) ∧
       ((∃ v ∈ P, mkD3 L v = 0) → mkD3 L x0 = 0) := by
     by_cases h1 : ∃ v ∈ P, mkD3 L v = 0 ∧ bcol v ∈ G
     · obtain ⟨v, hv, hd0, hbG⟩ := h1; exact ⟨v, hv, fun _ => ⟨hd0, hbG⟩, fun _ => hd0⟩
     · by_cases h2 : ∃ v ∈ P, mkD3 L v = 0
       · obtain ⟨v, hv, hd0⟩ := h2; exact ⟨v, hv, fun h => absurd h h1, fun _ => hd0⟩
       · obtain ⟨v, hv⟩ := hPne; exact ⟨v, hv, fun h => absurd h h1, fun h => absurd h h2⟩
   obtain ⟨x0, hx0P, hx0_0G, hx0_0⟩ := hx0_ex
   let need : Fin 13 → ℕ := fun v => if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v
   let gfree : Fin 13 → ℕ := fun v => (G.filter fun c => v ∉ mkU L c3 c).card
   have hgfree_eq : ∀ v ∈ P, gfree v = G.card - (if bcol v ∈ G then 1 else 0) := fun v hv => by
     have heq : G.filter (fun c => v ∉ mkU L c3 c) = G.erase (bcol v) := by
       ext c; simp only [mem_filter, mem_erase]
       constructor
       · rintro ⟨hcG, hnu⟩; exact ⟨fun h => hnu ((hG_iff c (mem_filter.mp hcG).2 v hv).mpr h), hcG⟩
       · rintro ⟨hne, hcG⟩; exact ⟨hcG, fun hm => hne ((hG_iff c (mem_filter.mp hcG).2 v hv).mp hm)⟩
     dsimp only [gfree]; rw [heq]
     by_cases hbm : bcol v ∈ G
     · rw [if_pos hbm, card_erase_of_mem hbm]
     · rw [if_neg hbm, Nat.sub_zero, erase_eq_of_notMem hbm]
   let def_vs := P.filter fun v => gfree v < need v
   have hdef_prop : ∀ v ∈ def_vs, mkD3 L v = 0 ∧ v ≠ x0 ∧ G.card = 4 ∧ bcol v ∈ G ∧ gfree v = 3 ∧ need v = 4 := fun v hv => by
     obtain ⟨hvP, hlt⟩ := mem_filter.mp hv
     have hgf := hgfree_eq v hvP
     have hif1 : (if bcol v ∈ G then 1 else 0) ≤ 1 := by split_ifs <;> omega
     have hdv0 : mkD3 L v = 0 := by
       by_contra hne0; have h1 : 1 ≤ mkD3 L v := by omega
       have hn2 : need v ≤ 2 := by dsimp only [need]; split_ifs <;> omega
       omega
     have hv_nex0 : v ≠ x0 := fun h => by
       have : need v = 3 := by dsimp only [need]; rw [if_pos h, hdv0]
       omega
     have hn4v : need v = 4 := by dsimp only [need]; rw [if_neg hv_nex0, hdv0]
     have hbG : bcol v ∈ G := by by_contra hno; rw [if_neg hno, Nat.sub_zero] at hgf; omega
     rw [if_pos hbG] at hgf; exact ⟨hdv0, hv_nex0, by omega, hbG, by omega, hn4v⟩
   let C_un := G.filter fun c => ∀ v ∈ P, bcol v ≠ c
   have hCun_card : C_un.card + (P.filter fun v => bcol v ∈ G).card = G.card := by
     have hcomp : G \ C_un = (P.filter fun v => bcol v ∈ G).image bcol := by
       ext c; simp only [C_un, mem_sdiff, mem_filter, mem_image]
       constructor
       · rintro ⟨hcG, hno⟩; push Not at hno
         obtain ⟨v, hvP, hvc⟩ := hno hcG; exact ⟨v, ⟨hvP, hvc ▸ hcG⟩, hvc⟩
       · rintro ⟨v, ⟨hvP, hbG⟩, rfl⟩; exact ⟨hbG, fun h => h.2 v hvP rfl⟩
     have hsp := card_sdiff_add_card_inter G C_un
     have hint : G ∩ C_un = C_un := inter_eq_right.mpr (filter_subset _ _)
     rw [hint, hcomp,
         card_image_of_injOn (fun a ha b hb h => by by_contra hne; exact hb_inj a (mem_filter.mp (mem_coe.mp ha)).1 b (mem_filter.mp (mem_coe.mp hb)).1 hne h)] at hsp
     omega
   have hAG_ex : ∃ A_G : Fin 7 → Finset (Fin 13),
       (∀ c ∈ G, ∀ v ∈ A_G c, v ∈ P ∧ 0 < need v ∧ v ∉ mkU L c3 c) ∧
       (∀ c ∈ G, (A_G c).card ≤ 3) ∧
       (∀ v ∈ P, need v ≤ (G.filter fun c => v ∈ A_G c).card + (if v ∈ def_vs then 1 else 0)) := by
     by_cases hall1 : ∀ v ∈ P, mkD3 L v ≤ 1
     ·
       have hsum_need : ∑ v ∈ P, need v + 2 * ∑ v ∈ P, mkD3 L v = 15 := by
         rw [Finset.mul_sum, ← sum_add_distrib]
         have heq : ∀ v ∈ P, need v + 2 * mkD3 L v = if v = x0 then 3 else 4 := fun v hv => by
           have h1 := hall1 v hv; dsimp only [need]; split_ifs <;> omega
         rw [sum_congr rfl heq]
         have hsp := add_sum_erase P (fun v => if v = x0 then 3 else 4) hx0P
         have hrest : ∑ v ∈ P.erase x0, (if v = x0 then 3 else 4) = 12 := by
           rw [sum_congr rfl (fun v hv => by rw [if_neg (mem_erase.mp hv).1]), sum_const, smul_eq_mul,
               card_erase_of_mem hx0P, hP4]
         rw [if_pos rfl] at hsp; omega
       let sl : Fin 13 → ℕ := fun v => gfree v + (if v ∈ def_vs then 1 else 0) - need v
       have hneed_le_tot : ∀ v ∈ P, need v ≤ gfree v + (if v ∈ def_vs then 1 else 0) := fun v hv => by
         by_cases hvd : v ∈ def_vs
         · rw [if_pos hvd]; have := (hdef_prop v hvd).2.2.2.2; omega
         · rw [if_neg hvd, add_zero]; by_contra hlt; exact hvd (mem_filter.mpr ⟨hv, by omega⟩)
       have hsl_sum : C_un.card ≤ ∑ v ∈ P, sl v := by
         have hsum_need_add : ∑ v ∈ P, sl v + ∑ v ∈ P, need v = ∑ v ∈ P, (gfree v + if v ∈ def_vs then 1 else 0) := by
           rw [← sum_add_distrib]
           exact sum_congr rfl fun v hv => Nat.sub_add_cancel (hneed_le_tot v hv)
         have hsum_gf : ∑ v ∈ P, gfree v = 4 * G.card - (P.filter fun v => bcol v ∈ G).card := by
           have h1 : ∑ v ∈ P, (gfree v + (if bcol v ∈ G then 1 else 0)) = 4 * G.card := by
             have h2 : ∀ v ∈ P, gfree v + (if bcol v ∈ G then 1 else 0) = G.card := fun v hv => by
               have := hgfree_eq v hv; split_ifs at this ⊢ <;> omega
             rw [sum_congr rfl h2, sum_const, smul_eq_mul, hP4]
           rw [sum_add_distrib, sum_boole, Nat.cast_id] at h1; omega
         have hsum_w_lb : 7 - G.card ≤ ∑ c : Fin 7, w c := by
           let R := univ.filter fun c : Fin 7 => w c ≠ 0
           have hR : R.card = 7 - G.card := by
             have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun c => w c = 0)
             rw [card_univ, Fintype.card_fin] at hsp; change G.card + R.card = 7 at hsp; omega
           have hge1 : R.card ≤ ∑ c ∈ R, w c := by
             have := sum_le_sum (s := R) (f := fun _ => 1) (g := w) (fun c hc => by have := (mem_filter.mp hc).2; omega)
             rw [sum_const, smul_eq_mul, mul_one] at this; exact this
           have hle := sum_le_univ_sum_of_nonneg (s := R) (f := w) (fun _ => Nat.zero_le _)
           omega
         have hgf_le : ∑ v ∈ P, gfree v ≤ ∑ v ∈ P, (gfree v + if v ∈ def_vs then 1 else 0) :=
           sum_le_sum fun _ _ => Nat.le_add_right _ _
         omega
       obtain ⟨drop, hdropP, hdrop_le⟩ := exists_drop_fn C_un P sl hsl_sum
       let A_G : Fin 7 → Finset (Fin 13) := fun c =>
         let F0 := P.filter fun v => 0 < need v ∧ v ∉ mkU L c3 c
         if c ∈ C_un then F0.erase (drop c) else F0
       refine ⟨A_G, fun c _ v hvA => ?_, fun c hcG => ?_, fun v hvP => ?_⟩
       · dsimp only [A_G] at hvA; split_ifs at hvA
         · exact mem_filter.mp (mem_erase.mp hvA).2
         · exact mem_filter.mp hvA
       · dsimp only [A_G]
         by_cases hcU : c ∈ C_un
         · rw [if_pos hcU]
           have hsub : (P.filter fun v => 0 < need v ∧ v ∉ mkU L c3 c).erase (drop c) ⊆ P.erase (drop c) :=
             erase_subset_erase _ (filter_subset _ _)
           exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hdropP c hcU), hP4])
         · rw [if_neg hcU]
           have hex_b : ∃ u ∈ P, bcol u = c := by
             by_contra hno; push Not at hno; exact hcU (mem_filter.mpr ⟨hcG, hno⟩)
           obtain ⟨u, huP, hbu⟩ := hex_b
           have hsub : P.filter (fun v => 0 < need v ∧ v ∉ mkU L c3 c) ⊆ P.erase u := fun v hv =>
             mem_erase.mpr ⟨fun h => (mem_filter.mp hv).2.2 (h ▸ (hG_iff c (mem_filter.mp hcG).2 u huP).mpr hbu.symm), (mem_filter.mp hv).1⟩
           exact (card_le_card hsub).trans (by rw [card_erase_of_mem huP, hP4])
       · have hpos : 0 < need v := by have := hall1 v hvP; dsimp only [need]; split_ifs <;> omega
         have hsub : (G.filter fun c => v ∉ mkU L c3 c) \ (C_un.filter fun c => drop c = v) ⊆ G.filter fun c => v ∈ A_G c := by
           intro c hc; obtain ⟨hc1, hc2⟩ := mem_sdiff.mp hc
           obtain ⟨hcG, hvU⟩ := mem_filter.mp hc1
           refine mem_filter.mpr ⟨hcG, ?_⟩
           dsimp only [A_G]; by_cases hcU : c ∈ C_un
           · rw [if_pos hcU]
             exact mem_erase.mpr ⟨fun h => hc2 (mem_filter.mpr ⟨hcU, h.symm⟩), mem_filter.mpr ⟨hvP, hpos, hvU⟩⟩
           · rw [if_neg hcU]; exact mem_filter.mpr ⟨hvP, hpos, hvU⟩
         have hsp := card_sdiff_add_card_inter (G.filter fun c => v ∉ mkU L c3 c) (C_un.filter fun c => drop c = v)
         have hle1 := card_le_card hsub
         have hle2 : ((G.filter fun c => v ∉ mkU L c3 c) ∩ (C_un.filter fun c => drop c = v)).card ≤ sl v :=
           (card_le_card inter_subset_right).trans (hdrop_le v hvP)
         have hneed_tot := hneed_le_tot v hvP
         change _ + _ = gfree v at hsp; dsimp only [sl] at hle2; omega
     ·
       push Not at hall1
       obtain ⟨v_hi, hvhiP, hvhi_ge2⟩ := hall1
       let A_G : Fin 7 → Finset (Fin 13) := fun c => P.filter fun v => 0 < need v ∧ v ∉ mkU L c3 c
       refine ⟨A_G, fun c _ v hvA => mem_filter.mp hvA, fun c _ => ?_, fun v hvP => ?_⟩
       · have hsub : A_G c ⊆ P.erase v_hi := fun v hv =>
           mem_erase.mpr ⟨fun h => by
             have hpos := (mem_filter.mp hv).2.1; rw [h] at hpos; dsimp only [need] at hpos; split_ifs at hpos <;> omega,
             (mem_filter.mp hv).1⟩
         exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvhiP, hP4])
       · by_cases hpos : 0 < need v
         · have heq : G.filter (fun c => v ∈ A_G c) = G.filter fun c => v ∉ mkU L c3 c := by
             ext c; simp only [A_G, mem_filter]; exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hvP, hpos, h2⟩⟩
           rw [heq]
           by_cases hvd : v ∈ def_vs
           · rw [if_pos hvd]; have := (hdef_prop v hvd).2.2.2.2; change need v ≤ gfree v + 1; omega
           · rw [if_neg hvd, add_zero]; by_contra hlt; exact hvd (mem_filter.mpr ⟨hvP, by dsimp only [gfree]; omega⟩)
         · omega
   obtain ⟨A_G, hAG_sub, hAG_le3, hAG_cov⟩ := hAG_ex
   have hG_cap : ∀ c ∈ G, ∀ v ∈ A_G c, (A_G c).card + (need v - 1) ≤ (mkRv L v \ mkU L c3 c).card := fun c hcG v hvA => by
     obtain ⟨hvP, hnpos, hvU⟩ := hAG_sub c hcG v hvA
     have hav := hav_lb v hvP c hvU
     rw [(mem_filter.mp hcG).2, mul_zero, Nat.sub_zero, hpen0 v hvP c, Nat.sub_zero] at hav
     have h3 := hAG_le3 c hcG
     dsimp only [need] at hnpos ⊢; split_ifs at hnpos ⊢ <;> omega
   by_cases hdef_emp : def_vs = ∅
   · refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (by omega)
       (fun i : Fin 0 => Fin.elim0 i) (fun a => Fin.elim0 a) (fun i => Fin.elim0 i)
       (fun i => Fin.elim0 i) A_G (fun i => Fin.elim0 i) (fun c hcG v hvA => (hAG_sub c hcG v hvA).2.2)
       (fun v hv => by
         have hc := hAG_cov v hv; rw [hdef_emp, if_neg (notMem_empty v), add_zero] at hc
         simpa [need] using hc)
       (fun i => Fin.elim0 i) hG_cap
   · obtain ⟨v_ex, hv_ex⟩ := nonempty_iff_ne_empty.mpr hdef_emp
     have hs_eq4 : G.card = 4 := (hdef_prop v_ex hv_ex).2.2.1
     obtain ⟨m0, hm0_w1⟩ := hM_ex_s4 hs_eq4
     have hm0_notG : m0 ∉ G := fun h => by have := (mem_filter.mp h).2; omega
     have hex_hi : ∃ v_hi ∈ P, 1 ≤ mkD3 L v_hi := by
       by_contra hno; push Not at hno
       have h0 : ∑ v ∈ P, mkD3 L v = 0 := sum_eq_zero fun v hv => by have := hno v hv; omega
       have h3 : 3 ≤ ∑ c : Fin 7, w c := by
         let R := univ.filter fun c : Fin 7 => w c ≠ 0
         have hR : R.card = 3 := by
           have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun c => w c = 0)
           rw [card_univ, Fintype.card_fin] at hsp; change G.card + R.card = 7 at hsp; omega
         have hge1 : R.card ≤ ∑ c ∈ R, w c := by
           have := sum_le_sum (s := R) (f := fun _ => 1) (g := w) (fun c hc => by have := (mem_filter.mp hc).2; omega)
           rw [sum_const, smul_eq_mul, mul_one] at this; exact this
         exact (by omega : 3 ≤ R.card).trans (hge1.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
       omega
     obtain ⟨v_hi, hvhiP, hvhi_ge1⟩ := hex_hi
     have hx0_d0' : mkD3 L x0 = 0 := hx0_0 ⟨v_ex, (mem_filter.mp hv_ex).1, (hdef_prop v_ex hv_ex).1⟩
     have hvhi_nex0 : v_hi ≠ x0 := fun h => by rw [h] at hvhi_ge1; omega
     have hdef_le2 : def_vs.card ≤ 2 := by
       have hsub : def_vs ⊆ (P.erase x0).erase v_hi := fun v hv =>
         mem_erase.mpr ⟨fun h => by have := (hdef_prop v hv).1; rw [h] at this; omega,
           mem_erase.mpr ⟨(hdef_prop v hv).2.1, (mem_filter.mp hv).1⟩⟩
       exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_erase.mpr ⟨hvhi_nex0, hvhiP⟩), card_erase_of_mem hx0P, hP4])
     refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (by omega)
       (fun _ : Fin 1 => m0) (fun a b _ => Subsingleton.elim a b) (fun _ => hm0_notG)
       (fun _ => def_vs) A_G
       (fun _ v hv => hd30_free_offG v (mem_filter.mp hv).1 (hdef_prop v hv).1 (by have := (hdef_prop v hv).2.2.2.2.1; change (G.filter fun c => v ∉ mkU L c3 c).card = 3 at this; omega) m0 hm0_notG)
       (fun c hcG v hvA => (hAG_sub c hcG v hvA).2.2)
       (fun v hv => by
         have hc := hAG_cov v hv
         by_cases hvd : v ∈ def_vs
         · have h1 : (univ.filter fun _ : Fin 1 => v ∈ def_vs).card = 1 := by simp [hvd]
           rw [if_pos hvd] at hc; change need v ≤ _; rw [h1]; omega
         · rw [if_neg hvd, add_zero] at hc; change need v ≤ _; omega)
       (fun i v hv => by
         have hi0 : i.1 = 0 := by omega
         have hpf0 : (univ.filter fun j : Fin 1 => j.1 < i.1 ∧ v ∉ mkU L c3 m0).card = 0 :=
           card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => by have := (mem_filter.mp hj).2.1; omega)
         have hfree := hd30_free_offG v (mem_filter.mp hv).1 (hdef_prop v hv).1 (by have := (hdef_prop v hv).2.2.2.2.1; change (G.filter fun c => v ∉ mkU L c3 c).card = 3 at this; omega) m0 hm0_notG
         have hav := hav_lb v (mem_filter.mp hv).1 m0 hfree
         rw [(hdef_prop v hv).1, hm0_w1, hpen0 v (mem_filter.mp hv).1 m0] at hav; rw [hpf0]; omega)
       hG_cap
private lemma precover_P_ge_3_tight40b (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (hP3 : (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 3)
   (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7)
   (hsum_w : ∑ c : Fin 7, w c ≤ 5)
   (hforb_cnt : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v)
   (hbcol_mem : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), v ∈ mkU L c3 (bcol v))
   (hav_lb : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), ∀ c : Fin 7, v ∉ mkU L c3 c →
     6 - 2 * mkD3 L v - 3 * w c ≤ (mkRv L v \ mkU L c3 c).card)
   (c0 c_free g1 : Fin 7) (hc0f : c0 ≠ c_free) (hg1f : g1 ≠ c_free) (hwc0 : 1 ≤ w c0)
   (hwcf : w c_free = 0) (hwg1 : w g1 = 0)
   (hG_iff : ∀ c : Fin 7, w c = 0 ↔ c = c_free ∨ c = g1)
   (hb_ne_cf : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), bcol v ≠ c_free)
   (hPc0_le2 : ((univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => bcol v = c0).card ≤ 2)
   (hb_inj : ∀ u ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), u ≠ v → bcol u = bcol v → bcol u = c0)
   (hallP : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), v ∈ mkU L c3 c_free ∧ mkD3 L v = 1)
   (hboost_c0 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), bcol v ≠ c0 →
     ((∃ u ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), bcol u = c0) → 2 ≤ (mkRv L v \ mkU L c3 c0).card) ∧
     ((univ.filter fun u : Fin 13 => u ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1) ∧ bcol u = c0).card = 2 →
       3 ≤ (mkRv L v \ mkU L c3 c0).card))
   (hboost_bu : ∀ u ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), u ≠ v →
     bcol u ≠ c0 → bcol u ≠ g1 → bcol u ≠ c_free →
     v ∉ mkU L c3 (bcol u) → 2 ≤ (mkRv L v \ mkU L c3 (bcol u)).card)
   (hboost_k2 : ∀ v0 v1 v2 : Fin 13,
     univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1) = {v0, v1, v2} →
     v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 → bcol v0 = c0 → bcol v1 = c0 → bcol v2 = g1 →
     ∃ m : Fin 7, m ≠ c0 ∧ m ≠ g1 ∧ m ≠ c_free ∧
       (2 ≤ (mkRv L v0 \ mkU L c3 m).card ∨ 2 ≤ (mkRv L v1 \ mkU L c3 m).card)) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 let G := univ.filter fun c : Fin 7 => w c = 0
 have hG_eq : G = {c_free, g1} := by
   ext c; simp only [G, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; exact hG_iff c
 have hG2 : G.card = 2 := by rw [hG_eq, card_pair hg1f.symm]
 have hg1_ne_c0 : g1 ≠ c0 := fun h => by rw [h] at hwg1; omega
 have hw_mid1 : ∀ c : Fin 7, c ≠ c_free → c ≠ g1 → w c = 1 := fun c h1 h2 => by
   have hpos : ∀ x ∈ ((univ : Finset (Fin 7)).erase c_free).erase g1, 1 ≤ w x := fun x hx => by
     have hx1 := (mem_erase.mp hx).1; have hx2 := (mem_erase.mp (mem_erase.mp hx).2).1
     by_contra h0; have : w x = 0 := by omega
     rcases (hG_iff x).mp this with rfl | rfl; exact hx2 rfl; exact hx1 rfl
   have hsum5 : ∑ x ∈ ((univ : Finset (Fin 7)).erase c_free).erase g1, w x = ∑ x : Fin 7, w x := by
     have hsp1 := add_sum_erase (univ : Finset (Fin 7)) w (mem_univ c_free)
     have hsp2 := add_sum_erase ((univ : Finset (Fin 7)).erase c_free) w (mem_erase.mpr ⟨hg1f, mem_univ g1⟩)
     omega
   have hge1 := hpos c (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩)
   by_contra hne1
   have hge2 : 2 ≤ w c := by omega
   have hsp := add_sum_erase (((univ : Finset (Fin 7)).erase c_free).erase g1) w
     (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩)
   have h4 := sum_le_sum (s := (((univ : Finset (Fin 7)).erase c_free).erase g1).erase c)
     (fun x hx => hpos x (erase_subset _ _ hx))
   rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩),
       card_erase_of_mem (mem_erase.mpr ⟨hg1f, mem_univ g1⟩), card_erase_of_mem (mem_univ c_free),
       card_univ, Fintype.card_fin] at h4; omega
 have hforb_sub : ∀ v ∈ P, ∀ c : Fin 7, c ≠ bcol v → c ≠ c_free → v ∉ mkU L c3 c := fun v hv c h1 h2 hvU => by
   have hbv_ne_cf : bcol v ≠ c_free := hb_ne_cf v hv
   have h3 : 3 ≤ (univ.filter fun x : Fin 7 => v ∈ mkU L c3 x).card := by
     have hsub : ({c, bcol v, c_free} : Finset (Fin 7)) ⊆ univ.filter fun x => v ∈ mkU L c3 x := by
       intro x hx; rcases mem_insert.mp hx with rfl | hx'
       · exact mem_filter.mpr ⟨mem_univ _, hvU⟩
       · rcases mem_insert.mp hx' with rfl | hx''
         · exact mem_filter.mpr ⟨mem_univ _, hbcol_mem v hv⟩
         · rw [mem_singleton.mp hx'']; exact mem_filter.mpr ⟨mem_univ _, (hallP v hv).1⟩
     have hc3 : ({c, bcol v, c_free} : Finset (Fin 7)).card = 3 := by
       rw [card_insert_of_notMem (by simp [h1, h2]), card_pair hbv_ne_cf]
     exact hc3 ▸ card_le_card hsub
   have := hforb_cnt v hv; have := (hallP v hv).2; omega
 have hav_ge1 : ∀ v ∈ P, ∀ c : Fin 7, c ≠ c_free → c ≠ g1 → c ≠ bcol v → 1 ≤ (mkRv L v \ mkU L c3 c).card := fun v hv c h1 h2 h3 => by
   have hav := hav_lb v hv c (hforb_sub v hv c h3 h1)
   rw [(hallP v hv).2, hw_mid1 c h1 h2] at hav; omega
 have hav_g1_4 : ∀ v ∈ P, g1 ≠ bcol v → 4 ≤ (mkRv L v \ mkU L c3 g1).card := fun v hv hne => by
   have hav := hav_lb v hv g1 (hforb_sub v hv g1 hne hg1f)
   rw [(hallP v hv).2, hwg1] at hav; omega
 let M4 : Finset (Fin 7) := ((univ : Finset (Fin 7)).erase c0).erase g1 |>.erase c_free
 have hM4_card : M4.card = 4 := by
   dsimp only [M4]
   rw [card_erase_of_mem (mem_erase.mpr ⟨hg1f.symm, mem_erase.mpr ⟨hc0f.symm, mem_univ _⟩⟩),
       card_erase_of_mem (mem_erase.mpr ⟨hg1_ne_c0, mem_univ _⟩), card_erase_of_mem (mem_univ _),
       card_univ, Fintype.card_fin]
 have hM4_ne : ∀ m ∈ M4, m ≠ c0 ∧ m ≠ g1 ∧ m ≠ c_free := fun m hm =>
   ⟨(mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1,
    (mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
 have hsolve_r2 : ∀ u0 u1 u2 : Fin 13, P = {u0, u1, u2} → u0 ≠ u1 → u0 ≠ u2 → u1 ≠ u2 →
     bcol u2 ≠ g1 → bcol u0 ≠ g1 → bcol u1 ≠ g1 →
     ∀ ma mb : Fin 7, ma ≠ mb → ma ∉ G → mb ∉ G →
     u0 ∉ mkU L c3 ma → u1 ∉ mkU L c3 mb → 2 ≤ (mkRv L u1 \ mkU L c3 mb).card →
     _ := fun u0 u1 u2 hPeq h01 h02 h12 hb2 hb0 hb1 ma mb hmab hmaG hmbG hu0ma hu1mb hbv1 => by
   have hu0P : u0 ∈ P := hPeq ▸ mem_insert_self _ _
   have hu1P : u1 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_self _ _)
   have hu2P : u2 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
   refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 u2 hu2P G (by omega)
     (fun i : Fin 2 => if i.1 = 0 then ma else mb)
     (fun a b h => by
       rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; dsimp only at h
       interval_cases a <;> interval_cases b
       · rfl
       · exact absurd h hmab
       · exact absurd h.symm hmab
       · rfl)
     (fun i => by rcases i with ⟨i, hi⟩; interval_cases i; exact hmaG; exact hmbG)
     (fun i => if i.1 = 0 then {u0} else {u1})
     (fun c => if c = g1 then {u0, u1, u2} else ∅)
     (fun i v hv => by
       rcases i with ⟨i, hi⟩; interval_cases i <;> dsimp only at hv ⊢
       · rw [mem_singleton.mp hv]; exact hu0ma
       · rw [mem_singleton.mp hv]; exact hu1mb)
     (fun c hcG v hv => by
       split_ifs at hv with hcg
       · rw [hcg]
         rcases mem_insert.mp hv with hve | hv'
         · rw [hve]; exact hforb_sub u0 hu0P g1 hb0.symm hg1f
         · rcases mem_insert.mp hv' with hve | hv''
           · rw [hve]; exact hforb_sub u1 hu1P g1 hb1.symm hg1f
           · rw [mem_singleton.mp hv'']; exact hforb_sub u2 hu2P g1 hb2.symm hg1f
       · exact absurd hv (notMem_empty _))
     (fun v hv => by
       have hvP' : v ∈ ({u0, u1, u2} : Block13) := hPeq ▸ hv
       have hg1G : g1 ∈ G := mem_filter.mpr ⟨mem_univ _, hwg1⟩
       have hGfil : ∀ x ∈ ({u0, u1, u2} : Block13), (G.filter fun c => x ∈ if c = g1 then ({u0, u1, u2} : Block13) else ∅).card = 1 := fun x hx => by
         have heq : G.filter (fun c => x ∈ if c = g1 then ({u0, u1, u2} : Block13) else ∅) = {g1} := by
           ext c; simp only [mem_filter, mem_singleton]; constructor
           · rintro ⟨_, h⟩; by_contra hne; rw [if_neg hne] at h; exact notMem_empty _ h
           · rintro rfl; exact ⟨hg1G, by rw [if_pos rfl]; exact hx⟩
         rw [heq, card_singleton]
       rcases mem_insert.mp hvP' with hve | hv'
       · rw [hve, (hallP u0 hu0P).2, if_neg h02, hGfil u0 (mem_insert_self _ _)]
         have h1 : 1 ≤ (univ.filter fun i : Fin 2 => u0 ∈ if i.1 = 0 then ({u0} : Block13) else {u1}).card :=
           card_pos.mpr ⟨⟨0, by decide⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
         omega
       · rcases mem_insert.mp hv' with hve | hv''
         · rw [hve, (hallP u1 hu1P).2, if_neg h12, hGfil u1 (mem_insert_of_mem (mem_insert_self _ _))]
           have h1 : 1 ≤ (univ.filter fun i : Fin 2 => u1 ∈ if i.1 = 0 then ({u0} : Block13) else {u1}).card :=
             card_pos.mpr ⟨⟨1, by decide⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
           omega
         · rw [mem_singleton.mp hv'', (hallP u2 hu2P).2, if_pos rfl, hGfil u2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))]; omega)
     (fun i v hv => by
       rcases i with ⟨i, hi⟩; interval_cases i
       · simp only [ite_true] at hv ⊢
         rw [mem_singleton.mp hv, card_singleton]
         have hpf0 : (univ.filter fun j : Fin 2 => j.1 < 0 ∧ u0 ∉ mkU L c3 (if j.1 = 0 then ma else mb)).card = 0 :=
           card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => by have := (mem_filter.mp hj).2.1; omega)
         have hav := hav_ge1 u0 hu0P ma (fun h => hmaG (h ▸ mem_filter.mpr ⟨mem_univ _, hwcf⟩))
           (fun h => hmaG (h ▸ mem_filter.mpr ⟨mem_univ _, hwg1⟩)) (fun h => hu0ma (h ▸ hbcol_mem u0 hu0P))
         rw [hpf0]; omega
       · simp only [Nat.one_ne_zero, ite_false] at hv ⊢
         rw [mem_singleton.mp hv, card_singleton, (hallP u1 hu1P).2, if_neg h12]; omega)
     (fun c hcG v hv => by
       split_ifs at hv with hcg
       · rw [hcg, if_pos rfl]
         have hc3 : ({u0, u1, u2} : Block13).card = 3 := by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
         rw [hc3]
         rcases mem_insert.mp hv with hve | hv'
         · rw [hve, (hallP u0 hu0P).2, if_neg h02]; have := hav_g1_4 u0 hu0P hb0.symm; omega
         · rcases mem_insert.mp hv' with hve | hv''
           · rw [hve, (hallP u1 hu1P).2, if_neg h12]; have := hav_g1_4 u1 hu1P hb1.symm; omega
           · rw [mem_singleton.mp hv'', (hallP u2 hu2P).2, if_pos rfl]; have := hav_g1_4 u2 hu2P hb2.symm; omega
       · exact absurd hv (notMem_empty _))
 have hsolve_r3 : ∀ u0 u1 u2 : Fin 13, P = {u0, u1, u2} → u0 ≠ u1 → u0 ≠ u2 → u1 ≠ u2 →
     bcol u0 ≠ g1 → bcol u1 ≠ g1 →
     ∀ mc ma mb : Fin 7, mc ≠ ma → mc ≠ mb → ma ≠ mb → mc ∉ G → ma ∉ G → mb ∉ G →
     u2 ∉ mkU L c3 mc → u0 ∉ mkU L c3 ma → u1 ∉ mkU L c3 mb →
     (u0 ∈ mkU L c3 mc ∨ 2 ≤ (mkRv L u0 \ mkU L c3 ma).card) →
     2 ≤ (mkRv L u1 \ mkU L c3 mb).card →
     _ := fun u0 u1 u2 hPeq h01 h02 h12 hb0 hb1 mc ma mb hmca hmcb hmab hmcG hmaG hmbG hu2mc hu0ma hu1mb hbu0 hbu1 => by
   have hu0P : u0 ∈ P := hPeq ▸ mem_insert_self _ _
   have hu1P : u1 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_self _ _)
   have hu2P : u2 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
   refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 u2 hu2P G (by omega)
     (fun i : Fin 3 => if i.1 = 0 then mc else if i.1 = 1 then ma else mb)
     (fun a b h => by
       rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; dsimp only at h
       interval_cases a <;> interval_cases b
       · rfl
       · exact absurd h hmca
       · exact absurd h hmcb
       · exact absurd h.symm hmca
       · rfl
       · exact absurd h hmab
       · exact absurd h.symm hmcb
       · exact absurd h.symm hmab
       · rfl)
     (fun i => by rcases i with ⟨i, hi⟩; interval_cases i; exact hmcG; exact hmaG; exact hmbG)
     (fun i => if i.1 = 0 then {u2} else if i.1 = 1 then {u0} else {u1})
     (fun c => if c = g1 then {u0, u1} else ∅)
     (fun i v hv => by
       rcases i with ⟨i, hi⟩; interval_cases i <;> dsimp only at hv ⊢
       · rw [mem_singleton.mp hv]; exact hu2mc
       · rw [mem_singleton.mp hv]; exact hu0ma
       · rw [mem_singleton.mp hv]; exact hu1mb)
     (fun c hcG v hv => by
       split_ifs at hv with hcg
       · rw [hcg]
         rcases mem_insert.mp hv with hve | hv'
         · rw [hve]; exact hforb_sub u0 hu0P g1 hb0.symm hg1f
         · rw [mem_singleton.mp hv']; exact hforb_sub u1 hu1P g1 hb1.symm hg1f
       · exact absurd hv (notMem_empty _))
     (fun v hv => by
       have hvP' : v ∈ ({u0, u1, u2} : Block13) := hPeq ▸ hv
       have hg1G : g1 ∈ G := mem_filter.mpr ⟨mem_univ _, hwg1⟩
       have hGfil : ∀ x ∈ ({u0, u1} : Block13), (G.filter fun c => x ∈ if c = g1 then ({u0, u1} : Block13) else ∅).card = 1 := fun x hx => by
         have heq : G.filter (fun c => x ∈ if c = g1 then ({u0, u1} : Block13) else ∅) = {g1} := by
           ext c; simp only [mem_filter, mem_singleton]; constructor
           · rintro ⟨_, h⟩; by_contra hne; rw [if_neg hne] at h; exact notMem_empty _ h
           · rintro rfl; exact ⟨hg1G, by rw [if_pos rfl]; exact hx⟩
         rw [heq, card_singleton]
       rcases mem_insert.mp hvP' with hve | hv'
       · rw [hve, (hallP u0 hu0P).2, if_neg h02, hGfil u0 (mem_insert_self _ _)]
         have h1 : 1 ≤ (univ.filter fun i : Fin 3 => u0 ∈ if i.1 = 0 then ({u2} : Block13) else if i.1 = 1 then {u0} else {u1}).card :=
           card_pos.mpr ⟨⟨1, by decide⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
         omega
       · rcases mem_insert.mp hv' with hve | hv''
         · rw [hve, (hallP u1 hu1P).2, if_neg h12, hGfil u1 (mem_insert_of_mem (mem_singleton_self _))]
           have h1 : 1 ≤ (univ.filter fun i : Fin 3 => u1 ∈ if i.1 = 0 then ({u2} : Block13) else if i.1 = 1 then {u0} else {u1}).card :=
             card_pos.mpr ⟨⟨2, by decide⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
           omega
         · rw [mem_singleton.mp hv'', (hallP u2 hu2P).2, if_pos rfl]
           have h1 : 1 ≤ (univ.filter fun i : Fin 3 => u2 ∈ if i.1 = 0 then ({u2} : Block13) else if i.1 = 1 then {u0} else {u1}).card :=
             card_pos.mpr ⟨⟨0, by decide⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
           omega)
     (fun i v hv => by
       rcases i with ⟨i, hi⟩; interval_cases i <;> simp only [ite_true, ite_false, Nat.reduceEqDiff] at hv ⊢
       · rw [mem_singleton.mp hv, card_singleton, (hallP u2 hu2P).2, if_pos rfl]
         have hav := hav_ge1 u2 hu2P mc (fun h => hmcG (h ▸ mem_filter.mpr ⟨mem_univ _, hwcf⟩))
           (fun h => hmcG (h ▸ mem_filter.mpr ⟨mem_univ _, hwg1⟩)) (fun h => hu2mc (h ▸ hbcol_mem u2 hu2P))
         omega
       · rw [mem_singleton.mp hv, card_singleton, (hallP u0 hu0P).2, if_neg h02]
         rcases hbu0 with hu0_in | hav2
         · have hpf0 : (univ.filter fun j : Fin 3 => j.1 < 1 ∧ u0 ∉ mkU L c3 (if j.1 = 0 then mc else if j.1 = 1 then ma else mb)).card = 0 :=
             card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => by
               obtain ⟨_, hlt, hnu⟩ := mem_filter.mp hj
               have hj0 : j.1 = 0 := by omega
               rw [if_pos hj0] at hnu; exact hnu hu0_in)
           have hav := hav_ge1 u0 hu0P ma (fun h => hmaG (h ▸ mem_filter.mpr ⟨mem_univ _, hwcf⟩))
             (fun h => hmaG (h ▸ mem_filter.mpr ⟨mem_univ _, hwg1⟩)) (fun h => hu0ma (h ▸ hbcol_mem u0 hu0P))
           rw [hpf0]; omega
         · omega
       · rw [mem_singleton.mp hv, card_singleton, (hallP u1 hu1P).2, if_neg h12]; omega)
     (fun c hcG v hv => by
       split_ifs at hv with hcg
       · rw [hcg, if_pos rfl, card_pair h01]
         rcases mem_insert.mp hv with hve | hv'
         · rw [hve, (hallP u0 hu0P).2, if_neg h02]; have := hav_g1_4 u0 hu0P hb0.symm; omega
         · rw [mem_singleton.mp hv', (hallP u1 hu1P).2, if_neg h12]; have := hav_g1_4 u1 hu1P hb1.symm; omega
       · exact absurd hv (notMem_empty _))
 obtain ⟨a, b, d, hab, had, hbd, hP_abd⟩ := Finset.card_eq_three.mp hP3
 change P = {a, b, d} at hP_abd
 have haP : a ∈ P := hP_abd ▸ mem_insert_self _ _
 have hbP : b ∈ P := hP_abd ▸ mem_insert_of_mem (mem_insert_self _ _)
 have hdP : d ∈ P := hP_abd ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
 let Pc0 := P.filter fun v => bcol v = c0
 have hPc0_le2' : Pc0.card ≤ 2 := hPc0_le2
 have hnotG_of : ∀ m : Fin 7, m ≠ g1 → m ≠ c_free → m ∉ G := fun m h1 h2 hm => by
   rcases (hG_iff m).mp (mem_filter.mp hm).2 with rfl | rfl; exact h2 rfl; exact h1 rfl
 by_cases hk0 : Pc0.card = 0
 ·
   have hnec0 : ∀ v ∈ P, bcol v ≠ c0 := fun v hv h => by
     have : 1 ≤ Pc0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩⟩; omega
   have hord : ∃ u0 u1 u2 : Fin 13, P = {u0, u1, u2} ∧ u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ bcol u0 ≠ g1 ∧ bcol u1 ≠ g1 := by
     by_cases hdg : bcol d = g1
     · exact ⟨a, b, d, hP_abd, hab, had, hbd, fun h => had (by by_contra hne; exact hnec0 a haP (hb_inj a haP d hdP hne (h.trans hdg.symm))),
         fun h => hbd (by by_contra hne; exact hnec0 b hbP (hb_inj b hbP d hdP hne (h.trans hdg.symm)))⟩
     · by_cases hbg : bcol b = g1
       · exact ⟨a, d, b, by rw [hP_abd]; ext z; simp only [mem_insert, mem_singleton]; tauto, had, hab, hbd.symm,
           fun h => hab (by by_contra hne; exact hnec0 a haP (hb_inj a haP b hbP hne (h.trans hbg.symm))), hdg⟩
       · exact ⟨b, d, a, by rw [hP_abd]; ext z; simp only [mem_insert, mem_singleton]; tauto, hbd, hab.symm, had.symm, hbg, hdg⟩
   obtain ⟨u0, u1, u2, hPeq, h01, h02, h12, hb0g, hb1g⟩ := hord
   have hu0P : u0 ∈ P := hPeq ▸ mem_insert_self _ _
   have hu1P : u1 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_self _ _)
   have hu2P : u2 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
   have hb01 : bcol u0 ≠ bcol u1 := fun h => hnec0 u0 hu0P (hb_inj u0 hu0P u1 hu1P h01 h)
   have hb02 : bcol u0 ≠ bcol u2 := fun h => hnec0 u0 hu0P (hb_inj u0 hu0P u2 hu2P h02 h)
   have hb12 : bcol u1 ≠ bcol u2 := fun h => hnec0 u1 hu1P (hb_inj u1 hu1P u2 hu2P h12 h)
   by_cases hb2g : bcol u2 = g1
   · exact hsolve_r3 u0 u1 u2 hPeq h01 h02 h12 hb0g hb1g c0 (bcol u1) (bcol u0)
       (hnec0 u1 hu1P).symm (hnec0 u0 hu0P).symm hb01.symm
       (hnotG_of c0 hg1_ne_c0.symm hc0f) (hnotG_of (bcol u1) hb1g (hb_ne_cf u1 hu1P)) (hnotG_of (bcol u0) hb0g (hb_ne_cf u0 hu0P))
       (hforb_sub u2 hu2P c0 (hnec0 u2 hu2P).symm hc0f)
       (hforb_sub u0 hu0P (bcol u1) hb01.symm (hb_ne_cf u1 hu1P))
       (hforb_sub u1 hu1P (bcol u0) hb01 (hb_ne_cf u0 hu0P))
       (Or.inr (hboost_bu u1 hu1P u0 hu0P h01.symm (hnec0 u1 hu1P) hb1g (hb_ne_cf u1 hu1P) (hforb_sub u0 hu0P (bcol u1) hb01.symm (hb_ne_cf u1 hu1P))))
       (hboost_bu u0 hu0P u1 hu1P h01 (hnec0 u0 hu0P) hb0g (hb_ne_cf u0 hu0P) (hforb_sub u1 hu1P (bcol u0) hb01 (hb_ne_cf u0 hu0P)))
   · exact hsolve_r2 u0 u1 u2 hPeq h01 h02 h12 hb2g hb0g hb1g (bcol u1) (bcol u0) hb01.symm
       (hnotG_of (bcol u1) hb1g (hb_ne_cf u1 hu1P)) (hnotG_of (bcol u0) hb0g (hb_ne_cf u0 hu0P))
       (hforb_sub u0 hu0P (bcol u1) hb01.symm (hb_ne_cf u1 hu1P))
       (hforb_sub u1 hu1P (bcol u0) hb01 (hb_ne_cf u0 hu0P))
       (hboost_bu u0 hu0P u1 hu1P h01 (hnec0 u0 hu0P) hb0g (hb_ne_cf u0 hu0P) (hforb_sub u1 hu1P (bcol u0) hb01 (hb_ne_cf u0 hu0P)))
 · by_cases hk1 : Pc0.card = 1
   ·
     obtain ⟨u0, hu0eq⟩ := card_eq_one.mp hk1
     have hu0m := mem_filter.mp (hu0eq ▸ mem_singleton_self u0)
     obtain ⟨x1, x2, hx12, hPer⟩ := card_eq_two.mp (show (P.erase u0).card = 2 by rw [card_erase_of_mem hu0m.1, hP3])
     have hx1m := mem_erase.mp (hPer ▸ mem_insert_self x1 {x2})
     have hx2m := mem_erase.mp (hPer ▸ mem_insert_of_mem (mem_singleton_self x2))
     have hx1c0 : bcol x1 ≠ c0 := fun h => hx1m.1 (mem_singleton.mp (hu0eq ▸ mem_filter.mpr ⟨hx1m.2, h⟩))
     have hx2c0 : bcol x2 ≠ c0 := fun h => hx2m.1 (mem_singleton.mp (hu0eq ▸ mem_filter.mpr ⟨hx2m.2, h⟩))
     have hx12b : bcol x1 ≠ bcol x2 := fun h => hx1c0 (hb_inj x1 hx1m.2 x2 hx2m.2 hx12 h)
     have hord : ∃ u1 u2 : Fin 13, P = {u0, u1, u2} ∧ u0 ≠ u1 ∧ u0 ≠ u2 ∧ u1 ≠ u2 ∧ bcol u1 ≠ c0 ∧ bcol u2 ≠ c0 ∧ bcol u1 ≠ g1 := by
       by_cases h1g : bcol x1 = g1
       · exact ⟨x2, x1, by rw [← insert_erase hu0m.1, hPer]; ext z; simp only [mem_insert, mem_singleton]; tauto,
           hx2m.1.symm, hx1m.1.symm, hx12.symm, hx2c0, hx1c0, fun h => hx12b (h1g.trans h.symm)⟩
       · exact ⟨x1, x2, by rw [← insert_erase hu0m.1, hPer], hx1m.1.symm, hx2m.1.symm, hx12, hx1c0, hx2c0, h1g⟩
     obtain ⟨u1, u2, hPeq, h01, h02, h12, hb1c0, hb2c0, hb1g⟩ := hord
     have hu1P : u1 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_self _ _)
     have hu2P : u2 ∈ P := hPeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
     have hb0g : bcol u0 ≠ g1 := hu0m.2.symm ▸ hg1_ne_c0.symm
     by_cases hb2g : bcol u2 = g1
     · obtain ⟨mo, hmo⟩ := card_pos.mp (show 0 < (M4.erase (bcol u1)).card by
         by_cases hm : bcol u1 ∈ M4; rw [card_erase_of_mem hm, hM4_card]; omega; rw [erase_eq_of_notMem hm, hM4_card]; omega)
       obtain ⟨hmo_ne1, hmo4⟩ := mem_erase.mp hmo
       obtain ⟨hmo_c0, hmo_g1, hmo_cf⟩ := hM4_ne mo hmo4
       exact hsolve_r3 u0 u1 u2 hPeq h01 h02 h12 hb0g hb1g mo (bcol u1) c0
         hmo_ne1 hmo_c0 hb1c0
         (hnotG_of mo hmo_g1 hmo_cf) (hnotG_of (bcol u1) hb1g (hb_ne_cf u1 hu1P)) (hnotG_of c0 hg1_ne_c0.symm hc0f)
         (hforb_sub u2 hu2P mo (hb2g.symm ▸ hmo_g1) hmo_cf)
         (hforb_sub u0 hu0m.1 (bcol u1) (hu0m.2.symm ▸ hb1c0) (hb_ne_cf u1 hu1P))
         (hforb_sub u1 hu1P c0 hb1c0.symm hc0f)
         (Or.inr (hboost_bu u1 hu1P u0 hu0m.1 h01.symm hb1c0 hb1g (hb_ne_cf u1 hu1P) (hforb_sub u0 hu0m.1 (bcol u1) (hu0m.2.symm ▸ hb1c0) (hb_ne_cf u1 hu1P))))
         ((hboost_c0 u1 hu1P hb1c0).1 ⟨u0, hu0m.1, hu0m.2⟩)
     · exact hsolve_r2 u0 u1 u2 hPeq h01 h02 h12 hb2g hb0g hb1g (bcol u1) c0 hb1c0
         (hnotG_of (bcol u1) hb1g (hb_ne_cf u1 hu1P)) (hnotG_of c0 hg1_ne_c0.symm hc0f)
         (hforb_sub u0 hu0m.1 (bcol u1) (hu0m.2.symm ▸ hb1c0) (hb_ne_cf u1 hu1P))
         (hforb_sub u1 hu1P c0 hb1c0.symm hc0f)
         ((hboost_c0 u1 hu1P hb1c0).1 ⟨u0, hu0m.1, hu0m.2⟩)
   ·
     have hk2 : Pc0.card = 2 := by omega
     obtain ⟨u0, u1, h01, hPc0eq⟩ := card_eq_two.mp hk2
     have hu0m := mem_filter.mp (hPc0eq ▸ mem_insert_self u0 {u1})
     have hu1m := mem_filter.mp (hPc0eq ▸ mem_insert_of_mem (mem_singleton_self u1))
     have hPdiff : (P \ Pc0).card = 1 := by
       have hsp := card_sdiff_add_card_inter P Pc0
       rw [inter_eq_right.mpr (filter_subset _ _), hP3, hk2] at hsp; omega
     obtain ⟨u2, hu2eq⟩ := card_eq_one.mp hPdiff
     have hu2m := mem_sdiff.mp (hu2eq ▸ mem_singleton_self u2)
     have hu2P : u2 ∈ P := hu2m.1
     have h02 : u0 ≠ u2 := fun h => hu2m.2 (h ▸ (hPc0eq ▸ mem_insert_self u0 {u1}))
     have h12 : u1 ≠ u2 := fun h => hu2m.2 (h ▸ (hPc0eq ▸ mem_insert_of_mem (mem_singleton_self u1)))
     have hb2c0 : bcol u2 ≠ c0 := fun h => hu2m.2 (mem_filter.mpr ⟨hu2P, h⟩)
     have hPeq : P = {u0, u1, u2} := by
       symm; refine eq_of_subset_of_card_le (insert_subset hu0m.1 (insert_subset hu1m.1 (singleton_subset_iff.mpr hu2P))) ?_
       rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12, hP3]
     have hb0g : bcol u0 ≠ g1 := hu0m.2.symm ▸ hg1_ne_c0.symm
     have hb1g : bcol u1 ≠ g1 := hu1m.2.symm ▸ hg1_ne_c0.symm
     by_cases hb2g : bcol u2 = g1
     · obtain ⟨mb, hmb_c0, hmb_g1, hmb_cf, hmb_boost⟩ := hboost_k2 u0 u1 u2 hPeq h01 h02 h12 hu0m.2 hu1m.2 hb2g
       obtain ⟨ma, hma⟩ := card_pos.mp (show 0 < (M4.erase mb).card by
         by_cases hm : mb ∈ M4; rw [card_erase_of_mem hm, hM4_card]; omega; rw [erase_eq_of_notMem hm, hM4_card]; omega)
       obtain ⟨hma_neb, hma4⟩ := mem_erase.mp hma
       obtain ⟨hma_c0, hma_g1, hma_cf⟩ := hM4_ne ma hma4
       rcases hmb_boost with h0b | h1b
       ·
         have hPeq' : P = {u1, u0, u2} := by rw [hPeq]; exact insert_comm u0 u1 {u2}
         exact hsolve_r3 u1 u0 u2 hPeq' h01.symm h12 h02 hb1g hb0g c0 ma mb
           hma_c0.symm hmb_c0.symm hma_neb
           (hnotG_of c0 hg1_ne_c0.symm hc0f) (hnotG_of ma hma_g1 hma_cf) (hnotG_of mb hmb_g1 hmb_cf)
           (hforb_sub u2 hu2P c0 hb2c0.symm hc0f)
           (hforb_sub u1 hu1m.1 ma (hu1m.2.symm ▸ hma_c0) hma_cf)
           (hforb_sub u0 hu0m.1 mb (hu0m.2.symm ▸ hmb_c0) hmb_cf)
           (Or.inl (hu1m.2 ▸ hbcol_mem u1 hu1m.1)) h0b
       · exact hsolve_r3 u0 u1 u2 hPeq h01 h02 h12 hb0g hb1g c0 ma mb
           hma_c0.symm hmb_c0.symm hma_neb
           (hnotG_of c0 hg1_ne_c0.symm hc0f) (hnotG_of ma hma_g1 hma_cf) (hnotG_of mb hmb_g1 hmb_cf)
           (hforb_sub u2 hu2P c0 hb2c0.symm hc0f)
           (hforb_sub u0 hu0m.1 ma (hu0m.2.symm ▸ hma_c0) hma_cf)
           (hforb_sub u1 hu1m.1 mb (hu1m.2.symm ▸ hmb_c0) hmb_cf)
           (Or.inl (hu0m.2 ▸ hbcol_mem u0 hu0m.1)) h1b
     ·
       obtain ⟨ma, hma⟩ := card_pos.mp (show 0 < (M4.erase (bcol u2)).card by
         by_cases hm : bcol u2 ∈ M4; rw [card_erase_of_mem hm, hM4_card]; omega; rw [erase_eq_of_notMem hm, hM4_card]; omega)
       obtain ⟨hma_ne2, hma4⟩ := mem_erase.mp hma
       obtain ⟨hma_c0, hma_g1, hma_cf⟩ := hM4_ne ma hma4
       exact hsolve_r2 u0 u1 u2 hPeq h01 h02 h12 hb2g hb0g hb1g ma (bcol u2) hma_ne2
         (hnotG_of ma hma_g1 hma_cf) (hnotG_of (bcol u2) hb2g (hb_ne_cf u2 hu2P))
         (hforb_sub u0 hu0m.1 ma (hu0m.2.symm ▸ hma_c0) hma_cf)
         (hforb_sub u1 hu1m.1 (bcol u2) (hu1m.2.symm ▸ hb2c0) (hb_ne_cf u2 hu2P))
         (hboost_bu u2 hu2P u1 hu1m.1 h12.symm hb2c0 hb2g (hb_ne_cf u2 hu2P) (hforb_sub u1 hu1m.1 (bcol u2) (hu1m.2.symm ▸ hb2c0) (hb_ne_cf u2 hu2P)))
private lemma precover_P_ge_3_s23_P4 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (hP4 : (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 4)
   (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7)
   (hav_lb : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), ∀ c : Fin 7, v ∉ mkU L c3 c →
     6 - 2 * mkD3 L v - 3 * w c ≤ (mkRv L v \ mkU L c3 c).card)
   (hb_inj : ∀ u ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), u ≠ v → bcol u ≠ bcol v)
   (hG_iff : ∀ c : Fin 7, w c = 0 → ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     v ∈ mkU L c3 c ↔ c = bcol v)
   (hs3 : (univ.filter fun c : Fin 7 => w c = 0).card = 3)
   (hd3_1 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD3 L v = 1) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 let G := univ.filter fun c : Fin 7 => w c = 0
 change P.card = 4 at hP4; change G.card = 3 at hs3
 obtain ⟨x0, hx0P⟩ := card_pos.mp (show 0 < P.card by omega)
 let G_out := G.filter fun c => ∀ v ∈ P, bcol v ≠ c
 let P_in := P.filter fun v => bcol v ∈ G
 have hPin_le : P_in.card = (G \ G_out).card := by
   have heq : G \ G_out = P_in.image bcol := by
     ext c; simp only [G_out, P_in, mem_sdiff, mem_filter, mem_image]
     constructor
     · rintro ⟨hcG, hnot⟩; push Not at hnot
       obtain ⟨v, hvP, hbv⟩ := hnot hcG; exact ⟨v, ⟨hvP, hbv ▸ hcG⟩, hbv⟩
     · rintro ⟨v, ⟨hvP, hbvG⟩, rfl⟩; exact ⟨hbvG, fun h => h.2 v hvP rfl⟩
   rw [heq, card_image_of_injOn (fun u hu v hv h => by
     by_contra hne; exact hb_inj u (mem_filter.mp (mem_coe.mp hu)).1 v (mem_filter.mp (mem_coe.mp hv)).1 hne h)]
 have hGout_le : G_out.card ≤ ∑ v ∈ P, (if bcol v ∈ G then 0 else 1) := by
   have hsp := card_sdiff_add_card_inter G G_out
   rw [inter_eq_right.mpr (filter_subset _ _), hs3] at hsp
   have hsum : ∑ v ∈ P, (if bcol v ∈ G then 0 else 1) = (P \ P_in).card := by
     rw [← Finset.sum_filter_not_add_sum_filter P (fun v => bcol v ∈ G)]
     have h0 : ∑ v ∈ P.filter (fun v => bcol v ∈ G), (if bcol v ∈ G then 0 else 1) = 0 :=
       sum_eq_zero fun v hv => if_pos (mem_filter.mp hv).2
     have h1 : ∑ v ∈ P.filter (fun v => ¬ bcol v ∈ G), (if bcol v ∈ G then 0 else 1) = (P \ P_in).card := by
       have hfeq : P.filter (fun v => ¬ bcol v ∈ G) = P \ P_in := by
         ext v; simp only [P_in, mem_filter, mem_sdiff]; tauto
       rw [hfeq, sum_congr rfl (fun v hv => if_neg (fun hm => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hm⟩))), sum_const, smul_eq_mul, mul_one]
     omega
   have hspP := card_sdiff_add_card_inter P P_in
   rw [inter_eq_right.mpr (filter_subset _ _), hP4] at hspP
   change (P \ P_in).card + P_in.card = 4 at hspP
   change (G \ G_out).card + G_out.card = 3 at hsp; omega
 obtain ⟨drop, hdrop_mem, hdrop_sl⟩ := exists_drop_fn G_out P (fun v => if bcol v ∈ G then 0 else 1) hGout_le
 let A_G : Fin 7 → Finset (Fin 13) := fun c =>
   if c ∈ G_out then P.erase (drop c) else P.filter fun v => bcol v ≠ c
 refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (r := 0) (by omega)
   Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) Fin.elim0 A_G
   (fun a => a.elim0) ?_ ?_ (fun a => a.elim0) ?_
 · intro c hcG v hv
   dsimp only [A_G] at hv; split_ifs at hv with hco
   · have hvP := (mem_erase.mp hv).2
     rw [hG_iff c (mem_filter.mp hcG).2 v hvP]; exact ((mem_filter.mp hco).2 v hvP).symm
   · obtain ⟨hvP, hne⟩ := mem_filter.mp hv
     rw [hG_iff c (mem_filter.mp hcG).2 v hvP]; exact hne.symm
 · intro v hv
   have hd1 := hd3_1 v hv
   by_cases hbvG : bcol v ∈ G
   · have hsub : G.erase (bcol v) ⊆ G.filter fun c => v ∈ A_G c := fun c hc => by
       obtain ⟨hne, hcG⟩ := mem_erase.mp hc
       refine mem_filter.mpr ⟨hcG, ?_⟩
       dsimp only [A_G]; split_ifs with hco
       · refine mem_erase.mpr ⟨fun h => ?_, hv⟩
         have hpos : 0 < (G_out.filter fun x => drop x = v).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨hco, h.symm⟩⟩
         have hsl := hdrop_sl v hv; rw [if_pos hbvG] at hsl; omega
       · exact mem_filter.mpr ⟨hv, hne.symm⟩
     have hle := card_le_card hsub; rw [card_erase_of_mem hbvG, hs3] at hle
     rw [hd1]; split_ifs <;> omega
   · have hsub : G \ (G_out.filter fun c => drop c = v) ⊆ G.filter fun c => v ∈ A_G c := fun c hc => by
       obtain ⟨hcG, hnd⟩ := mem_sdiff.mp hc
       refine mem_filter.mpr ⟨hcG, ?_⟩
       dsimp only [A_G]; split_ifs with hco
       · exact mem_erase.mpr ⟨fun h => hnd (mem_filter.mpr ⟨hco, h.symm⟩), hv⟩
       · exact mem_filter.mpr ⟨hv, fun h => hbvG (h ▸ hcG)⟩
     have hle := card_le_card hsub
     have hsp := card_sdiff_add_card_inter G (G_out.filter fun c => drop c = v)
     have hin : (G ∩ G_out.filter fun c => drop c = v).card ≤ 1 := by
       have := (card_le_card (s := G ∩ G_out.filter fun c => drop c = v) inter_subset_right).trans (hdrop_sl v hv); rw [if_neg hbvG] at this; exact this
     rw [hd1]; split_ifs <;> omega
 · intro c hcG v hv
   have hvP : v ∈ P := by
     dsimp only [A_G] at hv; split_ifs at hv
     · exact (mem_erase.mp hv).2
     · exact (mem_filter.mp hv).1
   have hvU : v ∉ mkU L c3 c := by
     dsimp only [A_G] at hv; split_ifs at hv with hco
     · rw [hG_iff c (mem_filter.mp hcG).2 v hvP]; exact ((mem_filter.mp hco).2 v hvP).symm
     · rw [hG_iff c (mem_filter.mp hcG).2 v hvP]; exact (mem_filter.mp hv).2.symm
   have hAc3 : (A_G c).card ≤ 3 := by
     dsimp only [A_G]; split_ifs with hco
     · rw [card_erase_of_mem (hdrop_mem c hco), hP4]
     · have hnot : ¬ (∀ u ∈ P, bcol u ≠ c) := fun h => hco (mem_filter.mpr ⟨hcG, h⟩)
       push Not at hnot; obtain ⟨u, huP, hbu⟩ := hnot
       have hsub : P.filter (fun x => bcol x ≠ c) ⊆ P.erase u := fun x hx =>
         mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2 (h ▸ hbu), (mem_filter.mp hx).1⟩
       exact (card_le_card hsub).trans (by rw [card_erase_of_mem huP, hP4])
   have hav := hav_lb v hvP c hvU
   rw [hd3_1 v hvP, (mem_filter.mp hcG).2] at hav
   rw [hd3_1 v hvP]; split_ifs <;> omega
private lemma precover_P_ge_3_s23_n0_0 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (hP_pos : 0 < (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card)
   (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7) (pen : Fin 13 → Fin 7 → ℕ)
   (hsum_w : ∑ c : Fin 7, w c ≤ 5)
   (hbcol_mem : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), v ∈ mkU L c3 (bcol v))
   (hforb_cnt : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v)
   (hav_lb : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), ∀ c : Fin 7, v ∉ mkU L c3 c →
     6 - 2 * mkD3 L v - 3 * w c - pen v c ≤ (mkRv L v \ mkU L c3 c).card)
   (hmode :
     let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
     ((∀ v ∈ P, ∀ c, pen v c = 0) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      (P.card = 4 → ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v)) ∨
     (P.card = 3 ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      ∃ c_a c_b : Fin 7, c_a ≠ c_b ∧
        ∀ v ∈ P, ∀ c : Fin 7, pen v c = if (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) then 1 else 0) ∨
     (P.card = 3 ∧
      (∀ v ∈ P, ∀ c, pen v c = 0) ∧
      ∃ c0 c_free : Fin 7, c0 ≠ c_free ∧ 1 ≤ w c0 ∧
        (∀ v ∈ P, bcol v ≠ c_free) ∧
        (P.filter fun v => bcol v = c0).card ≤ 2 ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u = bcol v → bcol u = c0) ∧
        (∀ c : Fin 7, w c = 0 → c ≠ c_free → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
        (w c0 = 1 → ∀ v ∈ P, v ∈ mkU L c3 c0 ↔ bcol v = c0) ∧
        (w c_free = 0 → ∀ v ∈ P, v ∈ mkU L c3 c_free → 1 ≤ mkD3 L v) ∧
        (w c_free = 0 → (univ.filter fun c : Fin 7 => w c = 0).card = 2 →
         (∀ v ∈ P, v ∈ mkU L c3 c_free ∧ mkD3 L v = 1) →
         ∃ g1 : Fin 7, g1 ≠ c_free ∧ w g1 = 0 ∧
           (∀ c : Fin 7, w c = 0 ↔ c = c_free ∨ c = g1) ∧
           (∀ v ∈ P, bcol v ≠ c0 →
             ((∃ u ∈ P, bcol u = c0) → 2 ≤ (mkRv L v \ mkU L c3 c0).card) ∧
             ((univ.filter fun u : Fin 13 => u ∈ P ∧ bcol u = c0).card = 2 → 3 ≤ (mkRv L v \ mkU L c3 c0).card)) ∧
           (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ c0 → bcol u ≠ g1 → bcol u ≠ c_free →
             v ∉ mkU L c3 (bcol u) → 2 ≤ (mkRv L v \ mkU L c3 (bcol u)).card) ∧
           (∀ v0 v1 v2 : Fin 13, P = {v0, v1, v2} → v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 →
             bcol v0 = c0 → bcol v1 = c0 → bcol v2 = g1 →
             (∃ m : Fin 7, m ≠ c0 ∧ m ≠ g1 ∧ m ≠ c_free ∧
               (2 ≤ (mkRv L v0 \ mkU L c3 m).card ∨ 2 ≤ (mkRv L v1 \ mkU L c3 m).card)) ∧
             ((∃ m : Fin 7, m ≠ c0 ∧ m ≠ g1 ∧ m ≠ c_free ∧ 2 ≤ (mkRv L v2 \ mkU L c3 m).card) ∨
              (∃ ma mb : Fin 7, ma ≠ mb ∧ ma ≠ c0 ∧ mb ≠ c0 ∧ ma ≠ g1 ∧ mb ≠ g1 ∧
                ma ≠ c_free ∧ mb ≠ c_free ∧
                2 ≤ (mkRv L v0 \ mkU L c3 ma).card ∧ 2 ≤ (mkRv L v1 \ mkU L c3 mb).card))))))
   (hs23 : (univ.filter fun c : Fin 7 => w c = 0).card = 2 ∨
           (univ.filter fun c : Fin 7 => w c = 0).card = 3)
   (hAct_le3 : ((univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1).card ≤ 3)
   (hAct_n0 : ∀ v ∈ (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1, mkD3 L v = 1) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 let Act := P.filter fun v => mkD3 L v ≤ 1
 let G := univ.filter fun c : Fin 7 => w c = 0
 let M := univ.filter fun c : Fin 7 => w c = 1
 change 0 < P.card at hP_pos; change G.card = 2 ∨ G.card = 3 at hs23
 change Act.card ≤ 3 at hAct_le3; change ∀ v ∈ Act, mkD3 L v = 1 at hAct_n0
 have hG_le3 : G.card ≤ 3 := by rcases hs23 with h | h <;> omega
 have hM_ge3 : 3 ≤ M.card := by
   let H := univ.filter fun c : Fin 7 => 2 ≤ w c
   have hpart : G.card + M.card + H.card = 7 := by
     have h1 : G ∪ M ∪ H = univ := by
       ext c; simp only [G, M, H, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
     have hdGM : Disjoint G M := disjoint_left.mpr fun c h1 h2 => by
       have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
     have hdGMH : Disjoint (G ∪ M) H := disjoint_left.mpr fun c h1 h2 => by
       have := (mem_filter.mp h2).2
       rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
     have := congrArg Finset.card h1
     rw [card_union_of_disjoint hdGMH, card_union_of_disjoint hdGM, card_univ, Fintype.card_fin] at this; exact this
   have hsum_lb : M.card + 2 * H.card ≤ ∑ c : Fin 7, w c := by
     have hdMH : Disjoint M H := disjoint_left.mpr fun c h1 h2 => by
       have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
     have hle1 := sum_le_sum_of_subset (f := w) (subset_univ (M ∪ H))
     rw [sum_union hdMH] at hle1
     have hM1 : M.card ≤ ∑ c ∈ M, w c := by
       have := sum_le_sum (s := M) (fun c hc => show 1 ≤ w c by have := (mem_filter.mp hc).2; omega)
       simpa using this
     have hH2 : 2 * H.card ≤ ∑ c ∈ H, w c := by
       have := sum_le_sum (s := H) (fun c hc => (mem_filter.mp hc).2)
       rw [sum_const, smul_eq_mul] at this; omega
     omega
   omega
 have hM_eq5 : G.card = 2 → M.card = 5 ∧ ∀ c : Fin 7, c ∉ G → w c = 1 := fun hG2 => by
   let H := univ.filter fun c : Fin 7 => 2 ≤ w c
   have hpart : G.card + M.card + H.card = 7 := by
     have h1 : G ∪ M ∪ H = univ := by
       ext c; simp only [G, M, H, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
     have hdGM : Disjoint G M := disjoint_left.mpr fun c h1 h2 => by
       have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
     have hdGMH : Disjoint (G ∪ M) H := disjoint_left.mpr fun c h1 h2 => by
       have := (mem_filter.mp h2).2
       rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
     have := congrArg Finset.card h1
     rw [card_union_of_disjoint hdGMH, card_union_of_disjoint hdGM, card_univ, Fintype.card_fin] at this; exact this
   have hsum_lb : M.card + 2 * H.card ≤ ∑ c : Fin 7, w c := by
     have hdMH : Disjoint M H := disjoint_left.mpr fun c h1 h2 => by
       have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
     have hle1 := sum_le_sum_of_subset (f := w) (subset_univ (M ∪ H))
     rw [sum_union hdMH] at hle1
     have hM1 : M.card ≤ ∑ c ∈ M, w c := by
       have := sum_le_sum (s := M) (fun c hc => show 1 ≤ w c by have := (mem_filter.mp hc).2; omega)
       simpa using this
     have hH2 : 2 * H.card ≤ ∑ c ∈ H, w c := by
       have := sum_le_sum (s := H) (fun c hc => (mem_filter.mp hc).2)
       rw [sum_const, smul_eq_mul] at this; omega
     omega
   have hH0 : H.card = 0 := by omega
   refine ⟨by omega, fun c hc => ?_⟩
   have hne0 : w c ≠ 0 := fun h => hc (mem_filter.mpr ⟨mem_univ _, h⟩)
   have hlt2 : w c < 2 := by
     by_contra h2; push Not at h2
     have : 0 < H.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h2⟩⟩; omega
   omega
 by_cases hAct_emp : Act = ∅
 · obtain ⟨x0, hx0P⟩ := card_pos.mp hP_pos
   refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (r := 0) (by omega)
     Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) Fin.elim0 (fun _ => ∅)
     (fun a => a.elim0) (fun _ _ _ h => absurd h (notMem_empty _)) (fun v hv => by
       have hd2 : 2 ≤ mkD3 L v := by
         by_contra hlt; push Not at hlt
         have : v ∈ Act := mem_filter.mpr ⟨hv, by omega⟩
         rw [hAct_emp] at this; exact notMem_empty _ this
       split_ifs <;> omega)
     (fun a => a.elim0) (fun _ _ _ h => absurd h (notMem_empty _))
 have hAct_ne : Act.Nonempty := nonempty_iff_ne_empty.mpr hAct_emp
 have hGcap_ok : ∀ x0 : Fin 13, (∀ c ∈ G, ∀ v ∈ Act, v ∉ mkU L c3 c →
     (Act.filter fun u => u ∉ mkU L c3 c).card + (if v = x0 then 0 else 1) ≤ (mkRv L v \ mkU L c3 c).card) →
     ∀ c ∈ G, ∀ v ∈ Act.filter (fun u => u ∉ mkU L c3 c),
       (Act.filter fun u => u ∉ mkU L c3 c).card + ((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - 1) ≤
       (mkRv L v \ mkU L c3 c).card := fun x0 h c hcG v hv => by
   obtain ⟨hvA, hvU⟩ := mem_filter.mp hv
   have := h c hcG v hvA hvU; rw [hAct_n0 v hvA]; split_ifs at this ⊢ <;> omega
 have hsolve_r0 : ∀ x0 ∈ P,
     (∀ v ∈ Act, (if v = x0 then 1 else 2) ≤ (G.filter fun c => v ∉ mkU L c3 c).card) →
     (∀ c ∈ G, ∀ v ∈ Act, v ∉ mkU L c3 c →
       (Act.filter fun u => u ∉ mkU L c3 c).card + (if v = x0 then 0 else 1) ≤ (mkRv L v \ mkU L c3 c).card) →
     _ := fun x0 hx0P hcov0 hcapG =>
   sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (r := 0) (by omega)
     Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) Fin.elim0 (fun c => Act.filter fun u => u ∉ mkU L c3 c)
     (fun a => a.elim0) (fun _ _ _ hv => (mem_filter.mp hv).2)
     (fun v hv => by
       by_cases hvA : v ∈ Act
       · have hc := hcov0 v hvA
         have hfeq : G.filter (fun c => v ∈ Act.filter fun u => u ∉ mkU L c3 c) = G.filter fun c => v ∉ mkU L c3 c := by
           ext c; simp only [mem_filter]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hvA, h2⟩⟩
         rw [hfeq, hAct_n0 v hvA]; split_ifs at hc ⊢ <;> omega
       · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hv, by omega⟩)
         split_ifs <;> omega)
     (fun a => a.elim0) (hGcap_ok x0 hcapG)
 have hsolve_r1 : ∀ x0 ∈ P, ∀ u0 ∈ Act, ∀ m0 ∈ M, u0 ∉ mkU L c3 m0 → pen u0 m0 = 0 →
     (∀ v ∈ Act, (if v = x0 then 1 else 2) ≤ (if v = u0 then 1 else 0) + (G.filter fun c => v ∉ mkU L c3 c).card) →
     (∀ c ∈ G, ∀ v ∈ Act, v ∉ mkU L c3 c →
       (Act.filter fun u => u ∉ mkU L c3 c).card + (if v = x0 then 0 else 1) ≤ (mkRv L v \ mkU L c3 c).card) →
     _ := fun x0 hx0P u0 hu0A m0 hm0M hu0m hpen0 hcov1 hcapG =>
   sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (r := 1) (by omega)
     (fun _ => m0) (fun a b _ => Fin.ext (by omega))
     (fun _ hm => by have := (mem_filter.mp hm).2; have := (mem_filter.mp hm0M).2; omega)
     (fun _ => {u0}) (fun c => Act.filter fun u => u ∉ mkU L c3 c)
     (fun _ v hv => by rw [mem_singleton.mp hv]; exact hu0m)
     (fun _ _ _ hv => (mem_filter.mp hv).2)
     (fun v hv => by
       by_cases hvA : v ∈ Act
       · have hc := hcov1 v hvA
         have hfeq : G.filter (fun c => v ∈ Act.filter fun u => u ∉ mkU L c3 c) = G.filter fun c => v ∉ mkU L c3 c := by
           ext c; simp only [mem_filter]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hvA, h2⟩⟩
         have hpre : (if v = u0 then 1 else 0) ≤ (univ.filter fun _ : Fin 1 => v ∈ ({u0} : Block13)).card := by
           by_cases hvu : v = u0
           · rw [if_pos hvu, hvu]; exact card_pos.mpr ⟨⟨0, by decide⟩, mem_filter.mpr ⟨mem_univ _, mem_singleton_self _⟩⟩
           · rw [if_neg hvu]; exact Nat.zero_le _
         rw [hfeq, hAct_n0 v hvA]; split_ifs at hc hpre ⊢ <;> omega
       · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hv, by omega⟩)
         split_ifs <;> omega)
     (fun i v hv => by
       rw [mem_singleton.mp hv, card_singleton]
       have hpf0 : (univ.filter fun j : Fin 1 => j.1 < i.1 ∧ u0 ∉ mkU L c3 m0).card = 0 :=
         card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => by have := (mem_filter.mp hj).2.1; omega)
       have hav := hav_lb u0 (mem_filter.mp hu0A).1 m0 hu0m
       rw [hAct_n0 u0 hu0A, (mem_filter.mp hm0M).2, hpen0] at hav
       rw [hpf0]; omega)
     (hGcap_ok x0 hcapG)
 have hsolve_r2 : ∀ x0 ∈ P, ∀ u0 ∈ Act, ∀ u1 ∈ Act, ∀ m0 ∈ M, ∀ m1 ∈ M, m0 ≠ m1 →
     u0 ∉ mkU L c3 m0 → u1 ∉ mkU L c3 m1 → u1 ∈ mkU L c3 m0 → pen u0 m0 = 0 → pen u1 m1 = 0 →
     (∀ v ∈ Act, (if v = x0 then 1 else 2) ≤
       (if v = u0 then 1 else 0) + (if v = u1 then 1 else 0) + (G.filter fun c => v ∉ mkU L c3 c).card) →
     (∀ c ∈ G, ∀ v ∈ Act, v ∉ mkU L c3 c →
       (Act.filter fun u => u ∉ mkU L c3 c).card + (if v = x0 then 0 else 1) ≤ (mkRv L v \ mkU L c3 c).card) →
     _ := fun x0 hx0P u0 hu0A u1 hu1A m0 hm0M m1 hm1M hm01 hu0m hu1m hu1in hpen0 hpen1 hcov2 hcapG =>
   sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G (r := 2) (by omega)
     (fun i : Fin 2 => if i.1 = 0 then m0 else m1)
     (fun a b h => by
       rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; dsimp only at h
       interval_cases a <;> interval_cases b
       · rfl
       · exact absurd h hm01
       · exact absurd h.symm hm01
       · rfl)
     (fun i hm => by
       rcases i with ⟨i, hi⟩; interval_cases i
       · simp only [ite_true] at hm; have := (mem_filter.mp hm).2; have := (mem_filter.mp hm0M).2; omega
       · simp only [Nat.one_ne_zero, ite_false] at hm; have := (mem_filter.mp hm).2; have := (mem_filter.mp hm1M).2; omega)
     (fun i : Fin 2 => if i.1 = 0 then {u0} else {u1})
     (fun c => Act.filter fun u => u ∉ mkU L c3 c)
     (fun i v hv => by
       rcases i with ⟨i, hi⟩; interval_cases i
       · simp only [ite_true] at hv ⊢; rw [mem_singleton.mp hv]; exact hu0m
       · simp only [Nat.one_ne_zero, ite_false] at hv ⊢; rw [mem_singleton.mp hv]; exact hu1m)
     (fun _ _ _ hv => (mem_filter.mp hv).2)
     (fun v hv => by
       by_cases hvA : v ∈ Act
       · have hc := hcov2 v hvA
         have hfeq : G.filter (fun c => v ∈ Act.filter fun u => u ∉ mkU L c3 c) = G.filter fun c => v ∉ mkU L c3 c := by
           ext c; simp only [mem_filter]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hvA, h2⟩⟩
         have hpre : (if v = u0 then 1 else 0) + (if v = u1 then 1 else 0) ≤
             (univ.filter fun i : Fin 2 => v ∈ if i.1 = 0 then ({u0} : Block13) else {u1}).card := by
           by_cases h0 : v = u0 <;> by_cases h1 : v = u1
           · rw [if_pos h0, if_pos h1]
             have heq : (univ.filter fun i : Fin 2 => v ∈ if i.1 = 0 then ({u0} : Block13) else {u1}) = univ := by
               ext i; rcases i with ⟨i, hi⟩; interval_cases i
               · simp [h0]
               · simp [h1]
             rw [heq, card_univ, Fintype.card_fin]
           · rw [if_pos h0, if_neg h1]
             exact card_pos.mpr ⟨⟨0, by decide⟩, mem_filter.mpr ⟨mem_univ _, by simp [h0]⟩⟩
           · rw [if_neg h0, if_pos h1]
             exact card_pos.mpr ⟨⟨1, by decide⟩, mem_filter.mpr ⟨mem_univ _, by simp [h1]⟩⟩
           · rw [if_neg h0, if_neg h1]; exact Nat.zero_le _
         rw [hfeq, hAct_n0 v hvA]; split_ifs at hc hpre ⊢ <;> omega
       · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hv, by omega⟩)
         split_ifs <;> omega)
     (fun i v hv => by
       rcases i with ⟨i, hi⟩; interval_cases i
       · simp only [ite_true] at hv ⊢
         rw [mem_singleton.mp hv, card_singleton]
         have hpf0 : (univ.filter fun j : Fin 2 => j.1 < 0 ∧ u0 ∉ mkU L c3 (if j.1 = 0 then m0 else m1)).card = 0 :=
           card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => by have := (mem_filter.mp hj).2.1; omega)
         have hav := hav_lb u0 (mem_filter.mp hu0A).1 m0 hu0m
         rw [hAct_n0 u0 hu0A, (mem_filter.mp hm0M).2, hpen0] at hav; rw [hpf0]; omega
       · simp only [Nat.one_ne_zero, ite_false] at hv ⊢
         rw [mem_singleton.mp hv, card_singleton]
         have hpf0 : (univ.filter fun j : Fin 2 => j.1 < 1 ∧ u1 ∉ mkU L c3 (if j.1 = 0 then m0 else m1)).card = 0 :=
           card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => by
             obtain ⟨_, hlt, hnu⟩ := mem_filter.mp hj; have hj0 : j.1 = 0 := by omega
             rw [if_pos hj0] at hnu; exact hnu hu1in)
         have hav := hav_lb u1 (mem_filter.mp hu1A).1 m1 hu1m
         rw [hAct_n0 u1 hu1A, (mem_filter.mp hm1M).2, hpen1] at hav; rw [hpf0]; omega)
     (hGcap_ok x0 hcapG)
 have hcapG_pen0 : (∀ v ∈ P, ∀ c, pen v c = 0) → ∀ x0 : Fin 13, ∀ c ∈ G, ∀ v ∈ Act, v ∉ mkU L c3 c →
     (Act.filter fun u => u ∉ mkU L c3 c).card + (if v = x0 then 0 else 1) ≤ (mkRv L v \ mkU L c3 c).card :=
   fun hpen0 x0 c hcG v hvA hvU => by
     have hav := hav_lb v (mem_filter.mp hvA).1 c hvU
     rw [hAct_n0 v hvA, (mem_filter.mp hcG).2, hpen0 v (mem_filter.mp hvA).1 c] at hav
     have hle3 : (Act.filter fun u => u ∉ mkU L c3 c).card ≤ 3 := (card_le_card (filter_subset _ _)).trans hAct_le3
     split_ifs <;> omega
 rcases hmode with ⟨hpen0, hb_inj, hG_iff, _⟩ | ⟨hP3, hb_inj, hG_iff, c_a, c_b, hcab, hpen_eq⟩ |
     ⟨hP3, hpen0, c0, c_free, hc0f, hwc0, hb_ne_cf, hPc0_le2, hb_inj, hG_iff_ncf, hwc0_iff, hcf_d3, hboost⟩
 ·
   have hgfree : ∀ v ∈ Act, (G.filter fun c => v ∉ mkU L c3 c).card = G.card - (if bcol v ∈ G then 1 else 0) := fun v hvA => by
     have hfeq : G.filter (fun c => v ∉ mkU L c3 c) = G.erase (bcol v) := by
       ext c; simp only [mem_filter, mem_erase]
       exact ⟨fun ⟨hcG, hvU⟩ => ⟨fun h => hvU ((hG_iff c (mem_filter.mp hcG).2 v (mem_filter.mp hvA).1).mpr h), hcG⟩,
         fun ⟨hne, hcG⟩ => ⟨hcG, fun hvU => hne ((hG_iff c (mem_filter.mp hcG).2 v (mem_filter.mp hvA).1).mp hvU)⟩⟩
     rw [hfeq]; by_cases hm : bcol v ∈ G
     · rw [card_erase_of_mem hm, if_pos hm]
     · rw [erase_eq_of_notMem hm, if_neg hm, Nat.sub_zero]
   rcases hs23 with hG2 | hG3
   · have hM5 := (hM_eq5 hG2).1
     let AinG := Act.filter fun v => bcol v ∈ G
     have hAinG_le2 : AinG.card ≤ 2 := by
       have hsub : AinG.image bcol ⊆ G := fun c hc => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hc; exact (mem_filter.mp hv).2
       have hinj : AinG.card = (AinG.image bcol).card := (card_image_of_injOn fun u hu v hv h => by
         by_contra hne; exact hb_inj u (mem_filter.mp (mem_filter.mp (mem_coe.mp hu)).1).1
           v (mem_filter.mp (mem_filter.mp (mem_coe.mp hv)).1).1 hne h).symm
       rw [hinj]; exact (card_le_card hsub).trans (by omega)
     by_cases hle1 : AinG.card ≤ 1
     · obtain ⟨x0, hx0A, hx0_all⟩ : ∃ x0 ∈ Act, ∀ v ∈ AinG, v = x0 := by
         by_cases he : AinG = ∅
         · obtain ⟨x0, hx0A⟩ := hAct_ne; exact ⟨x0, hx0A, fun v hv => by rw [he] at hv; exact absurd hv (notMem_empty _)⟩
         · obtain ⟨x0, hx0eq⟩ := card_eq_one.mp (show AinG.card = 1 by
             have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
           exact ⟨x0, (mem_filter.mp (hx0eq ▸ mem_singleton_self x0)).1, fun v hv => mem_singleton.mp (hx0eq ▸ hv)⟩
       exact hsolve_r0 x0 (mem_filter.mp hx0A).1 (fun v hvA => by
         rw [hgfree v hvA, hG2]; by_cases hm : bcol v ∈ G
         · rw [if_pos hm, if_pos (hx0_all v (mem_filter.mpr ⟨hvA, hm⟩))]
         · rw [if_neg hm]; split_ifs <;> omega) (hcapG_pen0 hpen0 x0)
     · obtain ⟨u0, u1, h01, hAeq⟩ := card_eq_two.mp (show AinG.card = 2 by omega)
       have hu0m := mem_filter.mp (hAeq ▸ mem_insert_self u0 {u1})
       have hu1m := mem_filter.mp (hAeq ▸ mem_insert_of_mem (mem_singleton_self u1))
       obtain ⟨m0, hm0⟩ := card_pos.mp (show 0 < (M.filter fun c => u0 ∉ mkU L c3 c).card by
         have hsp := card_sdiff_add_card_inter M (univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c)
         have hfeq : M \ (univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c) = M.filter fun c => u0 ∉ mkU L c3 c := by
           ext c; simp only [mem_sdiff, mem_filter, mem_univ, true_and]
         have hle2 : (M ∩ univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c).card ≤ 1 + mkD3 L u0 :=
           (card_le_card inter_subset_right).trans (hforb_cnt u0 (mem_filter.mp hu0m.1).1)
         rw [hAct_n0 u0 hu0m.1] at hle2; rw [hfeq, hM5] at hsp; omega)
       obtain ⟨hm0M, hu0m0⟩ := mem_filter.mp hm0
       exact hsolve_r1 u1 (mem_filter.mp hu1m.1).1 u0 hu0m.1 m0 hm0M hu0m0 (hpen0 u0 (mem_filter.mp hu0m.1).1 m0)
         (fun v hvA => by
           rw [hgfree v hvA, hG2]; by_cases hm : bcol v ∈ G
           · rw [if_pos hm]
             have hv' : v ∈ ({u0, u1} : Block13) := hAeq ▸ mem_filter.mpr ⟨hvA, hm⟩
             rcases mem_insert.mp hv' with rfl | h1
             · rw [if_pos rfl, if_neg h01]
             · rw [mem_singleton.mp h1, if_pos rfl]; omega
           · rw [if_neg hm]; split_ifs <;> omega) (hcapG_pen0 hpen0 u1)
   · obtain ⟨x0, hx0A⟩ := hAct_ne
     exact hsolve_r0 x0 (mem_filter.mp hx0A).1 (fun v hvA => by
       rw [hgfree v hvA, hG3]; split_ifs <;> omega) (hcapG_pen0 hpen0 x0)
 ·
   have hgfree : ∀ v ∈ Act, (G.filter fun c => v ∉ mkU L c3 c).card = G.card - (if bcol v ∈ G then 1 else 0) := fun v hvA => by
     have hfeq : G.filter (fun c => v ∉ mkU L c3 c) = G.erase (bcol v) := by
       ext c; simp only [mem_filter, mem_erase]
       exact ⟨fun ⟨hcG, hvU⟩ => ⟨fun h => hvU ((hG_iff c (mem_filter.mp hcG).2 v (mem_filter.mp hvA).1).mpr h), hcG⟩,
         fun ⟨hne, hcG⟩ => ⟨hcG, fun hvU => hne ((hG_iff c (mem_filter.mp hcG).2 v (mem_filter.mp hvA).1).mp hvU)⟩⟩
     rw [hfeq]; by_cases hm : bcol v ∈ G
     · rw [card_erase_of_mem hm, if_pos hm]
     · rw [erase_eq_of_notMem hm, if_neg hm, Nat.sub_zero]
   have hcapG_40a : ∀ x0 : Fin 13,
       (∀ v ∈ Act, ∀ c ∈ G, pen v c = 1 → (∀ u ∈ Act, bcol u ≠ c) → v = x0) →
       ∀ c ∈ G, ∀ v ∈ Act, v ∉ mkU L c3 c →
         (Act.filter fun u => u ∉ mkU L c3 c).card + (if v = x0 then 0 else 1) ≤ (mkRv L v \ mkU L c3 c).card :=
     fun x0 hx0p c hcG v hvA hvU => by
       have hav := hav_lb v (mem_filter.mp hvA).1 c hvU
       rw [hAct_n0 v hvA, (mem_filter.mp hcG).2] at hav
       have hle3 : (Act.filter fun u => u ∉ mkU L c3 c).card ≤ 3 := (card_le_card (filter_subset _ _)).trans hAct_le3
       have hp1 : pen v c ≤ 1 := by rw [hpen_eq v (mem_filter.mp hvA).1 c]; split_ifs <;> omega
       by_cases hp : pen v c = 0
       · split_ifs <;> omega
       · have hp_eq : pen v c = 1 := by omega
         by_cases hhit : ∃ u ∈ Act, bcol u = c
         · obtain ⟨u, huA, hbu⟩ := hhit
           have huU : u ∈ mkU L c3 c := hbu ▸ hbcol_mem u (mem_filter.mp huA).1
           have hle2 : (Act.filter fun y => y ∉ mkU L c3 c).card ≤ 2 := by
             have hsub : Act.filter (fun y => y ∉ mkU L c3 c) ⊆ Act.erase u := fun y hy =>
               mem_erase.mpr ⟨fun h => (mem_filter.mp hy).2 (h ▸ huU), (mem_filter.mp hy).1⟩
             exact (card_le_card hsub).trans (by rw [card_erase_of_mem huA]; omega)
           split_ifs <;> omega
         · push Not at hhit
           rw [if_pos (hx0p v hvA c hcG hp_eq hhit)]; omega
   have hvp_uniq : ∀ v1 ∈ Act, ∀ v2 ∈ Act,
       (∃ c ∈ G, pen v1 c = 1 ∧ ∀ u ∈ Act, bcol u ≠ c) →
       (∃ c ∈ G, pen v2 c = 1 ∧ ∀ u ∈ Act, bcol u ≠ c) → v1 = v2 := by
     rintro v1 hv1 v2 hv2 ⟨c1, _, hp1, hno1⟩ ⟨c2, _, hp2, hno2⟩
     rw [hpen_eq v1 (mem_filter.mp hv1).1 c1] at hp1
     rw [hpen_eq v2 (mem_filter.mp hv2).1 c2] at hp2
     have h1 : (bcol v1 = c_a ∧ c1 = c_b) ∨ (bcol v1 = c_b ∧ c1 = c_a) := by by_contra h; rw [if_neg h] at hp1; omega
     have h2 : (bcol v2 = c_a ∧ c2 = c_b) ∨ (bcol v2 = c_b ∧ c2 = c_a) := by by_contra h; rw [if_neg h] at hp2; omega
     by_contra hne
     have hbn : bcol v1 ≠ bcol v2 := hb_inj v1 (mem_filter.mp hv1).1 v2 (mem_filter.mp hv2).1 hne
     rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
     · exact hbn (ha1.trans ha2.symm)
     · exact hno1 v2 hv2 (hb2.trans hb1.symm)
     · exact hno2 v1 hv1 (hb1.trans hb2.symm)
     · exact hbn (hb1.trans hb2.symm)
   have hfind_m0 : G.card = 2 → ∀ u0 ∈ Act, ∃ m0 ∈ M, u0 ∉ mkU L c3 m0 ∧ pen u0 m0 = 0 := fun hG2 u0 hu0A => by
     have hM5 := (hM_eq5 hG2).1
     let Pen1 := univ.filter fun c : Fin 7 => pen u0 c = 1
     have hPen1_le1 : Pen1.card ≤ 1 := by
       by_cases ha : bcol u0 = c_a
       · refine (card_le_card (t := {c_b}) fun c hc => mem_singleton.mpr ?_).trans (by rw [card_singleton])
         have h := (mem_filter.mp hc).2; rw [hpen_eq u0 (mem_filter.mp hu0A).1 c] at h
         have h0 : (bcol u0 = c_a ∧ c = c_b) ∨ (bcol u0 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at h; omega
         rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2; exact absurd (ha.symm.trans h1) hcab
       · by_cases hb : bcol u0 = c_b
         · refine (card_le_card (t := {c_a}) fun c hc => mem_singleton.mpr ?_).trans (by rw [card_singleton])
           have h := (mem_filter.mp hc).2; rw [hpen_eq u0 (mem_filter.mp hu0A).1 c] at h
           have h0 : (bcol u0 = c_a ∧ c = c_b) ∨ (bcol u0 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at h; omega
           rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩; exact absurd h1 ha; exact h2
         · have he : Pen1 = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
             have h := (mem_filter.mp hc).2; rw [hpen_eq u0 (mem_filter.mp hu0A).1 c] at h
             have h0 : (bcol u0 = c_a ∧ c = c_b) ∨ (bcol u0 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at h; omega
             rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha h1; exact hb h1
           rw [he, card_empty]; omega
     let Good := M \ ((univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c) ∪ Pen1)
     have hpos : 0 < Good.card := by
       have hsp := card_sdiff_add_card_inter M ((univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c) ∪ Pen1)
       have hle : (M ∩ ((univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c) ∪ Pen1)).card ≤
           (univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c).card + Pen1.card :=
         (card_le_card inter_subset_right).trans (card_union_le _ _)
       have hfc := hforb_cnt u0 (mem_filter.mp hu0A).1; rw [hAct_n0 u0 hu0A] at hfc; rw [hM5] at hsp
       change Good.card + (M ∩ ((univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c) ∪ Pen1)).card = 5 at hsp; omega
     obtain ⟨m0, hm0⟩ := card_pos.mp hpos
     obtain ⟨hm0M, hm0not⟩ := mem_sdiff.mp hm0
     refine ⟨m0, hm0M, fun hu0U => hm0not (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hu0U⟩)), ?_⟩
     have hp1 : pen u0 m0 ≤ 1 := by rw [hpen_eq u0 (mem_filter.mp hu0A).1 m0]; split_ifs <;> omega
     by_contra hne0; exact hm0not (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
   rcases hs23 with hG2 | hG3
   · let AinG := Act.filter fun v => bcol v ∈ G
     have hAinG_le2 : AinG.card ≤ 2 := by
       have hsub : AinG.image bcol ⊆ G := fun c hc => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hc; exact (mem_filter.mp hv).2
       have hinj : AinG.card = (AinG.image bcol).card := (card_image_of_injOn fun u hu v hv h => by
         by_contra hne; exact hb_inj u (mem_filter.mp (mem_filter.mp (mem_coe.mp hu)).1).1
           v (mem_filter.mp (mem_filter.mp (mem_coe.mp hv)).1).1 hne h).symm
       rw [hinj]; exact (card_le_card hsub).trans (by omega)
     by_cases hvp : ∃ vp ∈ Act, ∃ c ∈ G, pen vp c = 1 ∧ ∀ u ∈ Act, bcol u ≠ c
     · obtain ⟨vp, hvpA, cg, hcgG, hpcg, hno_cg⟩ := hvp
       have hAinG_le1 : AinG.card ≤ 1 := by
         have hsub : AinG.image bcol ⊆ G.erase cg := fun c hc => by
           obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
           exact mem_erase.mpr ⟨hno_cg v (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
         have hinj : AinG.card = (AinG.image bcol).card := (card_image_of_injOn fun u hu v hv h => by
           by_contra hne; exact hb_inj u (mem_filter.mp (mem_filter.mp (mem_coe.mp hu)).1).1
             v (mem_filter.mp (mem_filter.mp (mem_coe.mp hv)).1).1 hne h).symm
         rw [hinj]; exact (card_le_card hsub).trans (by rw [card_erase_of_mem hcgG, hG2])
       by_cases he : AinG = ∅
       · exact hsolve_r0 vp (mem_filter.mp hvpA).1 (fun v hvA => by
           rw [hgfree v hvA, hG2]
           have hnot : bcol v ∉ G := fun hm => by have : v ∈ AinG := mem_filter.mpr ⟨hvA, hm⟩; rw [he] at this; exact notMem_empty _ this
           rw [if_neg hnot]; split_ifs <;> omega)
           (hcapG_40a vp fun v hvA c hcG hp hno => hvp_uniq v hvA vp hvpA ⟨c, hcG, hp, hno⟩ ⟨cg, hcgG, hpcg, hno_cg⟩)
       · obtain ⟨u0, hu0eq⟩ := card_eq_one.mp (show AinG.card = 1 by
           have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
         have hu0m := mem_filter.mp (hu0eq ▸ mem_singleton_self u0)
         obtain ⟨m0, hm0M, hu0m0, hpen0⟩ := hfind_m0 hG2 u0 hu0m.1
         exact hsolve_r1 vp (mem_filter.mp hvpA).1 u0 hu0m.1 m0 hm0M hu0m0 hpen0 (fun v hvA => by
           rw [hgfree v hvA, hG2]; by_cases hm : bcol v ∈ G
           · have hv0 : v = u0 := mem_singleton.mp (hu0eq ▸ mem_filter.mpr ⟨hvA, hm⟩)
             rw [if_pos hm, if_pos hv0]; split_ifs <;> omega
           · rw [if_neg hm]; split_ifs <;> omega)
           (hcapG_40a vp fun v hvA c hcG hp hno => hvp_uniq v hvA vp hvpA ⟨c, hcG, hp, hno⟩ ⟨cg, hcgG, hpcg, hno_cg⟩)
     · push Not at hvp
       have hcap_any : ∀ x0 : Fin 13, ∀ c ∈ G, ∀ v ∈ Act, v ∉ mkU L c3 c →
           (Act.filter fun u => u ∉ mkU L c3 c).card + (if v = x0 then 0 else 1) ≤ (mkRv L v \ mkU L c3 c).card :=
         fun x0 => hcapG_40a x0 fun v hvA c hcG hp hno => absurd (hvp v hvA c hcG hp) (by push Not; exact hno)
       by_cases hle1 : AinG.card ≤ 1
       · obtain ⟨x0, hx0A, hx0_all⟩ : ∃ x0 ∈ Act, ∀ v ∈ AinG, v = x0 := by
           by_cases he : AinG = ∅
           · obtain ⟨x0, hx0A⟩ := hAct_ne; exact ⟨x0, hx0A, fun v hv => by rw [he] at hv; exact absurd hv (notMem_empty _)⟩
           · obtain ⟨x0, hx0eq⟩ := card_eq_one.mp (show AinG.card = 1 by
               have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
             exact ⟨x0, (mem_filter.mp (hx0eq ▸ mem_singleton_self x0)).1, fun v hv => mem_singleton.mp (hx0eq ▸ hv)⟩
         exact hsolve_r0 x0 (mem_filter.mp hx0A).1 (fun v hvA => by
           rw [hgfree v hvA, hG2]; by_cases hm : bcol v ∈ G
           · rw [if_pos hm, if_pos (hx0_all v (mem_filter.mpr ⟨hvA, hm⟩))]
           · rw [if_neg hm]; split_ifs <;> omega) (hcap_any x0)
       · obtain ⟨u0, u1, h01, hAeq⟩ := card_eq_two.mp (show AinG.card = 2 by omega)
         have hu0m := mem_filter.mp (hAeq ▸ mem_insert_self u0 {u1})
         have hu1m := mem_filter.mp (hAeq ▸ mem_insert_of_mem (mem_singleton_self u1))
         obtain ⟨m0, hm0M, hu0m0, hpen0⟩ := hfind_m0 hG2 u0 hu0m.1
         exact hsolve_r1 u1 (mem_filter.mp hu1m.1).1 u0 hu0m.1 m0 hm0M hu0m0 hpen0 (fun v hvA => by
           rw [hgfree v hvA, hG2]; by_cases hm : bcol v ∈ G
           · rw [if_pos hm]
             have hv' : v ∈ ({u0, u1} : Block13) := hAeq ▸ mem_filter.mpr ⟨hvA, hm⟩
             rcases mem_insert.mp hv' with rfl | h1
             · rw [if_pos rfl, if_neg h01]
             · rw [mem_singleton.mp h1, if_pos rfl]; omega
           · rw [if_neg hm]; split_ifs <;> omega) (hcap_any u1)
   ·
     by_cases hvp : ∃ vp ∈ Act, ∃ c ∈ G, pen vp c = 1 ∧ ∀ u ∈ Act, bcol u ≠ c
     · obtain ⟨vp, hvpA, cg, hcgG, hpcg, hno_cg⟩ := hvp
       exact hsolve_r0 vp (mem_filter.mp hvpA).1 (fun v hvA => by rw [hgfree v hvA, hG3]; split_ifs <;> omega)
         (hcapG_40a vp fun v hvA c hcG hp hno => hvp_uniq v hvA vp hvpA ⟨c, hcG, hp, hno⟩ ⟨cg, hcgG, hpcg, hno_cg⟩)
     · push Not at hvp
       obtain ⟨x0, hx0A⟩ := hAct_ne
       exact hsolve_r0 x0 (mem_filter.mp hx0A).1 (fun v hvA => by rw [hgfree v hvA, hG3]; split_ifs <;> omega)
         (hcapG_40a x0 fun v hvA c hcG hp hno => absurd (hvp v hvA c hcG hp) (by push Not; exact hno))
 ·
   have hb_inj_G : ∀ u ∈ Act, ∀ v ∈ Act, u ≠ v → bcol u ∈ G → bcol u ≠ bcol v := fun u hu v hv huv huG heq => by
     have h1 := hb_inj u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 huv heq
     rw [h1] at huG; have := (mem_filter.mp huG).2; omega
   by_cases hcfG : c_free ∈ G
   ·
     have hwcf : w c_free = 0 := (mem_filter.mp hcfG).2
     have hgfree_40b : ∀ v ∈ Act,
         (G.filter fun c => v ∉ mkU L c3 c).card =
           G.card - (if v ∈ mkU L c3 c_free then 1 else 0) - (if bcol v ∈ G then 1 else 0) := fun v hvA => by
       have hbn : bcol v ≠ c_free := hb_ne_cf v (mem_filter.mp hvA).1
       have hfeq : G.filter (fun c => v ∉ mkU L c3 c) =
           (if v ∈ mkU L c3 c_free then G.erase c_free else G).erase (bcol v) := by
         ext c; simp only [mem_filter, mem_erase]
         by_cases hcfv : v ∈ mkU L c3 c_free
         · rw [if_pos hcfv]; simp only [mem_erase]; constructor
           · rintro ⟨hcG, hvU⟩
             refine ⟨fun h => hvU (h ▸ hbcol_mem v (mem_filter.mp hvA).1), fun h => hvU (h ▸ hcfv), hcG⟩
           · rintro ⟨hne1, hne2, hcG⟩
             exact ⟨hcG, fun hvU => hne1 ((hG_iff_ncf c (mem_filter.mp hcG).2 hne2 v (mem_filter.mp hvA).1).mp hvU)⟩
         · rw [if_neg hcfv]; constructor
           · rintro ⟨hcG, hvU⟩
             exact ⟨fun h => hvU (h ▸ hbcol_mem v (mem_filter.mp hvA).1), hcG⟩
           · rintro ⟨hne1, hcG⟩
             refine ⟨hcG, fun hvU => ?_⟩
             by_cases hccf : c = c_free
             · exact hcfv (hccf ▸ hvU)
             · exact hne1 ((hG_iff_ncf c (mem_filter.mp hcG).2 hccf v (mem_filter.mp hvA).1).mp hvU)
       rw [hfeq]; by_cases hcfv : v ∈ mkU L c3 c_free <;> by_cases hbvG : bcol v ∈ G
       · rw [if_pos hcfv, if_pos hcfv, if_pos hbvG, card_erase_of_mem (mem_erase.mpr ⟨hbn, hbvG⟩), card_erase_of_mem hcfG]
       · rw [if_pos hcfv, if_pos hcfv, if_neg hbvG, erase_eq_of_notMem (fun h => hbvG (mem_erase.mp h).2), card_erase_of_mem hcfG]; omega
       · rw [if_neg hcfv, if_neg hcfv, if_pos hbvG, card_erase_of_mem hbvG]; omega
       · rw [if_neg hcfv, if_neg hcfv, if_neg hbvG, erase_eq_of_notMem hbvG]; omega
     rcases hs23 with hG2 | hG3
     ·
       obtain ⟨hM5, hw_outG⟩ := hM_eq5 hG2
       obtain ⟨g1, hg1eq⟩ := card_eq_one.mp (show (G.erase c_free).card = 1 by rw [card_erase_of_mem hcfG, hG2])
       have hg1m := mem_erase.mp (hg1eq ▸ mem_singleton_self g1)
       have hG_eq : G = {c_free, g1} := by rw [← insert_erase hcfG, hg1eq]
       have hg1_ne_c0 : g1 ≠ c0 := fun h => by have := (mem_filter.mp hg1m.2).2; rw [h] at this; omega
       have hwc0_1 : w c0 = 1 := hw_outG c0 (fun hm => by have := (mem_filter.mp hm).2; omega)
       let Act_cf := Act.filter fun v => v ∈ mkU L c3 c_free
       by_cases htight : Act_cf.card = 3
       ·
         change P.card = 3 at hP3
         have hcf_leA : Act_cf.card ≤ Act.card := card_le_card (filter_subset _ _)
         have hAct_eq_P : Act = P := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
         have hActcf_eq_P : Act_cf = P := eq_of_subset_of_card_le ((filter_subset _ _).trans (filter_subset _ _)) (by omega)
         have hallP : ∀ v ∈ P, v ∈ mkU L c3 c_free ∧ mkD3 L v = 1 := fun v hv =>
           ⟨(mem_filter.mp (hActcf_eq_P.symm ▸ hv)).2, hAct_n0 v (hAct_eq_P.symm ▸ hv)⟩
         obtain ⟨g1', hg1'f, hwg1', hG_iff', hbc0, hbbu, hbk2_both⟩ := hboost hwcf hG2 hallP
         exact precover_P_ge_3_tight40b L hsize hlin hcov hb4 c3 hP_d4 hP3 w bcol hsum_w hforb_cnt hbcol_mem
           (fun v hv c hvU => by have := hav_lb v hv c hvU; rw [hpen0 v hv c] at this; simpa using this)
           c0 c_free g1' hc0f hg1'f hwc0 hwcf hwg1' hG_iff' hb_ne_cf hPc0_le2 hb_inj hallP hbc0 hbbu
           (fun v0 v1 v2 h1 h2 h3 h4 h5 h6 h7 => (hbk2_both v0 v1 v2 h1 h2 h3 h4 h5 h6 h7).1)
       · have hcf_leA : Act_cf.card ≤ Act.card := card_le_card (filter_subset _ _)
         have hActcf_le2 : Act_cf.card ≤ 2 := by omega
         have hforb_cf : ∀ v ∈ Act_cf, ∀ c : Fin 7, c ≠ bcol v → c ≠ c_free → v ∉ mkU L c3 c := fun v hv c h1 h2 hvU => by
           have hvA := (mem_filter.mp hv).1; have hvP := (mem_filter.mp hvA).1
           have h3 : 3 ≤ (univ.filter fun x : Fin 7 => v ∈ mkU L c3 x).card := by
             have hsub : ({c, bcol v, c_free} : Finset (Fin 7)) ⊆ univ.filter fun x => v ∈ mkU L c3 x := by
               intro x hx; rcases mem_insert.mp hx with rfl | hx'
               · exact mem_filter.mpr ⟨mem_univ _, hvU⟩
               · rcases mem_insert.mp hx' with rfl | hx''
                 · exact mem_filter.mpr ⟨mem_univ _, hbcol_mem v hvP⟩
                 · rw [mem_singleton.mp hx'']; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
             have hc3 : ({c, bcol v, c_free} : Finset (Fin 7)).card = 3 := by
               rw [card_insert_of_notMem (by simp [h1, h2]), card_pair (hb_ne_cf v hvP)]
             exact hc3 ▸ card_le_card hsub
           have := hforb_cnt v hvP; rw [hAct_n0 v hvA] at this; omega
         by_cases hug : ∃ ug ∈ Act_cf, bcol ug = g1
         · obtain ⟨ug, hug_cf, hbug⟩ := hug
           have hugA := (mem_filter.mp hug_cf).1
           have hoth_neg1 : ∀ v ∈ Act, v ≠ ug → bcol v ≠ g1 := fun v hvA hne h =>
             hb_inj_G ug hugA v hvA hne.symm (hbug ▸ hg1m.2) (hbug.trans h.symm)
           by_cases hcf1 : Act_cf.card = 1
           · obtain ⟨m0, hm0M⟩ := card_pos.mp (show 0 < M.card by omega)
             have hm0_ne : m0 ≠ g1 ∧ m0 ≠ c_free := ⟨fun h => by have := (mem_filter.mp hm0M).2; have := (mem_filter.mp hg1m.2).2; rw [h] at *; omega,
               fun h => by have := (mem_filter.mp hm0M).2; rw [h] at *; omega⟩
             exact hsolve_r1 ug (mem_filter.mp hugA).1 ug hugA m0 hm0M (hforb_cf ug hug_cf m0 (hbug.symm ▸ hm0_ne.1) hm0_ne.2)
               (hpen0 ug (mem_filter.mp hugA).1 m0)
               (fun v hvA => by
                 rw [hgfree_40b v hvA, hG2]; by_cases hvu : v = ug
                 · rw [if_pos hvu, if_pos hvu, hvu, if_pos (mem_filter.mp hug_cf).2, if_pos (hbug ▸ hg1m.2)]
                 · have hnotcf : v ∉ mkU L c3 c_free := fun h => hvu (by
                     have heq := Finset.eq_singleton_iff_unique_mem.mpr ⟨hug_cf, fun x hx => by
                       obtain ⟨a, ha⟩ := card_eq_one.mp hcf1
                       exact (mem_singleton.mp (ha ▸ hx)).trans (mem_singleton.mp (ha ▸ hug_cf)).symm⟩
                     exact mem_singleton.mp (heq ▸ mem_filter.mpr ⟨hvA, h⟩))
                   have hnotG : bcol v ∉ G := fun h => by
                     rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
                     · exact hb_ne_cf v (mem_filter.mp hvA).1 h1
                     · exact hoth_neg1 v hvA hvu (mem_singleton.mp h2)
                   rw [if_neg hvu, if_neg hvu, if_neg hnotcf, if_neg hnotG]) (hcapG_pen0 hpen0 ug)
           · obtain ⟨a, b, hab, hcf2⟩ := card_eq_two.mp (show Act_cf.card = 2 by
               have := card_pos.mpr ⟨ug, hug_cf⟩; omega)
             obtain ⟨u1, hu1_cf, hu1_ne, hcf_eq⟩ : ∃ u1 ∈ Act_cf, u1 ≠ ug ∧ Act_cf = {ug, u1} := by
               have hm : ug ∈ ({a, b} : Block13) := hcf2 ▸ hug_cf
               rcases mem_insert.mp hm with h1 | h1
               · exact ⟨b, hcf2.symm ▸ mem_insert_of_mem (mem_singleton_self b), fun heq => hab (h1.symm.trans heq.symm), h1 ▸ hcf2⟩
               · have hbe : ug = b := mem_singleton.mp h1
                 exact ⟨a, hcf2.symm ▸ mem_insert_self a {b}, fun heq => hab (heq.trans hbe), by rw [hcf2, hbe]; exact pair_comm a b⟩
             have hu1A := (mem_filter.mp hu1_cf).1
             have hbu1_notG : bcol u1 ∉ G := fun h => by
               rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
               · exact hb_ne_cf u1 (mem_filter.mp hu1A).1 h1
               · exact hoth_neg1 u1 hu1A hu1_ne (mem_singleton.mp h2)
             have hbu1M : bcol u1 ∈ M := mem_filter.mpr ⟨mem_univ _, hw_outG (bcol u1) hbu1_notG⟩
             obtain ⟨m1, hm1⟩ := card_pos.mp (show 0 < (M.erase (bcol u1)).card by rw [card_erase_of_mem hbu1M, hM5]; omega)
             obtain ⟨hm1_ne, hm1M⟩ := mem_erase.mp hm1
             have hm1_ncf : m1 ≠ c_free := fun h => by have := (mem_filter.mp hm1M).2; rw [h] at this; omega
             exact hsolve_r2 ug (mem_filter.mp hugA).1 ug hugA u1 hu1A (bcol u1) hbu1M m1 hm1M hm1_ne.symm
               (hforb_cf ug hug_cf (bcol u1) (hbug.symm ▸ (hoth_neg1 u1 hu1A hu1_ne)) (hb_ne_cf u1 (mem_filter.mp hu1A).1))
               (hforb_cf u1 hu1_cf m1 hm1_ne hm1_ncf) (hbcol_mem u1 (mem_filter.mp hu1A).1)
               (hpen0 ug (mem_filter.mp hugA).1 _) (hpen0 u1 (mem_filter.mp hu1A).1 _)
               (fun v hvA => by
                 rw [hgfree_40b v hvA, hG2]; by_cases hvu : v = ug
                 · rw [if_pos hvu, if_pos hvu, hvu, if_pos (mem_filter.mp hug_cf).2, hbug, if_pos hg1m.2]; omega
                 · by_cases hv1 : v = u1
                   · rw [if_neg hvu, if_neg hvu, if_pos hv1, hv1, if_pos (mem_filter.mp hu1_cf).2, if_neg hbu1_notG]
                   · have hnotcf : v ∉ mkU L c3 c_free := fun h => by
                       have hm' : v ∈ ({ug, u1} : Block13) := hcf_eq ▸ mem_filter.mpr ⟨hvA, h⟩
                       rcases mem_insert.mp hm' with h1 | h2; exact hvu h1; exact hv1 (mem_singleton.mp h2)
                     have hnotG : bcol v ∉ G := fun h => by
                       rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
                       · exact hb_ne_cf v (mem_filter.mp hvA).1 h1
                       · exact hoth_neg1 v hvA hvu (mem_singleton.mp h2)
                     rw [if_neg hvu, if_neg hvu, if_neg hv1, if_neg hnotcf, if_neg hnotG]) (hcapG_pen0 hpen0 ug)
         ·
           push Not at hug
           let Bad := Act.filter fun v => (G.filter fun c => v ∉ mkU L c3 c).card ≤ 1
           have hgfree_ge1 : ∀ v ∈ Act, 1 ≤ (G.filter fun c => v ∉ mkU L c3 c).card := fun v hvA => by
             rw [hgfree_40b v hvA, hG2]; by_cases hcfv : v ∈ mkU L c3 c_free
             · have hnotG : bcol v ∉ G := fun h => by
                 rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
                 · exact hb_ne_cf v (mem_filter.mp hvA).1 h1
                 · exact hug v (mem_filter.mpr ⟨hvA, hcfv⟩) (mem_singleton.mp h2)
               rw [if_pos hcfv, if_neg hnotG]
             · rw [if_neg hcfv]; split_ifs <;> omega
           by_cases hBad1 : Bad.card ≤ 1
           · obtain ⟨x0, hx0A, hx0_all⟩ : ∃ x0 ∈ Act, ∀ v ∈ Bad, v = x0 := by
               by_cases he : Bad = ∅
               · obtain ⟨x0, hx0A⟩ := hAct_ne; exact ⟨x0, hx0A, fun v hv => by rw [he] at hv; exact absurd hv (notMem_empty _)⟩
               · obtain ⟨x0, hx0eq⟩ := card_eq_one.mp (show Bad.card = 1 by
                   have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
                 exact ⟨x0, (mem_filter.mp (hx0eq ▸ mem_singleton_self x0)).1, fun v hv => mem_singleton.mp (hx0eq ▸ hv)⟩
             exact hsolve_r0 x0 (mem_filter.mp hx0A).1 (fun v hvA => by
               have h1 := hgfree_ge1 v hvA; by_cases hle : (G.filter fun c => v ∉ mkU L c3 c).card ≤ 1
               · rw [if_pos (hx0_all v (mem_filter.mpr ⟨hvA, hle⟩))]; omega
               · split_ifs <;> omega) (hcapG_pen0 hpen0 x0)
           · by_cases hBad2 : Bad.card = 2
             · obtain ⟨u0, u1, h01, hBeq⟩ := card_eq_two.mp hBad2
               have hu0m := mem_filter.mp (hBeq ▸ mem_insert_self u0 {u1})
               have hu1m := mem_filter.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self u1))
               obtain ⟨m0, hm0⟩ := card_pos.mp (show 0 < (M.filter fun c => u0 ∉ mkU L c3 c).card by
                 have hsp := card_sdiff_add_card_inter M (univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c)
                 have hfeq : M \ (univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c) = M.filter fun c => u0 ∉ mkU L c3 c := by
                   ext c; simp only [mem_sdiff, mem_filter, mem_univ, true_and]
                 have hle2 : (M ∩ univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c).card ≤ 1 + mkD3 L u0 :=
           (card_le_card inter_subset_right).trans (hforb_cnt u0 (mem_filter.mp hu0m.1).1)
                 rw [hAct_n0 u0 hu0m.1] at hle2; rw [hfeq, hM5] at hsp; omega)
               obtain ⟨hm0M, hu0m0⟩ := mem_filter.mp hm0
               exact hsolve_r1 u1 (mem_filter.mp hu1m.1).1 u0 hu0m.1 m0 hm0M hu0m0 (hpen0 u0 (mem_filter.mp hu0m.1).1 m0)
                 (fun v hvA => by
                   have h1 := hgfree_ge1 v hvA; by_cases hle : (G.filter fun c => v ∉ mkU L c3 c).card ≤ 1
                   · have hm' : v ∈ ({u0, u1} : Block13) := hBeq ▸ mem_filter.mpr ⟨hvA, hle⟩
                     rcases mem_insert.mp hm' with hve | h2
                     · rw [hve] at h1 ⊢; rw [if_neg h01, if_pos rfl]; omega
                     · rw [mem_singleton.mp h2] at h1 ⊢; rw [if_pos rfl]; omega
                   · split_ifs <;> omega) (hcapG_pen0 hpen0 u1)
             ·
               have hBad_leA : Bad.card ≤ Act.card := card_le_card (filter_subset _ _)
               have hBad3 : Bad.card = 3 := by omega
               have hBad_eq : Bad = Act := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
               have hAct3 : Act.card = 3 := by omega
               have hcf2 : Act_cf.card = 2 := by
                 have hsub1 : (Act \ Act_cf).card ≤ 1 := by
                   by_contra hgt; push Not at hgt
                   obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hgt
                   have hba : bcol a = g1 := by
                     have haB := (mem_filter.mp (hBad_eq.symm ▸ (mem_sdiff.mp ha).1)).2
                     rw [hgfree_40b a (mem_sdiff.mp ha).1, hG2, if_neg (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩))] at haB
                     have haG : bcol a ∈ G := by by_contra h; rw [if_neg h] at haB; omega
                     rw [hG_eq] at haG; rcases mem_insert.mp haG with h1 | h2
                     · exact absurd h1 (hb_ne_cf a (mem_filter.mp (mem_sdiff.mp ha).1).1)
                     · exact mem_singleton.mp h2
                   have hbb : bcol b = g1 := by
                     have hbB := (mem_filter.mp (hBad_eq.symm ▸ (mem_sdiff.mp hb).1)).2
                     rw [hgfree_40b b (mem_sdiff.mp hb).1, hG2, if_neg (fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩))] at hbB
                     have hbG : bcol b ∈ G := by by_contra h; rw [if_neg h] at hbB; omega
                     rw [hG_eq] at hbG; rcases mem_insert.mp hbG with h1 | h2
                     · exact absurd h1 (hb_ne_cf b (mem_filter.mp (mem_sdiff.mp hb).1).1)
                     · exact mem_singleton.mp h2
                   exact hb_inj_G a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab (hba ▸ hg1m.2) (hba.trans hbb.symm)
                 have hsp := card_sdiff_add_card_inter Act Act_cf
                 rw [inter_eq_right.mpr (filter_subset _ _)] at hsp
                 change (Act \ Act_cf).card + Act_cf.card = Act.card at hsp; omega
               obtain ⟨u1, u2, h12, hcf_eq⟩ := card_eq_two.mp hcf2
               have hu1_cf : u1 ∈ Act_cf := hcf_eq ▸ mem_insert_self u1 {u2}
               have hu2_cf : u2 ∈ Act_cf := hcf_eq ▸ mem_insert_of_mem (mem_singleton_self u2)
               have hu1A := (mem_filter.mp hu1_cf).1; have hu2A := (mem_filter.mp hu2_cf).1
               have hdiff1 : (Act \ Act_cf).card = 1 := by
                 have hsp := card_sdiff_add_card_inter Act Act_cf
                 rw [inter_eq_right.mpr (filter_subset _ _)] at hsp
                 change (Act \ Act_cf).card + Act_cf.card = Act.card at hsp; omega
               obtain ⟨u0, hu0eq⟩ := card_eq_one.mp hdiff1
               have hu0d := mem_sdiff.mp (hu0eq ▸ mem_singleton_self u0)
               have hu0A := hu0d.1
               have h01 : u0 ≠ u1 := fun h => hu0d.2 (h ▸ hu1_cf)
               have h02 : u0 ≠ u2 := fun h => hu0d.2 (h ▸ hu2_cf)
               have hbu0 : bcol u0 = g1 := by
                 have hB := (mem_filter.mp (hBad_eq.symm ▸ hu0A)).2
                 rw [hgfree_40b u0 hu0A, hG2, if_neg (fun h => hu0d.2 (mem_filter.mpr ⟨hu0A, h⟩))] at hB
                 have hG0 : bcol u0 ∈ G := by by_contra h; rw [if_neg h] at hB; omega
                 rw [hG_eq] at hG0; rcases mem_insert.mp hG0 with h1 | h2
                 · exact absurd h1 (hb_ne_cf u0 (mem_filter.mp hu0A).1)
                 · exact mem_singleton.mp h2
               have hAct_eq : Act = {u0, u1, u2} := by
                 symm; refine eq_of_subset_of_card_le (insert_subset hu0A (insert_subset hu1A (singleton_subset_iff.mpr hu2A))) ?_
                 rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]; omega
               have hpair_solve : ∀ w1 ∈ Act_cf, ∀ w2 ∈ Act_cf, w1 ≠ w2 → u0 ∉ mkU L c3 (bcol w2) →
                   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
                     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
                     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
                     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
                     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
                     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
                     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
                       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
                     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
                       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
                       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) :=
                 fun w1 hw1_cf w2 hw2_cf hw12 hu0nw2 => by
                   have hw1A := (mem_filter.mp hw1_cf).1; have hw2A := (mem_filter.mp hw2_cf).1
                   have hbw2_notG : bcol w2 ∉ G := fun h => by
                     rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
                     · exact hb_ne_cf w2 (mem_filter.mp hw2A).1 h1
                     · exact hug w2 hw2_cf (mem_singleton.mp h2)
                   have hbw2M : bcol w2 ∈ M := mem_filter.mpr ⟨mem_univ _, hw_outG (bcol w2) hbw2_notG⟩
                   obtain ⟨m1, hm1⟩ := card_pos.mp (show 0 < (M.erase (bcol w2)).card by rw [card_erase_of_mem hbw2M, hM5]; omega)
                   obtain ⟨hm1_ne, hm1M⟩ := mem_erase.mp hm1
                   have hm1_ncf : m1 ≠ c_free := fun h => by have := (mem_filter.mp hm1M).2; rw [h] at this; omega
                   exact hsolve_r2 w1 (mem_filter.mp hw1A).1 u0 hu0A w2 hw2A (bcol w2) hbw2M m1 hm1M hm1_ne.symm
                     hu0nw2 (hforb_cf w2 hw2_cf m1 hm1_ne hm1_ncf) (hbcol_mem w2 (mem_filter.mp hw2A).1)
                     (hpen0 u0 (mem_filter.mp hu0A).1 _) (hpen0 w2 (mem_filter.mp hw2A).1 _)
                     (fun v hvA => by
                       have h1 := hgfree_ge1 v hvA
                       have hve : v = u0 ∨ v = w1 ∨ v = w2 := by
                         by_cases hcfv : v ∈ Act_cf
                         · have hw_eq : Act_cf = {w1, w2} := by
                             symm; refine eq_of_subset_of_card_le (insert_subset hw1_cf (singleton_subset_iff.mpr hw2_cf)) (by rw [card_pair hw12, hcf2])
                           rw [hw_eq] at hcfv; rcases mem_insert.mp hcfv with rfl | h2; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (mem_singleton.mp h2))
                         · exact Or.inl (mem_singleton.mp (hu0eq ▸ mem_sdiff.mpr ⟨hvA, hcfv⟩))
                       rcases hve with hve | hve | hve
                       · have : u0 ≠ w1 := fun h => hu0d.2 (h ▸ hw1_cf)
                         rw [hve] at h1 ⊢; rw [if_neg this, if_pos rfl]; omega
                       · rw [hve] at h1 ⊢; rw [if_pos rfl]; omega
                       · rw [hve] at h1 ⊢; rw [if_neg hw12.symm, if_pos rfl]; omega) (hcapG_pen0 hpen0 w1)
               by_cases hu0in2 : u0 ∈ mkU L c3 (bcol u2)
               ·
                 have hbu2_nec0 : bcol u2 ≠ c0 := fun h => by
                   have := (hwc0_iff hwc0_1 u0 (mem_filter.mp hu0A).1).mp (h ▸ hu0in2)
                   exact hg1_ne_c0 (hbu0.symm.trans this)
                 have hbu12 : bcol u1 ≠ bcol u2 := fun h => hbu2_nec0 (h.symm.trans (hb_inj u1 (mem_filter.mp hu1A).1 u2 (mem_filter.mp hu2A).1 h12 h))
                 have hu0nw1 : u0 ∉ mkU L c3 (bcol u1) := fun hu0in1 => by
                   have h3 : 3 ≤ (univ.filter fun x : Fin 7 => u0 ∈ mkU L c3 x).card := by
                     have hsub : ({g1, bcol u1, bcol u2} : Finset (Fin 7)) ⊆ univ.filter fun x => u0 ∈ mkU L c3 x := by
                       intro x hx; rcases mem_insert.mp hx with rfl | hx'
                       · exact mem_filter.mpr ⟨mem_univ _, hbu0 ▸ hbcol_mem u0 (mem_filter.mp hu0A).1⟩
                       · rcases mem_insert.mp hx' with rfl | hx''
                         · exact mem_filter.mpr ⟨mem_univ _, hu0in1⟩
                         · rw [mem_singleton.mp hx'']; exact mem_filter.mpr ⟨mem_univ _, hu0in2⟩
                     have hc3 : ({g1, bcol u1, bcol u2} : Finset (Fin 7)).card = 3 := by
                       rw [card_insert_of_notMem (by simp [Ne.symm (hug u1 hu1_cf), Ne.symm (hug u2 hu2_cf)]), card_pair hbu12]
                     exact hc3 ▸ card_le_card hsub
                   have := hforb_cnt u0 (mem_filter.mp hu0A).1; rw [hAct_n0 u0 hu0A] at this; omega
                 exact hpair_solve u2 hu2_cf u1 hu1_cf h12.symm hu0nw1
               · exact hpair_solve u1 hu1_cf u2 hu2_cf h12 hu0in2
     ·
       let Bad := Act.filter fun v => v ∈ mkU L c3 c_free ∧ bcol v ∈ G
       have hBad_le2 : Bad.card ≤ 2 := by
         have hsub : Bad.image bcol ⊆ G.erase c_free := fun c hc => by
           obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
           exact mem_erase.mpr ⟨hb_ne_cf v (mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2.2⟩
         have hinj : Bad.card = (Bad.image bcol).card := (card_image_of_injOn fun u hu v hv h => by
           by_contra hne; exact hb_inj_G u (mem_filter.mp (mem_coe.mp hu)).1 v (mem_filter.mp (mem_coe.mp hv)).1 hne
             (mem_filter.mp (mem_coe.mp hu)).2.2 h).symm
         rw [hinj]; exact (card_le_card hsub).trans (by rw [card_erase_of_mem hcfG, hG3])
       by_cases hBad1 : Bad.card ≤ 1
       · obtain ⟨x0, hx0A, hx0_all⟩ : ∃ x0 ∈ Act, ∀ v ∈ Bad, v = x0 := by
           by_cases he : Bad = ∅
           · obtain ⟨x0, hx0A⟩ := hAct_ne; exact ⟨x0, hx0A, fun v hv => by rw [he] at hv; exact absurd hv (notMem_empty _)⟩
           · obtain ⟨x0, hx0eq⟩ := card_eq_one.mp (show Bad.card = 1 by
               have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
             exact ⟨x0, (mem_filter.mp (hx0eq ▸ mem_singleton_self x0)).1, fun v hv => mem_singleton.mp (hx0eq ▸ hv)⟩
         exact hsolve_r0 x0 (mem_filter.mp hx0A).1 (fun v hvA => by
           rw [hgfree_40b v hvA, hG3]; by_cases h1 : v ∈ mkU L c3 c_free <;> by_cases h2 : bcol v ∈ G
           · rw [if_pos h1, if_pos h2, if_pos (hx0_all v (mem_filter.mpr ⟨hvA, h1, h2⟩))]
           · rw [if_pos h1, if_neg h2]; split_ifs <;> omega
           · rw [if_neg h1, if_pos h2]; split_ifs <;> omega
           · rw [if_neg h1, if_neg h2]; split_ifs <;> omega) (hcapG_pen0 hpen0 x0)
       · obtain ⟨u0, u1, h01, hBeq⟩ := card_eq_two.mp (show Bad.card = 2 by omega)
         have hu0m := mem_filter.mp (hBeq ▸ mem_insert_self u0 {u1})
         have hu1m := mem_filter.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self u1))
         obtain ⟨m0, hm0M⟩ := card_pos.mp (show 0 < M.card by omega)
         have hu0m0 : u0 ∉ mkU L c3 m0 := fun hu0U => by
           have hm0_ne1 : m0 ≠ bcol u0 := fun h => by have := (mem_filter.mp hm0M).2; have := (mem_filter.mp hu0m.2.2).2; rw [h] at *; omega
           have hm0_ne2 : m0 ≠ c_free := fun h => by have := (mem_filter.mp hm0M).2; rw [h] at *; omega
           have h3 : 3 ≤ (univ.filter fun x : Fin 7 => u0 ∈ mkU L c3 x).card := by
             have hsub : ({m0, bcol u0, c_free} : Finset (Fin 7)) ⊆ univ.filter fun x => u0 ∈ mkU L c3 x := by
               intro x hx; rcases mem_insert.mp hx with rfl | hx'
               · exact mem_filter.mpr ⟨mem_univ _, hu0U⟩
               · rcases mem_insert.mp hx' with rfl | hx''
                 · exact mem_filter.mpr ⟨mem_univ _, hbcol_mem u0 (mem_filter.mp hu0m.1).1⟩
                 · rw [mem_singleton.mp hx'']; exact mem_filter.mpr ⟨mem_univ _, hu0m.2.1⟩
             have hc3 : ({m0, bcol u0, c_free} : Finset (Fin 7)).card = 3 := by
               rw [card_insert_of_notMem (by simp [hm0_ne1, hm0_ne2]), card_pair (hb_ne_cf u0 (mem_filter.mp hu0m.1).1)]
             exact hc3 ▸ card_le_card hsub
           have := hforb_cnt u0 (mem_filter.mp hu0m.1).1; rw [hAct_n0 u0 hu0m.1] at this; omega
         exact hsolve_r1 u1 (mem_filter.mp hu1m.1).1 u0 hu0m.1 m0 hm0M hu0m0 (hpen0 u0 (mem_filter.mp hu0m.1).1 m0)
           (fun v hvA => by
             rw [hgfree_40b v hvA, hG3]; by_cases h1 : v ∈ mkU L c3 c_free <;> by_cases h2 : bcol v ∈ G
             · have hm' : v ∈ ({u0, u1} : Block13) := hBeq ▸ mem_filter.mpr ⟨hvA, h1, h2⟩
               rcases mem_insert.mp hm' with hve | h3
               · rw [if_pos h1, if_pos h2, hve, if_pos rfl, if_neg h01]
               · rw [if_pos h1, if_pos h2, mem_singleton.mp h3, if_pos rfl]; omega
             · rw [if_pos h1, if_neg h2]; split_ifs <;> omega
             · rw [if_neg h1, if_pos h2]; split_ifs <;> omega
             · rw [if_neg h1, if_neg h2]; split_ifs <;> omega) (hcapG_pen0 hpen0 u1)
   ·
     have hgfree : ∀ v ∈ Act, (G.filter fun c => v ∉ mkU L c3 c).card = G.card - (if bcol v ∈ G then 1 else 0) := fun v hvA => by
       have hfeq : G.filter (fun c => v ∉ mkU L c3 c) = G.erase (bcol v) := by
         ext c; simp only [mem_filter, mem_erase]
         have hncf : c ∈ G → c ≠ c_free := fun hcG h => hcfG (h ▸ hcG)
         exact ⟨fun ⟨hcG, hvU⟩ => ⟨fun h => hvU ((hG_iff_ncf c (mem_filter.mp hcG).2 (hncf hcG) v (mem_filter.mp hvA).1).mpr h), hcG⟩,
           fun ⟨hne, hcG⟩ => ⟨hcG, fun hvU => hne ((hG_iff_ncf c (mem_filter.mp hcG).2 (hncf hcG) v (mem_filter.mp hvA).1).mp hvU)⟩⟩
       rw [hfeq]; by_cases hm : bcol v ∈ G
       · rw [card_erase_of_mem hm, if_pos hm]
       · rw [erase_eq_of_notMem hm, if_neg hm, Nat.sub_zero]
     rcases hs23 with hG2 | hG3
     · have hM5 := (hM_eq5 hG2).1
       let AinG := Act.filter fun v => bcol v ∈ G
       have hAinG_le2 : AinG.card ≤ 2 := by
         have hsub : AinG.image bcol ⊆ G := fun c hc => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hc; exact (mem_filter.mp hv).2
         have hinj : AinG.card = (AinG.image bcol).card := (card_image_of_injOn fun u hu v hv h => by
           by_contra hne; exact hb_inj_G u (mem_filter.mp (mem_coe.mp hu)).1 v (mem_filter.mp (mem_coe.mp hv)).1 hne
             (mem_filter.mp (mem_coe.mp hu)).2 h).symm
         rw [hinj]; exact (card_le_card hsub).trans (by omega)
       by_cases hle1 : AinG.card ≤ 1
       · obtain ⟨x0, hx0A, hx0_all⟩ : ∃ x0 ∈ Act, ∀ v ∈ AinG, v = x0 := by
           by_cases he : AinG = ∅
           · obtain ⟨x0, hx0A⟩ := hAct_ne; exact ⟨x0, hx0A, fun v hv => by rw [he] at hv; exact absurd hv (notMem_empty _)⟩
           · obtain ⟨x0, hx0eq⟩ := card_eq_one.mp (show AinG.card = 1 by
               have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega)
             exact ⟨x0, (mem_filter.mp (hx0eq ▸ mem_singleton_self x0)).1, fun v hv => mem_singleton.mp (hx0eq ▸ hv)⟩
         exact hsolve_r0 x0 (mem_filter.mp hx0A).1 (fun v hvA => by
           rw [hgfree v hvA, hG2]; by_cases hm : bcol v ∈ G
           · rw [if_pos hm, if_pos (hx0_all v (mem_filter.mpr ⟨hvA, hm⟩))]
           · rw [if_neg hm]; split_ifs <;> omega) (hcapG_pen0 hpen0 x0)
       · obtain ⟨u0, u1, h01, hAeq⟩ := card_eq_two.mp (show AinG.card = 2 by omega)
         have hu0m := mem_filter.mp (hAeq ▸ mem_insert_self u0 {u1})
         have hu1m := mem_filter.mp (hAeq ▸ mem_insert_of_mem (mem_singleton_self u1))
         obtain ⟨m0, hm0⟩ := card_pos.mp (show 0 < (M.filter fun c => u0 ∉ mkU L c3 c).card by
           have hsp := card_sdiff_add_card_inter M (univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c)
           have hfeq : M \ (univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c) = M.filter fun c => u0 ∉ mkU L c3 c := by
             ext c; simp only [mem_sdiff, mem_filter, mem_univ, true_and]
           have hle2 : (M ∩ univ.filter fun c : Fin 7 => u0 ∈ mkU L c3 c).card ≤ 1 + mkD3 L u0 :=
           (card_le_card inter_subset_right).trans (hforb_cnt u0 (mem_filter.mp hu0m.1).1)
           rw [hAct_n0 u0 hu0m.1] at hle2; rw [hfeq, hM5] at hsp; omega)
         obtain ⟨hm0M, hu0m0⟩ := mem_filter.mp hm0
         exact hsolve_r1 u1 (mem_filter.mp hu1m.1).1 u0 hu0m.1 m0 hm0M hu0m0 (hpen0 u0 (mem_filter.mp hu0m.1).1 m0)
           (fun v hvA => by
             rw [hgfree v hvA, hG2]; by_cases hm : bcol v ∈ G
             · rw [if_pos hm]
               have hv' : v ∈ ({u0, u1} : Block13) := hAeq ▸ mem_filter.mpr ⟨hvA, hm⟩
               rcases mem_insert.mp hv' with rfl | h1
               · rw [if_pos rfl, if_neg h01]
               · rw [mem_singleton.mp h1, if_pos rfl]; omega
             · rw [if_neg hm]; split_ifs <;> omega) (hcapG_pen0 hpen0 u1)
     · obtain ⟨x0, hx0A⟩ := hAct_ne
       exact hsolve_r0 x0 (mem_filter.mp hx0A).1 (fun v hvA => by rw [hgfree v hvA, hG3]; split_ifs <;> omega)
         (hcapG_pen0 hpen0 x0)
private lemma card_fin_filter_get {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
   (univ.filter fun i : Fin l.length => p (l.get i)).card = (l.filter fun x => decide (p x)).length := by
 induction l with
 | nil => simp
 | cons a t ih =>
   have hcard : (univ.filter fun i : Fin (a :: t).length => p ((a :: t).get i)).card =
       (if p a then 1 else 0) + (univ.filter fun i : Fin t.length => p (t.get i)).card := by
     let S0 := (univ.filter fun i : Fin (a :: t).length => p ((a :: t).get i)).filter fun i => i.1 = 0
     let S1 := (univ.filter fun i : Fin (a :: t).length => p ((a :: t).get i)).filter fun i => ¬ i.1 = 0
     have hsp := card_filter_add_card_filter_not (s := univ.filter fun i : Fin (a :: t).length => p ((a :: t).get i)) (p := fun i => i.1 = 0)
     have hS0 : S0.card = if p a then 1 else 0 := by
       by_cases hpa : p a
       · rw [if_pos hpa]; refine card_eq_one.mpr ⟨⟨0, by simp⟩, ?_⟩
         ext i; simp only [S0, mem_filter, mem_univ, true_and, mem_singleton]; constructor
         · intro h; exact Fin.ext h.2
         · rintro rfl; exact ⟨hpa, rfl⟩
       · rw [if_neg hpa]; refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
         have hm1 := (mem_filter.mp hi).1; have hi0 := (mem_filter.mp hi).2
         have hpi := (mem_filter.mp hm1).2
         have : i = ⟨0, by simp⟩ := Fin.ext hi0
         rw [this] at hpi; exact hpa hpi
     have hS1 : S1.card = (univ.filter fun i : Fin t.length => p (t.get i)).card := by
       refine card_bij (fun i hi => ⟨i.1 - 1, by
         have h1 := i.2; have hi0 := (mem_filter.mp hi).2; simp only [List.length_cons] at h1; omega⟩) ?_ ?_ ?_
       · intro i hi
         have hpi := (mem_filter.mp (mem_filter.mp hi).1).2; have hi0 := (mem_filter.mp hi).2
         refine mem_filter.mpr ⟨mem_univ _, ?_⟩
         simp only [List.get_eq_getElem] at hpi ⊢
         rcases i with ⟨_ | k', hi'⟩
         · exact absurd rfl hi0
         · exact hpi
       · intro i1 hi1 i2 hi2 heq
         have h1 := (mem_filter.mp hi1).2; have h2 := (mem_filter.mp hi2).2
         have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
       · intro j hj
         refine ⟨⟨j.1 + 1, by simp⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hj).2⟩, by simp⟩, Fin.ext (by simp)⟩
     change S0.card + S1.card = (univ.filter fun i : Fin (a :: t).length => p ((a :: t).get i)).card at hsp; omega
   rw [hcard, ih, List.filter_cons]
   by_cases hpa : p a <;> simp [hpa]; omega
private lemma sched_0edge_list (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (x0 : Fin 13) (hx0P : x0 ∈ univ.filter fun w : Fin 13 => mkD4 L w ≤ 1)
   (G : Finset (Fin 7))
   (pre : List (Fin 7 × Finset (Fin 13)))
   (hlen : pre.length + G.card ≤ 7)
   (hnd : (pre.map Prod.fst).Nodup)
   (hnotG : ∀ p ∈ pre, p.1 ∉ G)
   (A_G : Fin 7 → Finset (Fin 13))
   (hpre_forb : ∀ p ∈ pre, ∀ v ∈ p.2, v ∉ mkU L c3 p.1)
   (hG_forb : ∀ c ∈ G, ∀ v ∈ A_G c, v ∉ mkU L c3 c)
   (hneed_cov : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) ≤
       (pre.filter fun p => decide (v ∈ p.2)).length + (G.filter fun c => v ∈ A_G c).card)
   (hpre_cap : ∀ i : Fin pre.length, ∀ v ∈ (pre.get i).2,
     (pre.get i).2.card + min ((pre.take i.1).filter fun p => decide (v ∉ mkU L c3 p.1)).length
       ((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - 1) ≤
     (mkRv L v \ mkU L c3 (pre.get i).1).card)
   (hG_cap : ∀ c ∈ G, ∀ v ∈ A_G c,
     (A_G c).card + ((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - 1) ≤
     (mkRv L v \ mkU L c3 c).card) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 refine sched_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G hlen
   (fun i => (pre.get i).1)
   (fun a b hab => by
     have hget : (pre.map Prod.fst).get ⟨a.1, by simp⟩ = (pre.map Prod.fst).get ⟨b.1, by simp⟩ := by
       simpa using hab
     have heq := (List.nodup_iff_injective_get.mp hnd) hget
     exact Fin.ext (by simpa using congrArg Fin.val heq))
   (fun i => hnotG (pre.get i) (List.get_mem pre i))
   (fun i => (pre.get i).2) A_G
   (fun i v hv => hpre_forb (pre.get i) (List.get_mem pre i) v hv)
   hG_forb
   (fun v hv => by
     have hc := hneed_cov v hv
     rw [card_fin_filter_get pre (fun p => v ∈ p.2)]; exact hc)
   (fun i v hv => by
     have hc := hpre_cap i v hv
     have hpf_le : (univ.filter fun j : Fin pre.length => j.1 < i.1 ∧ v ∉ mkU L c3 (pre.get j).1).card ≤
         ((pre.take i.1).filter fun p => decide (v ∉ mkU L c3 p.1)).length := by
       by_cases hi0 : i.1 = 0
       · have he : (univ.filter fun j : Fin pre.length => j.1 < i.1 ∧ v ∉ mkU L c3 (pre.get j).1) = ∅ :=
           eq_empty_iff_forall_notMem.mpr fun j hj => by have := (mem_filter.mp hj).2.1; omega
         rw [he, card_empty]; exact Nat.zero_le _
       · rw [← card_fin_filter_get (pre.take i.1) (fun p => v ∉ mkU L c3 p.1)]
         refine Finset.card_le_card_of_injOn
           (fun j : Fin pre.length => if h : j.1 < (pre.take i.1).length then (⟨j.1, h⟩ : Fin (pre.take i.1).length) else ⟨0, by
             have := i.2; rw [List.length_take]; omega⟩) ?_ ?_
         · intro j hj
           obtain ⟨_, hlt, hnu⟩ := mem_filter.mp (mem_coe.mp hj)
           have hlt' : j.1 < (pre.take i.1).length := by have := i.2; rw [List.length_take]; omega
           rw [mem_coe]; dsimp only; rw [dif_pos hlt']
           refine mem_filter.mpr ⟨mem_univ _, ?_⟩
           have hg : (pre.take i.1).get ⟨j.1, hlt'⟩ = pre.get j := by simp [List.get_eq_getElem]
           rwa [hg]
         · intro a ha b hb heq
           have ha' : a.1 < (pre.take i.1).length := by have := i.2; rw [List.length_take]; have := (mem_filter.mp (mem_coe.mp ha)).2.1; omega
           have hb' : b.1 < (pre.take i.1).length := by have := i.2; rw [List.length_take]; have := (mem_filter.mp (mem_coe.mp hb)).2.1; omega
           dsimp only at heq; rw [dif_pos ha', dif_pos hb'] at heq
           exact Fin.ext (by simpa using congrArg Fin.val heq)
     omega)
   hG_cap
private lemma sched_1edge_list (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (x0 : Fin 13) (hx0P : x0 ∈ univ.filter fun w : Fin 13 => mkD4 L w ≤ 1)
   (u0 u1 : Fin 13) (he0_L2 : ({u0, u1} : Block13) ∈ L.filter fun e => e.card = 2)
   (c_init : Fin 7) (hu0_free : u0 ∉ mkU L c3 c_init) (hu1_free : u1 ∉ mkU L c3 c_init)
   (G : Finset (Fin 7)) (hcinit_notG : c_init ∉ G)
   (pre : List (Fin 7 × Finset (Fin 13)))
   (hlen : pre.length + G.card ≤ 6)
   (hnd : (pre.map Prod.fst).Nodup)
   (hnotG : ∀ p ∈ pre, p.1 ∉ G)
   (hnec : ∀ p ∈ pre, p.1 ≠ c_init)
   (A_G : Fin 7 → Finset (Fin 13))
   (hpre_forb : ∀ p ∈ pre, ∀ v ∈ p.2, v ∉ mkU L c3 p.1)
   (hG_forb : ∀ c ∈ G, ∀ v ∈ A_G c, v ∉ mkU L c3 c)
   (hneed_cov : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ ({u0, u1} : Block13) then 1 else 0) ≤
       (pre.filter fun p => decide (v ∈ p.2)).length + (G.filter fun c => v ∈ A_G c).card)
   (hpre_cap : ∀ i : Fin pre.length, ∀ v ∈ (pre.get i).2,
     (pre.get i).2.card + min ((pre.take i.1).filter fun p => decide (v ∉ mkU L c3 p.1)).length
       (((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ ({u0, u1} : Block13) then 1 else 0)) - 1) +
       (if (v = u0 ∧ u1 ∉ mkU L c3 (pre.get i).1) ∨ (v = u1 ∧ u0 ∉ mkU L c3 (pre.get i).1) then 1 else 0) ≤
     (mkRv L v \ mkU L c3 (pre.get i).1).card)
   (hG_cap : ∀ c ∈ G, ∀ v ∈ A_G c,
     (A_G c).card + (((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ ({u0, u1} : Block13) then 1 else 0)) - 1) +
       (if (v = u0 ∧ u1 ∉ mkU L c3 c) ∨ (v = u1 ∧ u0 ∉ mkU L c3 c) then 1 else 0) ≤
     (mkRv L v \ mkU L c3 c).card) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 refine sched_1edge_prefix_G L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P u0 u1 he0_L2 c_init hu0_free hu1_free G hcinit_notG hlen
   (fun i => (pre.get i).1)
   (fun a b hab => by
     have hget : (pre.map Prod.fst).get ⟨a.1, by simp⟩ = (pre.map Prod.fst).get ⟨b.1, by simp⟩ := by
       simpa using hab
     have heq := (List.nodup_iff_injective_get.mp hnd) hget
     exact Fin.ext (by simpa using congrArg Fin.val heq))
   (fun i => hnotG (pre.get i) (List.get_mem pre i))
   (fun i => hnec (pre.get i) (List.get_mem pre i))
   (fun i => (pre.get i).2) A_G
   (fun i v hv => hpre_forb (pre.get i) (List.get_mem pre i) v hv)
   hG_forb
   (fun v hv => by
     have hc := hneed_cov v hv
     rw [card_fin_filter_get pre (fun p => v ∈ p.2)]; exact hc)
   (fun i v hv => by
     have hc := hpre_cap i v hv
     have hpf_le : (univ.filter fun j : Fin pre.length => j.1 < i.1 ∧ v ∉ mkU L c3 (pre.get j).1).card ≤
         ((pre.take i.1).filter fun p => decide (v ∉ mkU L c3 p.1)).length := by
       by_cases hi0 : i.1 = 0
       · have he : (univ.filter fun j : Fin pre.length => j.1 < i.1 ∧ v ∉ mkU L c3 (pre.get j).1) = ∅ :=
           eq_empty_iff_forall_notMem.mpr fun j hj => by have := (mem_filter.mp hj).2.1; omega
         rw [he, card_empty]; exact Nat.zero_le _
       · rw [← card_fin_filter_get (pre.take i.1) (fun p => v ∉ mkU L c3 p.1)]
         refine Finset.card_le_card_of_injOn
           (fun j : Fin pre.length => if h : j.1 < (pre.take i.1).length then (⟨j.1, h⟩ : Fin (pre.take i.1).length) else ⟨0, by
             have := i.2; rw [List.length_take]; omega⟩) ?_ ?_
         · intro j hj
           obtain ⟨_, hlt, hnu⟩ := mem_filter.mp (mem_coe.mp hj)
           have hlt' : j.1 < (pre.take i.1).length := by have := i.2; rw [List.length_take]; omega
           rw [mem_coe]; dsimp only; rw [dif_pos hlt']
           refine mem_filter.mpr ⟨mem_univ _, ?_⟩
           have hg : (pre.take i.1).get ⟨j.1, hlt'⟩ = pre.get j := by simp [List.get_eq_getElem]
           rwa [hg]
         · intro a ha b hb heq
           have ha' : a.1 < (pre.take i.1).length := by have := i.2; rw [List.length_take]; have := (mem_filter.mp (mem_coe.mp ha)).2.1; omega
           have hb' : b.1 < (pre.take i.1).length := by have := i.2; rw [List.length_take]; have := (mem_filter.mp (mem_coe.mp hb)).2.1; omega
           dsimp only at heq; rw [dif_pos ha', dif_pos hb'] at heq
           exact Fin.ext (by simpa using congrArg Fin.val heq)
     omega)
   hG_cap
private lemma s23_mode_props (L : Finset Block13)
   (c3 : ↑(mkL3 L) → Fin 7)
   (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7) (pen : Fin 13 → Fin 7 → ℕ)
   (hsum_w : ∑ c : Fin 7, w c ≤ 5)
   (hbcol_mem : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), v ∈ mkU L c3 (bcol v))
   (hforb_cnt : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v)
   (hmode :
     let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
     ((∀ v ∈ P, ∀ c, pen v c = 0) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      (P.card = 4 → ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v)) ∨
     (P.card = 3 ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      ∃ c_a c_b : Fin 7, c_a ≠ c_b ∧
        ∀ v ∈ P, ∀ c : Fin 7, pen v c = if (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) then 1 else 0) ∨
     (P.card = 3 ∧
      (∀ v ∈ P, ∀ c, pen v c = 0) ∧
      ∃ c0 c_free : Fin 7, c0 ≠ c_free ∧ 1 ≤ w c0 ∧
        (∀ v ∈ P, bcol v ≠ c_free) ∧
        (P.filter fun v => bcol v = c0).card ≤ 2 ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u = bcol v → bcol u = c0) ∧
        (∀ c : Fin 7, w c = 0 → c ≠ c_free → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
        (w c0 = 1 → ∀ v ∈ P, v ∈ mkU L c3 c0 ↔ bcol v = c0) ∧
        (w c_free = 0 → ∀ v ∈ P, v ∈ mkU L c3 c_free → 1 ≤ mkD3 L v)))
   (hs23 : (univ.filter fun c : Fin 7 => w c = 0).card = 2 ∨
           (univ.filter fun c : Fin 7 => w c = 0).card = 3) :
   let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
   let Act := P.filter fun v => mkD3 L v ≤ 1
   let G := univ.filter fun c : Fin 7 => w c = 0
   let M := univ.filter fun c : Fin 7 => w c = 1
   (3 ≤ M.card) ∧
   (G.card = 2 → M.card = 5 ∧ ∀ c : Fin 7, c ∉ G → w c = 1) ∧
   (∀ v ∈ Act, ∀ c : Fin 7, pen v c ≤ 1) ∧
   (∀ v ∈ Act, (univ.filter fun c : Fin 7 => pen v c = 1).card ≤ 1) ∧
   (∀ v ∈ Act, mkD3 L v = 0 → ∀ c : Fin 7, v ∈ mkU L c3 c ↔ c = bcol v) ∧
   (∀ u ∈ Act, ∀ v ∈ Act, u ≠ v → bcol u ∈ G → bcol u ≠ bcol v) ∧
   (∀ v ∈ Act, ∀ c ∈ G, pen v c = 1 → (∀ u ∈ Act, bcol u ≠ c) →
     (∀ u ∈ Act, u ≠ v → ∀ c' : Fin 7, pen u c' = 0) ∧
     (∀ g ∈ G, g ≠ c → (∀ u ∈ Act, bcol u ≠ g) → ∀ u ∈ Act, pen u g = 0)) ∧
   (∀ v ∈ Act, mkD3 L v = 1 → (G.filter fun c => v ∉ mkU L c3 c).card = 0 →
     G.card = 2 ∧ (∀ c : Fin 7, c ∉ G → w c = 1) ∧ (∀ u ∈ Act, ∀ c : Fin 7, pen u c = 0) ∧
     (∀ m ∈ M, v ∉ mkU L c3 m) ∧
     (∀ u ∈ Act, u ≠ v → bcol u ∈ M ∧ 1 ≤ (G.filter fun c => u ∉ mkU L c3 c).card)) ∧
   (G.card = 3 → ∀ v1 ∈ Act, ∀ v2 ∈ Act, v1 ≠ v2 → mkD3 L v1 = 1 → mkD3 L v2 = 1 →
     (G.filter fun c => v1 ∉ mkU L c3 c).card ≤ 1 → (G.filter fun c => v2 ∉ mkU L c3 c).card ≤ 1 →
     (∀ u ∈ Act, ∀ c : Fin 7, pen u c = 0) ∧ (∀ u ∈ Act, mkD3 L u = 0 → bcol u ∉ G)) ∧
   (∀ v1 ∈ Act, ∀ v2 ∈ Act, v1 ≠ v2 →
     (univ.filter fun c : Fin 7 => c ≠ bcol v1 ∧ c ≠ bcol v2 ∧ (pen v1 c = 1 ∨ pen v2 c = 1)).card ≤ 1) ∧
   (G.card = 2 → ∀ v0 ∈ Act, ∀ v1 ∈ Act, ∀ v2 ∈ Act, v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 →
     mkD3 L v2 = 1 → (G.filter fun c => v2 ∉ mkU L c3 c).card = 1 → ¬ (bcol v0 ∈ G ∧ bcol v1 ∈ G)) ∧
   (∀ u ∈ Act, ∀ v ∈ Act, u ≠ v → ∀ c : Fin 7, pen u c = 1 → pen v c = 0) := by
 intro P Act G M
 change G.card = 2 ∨ G.card = 3 at hs23
 let H := univ.filter fun c : Fin 7 => 2 ≤ w c
 have hpart : G.card + M.card + H.card = 7 := by
   have h1 : G ∪ M ∪ H = univ := by
     ext c; simp only [G, M, H, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
   have hdGM : Disjoint G M := disjoint_left.mpr fun c h1 h2 => by
     have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
   have hdGMH : Disjoint (G ∪ M) H := disjoint_left.mpr fun c h1 h2 => by
     have := (mem_filter.mp h2).2
     rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
   have := congrArg Finset.card h1
   rw [card_union_of_disjoint hdGMH, card_union_of_disjoint hdGM, card_univ, Fintype.card_fin] at this; exact this
 have hsum_lb : M.card + 2 * H.card ≤ ∑ c : Fin 7, w c := by
   have hdMH : Disjoint M H := disjoint_left.mpr fun c h1 h2 => by
     have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
   have hle1 := sum_le_sum_of_subset (f := w) (subset_univ (M ∪ H))
   rw [sum_union hdMH] at hle1
   have hM1 : M.card ≤ ∑ c ∈ M, w c := by
     have := sum_le_sum (s := M) (fun c hc => show 1 ≤ w c by have := (mem_filter.mp hc).2; omega)
     simpa using this
   have hH2 : 2 * H.card ≤ ∑ c ∈ H, w c := by
     have := sum_le_sum (s := H) (fun c hc => (mem_filter.mp hc).2)
     rw [sum_const, smul_eq_mul] at this; omega
   omega
 have hM3 : 3 ≤ M.card := by rcases hs23 with h | h <;> omega
 have hM5 : G.card = 2 → M.card = 5 ∧ ∀ c : Fin 7, c ∉ G → w c = 1 := fun hG2 => by
   have hH0 : H.card = 0 := by omega
   refine ⟨by omega, fun c hc => ?_⟩
   have hne0 : w c ≠ 0 := fun h => hc (mem_filter.mpr ⟨mem_univ _, h⟩)
   have hlt2 : w c < 2 := by
     by_contra h2; push Not at h2
     have : 0 < H.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h2⟩⟩; omega
   omega
 have hforb0 : ∀ v ∈ Act, mkD3 L v = 0 → ∀ c : Fin 7, v ∈ mkU L c3 c ↔ c = bcol v := fun v hvA hd0 c => by
   have hvP := (mem_filter.mp hvA).1
   constructor
   · intro hvU; by_contra hne
     have h2 : 2 ≤ (univ.filter fun x : Fin 7 => v ∈ mkU L c3 x).card := by
       have hsub : ({c, bcol v} : Finset (Fin 7)) ⊆ univ.filter fun x => v ∈ mkU L c3 x := fun x hx => by
         rcases mem_insert.mp hx with rfl | hx'
         · exact mem_filter.mpr ⟨mem_univ _, hvU⟩
         · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hbcol_mem v hvP⟩
       exact (card_pair hne).symm.trans_le (card_le_card hsub)
     have := hforb_cnt v hvP; omega
   · rintro rfl; exact hbcol_mem v hvP
 refine ⟨hM3, hM5, ?_, ?_, hforb0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro v hvA c
   rcases hmode with ⟨h0, _⟩ | ⟨_, _, _, c_a, c_b, _, hp⟩ | ⟨_, h0, _⟩
   · rw [h0 v (mem_filter.mp hvA).1 c]; omega
   · rw [hp v (mem_filter.mp hvA).1 c]; split_ifs <;> omega
   · rw [h0 v (mem_filter.mp hvA).1 c]; omega
 · intro v hvA
   rcases hmode with ⟨h0, _⟩ | ⟨_, _, _, c_a, c_b, hcab, hp⟩ | ⟨_, h0, _⟩
   · have he : (univ.filter fun c : Fin 7 => pen v c = 1) = ∅ :=
       eq_empty_iff_forall_notMem.mpr fun c hc => by have := (mem_filter.mp hc).2; rw [h0 v (mem_filter.mp hvA).1 c] at this; omega
     rw [he, card_empty]; omega
   · by_cases ha : bcol v = c_a
     · refine (card_le_card (t := {c_b}) fun c hc => mem_singleton.mpr ?_).trans (by rw [card_singleton])
       have h := (mem_filter.mp hc).2; rw [hp v (mem_filter.mp hvA).1 c] at h
       have h1 : (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at h; omega
       rcases h1 with ⟨_, h2⟩ | ⟨h2, _⟩; exact h2; exact absurd (ha.symm.trans h2) hcab
     · by_cases hb : bcol v = c_b
       · refine (card_le_card (t := {c_a}) fun c hc => mem_singleton.mpr ?_).trans (by rw [card_singleton])
         have h := (mem_filter.mp hc).2; rw [hp v (mem_filter.mp hvA).1 c] at h
         have h1 : (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at h; omega
         rcases h1 with ⟨h2, _⟩ | ⟨_, h2⟩; exact absurd h2 ha; exact h2
       · have he : (univ.filter fun c : Fin 7 => pen v c = 1) = ∅ :=
           eq_empty_iff_forall_notMem.mpr fun c hc => by
             have h := (mem_filter.mp hc).2; rw [hp v (mem_filter.mp hvA).1 c] at h
             have h1 : (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at h; omega
             rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩; exact ha h2; exact hb h2
         rw [he, card_empty]; omega
   · have he : (univ.filter fun c : Fin 7 => pen v c = 1) = ∅ :=
       eq_empty_iff_forall_notMem.mpr fun c hc => by have := (mem_filter.mp hc).2; rw [h0 v (mem_filter.mp hvA).1 c] at this; omega
     rw [he, card_empty]; omega
 · intro u huA v hvA huv huG heq
   rcases hmode with ⟨_, hinj, _⟩ | ⟨_, hinj, _⟩ | ⟨_, _, c0, _, _, hwc0, _, _, hinj, _⟩
   · exact hinj u (mem_filter.mp huA).1 v (mem_filter.mp hvA).1 huv heq
   · exact hinj u (mem_filter.mp huA).1 v (mem_filter.mp hvA).1 huv heq
   · have h1 := hinj u (mem_filter.mp huA).1 v (mem_filter.mp hvA).1 huv heq
     rw [h1] at huG; have := (mem_filter.mp huG).2; omega
 · intro v hvA c hcG hpvc hnoc
   rcases hmode with ⟨h0, _⟩ | ⟨_, hinj, _, c_a, c_b, _, hp⟩ | ⟨_, h0, _⟩
   · rw [h0 v (mem_filter.mp hvA).1 c] at hpvc; omega
   · rw [hp v (mem_filter.mp hvA).1 c] at hpvc
     have h1 : (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at hpvc; omega
     constructor
     · intro u huA huv c'
       rw [hp u (mem_filter.mp huA).1 c']; refine if_neg fun h2 => ?_
       have hbn : bcol u ≠ bcol v := hinj u (mem_filter.mp huA).1 v (mem_filter.mp hvA).1 huv
       rcases h1 with ⟨hva, hcb⟩ | ⟨hvb, hca⟩ <;> rcases h2 with ⟨hua, _⟩ | ⟨hub, _⟩
       · exact hbn (hua.trans hva.symm)
       · exact hnoc u huA (hub.trans hcb.symm)
       · exact hnoc u huA (hua.trans hca.symm)
       · exact hbn (hub.trans hvb.symm)
     · intro g hgG hgc hnog u huA
       rw [hp u (mem_filter.mp huA).1 g]; refine if_neg fun h2 => ?_
       rcases h1 with ⟨hva, hcb⟩ | ⟨hvb, hca⟩ <;> rcases h2 with ⟨hua, hgb⟩ | ⟨hub, hga⟩
       · exact hgc (hgb.trans hcb.symm)
       · exact hnog v hvA (hva.trans hga.symm)
       · exact hnog v hvA (hvb.trans hgb.symm)
       · exact hgc (hga.trans hca.symm)
   · rw [h0 v (mem_filter.mp hvA).1 c] at hpvc; omega
 ·
   intro v hvA hd1 hgf0
   have hG_sub_forb : G ⊆ univ.filter fun c : Fin 7 => v ∈ mkU L c3 c := fun c hcG => by
     refine mem_filter.mpr ⟨mem_univ _, ?_⟩
     by_contra hvU
     have : 0 < (G.filter fun x => v ∉ mkU L c3 x).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨hcG, hvU⟩⟩
     omega
   have hforb_le2 := hforb_cnt v (mem_filter.mp hvA).1; rw [hd1] at hforb_le2
   have hG2 : G.card = 2 := by have := card_le_card hG_sub_forb; rcases hs23 with h | h <;> omega
   have hG_eq_forb : G = univ.filter fun c : Fin 7 => v ∈ mkU L c3 c :=
     eq_of_subset_of_card_le hG_sub_forb (by omega)
   have hv_notM : ∀ m ∈ M, v ∉ mkU L c3 m := fun m hmM hvU => by
     have hmG : m ∈ G := hG_eq_forb.symm ▸ mem_filter.mpr ⟨mem_univ _, hvU⟩
     have := (mem_filter.mp hmM).2; have := (mem_filter.mp hmG).2; omega
   obtain ⟨hM5, hw_outG⟩ := hM5 hG2
   rcases hmode with ⟨_, _, hG_iff, _⟩ | ⟨_, _, hG_iff, _⟩ |
       ⟨_, hpen0, c0, c_free, hc0f, hwc0, hb_ne_cf, _, hb_inj, hG_iff_ncf, _, _⟩
   · exfalso
     have hG_sub1 : G ⊆ {bcol v} := fun c hcG => mem_singleton.mpr
       ((hG_iff c (mem_filter.mp hcG).2 v (mem_filter.mp hvA).1).mp (mem_filter.mp (hG_sub_forb hcG)).2)
     have := (card_le_card hG_sub1).trans (by rw [card_singleton]); omega
   · exfalso
     have hG_sub1 : G ⊆ {bcol v} := fun c hcG => mem_singleton.mpr
       ((hG_iff c (mem_filter.mp hcG).2 v (mem_filter.mp hvA).1).mp (mem_filter.mp (hG_sub_forb hcG)).2)
     have := (card_le_card hG_sub1).trans (by rw [card_singleton]); omega
   · have hbvG : bcol v ∈ G := hG_eq_forb.symm ▸ mem_filter.mpr ⟨mem_univ _, hbcol_mem v (mem_filter.mp hvA).1⟩
     have hcfG : c_free ∈ G := by
       obtain ⟨c1, hc1⟩ := card_pos.mp (show 0 < (G.erase (bcol v)).card by rw [card_erase_of_mem hbvG, hG2]; omega)
       obtain ⟨hc1_ne, hc1G⟩ := mem_erase.mp hc1
       by_contra hncf
       have h1 : c1 ≠ c_free := fun h => hncf (h ▸ hc1G)
       exact hc1_ne ((hG_iff_ncf c1 (mem_filter.mp hc1G).2 h1 v (mem_filter.mp hvA).1).mp (mem_filter.mp (hG_sub_forb hc1G)).2)
     have hG_eq : G = {c_free, bcol v} := by
       symm; refine eq_of_subset_of_card_le (insert_subset hcfG (singleton_subset_iff.mpr hbvG))
         (by rw [card_pair (hb_ne_cf v (mem_filter.mp hvA).1).symm, hG2])
     refine ⟨hG2, hw_outG, fun u huA c => hpen0 u (mem_filter.mp huA).1 c, hv_notM, fun u huA huv => ?_⟩
     have hbu_notG : bcol u ∉ G := fun h => by
       rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
       · exact hb_ne_cf u (mem_filter.mp huA).1 h1
       · have hbc0 := hb_inj u (mem_filter.mp huA).1 v (mem_filter.mp hvA).1 huv (mem_singleton.mp h2)
         have := (mem_filter.mp hbvG).2; rw [← mem_singleton.mp h2, hbc0] at this; omega
     refine ⟨mem_filter.mpr ⟨mem_univ _, hw_outG (bcol u) hbu_notG⟩, card_pos.mpr ⟨bcol v, mem_filter.mpr ⟨hbvG, fun huU => ?_⟩⟩⟩
     have h1 := (hG_iff_ncf (bcol v) (mem_filter.mp hbvG).2 (hb_ne_cf v (mem_filter.mp hvA).1) u (mem_filter.mp huA).1).mp huU
     exact hbu_notG (h1 ▸ hbvG)
 ·
   intro hG3 v1 hv1 v2 hv2 h12 hd1 hd2 hgf1 hgf2
   have hnot_iff : ∀ hiff : ∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v, False := fun hiff => by
     have hsub : G.erase (bcol v1) ⊆ G.filter fun c => v1 ∉ mkU L c3 c := fun c hc => by
       obtain ⟨hne, hcG⟩ := mem_erase.mp hc
       exact mem_filter.mpr ⟨hcG, fun hvU => hne ((hiff c (mem_filter.mp hcG).2 v1 (mem_filter.mp hv1).1).mp hvU)⟩
     have hle := card_le_card hsub
     by_cases hm : bcol v1 ∈ G
     · rw [card_erase_of_mem hm, hG3] at hle; omega
     · rw [erase_eq_of_notMem hm, hG3] at hle; omega
   rcases hmode with ⟨_, _, hiff, _⟩ | ⟨_, _, hiff, _⟩ |
       ⟨_, hpen0, c0, c_free, hc0f, hwc0, hb_ne_cf, _, hb_inj, hG_iff_ncf, _, _⟩
   · exact absurd hiff hnot_iff
   · exact absurd hiff hnot_iff
   · refine ⟨fun u huA c => hpen0 u (mem_filter.mp huA).1 c, fun u huA hdu0 hbuG => ?_⟩
     have hcfG : c_free ∈ G := by
       by_contra hncf
       have hsub : G.erase (bcol v1) ⊆ G.filter fun c => v1 ∉ mkU L c3 c := fun c hc => by
         obtain ⟨hne, hcG⟩ := mem_erase.mp hc
         exact mem_filter.mpr ⟨hcG, fun hvU => hne ((hG_iff_ncf c (mem_filter.mp hcG).2 (fun h => hncf (h ▸ hcG)) v1 (mem_filter.mp hv1).1).mp hvU)⟩
       have hle := card_le_card hsub
       by_cases hm : bcol v1 ∈ G; rw [card_erase_of_mem hm, hG3] at hle; omega; rw [erase_eq_of_notMem hm, hG3] at hle; omega
     have hbv_inG : ∀ v ∈ Act, (G.filter fun c => v ∉ mkU L c3 c).card ≤ 1 → bcol v ∈ G := fun v hvA hgf => by
       by_contra hnot
       have hsub : G.erase c_free ⊆ G.filter fun c => v ∉ mkU L c3 c := fun c hc => by
         obtain ⟨hne, hcG⟩ := mem_erase.mp hc
         exact mem_filter.mpr ⟨hcG, fun hvU => hnot ((hG_iff_ncf c (mem_filter.mp hcG).2 hne v (mem_filter.mp hvA).1).mp hvU ▸ hcG)⟩
       have hle := (card_le_card hsub).trans hgf; rw [card_erase_of_mem hcfG, hG3] at hle; omega
     have hb1G := hbv_inG v1 hv1 hgf1; have hb2G := hbv_inG v2 hv2 hgf2
     have hb12 : bcol v1 ≠ bcol v2 := fun h => by
       have hc0 := hb_inj v1 (mem_filter.mp hv1).1 v2 (mem_filter.mp hv2).1 h12 h
       have hw0 := (mem_filter.mp hb1G).2; rw [hc0] at hw0; omega
     have hG_eq : G = {c_free, bcol v1, bcol v2} := by
       symm; refine eq_of_subset_of_card_le (insert_subset hcfG (insert_subset hb1G (singleton_subset_iff.mpr hb2G))) ?_
       rw [card_insert_of_notMem (by simp [Ne.symm (hb_ne_cf v1 (mem_filter.mp hv1).1), Ne.symm (hb_ne_cf v2 (mem_filter.mp hv2).1)]), card_pair hb12, hG3]
     rw [hG_eq] at hbuG
     rcases mem_insert.mp hbuG with h1 | h2
     · exact hb_ne_cf u (mem_filter.mp huA).1 h1
     · rcases mem_insert.mp h2 with h3 | h4
       · have huv1 : u ≠ v1 := fun h => by rw [h] at hdu0; omega
         have hc0 := hb_inj u (mem_filter.mp huA).1 v1 (mem_filter.mp hv1).1 huv1 h3
         have hw0 := (mem_filter.mp hb1G).2; rw [← h3, hc0] at hw0; omega
       · have huv2 : u ≠ v2 := fun h => by rw [h] at hdu0; omega
         have hc0 := hb_inj u (mem_filter.mp huA).1 v2 (mem_filter.mp hv2).1 huv2 (mem_singleton.mp h4)
         have hw0 := (mem_filter.mp hb2G).2; rw [← mem_singleton.mp h4, hc0] at hw0; omega
 ·
   intro v1 hv1 v2 hv2 h12
   rcases hmode with ⟨h0, _⟩ | ⟨_, hinj, _, c_a, c_b, hcab, hp⟩ | ⟨_, h0, _⟩
   · have he : (univ.filter fun c : Fin 7 => c ≠ bcol v1 ∧ c ≠ bcol v2 ∧ (pen v1 c = 1 ∨ pen v2 c = 1)) = ∅ :=
       eq_empty_iff_forall_notMem.mpr fun c hc => by
         rcases (mem_filter.mp hc).2.2.2 with h | h
         · rw [h0 v1 (mem_filter.mp hv1).1 c] at h; omega
         · rw [h0 v2 (mem_filter.mp hv2).1 c] at h; omega
     rw [he, card_empty]; omega
   · have hbn : bcol v1 ≠ bcol v2 := hinj v1 (mem_filter.mp hv1).1 v2 (mem_filter.mp hv2).1 h12
     by_cases h1 : bcol v1 = c_a ∨ bcol v1 = c_b
     · rcases h1 with ha1 | hb1
       · refine (card_le_card (t := {c_b}) fun c hc => mem_singleton.mpr ?_).trans (by rw [card_singleton])
         obtain ⟨_, hne1, hne2, hpen⟩ := mem_filter.mp hc
         rcases hpen with hp1 | hp2
         · rw [hp v1 (mem_filter.mp hv1).1 c] at hp1
           have h : (bcol v1 = c_a ∧ c = c_b) ∨ (bcol v1 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at hp1; omega
           rcases h with ⟨_, h2⟩ | ⟨h2, _⟩; exact h2; exact absurd (ha1.symm.trans h2) hcab
         · rw [hp v2 (mem_filter.mp hv2).1 c] at hp2
           have h : (bcol v2 = c_a ∧ c = c_b) ∨ (bcol v2 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at hp2; omega
           rcases h with ⟨h2, _⟩ | ⟨h2, h3⟩
           · exact absurd (ha1.trans h2.symm) hbn
           · exact absurd (h3.trans ha1.symm) hne1
       · refine (card_le_card (t := {c_a}) fun c hc => mem_singleton.mpr ?_).trans (by rw [card_singleton])
         obtain ⟨_, hne1, hne2, hpen⟩ := mem_filter.mp hc
         rcases hpen with hp1 | hp2
         · rw [hp v1 (mem_filter.mp hv1).1 c] at hp1
           have h : (bcol v1 = c_a ∧ c = c_b) ∨ (bcol v1 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at hp1; omega
           rcases h with ⟨h2, _⟩ | ⟨_, h2⟩; exact absurd (h2.symm.trans hb1) hcab; exact h2
         · rw [hp v2 (mem_filter.mp hv2).1 c] at hp2
           have h : (bcol v2 = c_a ∧ c = c_b) ∨ (bcol v2 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at hp2; omega
           rcases h with ⟨h2, h3⟩ | ⟨h2, _⟩
           · exact absurd (h3.trans hb1.symm) hne1
           · exact absurd (hb1.trans h2.symm) hbn
     · push Not at h1
       by_cases h2 : bcol v2 = c_a ∨ bcol v2 = c_b
       · rcases h2 with ha2 | hb2
         · refine (card_le_card (t := {c_b}) fun c hc => mem_singleton.mpr ?_).trans (by rw [card_singleton])
           obtain ⟨_, _, _, hpen⟩ := mem_filter.mp hc
           rcases hpen with hp1 | hp2
           · rw [hp v1 (mem_filter.mp hv1).1 c] at hp1
             rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact h1.1 h; exact h1.2 h)] at hp1; omega
           · rw [hp v2 (mem_filter.mp hv2).1 c] at hp2
             have h : (bcol v2 = c_a ∧ c = c_b) ∨ (bcol v2 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at hp2; omega
             rcases h with ⟨_, hc⟩ | ⟨h', _⟩; exact hc; exact absurd (ha2.symm.trans h') hcab
         · refine (card_le_card (t := {c_a}) fun c hc => mem_singleton.mpr ?_).trans (by rw [card_singleton])
           obtain ⟨_, _, _, hpen⟩ := mem_filter.mp hc
           rcases hpen with hp1 | hp2
           · rw [hp v1 (mem_filter.mp hv1).1 c] at hp1
             rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact h1.1 h; exact h1.2 h)] at hp1; omega
           · rw [hp v2 (mem_filter.mp hv2).1 c] at hp2
             have h : (bcol v2 = c_a ∧ c = c_b) ∨ (bcol v2 = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at hp2; omega
             rcases h with ⟨h', _⟩ | ⟨_, hc⟩; exact absurd (h'.symm.trans hb2) hcab; exact hc
       · push Not at h2
         have he : (univ.filter fun c : Fin 7 => c ≠ bcol v1 ∧ c ≠ bcol v2 ∧ (pen v1 c = 1 ∨ pen v2 c = 1)) = ∅ :=
           eq_empty_iff_forall_notMem.mpr fun c hc => by
             rcases (mem_filter.mp hc).2.2.2 with hp1 | hp2
             · rw [hp v1 (mem_filter.mp hv1).1 c, if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact h1.1 h; exact h1.2 h)] at hp1; omega
             · rw [hp v2 (mem_filter.mp hv2).1 c, if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact h2.1 h; exact h2.2 h)] at hp2; omega
         rw [he, card_empty]; omega
   · have he : (univ.filter fun c : Fin 7 => c ≠ bcol v1 ∧ c ≠ bcol v2 ∧ (pen v1 c = 1 ∨ pen v2 c = 1)) = ∅ :=
       eq_empty_iff_forall_notMem.mpr fun c hc => by
         rcases (mem_filter.mp hc).2.2.2 with h | h
         · rw [h0 v1 (mem_filter.mp hv1).1 c] at h; omega
         · rw [h0 v2 (mem_filter.mp hv2).1 c] at h; omega
     rw [he, card_empty]; omega
 ·
   rintro hG2 v0 hv0 v1 hv1 v2 hv2 h01 h02 h12 _ hgf1 ⟨hb0G, hb1G⟩
   have hb01 : bcol v0 ≠ bcol v1 := by
     rcases hmode with ⟨_, hinj, _⟩ | ⟨_, hinj, _⟩ | ⟨_, _, c0, _, _, hwc0, _, _, hinj, _⟩
     · exact hinj v0 (mem_filter.mp hv0).1 v1 (mem_filter.mp hv1).1 h01
     · exact hinj v0 (mem_filter.mp hv0).1 v1 (mem_filter.mp hv1).1 h01
     · intro heq; have hc0 := hinj v0 (mem_filter.mp hv0).1 v1 (mem_filter.mp hv1).1 h01 heq
       have hw0 := (mem_filter.mp hb0G).2; rw [hc0] at hw0; omega
   have hG_eq : G = {bcol v0, bcol v1} := by
     symm; refine eq_of_subset_of_card_le (insert_subset hb0G (singleton_subset_iff.mpr hb1G)) (by rw [card_pair hb01, hG2])
   rcases hmode with ⟨_, hinj, hiff, _⟩ | ⟨_, hinj, hiff, _⟩ |
       ⟨_, _, c0, c_free, _, hwc0, hb_ne_cf, _, hinj, hG_iff_ncf, _, _⟩
   · have hfeq : G.filter (fun c => v2 ∉ mkU L c3 c) = G := by
       refine filter_eq_self.mpr fun c hcG hv2U => ?_
       have heq := (hiff c (mem_filter.mp hcG).2 v2 (mem_filter.mp hv2).1).mp hv2U
       rw [hG_eq] at hcG; rcases mem_insert.mp hcG with h1 | h2
       · exact hinj v2 (mem_filter.mp hv2).1 v0 (mem_filter.mp hv0).1 h02.symm (heq.symm.trans h1)
       · exact hinj v2 (mem_filter.mp hv2).1 v1 (mem_filter.mp hv1).1 h12.symm (heq.symm.trans (mem_singleton.mp h2))
     rw [hfeq, hG2] at hgf1; omega
   · have hfeq : G.filter (fun c => v2 ∉ mkU L c3 c) = G := by
       refine filter_eq_self.mpr fun c hcG hv2U => ?_
       have heq := (hiff c (mem_filter.mp hcG).2 v2 (mem_filter.mp hv2).1).mp hv2U
       rw [hG_eq] at hcG; rcases mem_insert.mp hcG with h1 | h2
       · exact hinj v2 (mem_filter.mp hv2).1 v0 (mem_filter.mp hv0).1 h02.symm (heq.symm.trans h1)
       · exact hinj v2 (mem_filter.mp hv2).1 v1 (mem_filter.mp hv1).1 h12.symm (heq.symm.trans (mem_singleton.mp h2))
     rw [hfeq, hG2] at hgf1; omega
   ·
     have hcf_notG : c_free ∉ G := fun h => by
       rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
       · exact hb_ne_cf v0 (mem_filter.mp hv0).1 h1.symm
       · exact hb_ne_cf v1 (mem_filter.mp hv1).1 (mem_singleton.mp h2).symm
     have hfeq : G.filter (fun c => v2 ∉ mkU L c3 c) = G := by
       refine filter_eq_self.mpr fun c hcG hv2U => ?_
       have hncf : c ≠ c_free := fun h => hcf_notG (h ▸ hcG)
       have heq := (hG_iff_ncf c (mem_filter.mp hcG).2 hncf v2 (mem_filter.mp hv2).1).mp hv2U
       rw [hG_eq] at hcG; rcases mem_insert.mp hcG with h1 | h2
       · have hc0 := hinj v2 (mem_filter.mp hv2).1 v0 (mem_filter.mp hv0).1 h02.symm (heq.symm.trans h1)
         have hw0 := (mem_filter.mp hb0G).2; rw [← h1, heq, hc0] at hw0; omega
       · have hc0 := hinj v2 (mem_filter.mp hv2).1 v1 (mem_filter.mp hv1).1 h12.symm (heq.symm.trans (mem_singleton.mp h2))
         have hw0 := (mem_filter.mp hb1G).2; rw [← mem_singleton.mp h2, heq, hc0] at hw0; omega
     rw [hfeq, hG2] at hgf1; omega
 ·
   intro u huA v hvA huv c hpuc
   rcases hmode with ⟨h0, _⟩ | ⟨_, hinj, _, c_a, c_b, hcab, hp⟩ | ⟨_, h0, _⟩
   · rw [h0 u (mem_filter.mp huA).1 c] at hpuc; omega
   · rw [hp u (mem_filter.mp huA).1 c] at hpuc
     have h1 : (bcol u = c_a ∧ c = c_b) ∨ (bcol u = c_b ∧ c = c_a) := by by_contra hn; rw [if_neg hn] at hpuc; omega
     rw [hp v (mem_filter.mp hvA).1 c]; refine if_neg fun h2 => ?_
     have hbn := hinj u (mem_filter.mp huA).1 v (mem_filter.mp hvA).1 huv
     rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
     · exact hbn (ha1.trans ha2.symm)
     · exact hcab (ha2.symm.trans hb1)
     · exact hcab (ha1.symm.trans hb2)
     · exact hbn (hb1.trans hb2.symm)
   · rw [h0 u (mem_filter.mp huA).1 c] at hpuc; omega
private lemma precover_P_ge_3_s23_n0_1 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (hL4_P_le1 : ∀ b ∈ mkL4 L, (b ∩ univ.filter (fun v : Fin 13 => mkD4 L v ≤ 1)).card ≤ 1)
   (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7) (pen : Fin 13 → Fin 7 → ℕ)
   (hsum_w : ∑ c : Fin 7, w c ≤ 5)
   (hbcol_mem : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), v ∈ mkU L c3 (bcol v))
   (hforb_cnt : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v)
   (hav_lb : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), ∀ c : Fin 7, v ∉ mkU L c3 c →
     6 - 2 * mkD3 L v - 3 * w c - pen v c ≤ (mkRv L v \ mkU L c3 c).card)
   (hmode :
     let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
     ((∀ v ∈ P, ∀ c, pen v c = 0) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      (P.card = 4 → ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v)) ∨
     (P.card = 3 ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      ∃ c_a c_b : Fin 7, c_a ≠ c_b ∧
        ∀ v ∈ P, ∀ c : Fin 7, pen v c = if (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) then 1 else 0) ∨
     (P.card = 3 ∧
      (∀ v ∈ P, ∀ c, pen v c = 0) ∧
      ∃ c0 c_free : Fin 7, c0 ≠ c_free ∧ 1 ≤ w c0 ∧
        (∀ v ∈ P, bcol v ≠ c_free) ∧
        (P.filter fun v => bcol v = c0).card ≤ 2 ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u = bcol v → bcol u = c0) ∧
        (∀ c : Fin 7, w c = 0 → c ≠ c_free → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
        (w c0 = 1 → ∀ v ∈ P, v ∈ mkU L c3 c0 ↔ bcol v = c0) ∧
        (w c_free = 0 → ∀ v ∈ P, v ∈ mkU L c3 c_free → 1 ≤ mkD3 L v)))
   (hs23 : (univ.filter fun c : Fin 7 => w c = 0).card = 2 ∨
           (univ.filter fun c : Fin 7 => w c = 0).card = 3)
   (hAct_le3 : ((univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1).card ≤ 3)
   (u0 : Fin 13)
   (hu0A : u0 ∈ (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1)
   (hu0_d0 : mkD3 L u0 = 0)
   (hoth_d1 : ∀ v ∈ (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1, v ≠ u0 → mkD3 L v = 1) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 let Act := P.filter fun v => mkD3 L v ≤ 1
 let G := univ.filter fun c : Fin 7 => w c = 0
 let M := univ.filter fun c : Fin 7 => w c = 1
 change G.card = 2 ∨ G.card = 3 at hs23
 change Act.card ≤ 3 at hAct_le3
 change u0 ∈ Act at hu0A
 change ∀ v ∈ Act, v ≠ u0 → mkD3 L v = 1 at hoth_d1
 obtain ⟨hM3, hM5, hpen_le1, hpen_uniq, hforb0, hb_inj_G, hpenG_uniq, hgf0_imp, hs3_two_d1, _, _, _⟩ :=
   s23_mode_props L c3 w bcol pen hsum_w hbcol_mem hforb_cnt hmode hs23
 change 3 ≤ M.card at hM3
 change G.card = 2 → M.card = 5 ∧ ∀ c : Fin 7, c ∉ G → w c = 1 at hM5
 have hu0P : u0 ∈ P := (mem_filter.mp hu0A).1
 let D1 := Act.erase u0
 have hD1_le2 : D1.card ≤ 2 := by rw [card_erase_of_mem hu0A]; omega
 let dropG : Fin 7 → Prop := fun c => (∃ v ∈ D1, pen v c = 1) ∧ ∀ u ∈ Act, bcol u ≠ c
 let A_G : Fin 7 → Finset (Fin 13) := fun c =>
   if dropG c then (Act.filter fun u => u ∉ mkU L c3 c).erase u0
   else Act.filter fun u => u ∉ mkU L c3 c
 have hG_forb : ∀ c ∈ G, ∀ v ∈ A_G c, v ∉ mkU L c3 c := fun c _ v hv => by
   dsimp only [A_G] at hv; split_ifs at hv
   · exact (mem_filter.mp (mem_erase.mp hv).2).2
   · exact (mem_filter.mp hv).2
 have hAG_v_iff : ∀ c ∈ G, ∀ v ∈ D1, v ∈ A_G c ↔ v ∉ mkU L c3 c := fun c _ v hvD => by
   have hvA := (mem_erase.mp hvD).2; have hvu := (mem_erase.mp hvD).1
   dsimp only [A_G]; split_ifs
   · simp only [mem_erase, mem_filter]; exact ⟨fun h => h.2.2, fun h => ⟨hvu, hvA, h⟩⟩
   · simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hvA, h⟩⟩
 have hGcap_0 : ∀ c ∈ G, ∀ v ∈ A_G c,
     (A_G c).card + ((if v = u0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - 1) ≤ (mkRv L v \ mkU L c3 c).card := by
   intro c hcG v hv
   have hvA : v ∈ Act := by
     dsimp only [A_G] at hv; split_ifs at hv; exact (mem_filter.mp (mem_erase.mp hv).2).1; exact (mem_filter.mp hv).1
   have hvU := hG_forb c hcG v hv
   have hav := hav_lb v (mem_filter.mp hvA).1 c hvU
   rw [(mem_filter.mp hcG).2] at hav
   have hp1 := hpen_le1 v hvA c
   have hAc3 : (A_G c).card ≤ 3 := by
     dsimp only [A_G]; split_ifs
     · exact (card_le_card (erase_subset _ _)).trans ((card_le_card (filter_subset _ _)).trans hAct_le3)
     · exact (card_le_card (filter_subset _ _)).trans hAct_le3
   by_cases hvu : v = u0
   · rw [hvu] at hp1; rw [hvu, hu0_d0] at hav ⊢; rw [if_pos rfl]; omega
   · have hd1 := hoth_d1 v hvA hvu
     rw [hd1] at hav ⊢; rw [if_neg hvu]
     by_cases hp : pen v c = 0
     · omega
     · have hp_eq : pen v c = 1 := by omega
       by_cases hhit : ∃ u ∈ Act, bcol u = c
       · obtain ⟨u, huA, hbu⟩ := hhit
         have huU : u ∈ mkU L c3 c := hbu ▸ hbcol_mem u (mem_filter.mp huA).1
         have hS2 : (Act.filter fun y => y ∉ mkU L c3 c).card ≤ 2 := by
           have hsub : Act.filter (fun y => y ∉ mkU L c3 c) ⊆ Act.erase u := fun y hy =>
             mem_erase.mpr ⟨fun h => (mem_filter.mp hy).2 (h ▸ huU), (mem_filter.mp hy).1⟩
           exact (card_le_card hsub).trans (by rw [card_erase_of_mem huA]; omega)
         have hAc2 : (A_G c).card ≤ 2 := by
           dsimp only [A_G]; split_ifs; exact (card_le_card (erase_subset _ _)).trans hS2; exact hS2
         omega
       · push Not at hhit
         have hdr : dropG c := ⟨⟨v, mem_erase.mpr ⟨hvu, hvA⟩, hp_eq⟩, hhit⟩
         have hu0_inS : u0 ∈ Act.filter fun y => y ∉ mkU L c3 c :=
           mem_filter.mpr ⟨hu0A, fun h => hhit u0 hu0A ((hforb0 u0 hu0A hu0_d0 c).mp h).symm⟩
         have hAc2 : (A_G c).card ≤ 2 := by
           dsimp only [A_G]; rw [if_pos hdr, card_erase_of_mem hu0_inS]
           have := (card_le_card (filter_subset (fun y => y ∉ mkU L c3 c) Act)).trans hAct_le3; omega
         omega
 have hGcap_1 : ∀ w1 ∈ D1, ∀ c ∈ G, ∀ v ∈ A_G c,
     (A_G c).card + (((if v = u0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ ({u0, w1} : Block13) then 1 else 0)) - 1) +
       (if (v = u0 ∧ w1 ∉ mkU L c3 c) ∨ (v = w1 ∧ u0 ∉ mkU L c3 c) then 1 else 0) ≤ (mkRv L v \ mkU L c3 c).card := by
   intro w1 hw1 c hcG v hv
   have h0 := hGcap_0 c hcG v hv
   have hvA : v ∈ Act := by
     dsimp only [A_G] at hv; split_ifs at hv; exact (mem_filter.mp (mem_erase.mp hv).2).1; exact (mem_filter.mp hv).1
   by_cases hvu : v = u0
   · rw [hvu, hu0_d0] at h0 ⊢; rw [if_pos rfl] at h0 ⊢; rw [if_pos (mem_insert_self _ _)]; split_ifs <;> omega
   · have hd1 := hoth_d1 v hvA hvu
     by_cases hvw : v = w1
     · rw [if_neg hvu, hd1] at h0 ⊢; rw [hvw] at h0 ⊢; rw [if_pos (mem_insert_of_mem (mem_singleton_self _))]; split_ifs <;> omega
     · have hnot : v ∉ ({u0, w1} : Block13) := by simp [hvu, hvw]
       have hnot2 : ¬ ((v = u0 ∧ w1 ∉ mkU L c3 c) ∨ (v = w1 ∧ u0 ∉ mkU L c3 c)) := by
         intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hvu h1; exact hvw h1
       rw [if_neg hnot, if_neg hnot2]; omega
 have hdropG_le1 : (G.filter dropG).card ≤ 1 := by
   by_contra hgt; push Not at hgt
   obtain ⟨c1, hc1, c2, hc2, h12⟩ := one_lt_card.mp hgt
   obtain ⟨hc1G, ⟨v1, hv1D, hp1⟩, hno1⟩ := mem_filter.mp hc1
   obtain ⟨hc2G, ⟨v2, hv2D, hp2⟩, hno2⟩ := mem_filter.mp hc2
   have h0 := (hpenG_uniq v1 (mem_erase.mp hv1D).2 c1 hc1G hp1 hno1).2 c2 hc2G h12.symm hno2 v2 (mem_erase.mp hv2D).2
   omega
 let S0 := M.filter fun c => u0 ∉ mkU L c3 c ∧ pen u0 c = 0
 let rem : Fin 13 → ℕ := fun v =>
   (if v = u0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (G.filter fun c => v ∈ A_G c).card
 have hrem_u0_ub : rem u0 ≤ 3 - (G.card - (if bcol u0 ∈ G then 1 else 0) - (G.filter dropG).card) := by
   have hsub : (G.erase (bcol u0)) \ (G.filter dropG) ⊆ G.filter fun c => u0 ∈ A_G c := fun c hc => by
     obtain ⟨hce, hnd⟩ := mem_sdiff.mp hc; obtain ⟨hne, hcG⟩ := mem_erase.mp hce
     have hndr : ¬ dropG c := fun h => hnd (mem_filter.mpr ⟨hcG, h⟩)
     refine mem_filter.mpr ⟨hcG, ?_⟩
     dsimp only [A_G]; rw [if_neg hndr]
     exact mem_filter.mpr ⟨hu0A, fun h => hne ((hforb0 u0 hu0A hu0_d0 c).mp h)⟩
   have hle := card_le_card hsub
   have hsp := card_sdiff_add_card_inter (G.erase (bcol u0)) (G.filter dropG)
   have hin : (G.erase (bcol u0) ∩ G.filter dropG).card ≤ (G.filter dropG).card := card_le_card inter_subset_right
   have her : (G.erase (bcol u0)).card = G.card - (if bcol u0 ∈ G then 1 else 0) := by
     by_cases hm : bcol u0 ∈ G; rw [card_erase_of_mem hm, if_pos hm]; rw [erase_eq_of_notMem hm, if_neg hm, Nat.sub_zero]
   dsimp only [rem]; rw [if_pos rfl, hu0_d0]; omega
 have hS0_lb : M.card - (if bcol u0 ∈ M then 1 else 0) - (if 1 ≤ (G.filter dropG).card then 0 else 1) ≤ S0.card := by
   have hsub : M \ ((if bcol u0 ∈ M then {bcol u0} else ∅) ∪ univ.filter fun c : Fin 7 => pen u0 c = 1) ⊆ S0 := fun c hc => by
     obtain ⟨hcM, hnot⟩ := mem_sdiff.mp hc
     refine mem_filter.mpr ⟨hcM, fun hU => ?_, ?_⟩
     · have hceq := (hforb0 u0 hu0A hu0_d0 c).mp hU
       exact hnot (mem_union_left _ (by rw [if_pos (hceq ▸ hcM)]; exact mem_singleton.mpr hceq))
     · have hp1 := hpen_le1 u0 hu0A c
       by_contra hne0; exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
   have hle := card_le_card hsub
   have hsp := card_sdiff_add_card_inter M ((if bcol u0 ∈ M then {bcol u0} else ∅) ∪ univ.filter fun c : Fin 7 => pen u0 c = 1)
   have hun : (M ∩ ((if bcol u0 ∈ M then {bcol u0} else ∅) ∪ univ.filter fun c : Fin 7 => pen u0 c = 1)).card ≤
       (if bcol u0 ∈ M then 1 else 0) + (univ.filter fun c : Fin 7 => pen u0 c = 1).card := by
     refine (card_le_card inter_subset_right).trans ((card_union_le _ _).trans ?_)
     by_cases hm : bcol u0 ∈ M; rw [if_pos hm, if_pos hm, card_singleton]; rw [if_neg hm, if_neg hm, card_empty]
   have hp_ub : (univ.filter fun c : Fin 7 => pen u0 c = 1).card ≤ if 1 ≤ (G.filter dropG).card then 0 else 1 := by
     by_cases hdr : 1 ≤ (G.filter dropG).card
     · rw [if_pos hdr]
       obtain ⟨cg, hcg⟩ := card_pos.mp hdr
       obtain ⟨hcgG, ⟨v1, hv1D, hp1⟩, hno1⟩ := mem_filter.mp hcg
       have h0 := (hpenG_uniq v1 (mem_erase.mp hv1D).2 cg hcgG hp1 hno1).1 u0 hu0A (mem_erase.mp hv1D).1.symm
       have he : (univ.filter fun c : Fin 7 => pen u0 c = 1) = ∅ :=
         eq_empty_iff_forall_notMem.mpr fun c hc => by have := (mem_filter.mp hc).2; rw [h0 c] at this; omega
       rw [he, card_empty]
     · rw [if_neg hdr]; exact hpen_uniq u0 hu0A
   omega
 have hb0_disj : ¬ (bcol u0 ∈ G ∧ bcol u0 ∈ M) := fun ⟨h1, h2⟩ => by
   have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
 have hrun0_tail : ∀ (hd : List (Fin 7 × Finset (Fin 13))) (S : Finset (Fin 7)),
     hd.length ≤ 1 → (∀ p ∈ hd, p.1 ∈ M ∧ ∀ v ∈ p.2, v ∈ D1 ∧ v ∉ mkU L c3 p.1 ∧ pen v p.1 = 0 ∧ p.2 = {v}) →
     (∀ c ∈ S, c ∈ S0 ∧ ∀ p ∈ hd, p.1 ≠ c) → rem u0 ≤ S.card →
     (∀ v ∈ D1, rem v ≤ (hd.filter fun p => decide (v ∈ p.2)).length) →
     _ := fun hd S hhd_le1 hhd_ok hS_ok hS_ge hD1_cov => by
   let tail : List (Fin 7 × Finset (Fin 13)) := (S.toList.take (rem u0)).map fun c => (c, ({u0} : Finset (Fin 13)))
   let pre : List (Fin 7 × Finset (Fin 13)) := hd ++ tail
   have htail_len : tail.length = rem u0 := by simp [tail, List.length_take, length_toList, Nat.min_eq_left hS_ge]
   have htail_nd : (tail.map Prod.fst).Nodup := by
     have heq : tail.map Prod.fst = S.toList.take (rem u0) := by simp [tail, Function.comp_def]
     rw [heq]; exact (S.nodup_toList).sublist (List.take_sublist _ _)
   have htail_mem : ∀ p ∈ tail, p.1 ∈ S ∧ p.2 = {u0} := fun p hp => by
     obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
     exact ⟨mem_toList.mp (List.mem_of_mem_take hc), rfl⟩
   have hrem_le3 : rem u0 ≤ 3 := by dsimp only [rem]; rw [if_pos rfl, hu0_d0]; omega
   have hlen : pre.length + G.card ≤ 7 := by
     rw [List.length_append, htail_len]; rcases hs23 with hG2 | hG3
     · omega
     ·
       have : rem u0 ≤ 2 := by
         have h1 := hrem_u0_ub; have h2 := hdropG_le1
         by_cases hm : bcol u0 ∈ G
         · rw [if_pos hm] at h1; omega
         · rw [if_neg hm] at h1; omega
       omega
   refine sched_0edge_list L hsize hlin hcov hb4 c3 hP_d4 u0 hu0P G pre hlen ?_ ?_ A_G ?_ hG_forb ?_ ?_ hGcap_0
   · rw [List.map_append, List.nodup_append]
     refine ⟨?_, htail_nd, fun c hc1 d hc2 hcd => ?_⟩
     · cases hd with
       | nil => simp
       | cons p t =>
         have : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hhd_le1; omega)
         rw [this]; simp
     · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc1
       obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hc2
       exact (hS_ok q.1 (htail_mem q hq).1).2 p hp (hcd.trans hqeq.symm)
   · intro p hp hm
     rcases List.mem_append.mp hp with h1 | h2
     · have := (mem_filter.mp hm).2; have := (mem_filter.mp (hhd_ok p h1).1).2; omega
     · have := (mem_filter.mp hm).2; have := (mem_filter.mp (mem_filter.mp (hS_ok p.1 (htail_mem p h2).1).1).1).2; omega
   · intro p hp v hv
     rcases List.mem_append.mp hp with h1 | h2
     · exact ((hhd_ok p h1).2 v hv).2.1
     · rw [(htail_mem p h2).2] at hv; rw [mem_singleton.mp hv]
       exact (mem_filter.mp (hS_ok p.1 (htail_mem p h2).1).1).2.1
   · intro v hvP
     by_cases hvA : v ∈ Act
     · by_cases hvu : v = u0
       · rw [hvu, if_pos rfl, hu0_d0]
         have hfil : rem u0 ≤ (pre.filter fun p => decide (u0 ∈ p.2)).length := by
           dsimp only [pre]; rw [List.filter_append, List.length_append]
           have ht : (tail.filter fun p => decide (u0 ∈ p.2)).length = rem u0 := by
             rw [List.filter_eq_self.mpr (fun p hp => decide_eq_true ((htail_mem p hp).2 ▸ mem_singleton_self u0)), htail_len]
           omega
         dsimp only [rem] at hfil; rw [if_pos rfl, hu0_d0] at hfil; omega
       · have hvD : v ∈ D1 := mem_erase.mpr ⟨hvu, hvA⟩
         have hcov := hD1_cov v hvD
         have hfil : (hd.filter fun p => decide (v ∈ p.2)).length ≤ (pre.filter fun p => decide (v ∈ p.2)).length := by
           rw [List.filter_append, List.length_append]; omega
         dsimp only [rem] at hcov; rw [if_neg hvu] at hcov; rw [if_neg hvu]; omega
     · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hvP, by omega⟩)
       split_ifs <;> omega
   · intro i v hv
     by_cases hi : i.1 < hd.length
     · have hget : pre.get i = hd.get ⟨i.1, hi⟩ := by simp [pre, List.get_eq_getElem, List.getElem_append_left hi]
       have hpm := hhd_ok (pre.get i) (hget ▸ List.get_mem hd ⟨i.1, hi⟩)
       obtain ⟨hvD, hvU, hpen0, hp_eq⟩ := hpm.2 v hv
       have hi0 : i.1 = 0 := by omega
       have htake0 : (pre.take i.1).length = 0 := by rw [hi0]; simp
       have hpf0 : ((pre.take i.1).filter fun p => decide (v ∉ mkU L c3 p.1)).length = 0 := by
         have := List.length_filter_le (fun p : Fin 7 × Finset (Fin 13) => decide (v ∉ mkU L c3 p.1)) (pre.take i.1); omega
       have hav := hav_lb v (mem_filter.mp (mem_erase.mp hvD).2).1 (pre.get i).1 hvU
       rw [hoth_d1 v (mem_erase.mp hvD).2 (mem_erase.mp hvD).1, (mem_filter.mp hpm.1).2, hpen0] at hav
       rw [hp_eq, card_singleton, hpf0]; omega
     · have hge : hd.length ≤ i.1 := Nat.le_of_not_lt hi
       have hmem_t : pre.get i ∈ tail := by
         have h1 : pre.get i = tail.get ⟨i.1 - hd.length, by have := i.2; simp only [pre, List.length_append] at this; omega⟩ := by
           simp only [pre, List.get_eq_getElem, List.getElem_append_right hge]
         rw [h1]; exact List.get_mem tail _
       obtain ⟨hcS, hp_eq⟩ := htail_mem (pre.get i) hmem_t
       rw [hp_eq] at hv; rw [mem_singleton.mp hv, hp_eq, card_singleton, if_pos rfl, hu0_d0]
       obtain ⟨hcM, hu0U, hpen0⟩ := mem_filter.mp (hS_ok (pre.get i).1 hcS).1
       have hav := hav_lb u0 hu0P (pre.get i).1 hu0U
       rw [hu0_d0, (mem_filter.mp hcM).2, hpen0] at hav; omega
 by_cases hgf0 : ∃ u ∈ D1, (G.filter fun c => u ∉ mkU L c3 c).card = 0
 ·
   obtain ⟨u, huD, hgf_u0⟩ := hgf0
   have huA := (mem_erase.mp huD).2; have hu_ne := (mem_erase.mp huD).1
   obtain ⟨hG2, hw_outG, hpen0, hu_notM, hoth_M⟩ := hgf0_imp u huA (hoth_d1 u huA hu_ne) hgf_u0
   have hM5 := (hM5 hG2).1
   obtain ⟨hb0M, _⟩ := hoth_M u0 hu0A hu_ne.symm
   have hdrop0 : ∀ c ∈ G, ¬ dropG c := fun c _ ⟨⟨v, hvD, hp⟩, _⟩ => by rw [hpen0 v (mem_erase.mp hvD).2 c] at hp; omega
   have hrem_u0_1 : rem u0 = 1 := by
     have hfeq : G.filter (fun c => u0 ∈ A_G c) = G := by
       ext c; simp only [mem_filter, and_iff_left_iff_imp]; intro hcG
       dsimp only [A_G]; rw [if_neg (hdrop0 c hcG)]
       refine mem_filter.mpr ⟨hu0A, fun hU => ?_⟩
       have := (hforb0 u0 hu0A hu0_d0 c).mp hU
       exact hb0_disj ⟨this ▸ hcG, hb0M⟩
     dsimp only [rem]; rw [if_pos rfl, hu0_d0, hfeq, hG2]
   obtain ⟨c_init, hc_in⟩ := card_pos.mp (show 0 < (M.erase (bcol u0)).card by rw [card_erase_of_mem hb0M, hM5]; omega)
   obtain ⟨hc_ne_b0, hc_inM⟩ := mem_erase.mp hc_in
   have he0 : ({u0, u} : Block13) ∈ L.filter fun e => e.card = 2 :=
     pair_L2_of_d3_0 L hsize hcov hb4 hL4_P_le1 hu0P (mem_filter.mp huA).1 hu_ne.symm hu0_d0
   have hc_notG : c_init ∉ G := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hc_inM).2; omega
   have hu0_free : u0 ∉ mkU L c3 c_init := fun h => hc_ne_b0 ((hforb0 u0 hu0A hu0_d0 c_init).mp h)
   have hu_free : u ∉ mkU L c3 c_init := hu_notM c_init hc_inM
   by_cases hw_ex : ∃ w1 ∈ D1.erase u, rem w1 = 1
   · obtain ⟨w1, hw1m, hrem_w1⟩ := hw_ex
     obtain ⟨hw1_neu, hw1D⟩ := mem_erase.mp hw1m
     have hw1A := (mem_erase.mp hw1D).2; have hw1_ne0 := (mem_erase.mp hw1D).1
     have hm1_pos : 0 < (((M.erase c_init).erase (bcol u0)).filter fun c => w1 ∉ mkU L c3 c).card := by
       let M3 := (M.erase c_init).erase (bcol u0)
       change 0 < (M3.filter fun c => w1 ∉ mkU L c3 c).card
       have hM3c : M3.card = 3 := by
         dsimp only [M3]; rw [card_erase_of_mem (mem_erase.mpr ⟨hc_ne_b0.symm, hb0M⟩), card_erase_of_mem hc_inM, hM5]
       have hsp := card_sdiff_add_card_inter M3 (univ.filter fun c : Fin 7 => w1 ∈ mkU L c3 c)
       have hfeq : M3 \ (univ.filter fun c : Fin 7 => w1 ∈ mkU L c3 c) = M3.filter fun c => w1 ∉ mkU L c3 c := by
         ext c; simp only [mem_sdiff, mem_filter, mem_univ, true_and]
       have hle2 : (M3 ∩ univ.filter fun c : Fin 7 => w1 ∈ mkU L c3 c).card ≤ 1 + mkD3 L w1 :=
         (card_le_card inter_subset_right).trans (hforb_cnt w1 (mem_filter.mp hw1A).1)
       rw [hoth_d1 w1 hw1A hw1_ne0] at hle2; rw [hfeq, hM3c] at hsp; omega
     obtain ⟨m1, hm1⟩ := card_pos.mp hm1_pos
     obtain ⟨hm1_er, hw1_m1⟩ := mem_filter.mp hm1
     obtain ⟨hm1_neb0, hm1_er2⟩ := mem_erase.mp hm1_er
     obtain ⟨hm1_neci, hm1M⟩ := mem_erase.mp hm1_er2
     refine sched_1edge_list L hsize hlin hcov hb4 c3 hP_d4 u0 hu0P u0 u he0 c_init hu0_free hu_free G hc_notG
       [(m1, {w1}), (bcol u0, {u})] (by simp; omega) (by simp [hm1_neb0])
       (fun p hp hm => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl
         · dsimp only at hm; have := (mem_filter.mp hm).2; have := (mem_filter.mp hm1M).2; omega
         · dsimp only at hm; have := (mem_filter.mp hm).2; have := (mem_filter.mp hb0M).2; omega)
       (fun p hp => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl; exact hm1_neci; exact hc_ne_b0.symm)
       A_G
       (fun p hp v hv => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl
         · rw [mem_singleton.mp hv]; exact hw1_m1
         · rw [mem_singleton.mp hv]; exact hu_notM (bcol u0) hb0M)
       hG_forb
       (fun v hvP => by
         by_cases hvA : v ∈ Act
         · by_cases hvu0 : v = u0
           · rw [hvu0, if_pos rfl, if_pos (mem_insert_self _ _)]
             dsimp only [rem] at hrem_u0_1; rw [if_pos rfl, hu0_d0] at hrem_u0_1; rw [hu0_d0]; omega
           · by_cases hvu : v = u
             · rw [hvu, if_neg hu_ne, hoth_d1 u huA hu_ne, if_pos (mem_insert_of_mem (mem_singleton_self _))]
               have h1 : 0 < (([(m1, ({w1} : Finset (Fin 13))), (bcol u0, {u})]).filter fun p => decide (u ∈ p.2)).length :=
                 List.length_pos_of_mem (a := (bcol u0, {u})) (List.mem_filter.mpr ⟨by simp, decide_eq_true (mem_singleton_self u)⟩)
               omega
             · have hvD : v ∈ D1 := mem_erase.mpr ⟨hvu0, hvA⟩
               have hvw : v = w1 := by
                 have hD1_eq : D1 = {u, w1} := by
                   symm; refine eq_of_subset_of_card_le (insert_subset huD (singleton_subset_iff.mpr hw1D)) (by rw [card_pair hw1_neu.symm]; omega)
                 rw [hD1_eq] at hvD; rcases mem_insert.mp hvD with h1 | h2; exact absurd h1 hvu; exact mem_singleton.mp h2
               rw [hvw, if_neg hw1_ne0, hoth_d1 w1 hw1A hw1_ne0, if_neg (by simp [hw1_ne0, hw1_neu])]
               have h1 : 0 < (([(m1, ({w1} : Finset (Fin 13))), (bcol u0, {u})]).filter fun p => decide (w1 ∈ p.2)).length :=
                 List.length_pos_of_mem (a := (m1, {w1})) (List.mem_filter.mpr ⟨by simp, decide_eq_true (mem_singleton_self w1)⟩)
               dsimp only [rem] at hrem_w1; rw [if_neg hw1_ne0, hoth_d1 w1 hw1A hw1_ne0] at hrem_w1; omega
         · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hvP, by omega⟩)
           split_ifs <;> omega)
       (fun i v hv => by
         rcases i with ⟨i, hi⟩; simp only [List.length_cons, List.length_nil] at hi; interval_cases i
         · simp only [List.get_eq_getElem, List.getElem_cons_zero] at hv ⊢
           have hnot2 : ¬ ((w1 = u0 ∧ u ∉ mkU L c3 m1) ∨ (w1 = u ∧ u0 ∉ mkU L c3 m1)) := by
             intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hw1_ne0 h1; exact hw1_neu h1
           rw [mem_singleton.mp hv, card_singleton, if_neg hw1_ne0, hoth_d1 w1 hw1A hw1_ne0, if_neg (by simp [hw1_ne0, hw1_neu]), if_neg hnot2]
           have hav := hav_lb w1 (mem_filter.mp hw1A).1 m1 hw1_m1
           rw [hoth_d1 w1 hw1A hw1_ne0, (mem_filter.mp hm1M).2, hpen0 w1 hw1A m1] at hav
           simp only [List.take_zero, List.filter_nil, List.length_nil]; omega
         · simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at hv ⊢
           rw [mem_singleton.mp hv, card_singleton, if_neg hu_ne, hoth_d1 u huA hu_ne,
               if_pos (mem_insert_of_mem (mem_singleton_self _)),
               if_neg (by intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu_ne h1; exact h2 (hbcol_mem u0 hu0P))]
           have hav := hav_lb u (mem_filter.mp huA).1 (bcol u0) (hu_notM (bcol u0) hb0M)
           rw [hoth_d1 u huA hu_ne, (mem_filter.mp hb0M).2, hpen0 u huA (bcol u0)] at hav; omega)
       (hGcap_1 u huD)
   ·
     push Not at hw_ex
     refine sched_1edge_list L hsize hlin hcov hb4 c3 hP_d4 u0 hu0P u0 u he0 c_init hu0_free hu_free G hc_notG
       [(bcol u0, {u})] (by simp; omega) (by simp)
       (fun p hp hm => by simp at hp; rw [hp] at hm; dsimp only at hm; have := (mem_filter.mp hm).2; have := (mem_filter.mp hb0M).2; omega)
       (fun p hp => by simp at hp; rw [hp]; exact hc_ne_b0.symm)
       A_G
       (fun p hp v hv => by simp at hp; rw [hp] at hv ⊢; rw [mem_singleton.mp hv]; exact hu_notM (bcol u0) hb0M)
       hG_forb
       (fun v hvP => by
         by_cases hvA : v ∈ Act
         · by_cases hvu0 : v = u0
           · rw [hvu0, if_pos rfl, if_pos (mem_insert_self _ _)]
             dsimp only [rem] at hrem_u0_1; rw [if_pos rfl, hu0_d0] at hrem_u0_1; rw [hu0_d0]; omega
           · by_cases hvu : v = u
             · rw [hvu, if_neg hu_ne, hoth_d1 u huA hu_ne, if_pos (mem_insert_of_mem (mem_singleton_self _))]
               have h1 : 0 < (([(bcol u0, ({u} : Finset (Fin 13)))]).filter fun p => decide (u ∈ p.2)).length :=
                 List.length_pos_of_mem (a := (bcol u0, {u})) (List.mem_filter.mpr ⟨by simp, decide_eq_true (mem_singleton_self u)⟩)
               omega
             · have hvD : v ∈ D1 := mem_erase.mpr ⟨hvu0, hvA⟩
               have hgf1 : 1 ≤ (G.filter fun c => v ∉ mkU L c3 c).card := (hoth_M v hvA hvu).2
               have hfeq : G.filter (fun c => v ∈ A_G c) = G.filter fun c => v ∉ mkU L c3 c := by
                 ext c; simp only [mem_filter]; exact ⟨fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v hvD).mp h⟩, fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v hvD).mpr h⟩⟩
               have hne1 := hw_ex v (mem_erase.mpr ⟨hvu, hvD⟩)
               dsimp only [rem] at hne1; rw [if_neg hvu0, hoth_d1 v hvA hvu0, hfeq] at hne1
               rw [if_neg hvu0, hoth_d1 v hvA hvu0, hfeq, if_neg (by simp [hvu0, hvu])]; omega
         · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hvP, by omega⟩)
           split_ifs <;> omega)
       (fun i v hv => by
         rcases i with ⟨i, hi⟩; simp only [List.length_cons, List.length_nil] at hi; interval_cases i
         simp only [List.get_eq_getElem, List.getElem_cons_zero] at hv ⊢
         rw [mem_singleton.mp hv, card_singleton, if_neg hu_ne, hoth_d1 u huA hu_ne,
             if_pos (mem_insert_of_mem (mem_singleton_self _)),
             if_neg (by intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu_ne h1; exact h2 (hbcol_mem u0 hu0P))]
         have hav := hav_lb u (mem_filter.mp huA).1 (bcol u0) (hu_notM (bcol u0) hb0M)
         rw [hoth_d1 u huA hu_ne, (mem_filter.mp hb0M).2, hpen0 u huA (bcol u0)] at hav; omega)
       (hGcap_1 u huD)
 ·
   push Not at hgf0
   have hrem_D1_le1 : ∀ v ∈ D1, rem v ≤ 1 := fun v hvD => by
     have hvA := (mem_erase.mp hvD).2; have hvu := (mem_erase.mp hvD).1
     have hfeq : G.filter (fun c => v ∈ A_G c) = G.filter fun c => v ∉ mkU L c3 c := by
       ext c; simp only [mem_filter]; exact ⟨fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v hvD).mp h⟩, fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v hvD).mpr h⟩⟩
     have hne0 := hgf0 v hvD
     dsimp only [rem]; rw [if_neg hvu, hoth_d1 v hvA hvu, hfeq]; omega
   let D1_need := D1.filter fun v => rem v = 1
   have hD1n_le2 : D1_need.card ≤ 2 := (card_le_card (filter_subset _ _)).trans hD1_le2
   have hD1_M_ge2 : ∀ v ∈ D1, rem v = 1 → 2 ≤ (M.filter fun c => v ∉ mkU L c3 c ∧ pen v c = 0).card := fun v hvD hrv => by
     have hvA := (mem_erase.mp hvD).2; have hvu := (mem_erase.mp hvD).1
     have hfeq : G.filter (fun c => v ∈ A_G c) = G.filter fun c => v ∉ mkU L c3 c := by
       ext c; simp only [mem_filter]; exact ⟨fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v hvD).mp h⟩, fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v hvD).mpr h⟩⟩
     have hgf1 : (G.filter fun c => v ∉ mkU L c3 c).card = 1 := by
       have hne0 := hgf0 v hvD; dsimp only [rem] at hrv; rw [if_neg hvu, hoth_d1 v hvA hvu, hfeq] at hrv; omega
     have hforbG : (G.filter fun c => v ∈ mkU L c3 c).card = G.card - 1 := by
       have hsp := card_filter_add_card_filter_not (s := G) (p := fun c => v ∈ mkU L c3 c)
       omega
     have hforbM : (M.filter fun c => v ∈ mkU L c3 c).card ≤ 2 - (G.card - 1) := by
       have hdj : Disjoint (G.filter fun c => v ∈ mkU L c3 c) (M.filter fun c => v ∈ mkU L c3 c) :=
         disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp (mem_filter.mp h1).1).2; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
       have hsub : (G.filter fun c => v ∈ mkU L c3 c) ∪ (M.filter fun c => v ∈ mkU L c3 c) ⊆
           univ.filter fun c : Fin 7 => v ∈ mkU L c3 c :=
         union_subset (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
           (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
       have hle := card_le_card hsub; rw [card_union_of_disjoint hdj] at hle
       have hfc := hforb_cnt v (mem_filter.mp hvA).1; rw [hoth_d1 v hvA hvu] at hfc; omega
     have hsub : M \ ((M.filter fun c => v ∈ mkU L c3 c) ∪ univ.filter fun c : Fin 7 => pen v c = 1) ⊆
         M.filter fun c => v ∉ mkU L c3 c ∧ pen v c = 0 := fun c hc => by
       obtain ⟨hcM, hnot⟩ := mem_sdiff.mp hc
       refine mem_filter.mpr ⟨hcM, fun hU => hnot (mem_union_left _ (mem_filter.mpr ⟨hcM, hU⟩)), ?_⟩
       have hp1 := hpen_le1 v hvA c
       by_contra hne0; exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
     have hle := card_le_card hsub
     have hsp := card_sdiff_add_card_inter M ((M.filter fun c => v ∈ mkU L c3 c) ∪ univ.filter fun c : Fin 7 => pen v c = 1)
     have hun : (M ∩ ((M.filter fun c => v ∈ mkU L c3 c) ∪ univ.filter fun c : Fin 7 => pen v c = 1)).card ≤
         (M.filter fun c => v ∈ mkU L c3 c).card + (univ.filter fun c : Fin 7 => pen v c = 1).card :=
       (card_le_card inter_subset_right).trans (card_union_le _ _)
     have hpu := hpen_uniq v hvA
     rcases hs23 with hG2 | hG3
     · have := (hM5 hG2).1; omega
     · omega
   by_cases hD0 : D1_need.card = 0
   ·
     have hS0_ge : rem u0 ≤ S0.card := by
       rcases hs23 with hG2 | hG3
       · have := (hM5 hG2).1; by_cases hm : bcol u0 ∈ G <;> by_cases hm2 : bcol u0 ∈ M
         · exact absurd ⟨hm, hm2⟩ hb0_disj
         · split_ifs at hrem_u0_ub hS0_lb <;> omega
         · split_ifs at hrem_u0_ub hS0_lb <;> omega
         · split_ifs at hrem_u0_ub hS0_lb <;> omega
       · by_cases hm : bcol u0 ∈ G <;> by_cases hm2 : bcol u0 ∈ M
         · exact absurd ⟨hm, hm2⟩ hb0_disj
         · split_ifs at hrem_u0_ub hS0_lb <;> omega
         · split_ifs at hrem_u0_ub hS0_lb <;> omega
         · split_ifs at hrem_u0_ub hS0_lb <;> omega
     exact hrun0_tail [] S0 (by simp) (fun _ h => absurd h (List.not_mem_nil)) (fun _ hc => ⟨hc, fun _ h => absurd h (List.not_mem_nil)⟩) hS0_ge
       (fun v hvD => by
         have hr1 := hrem_D1_le1 v hvD
         have hne1 : rem v ≠ 1 := fun h => by
           have : 0 < D1_need.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvD, h⟩⟩; omega
         omega)
   · by_cases hD1 : D1_need.card = 1
     ·
       obtain ⟨v1, hv1eq⟩ := card_eq_one.mp hD1
       obtain ⟨hv1D, hrv1⟩ := mem_filter.mp (hv1eq ▸ mem_singleton_self v1)
       obtain ⟨m1, hm1⟩ := card_pos.mp (show 0 < (M.filter fun c => v1 ∉ mkU L c3 c ∧ pen v1 c = 0).card by
         have := hD1_M_ge2 v1 hv1D hrv1; omega)
       obtain ⟨hm1M, hv1_m1, hpen_v1⟩ := mem_filter.mp hm1
       have hS0_er_ge : rem u0 ≤ (S0.erase m1).card := by
         have her : S0.card - 1 ≤ (S0.erase m1).card := by
           by_cases hm : m1 ∈ S0; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
         rcases hs23 with hG2 | hG3
         · have := (hM5 hG2).1; by_cases h1 : bcol u0 ∈ G <;> by_cases h2 : bcol u0 ∈ M
           · exact absurd ⟨h1, h2⟩ hb0_disj
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
         ·
           have hdrop0 : (G.filter dropG).card = 0 := by
             by_contra hne0
             obtain ⟨cg, hcg⟩ := card_pos.mp (show 0 < (G.filter dropG).card by omega)
             obtain ⟨hcgG, ⟨v', hv'D, hp'⟩, _⟩ := mem_filter.mp hcg
             rcases hmode with ⟨h0, _⟩ | ⟨_, _, hiff, _⟩ | ⟨_, h0, _⟩
             · rw [h0 v' (mem_filter.mp (mem_erase.mp hv'D).2).1 cg] at hp'; omega
             · have hsub : G.erase (bcol v1) ⊆ G.filter fun c => v1 ∈ A_G c := fun c hc => by
                 obtain ⟨hne, hcG⟩ := mem_erase.mp hc
                 exact mem_filter.mpr ⟨hcG, (hAG_v_iff c hcG v1 hv1D).mpr fun hU => hne ((hiff c (mem_filter.mp hcG).2 v1 (mem_filter.mp (mem_erase.mp hv1D).2).1).mp hU)⟩
               have hle := card_le_card hsub
               have h2 : 2 ≤ (G.filter fun c => v1 ∈ A_G c).card := by
                 by_cases hm : bcol v1 ∈ G; rw [card_erase_of_mem hm, hG3] at hle; omega; rw [erase_eq_of_notMem hm, hG3] at hle; omega
               dsimp only [rem] at hrv1; rw [if_neg (mem_erase.mp hv1D).1, hoth_d1 v1 (mem_erase.mp hv1D).2 (mem_erase.mp hv1D).1] at hrv1; omega
             · rw [h0 v' (mem_filter.mp (mem_erase.mp hv'D).2).1 cg] at hp'; omega
           by_cases h1 : bcol u0 ∈ G <;> by_cases h2 : bcol u0 ∈ M
           · exact absurd ⟨h1, h2⟩ hb0_disj
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
       exact hrun0_tail [(m1, {v1})] (S0.erase m1) (by simp)
         (fun p hp => by simp at hp; rw [hp]; exact ⟨hm1M, fun v hv => by rw [mem_singleton.mp hv]; exact ⟨hv1D, hv1_m1, hpen_v1, rfl⟩⟩)
         (fun c hc => ⟨(mem_erase.mp hc).2, fun p hp => by simp at hp; rw [hp]; exact (mem_erase.mp hc).1.symm⟩)
         hS0_er_ge
         (fun v hvD => by
           have hr1 := hrem_D1_le1 v hvD
           by_cases hv1 : rem v = 1
           · have heq : v = v1 := mem_singleton.mp (hv1eq ▸ mem_filter.mpr ⟨hvD, hv1⟩)
             rw [heq] at hv1 ⊢; rw [hv1]
             exact List.length_pos_of_mem (a := (m1, {v1})) (List.mem_filter.mpr ⟨by simp, decide_eq_true (mem_singleton_self v1)⟩)
           · omega)
     ·
       obtain ⟨v1, v2, h12, hD2eq⟩ := card_eq_two.mp (show D1_need.card = 2 by omega)
       obtain ⟨hv1D, hrv1⟩ := mem_filter.mp (hD2eq ▸ mem_insert_self v1 {v2})
       obtain ⟨hv2D, hrv2⟩ := mem_filter.mp (hD2eq ▸ mem_insert_of_mem (mem_singleton_self v2))
       have hv1A := (mem_erase.mp hv1D).2; have hv1_ne0 := (mem_erase.mp hv1D).1
       have hv2A := (mem_erase.mp hv2D).2; have hv2_ne0 := (mem_erase.mp hv2D).1
       have hD1_eq : D1 = {v1, v2} := by
         symm; refine eq_of_subset_of_card_le (insert_subset hv1D (singleton_subset_iff.mpr hv2D)) (by rw [card_pair h12]; omega)
       have hci_pos : 0 < (M.filter fun c => u0 ∉ mkU L c3 c ∧ v2 ∉ mkU L c3 c).card := by
         have hsub : (M.filter fun c => v2 ∉ mkU L c3 c ∧ pen v2 c = 0).erase (bcol u0) ⊆
             M.filter fun c => u0 ∉ mkU L c3 c ∧ v2 ∉ mkU L c3 c := fun c hc => by
           obtain ⟨hne, hm⟩ := mem_erase.mp hc; obtain ⟨hcM, hv2U, _⟩ := mem_filter.mp hm
           exact mem_filter.mpr ⟨hcM, fun hU => hne ((hforb0 u0 hu0A hu0_d0 c).mp hU), hv2U⟩
         have h2 := hD1_M_ge2 v2 hv2D hrv2
         have her : 1 ≤ ((M.filter fun c => v2 ∉ mkU L c3 c ∧ pen v2 c = 0).erase (bcol u0)).card := by
           by_cases hm : bcol u0 ∈ M.filter fun c => v2 ∉ mkU L c3 c ∧ pen v2 c = 0
           · rw [card_erase_of_mem hm]; omega
           · rw [erase_eq_of_notMem hm]; omega
         exact lt_of_lt_of_le (by omega) (card_le_card hsub)
       obtain ⟨c_init, hci⟩ := card_pos.mp hci_pos
       obtain ⟨hciM, hu0_ci, hv2_ci⟩ := mem_filter.mp hci
       have hci_notG : c_init ∉ G := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hciM).2; omega
       have hm1_pos : 0 < ((M.filter fun c => v1 ∉ mkU L c3 c ∧ pen v1 c = 0).erase c_init).card := by
         have h2 := hD1_M_ge2 v1 hv1D hrv1
         by_cases hm : c_init ∈ M.filter fun c => v1 ∉ mkU L c3 c ∧ pen v1 c = 0
         · rw [card_erase_of_mem hm]; omega
         · rw [erase_eq_of_notMem hm]; omega
       obtain ⟨m1, hm1⟩ := card_pos.mp hm1_pos
       obtain ⟨hm1_neci, hm1f⟩ := mem_erase.mp hm1
       obtain ⟨hm1M, hv1_m1, hpen_v1⟩ := mem_filter.mp hm1f
       let Srem := (S0.erase c_init).erase m1
       have hSrem_ge : rem u0 - 1 ≤ Srem.card := by
         have her : S0.card - 2 ≤ Srem.card := by
           have h1 : S0.card - 1 ≤ (S0.erase c_init).card := by
             by_cases hm : c_init ∈ S0; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
           have h2 : (S0.erase c_init).card - 1 ≤ Srem.card := by
             by_cases hm : m1 ∈ S0.erase c_init
             · change (S0.erase c_init).card - 1 ≤ ((S0.erase c_init).erase m1).card; rw [card_erase_of_mem hm]
             · change (S0.erase c_init).card - 1 ≤ ((S0.erase c_init).erase m1).card; rw [erase_eq_of_notMem hm]; omega
           omega
         rcases hs23 with hG2 | hG3
         · have := (hM5 hG2).1; by_cases h1 : bcol u0 ∈ G <;> by_cases h2 : bcol u0 ∈ M
           · exact absurd ⟨h1, h2⟩ hb0_disj
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
           · split_ifs at hrem_u0_ub hS0_lb <;> omega
         ·
           have hgf1 : (G.filter fun c => v1 ∉ mkU L c3 c).card ≤ 1 := by
             have hfeq : G.filter (fun c => v1 ∈ A_G c) = G.filter fun c => v1 ∉ mkU L c3 c := by
               ext c; simp only [mem_filter]; exact ⟨fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v1 hv1D).mp h⟩, fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v1 hv1D).mpr h⟩⟩
             dsimp only [rem] at hrv1; rw [if_neg hv1_ne0, hoth_d1 v1 hv1A hv1_ne0, hfeq] at hrv1; omega
           have hgf2 : (G.filter fun c => v2 ∉ mkU L c3 c).card ≤ 1 := by
             have hfeq : G.filter (fun c => v2 ∈ A_G c) = G.filter fun c => v2 ∉ mkU L c3 c := by
               ext c; simp only [mem_filter]; exact ⟨fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v2 hv2D).mp h⟩, fun ⟨hcG, h⟩ => ⟨hcG, (hAG_v_iff c hcG v2 hv2D).mpr h⟩⟩
             dsimp only [rem] at hrv2; rw [if_neg hv2_ne0, hoth_d1 v2 hv2A hv2_ne0, hfeq] at hrv2; omega
           obtain ⟨hpen0, hb0_notG⟩ := hs3_two_d1 hG3 v1 hv1A v2 hv2A h12 (hoth_d1 v1 hv1A hv1_ne0) (hoth_d1 v2 hv2A hv2_ne0) hgf1 hgf2
           have hdrop0 : (G.filter dropG).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc => by
             obtain ⟨_, ⟨v, hvD, hp⟩, _⟩ := mem_filter.mp hc; rw [hpen0 v (mem_erase.mp hvD).2 c] at hp; omega)
           rw [if_neg (hb0_notG u0 hu0A hu0_d0), hG3, hdrop0] at hrem_u0_ub; omega
       let tail : List (Fin 7 × Finset (Fin 13)) := (Srem.toList.take (rem u0 - 1)).map fun c => (c, ({u0} : Finset (Fin 13)))
       let pre : List (Fin 7 × Finset (Fin 13)) := (m1, ({v1} : Finset (Fin 13))) :: tail
       have htail_len : tail.length = rem u0 - 1 := by simp [tail, List.length_take, length_toList, Nat.min_eq_left hSrem_ge]
       have htail_mem : ∀ p ∈ tail, p.1 ∈ Srem ∧ p.2 = {u0} := fun p hp => by
         obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
         exact ⟨mem_toList.mp (List.mem_of_mem_take hc), rfl⟩
       have hrem_le3 : rem u0 ≤ 3 := by dsimp only [rem]; rw [if_pos rfl, hu0_d0]; omega
       have hlen : pre.length + G.card ≤ 6 := by
         simp only [pre, List.length_cons, htail_len]; rcases hs23 with hG2 | hG3
         · omega
         · have : rem u0 ≤ 2 := by
             have h1 := hrem_u0_ub; have h2 := hdropG_le1
             by_cases hm : bcol u0 ∈ G
             · rw [if_pos hm] at h1; omega
             · rw [if_neg hm] at h1; omega
           omega
       have he0 : ({u0, v2} : Block13) ∈ L.filter fun e => e.card = 2 :=
         pair_L2_of_d3_0 L hsize hcov hb4 hL4_P_le1 hu0P (mem_filter.mp hv2A).1 hv2_ne0.symm hu0_d0
       refine sched_1edge_list L hsize hlin hcov hb4 c3 hP_d4 u0 hu0P u0 v2 he0 c_init hu0_ci hv2_ci G hci_notG
         pre hlen ?_ ?_ ?_ A_G ?_ hG_forb ?_ ?_ (hGcap_1 v2 hv2D)
       · rw [List.map_cons, List.nodup_cons]
         refine ⟨fun hm => ?_, ?_⟩
         · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
           exact (mem_erase.mp (htail_mem p hp).1).1 hpeq
         · have heq : tail.map Prod.fst = Srem.toList.take (rem u0 - 1) := by simp [tail, Function.comp_def]
           rw [heq]; exact (Srem.nodup_toList).sublist (List.take_sublist _ _)
       · intro p hp hm
         rcases List.mem_cons.mp hp with rfl | h2
         · dsimp only at hm; have := (mem_filter.mp hm).2; have := (mem_filter.mp hm1M).2; omega
         · have hS0m := (mem_erase.mp (mem_erase.mp (htail_mem p h2).1).2).2
           have := (mem_filter.mp hm).2; have := (mem_filter.mp (mem_filter.mp hS0m).1).2; omega
       · intro p hp
         rcases List.mem_cons.mp hp with rfl | h2
         · exact hm1_neci
         · exact (mem_erase.mp (mem_erase.mp (htail_mem p h2).1).2).1
       · intro p hp v hv
         rcases List.mem_cons.mp hp with rfl | h2
         · rw [mem_singleton.mp hv]; exact hv1_m1
         · rw [(htail_mem p h2).2] at hv; rw [mem_singleton.mp hv]
           exact (mem_filter.mp (mem_erase.mp (mem_erase.mp (htail_mem p h2).1).2).2).2.1
       · intro v hvP
         by_cases hvA : v ∈ Act
         · by_cases hvu0 : v = u0
           · rw [hvu0, if_pos rfl, hu0_d0, if_pos (mem_insert_self _ _)]
             have hfil : rem u0 - 1 ≤ (pre.filter fun p => decide (u0 ∈ p.2)).length := by
               simp only [pre, List.filter_cons]
               have ht : (tail.filter fun p => decide (u0 ∈ p.2)).length = rem u0 - 1 := by
                 rw [List.filter_eq_self.mpr (fun p hp => decide_eq_true ((htail_mem p hp).2 ▸ mem_singleton_self u0)), htail_len]
               split_ifs <;> simp [ht]
             dsimp only [rem] at hfil; rw [if_pos rfl, hu0_d0] at hfil; omega
           · have hvD : v ∈ D1 := mem_erase.mpr ⟨hvu0, hvA⟩
             rw [hD1_eq] at hvD; rcases mem_insert.mp hvD with hve | hve
             · rw [hve, if_neg hv1_ne0, hoth_d1 v1 hv1A hv1_ne0, if_neg (by simp [hv1_ne0, h12])]
               have h1 : 0 < (pre.filter fun p => decide (v1 ∈ p.2)).length :=
                 List.length_pos_of_mem (a := (m1, {v1})) (List.mem_filter.mpr ⟨by simp [pre], decide_eq_true (mem_singleton_self v1)⟩)
               dsimp only [rem] at hrv1; rw [if_neg hv1_ne0, hoth_d1 v1 hv1A hv1_ne0] at hrv1; omega
             · rw [mem_singleton.mp hve, if_neg hv2_ne0, hoth_d1 v2 hv2A hv2_ne0, if_pos (mem_insert_of_mem (mem_singleton_self _))]
               dsimp only [rem] at hrv2; rw [if_neg hv2_ne0, hoth_d1 v2 hv2A hv2_ne0] at hrv2; omega
         · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hvP, by omega⟩)
           split_ifs <;> omega
       · intro i v hv
         rcases i with ⟨i, hi⟩; cases i with
         | zero =>
           simp only [pre, List.get_eq_getElem, List.getElem_cons_zero] at hv ⊢
           have hnot2 : ¬ ((v1 = u0 ∧ v2 ∉ mkU L c3 m1) ∨ (v1 = v2 ∧ u0 ∉ mkU L c3 m1)) := by
             intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv1_ne0 h1; exact h12 h1
           rw [mem_singleton.mp hv, card_singleton, if_neg hv1_ne0, hoth_d1 v1 hv1A hv1_ne0, if_neg (by simp [hv1_ne0, h12]), if_neg hnot2]
           have hav := hav_lb v1 (mem_filter.mp hv1A).1 m1 hv1_m1
           rw [hoth_d1 v1 hv1A hv1_ne0, (mem_filter.mp hm1M).2, hpen_v1] at hav
           simp only [List.take_zero, List.filter_nil, List.length_nil]; omega
         | succ k =>
           have hmem_t : pre.get ⟨k + 1, hi⟩ ∈ tail := by
             have : pre.get ⟨k + 1, hi⟩ = tail.get ⟨k, by simp [pre] at hi; omega⟩ := by simp [pre, List.get_eq_getElem]
             rw [this]; exact List.get_mem tail _
           obtain ⟨hcSr, hp_eq⟩ := htail_mem _ hmem_t
           rw [hp_eq] at hv; rw [mem_singleton.mp hv, hp_eq, card_singleton, if_pos rfl, hu0_d0, if_pos (mem_insert_self _ _)]
           obtain ⟨hcM, hu0U, hpen0⟩ := mem_filter.mp (mem_erase.mp (mem_erase.mp hcSr).2).2
           have hav := hav_lb u0 hu0P (pre.get ⟨k + 1, hi⟩).1 hu0U
           rw [hu0_d0, (mem_filter.mp hcM).2, hpen0] at hav; split_ifs <;> omega
set_option maxHeartbeats 800000 in
private lemma precover_P_ge_3_s23_n0_2 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (hL4_P_le1 : ∀ b ∈ mkL4 L, (b ∩ univ.filter (fun v : Fin 13 => mkD4 L v ≤ 1)).card ≤ 1)
   (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7) (pen : Fin 13 → Fin 7 → ℕ)
   (hsum_w : ∑ c : Fin 7, w c ≤ 5)
   (hbcol_mem : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), v ∈ mkU L c3 (bcol v))
   (hforb_cnt : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v)
   (hav_lb : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), ∀ c : Fin 7, v ∉ mkU L c3 c →
     6 - 2 * mkD3 L v - 3 * w c - pen v c ≤ (mkRv L v \ mkU L c3 c).card)
   (hmode :
     let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
     ((∀ v ∈ P, ∀ c, pen v c = 0) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      (P.card = 4 → ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v)) ∨
     (P.card = 3 ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      ∃ c_a c_b : Fin 7, c_a ≠ c_b ∧
        ∀ v ∈ P, ∀ c : Fin 7, pen v c = if (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) then 1 else 0) ∨
     (P.card = 3 ∧
      (∀ v ∈ P, ∀ c, pen v c = 0) ∧
      ∃ c0 c_free : Fin 7, c0 ≠ c_free ∧ 1 ≤ w c0 ∧
        (∀ v ∈ P, bcol v ≠ c_free) ∧
        (P.filter fun v => bcol v = c0).card ≤ 2 ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u = bcol v → bcol u = c0) ∧
        (∀ c : Fin 7, w c = 0 → c ≠ c_free → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
        (w c0 = 1 → ∀ v ∈ P, v ∈ mkU L c3 c0 ↔ bcol v = c0) ∧
        (w c_free = 0 → ∀ v ∈ P, v ∈ mkU L c3 c_free → 1 ≤ mkD3 L v)))
   (hs23 : (univ.filter fun c : Fin 7 => w c = 0).card = 2 ∨
           (univ.filter fun c : Fin 7 => w c = 0).card = 3)
   (hAct_le3 : ((univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1).card ≤ 3)
   (u0 u1 : Fin 13) (h01 : u0 ≠ u1)
   (hu0A : u0 ∈ (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1)
   (hu1A : u1 ∈ (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1)
   (hu0_d0 : mkD3 L u0 = 0) (hu1_d0 : mkD3 L u1 = 0)
   (hoth_d1 : ∀ v ∈ (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1,
     v ≠ u0 → v ≠ u1 → mkD3 L v = 1) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 let Act := P.filter fun v => mkD3 L v ≤ 1
 let G := univ.filter fun c : Fin 7 => w c = 0
 let M := univ.filter fun c : Fin 7 => w c = 1
 change G.card = 2 ∨ G.card = 3 at hs23
 change Act.card ≤ 3 at hAct_le3
 change u0 ∈ Act at hu0A; change u1 ∈ Act at hu1A
 change ∀ v ∈ Act, v ≠ u0 → v ≠ u1 → mkD3 L v = 1 at hoth_d1
 obtain ⟨hM3, hM5, hpen_le1, hpen_uniq, hforb0, hb_inj_G, hpenG_uniq, hgf0_imp, _, hpen_pair, hgf1_not2G, hpen_disj_v⟩ :=
   s23_mode_props L c3 w bcol pen hsum_w hbcol_mem hforb_cnt hmode hs23
 change 3 ≤ M.card at hM3
 change G.card = 2 → M.card = 5 ∧ ∀ c : Fin 7, c ∉ G → w c = 1 at hM5
 have hord : ∃ x0 x1 : Fin 13, x0 ≠ x1 ∧ x0 ∈ Act ∧ x1 ∈ Act ∧ mkD3 L x0 = 0 ∧ mkD3 L x1 = 0 ∧
     (∀ v ∈ Act, v ≠ x0 → v ≠ x1 → mkD3 L v = 1) ∧
     (∀ c ∈ G, pen x1 c = 1 → ∃ u ∈ Act, bcol u = c) ∧
     (bcol x1 ∈ G → bcol x0 ∈ G ∨ (∃ c ∈ G, pen x0 c = 1 ∧ ∀ u ∈ Act, bcol u ≠ c)) := by
   by_cases hp1 : ∃ c ∈ G, pen u1 c = 1 ∧ ∀ u ∈ Act, bcol u ≠ c
   · obtain ⟨cg, hcgG, hpcg, hnocg⟩ := hp1
     refine ⟨u1, u0, h01.symm, hu1A, hu0A, hu1_d0, hu0_d0, fun v hv h1 h2 => hoth_d1 v hv h2 h1,
       fun c hcG hp => by
         have h0 := (hpenG_uniq u1 hu1A cg hcgG hpcg hnocg).1 u0 hu0A h01 c; omega,
       fun _ => Or.inr ⟨cg, hcgG, hpcg, hnocg⟩⟩
   · push Not at hp1
     by_cases hp0 : ∃ c ∈ G, pen u0 c = 1 ∧ ∀ u ∈ Act, bcol u ≠ c
     · exact ⟨u0, u1, h01, hu0A, hu1A, hu0_d0, hu1_d0, hoth_d1, hp1, fun _ => Or.inr hp0⟩
     · push Not at hp0
       by_cases hb1 : bcol u1 ∈ G ∧ bcol u0 ∉ G
       · exact ⟨u1, u0, h01.symm, hu1A, hu0A, hu1_d0, hu0_d0, fun v hv h1 h2 => hoth_d1 v hv h2 h1, hp0, fun _ => Or.inl hb1.1⟩
       · exact ⟨u0, u1, h01, hu0A, hu1A, hu0_d0, hu1_d0, hoth_d1, hp1, fun h1 => Or.inl (by by_contra h0; exact hb1 ⟨h1, h0⟩)⟩
 obtain ⟨x0, x1, hx01, hx0A, hx1A, hx0_d0, hx1_d0, hx_oth, hx1_noGpen, hx_ordG⟩ := hord
 have hx0P : x0 ∈ P := (mem_filter.mp hx0A).1
 have hx1P : x1 ∈ P := (mem_filter.mp hx1A).1
 let D1 := (Act.erase x0).erase x1
 have hD1_le1 : D1.card ≤ 1 := by
   rw [card_erase_of_mem (mem_erase.mpr ⟨hx01.symm, hx1A⟩), card_erase_of_mem hx0A]; omega
 let dropG : Fin 7 → Prop := fun c => (∃ v ∈ D1, pen v c = 1) ∧ ∀ u ∈ Act, bcol u ≠ c
 let A_G : Fin 7 → Finset (Fin 13) := fun c =>
   if dropG c then (Act.filter fun u => u ∉ mkU L c3 c).erase x0
   else Act.filter fun u => u ∉ mkU L c3 c
 have hG_forb : ∀ c ∈ G, ∀ v ∈ A_G c, v ∉ mkU L c3 c := fun c _ v hv => by
   dsimp only [A_G] at hv; split_ifs at hv
   · exact (mem_filter.mp (mem_erase.mp hv).2).2
   · exact (mem_filter.mp hv).2
 have hAG_ne0 : ∀ c ∈ G, ∀ v ∈ Act, v ≠ x0 → (v ∈ A_G c ↔ v ∉ mkU L c3 c) := fun c _ v hvA hvx => by
   dsimp only [A_G]; split_ifs
   · simp only [mem_erase, mem_filter]; exact ⟨fun h => h.2.2, fun h => ⟨hvx, hvA, h⟩⟩
   · simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hvA, h⟩⟩
 have hGcap_0 : ∀ c ∈ G, ∀ v ∈ A_G c,
     (A_G c).card + ((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - 1) ≤ (mkRv L v \ mkU L c3 c).card := by
   intro c hcG v hv
   have hvA : v ∈ Act := by
     dsimp only [A_G] at hv; split_ifs at hv; exact (mem_filter.mp (mem_erase.mp hv).2).1; exact (mem_filter.mp hv).1
   have hvU := hG_forb c hcG v hv
   have hav := hav_lb v (mem_filter.mp hvA).1 c hvU; rw [(mem_filter.mp hcG).2] at hav
   have hp1 := hpen_le1 v hvA c
   have hAc3 : (A_G c).card ≤ 3 := by
     dsimp only [A_G]; split_ifs
     · exact (card_le_card (erase_subset _ _)).trans ((card_le_card (filter_subset _ _)).trans hAct_le3)
     · exact (card_le_card (filter_subset _ _)).trans hAct_le3
   by_cases hv0 : v = x0
   · rw [hv0] at hp1; rw [hv0, hx0_d0] at hav ⊢; rw [if_pos rfl]; omega
   · by_cases hv1 : v = x1
     · rw [hv1, hx1_d0] at hav ⊢; rw [if_neg hx01.symm]
       by_cases hp : pen x1 c = 0
       · omega
       · have hp_eq : pen x1 c = 1 := by rw [hv1] at hp1; omega
         obtain ⟨u, huA, hbu⟩ := hx1_noGpen c hcG hp_eq
         have hS2 : (Act.filter fun y => y ∉ mkU L c3 c).card ≤ 2 := by
           have hsub : Act.filter (fun y => y ∉ mkU L c3 c) ⊆ Act.erase u := fun y hy =>
             mem_erase.mpr ⟨fun h => (mem_filter.mp hy).2 (h ▸ (hbu ▸ hbcol_mem u (mem_filter.mp huA).1)), (mem_filter.mp hy).1⟩
           exact (card_le_card hsub).trans (by rw [card_erase_of_mem huA]; omega)
         have hAc2 : (A_G c).card ≤ 2 := by
           dsimp only [A_G]; split_ifs; exact (card_le_card (erase_subset _ _)).trans hS2; exact hS2
         omega
     · have hd1 := hx_oth v hvA hv0 hv1; rw [hd1] at hav ⊢; rw [if_neg hv0]
       by_cases hp : pen v c = 0
       · omega
       · have hp_eq : pen v c = 1 := by omega
         by_cases hhit : ∃ u ∈ Act, bcol u = c
         · obtain ⟨u, huA, hbu⟩ := hhit
           have hS2 : (Act.filter fun y => y ∉ mkU L c3 c).card ≤ 2 := by
             have hsub : Act.filter (fun y => y ∉ mkU L c3 c) ⊆ Act.erase u := fun y hy =>
               mem_erase.mpr ⟨fun h => (mem_filter.mp hy).2 (h ▸ (hbu ▸ hbcol_mem u (mem_filter.mp huA).1)), (mem_filter.mp hy).1⟩
             exact (card_le_card hsub).trans (by rw [card_erase_of_mem huA]; omega)
           have hAc2 : (A_G c).card ≤ 2 := by
             dsimp only [A_G]; split_ifs; exact (card_le_card (erase_subset _ _)).trans hS2; exact hS2
           omega
         · push Not at hhit
           have hdr : dropG c := ⟨⟨v, mem_erase.mpr ⟨hv1, mem_erase.mpr ⟨hv0, hvA⟩⟩, hp_eq⟩, hhit⟩
           have hx0_inS : x0 ∈ Act.filter fun y => y ∉ mkU L c3 c :=
             mem_filter.mpr ⟨hx0A, fun h => hhit x0 hx0A ((hforb0 x0 hx0A hx0_d0 c).mp h).symm⟩
           have hAc2 : (A_G c).card ≤ 2 := by
             dsimp only [A_G]; rw [if_pos hdr, card_erase_of_mem hx0_inS]
             have := (card_le_card (filter_subset (fun y => y ∉ mkU L c3 c) Act)).trans hAct_le3; omega
           omega
 have hdropG_le1 : (G.filter dropG).card ≤ 1 := by
   by_contra hgt; push Not at hgt
   obtain ⟨c1, hc1, c2, hc2, h12⟩ := one_lt_card.mp hgt
   obtain ⟨hc1G, ⟨v1, hv1D, hp1⟩, hno1⟩ := mem_filter.mp hc1
   obtain ⟨hc2G, ⟨v2, hv2D, hp2⟩, hno2⟩ := mem_filter.mp hc2
   have h0 := (hpenG_uniq v1 (mem_erase.mp (mem_erase.mp hv1D).2).2 c1 hc1G hp1 hno1).2 c2 hc2G h12.symm hno2 v2 (mem_erase.mp (mem_erase.mp hv2D).2).2
   omega
 let rem : Fin 13 → ℕ := fun v =>
   (if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (G.filter fun c => v ∈ A_G c).card
 have hrem_x1 : rem x1 = 4 - (G.card - (if bcol x1 ∈ G then 1 else 0)) := by
   have hfeq : G.filter (fun c => x1 ∈ A_G c) = G.erase (bcol x1) := by
     ext c; simp only [mem_filter, mem_erase]
     constructor
     · rintro ⟨hcG, hx1A'⟩
       exact ⟨fun h => ((hAG_ne0 c hcG x1 hx1A hx01.symm).mp hx1A') ((hforb0 x1 hx1A hx1_d0 c).mpr h), hcG⟩
     · rintro ⟨hne, hcG⟩
       exact ⟨hcG, (hAG_ne0 c hcG x1 hx1A hx01.symm).mpr fun h => hne ((hforb0 x1 hx1A hx1_d0 c).mp h)⟩
   dsimp only [rem]; rw [if_neg hx01.symm, hx1_d0, hfeq]
   by_cases hm : bcol x1 ∈ G
   · rw [card_erase_of_mem hm, if_pos hm]
   · rw [erase_eq_of_notMem hm, if_neg hm]; rfl
 have hrem_x0_ub : rem x0 ≤ 3 - (G.card - (if bcol x0 ∈ G then 1 else 0) - (G.filter dropG).card) := by
   have hsub : (G.erase (bcol x0)) \ (G.filter dropG) ⊆ G.filter fun c => x0 ∈ A_G c := fun c hc => by
     obtain ⟨hce, hnd⟩ := mem_sdiff.mp hc; obtain ⟨hne, hcG⟩ := mem_erase.mp hce
     have hndr : ¬ dropG c := fun h => hnd (mem_filter.mpr ⟨hcG, h⟩)
     refine mem_filter.mpr ⟨hcG, ?_⟩
     dsimp only [A_G]; rw [if_neg hndr]
     exact mem_filter.mpr ⟨hx0A, fun h => hne ((hforb0 x0 hx0A hx0_d0 c).mp h)⟩
   have hle := card_le_card hsub
   have hsp := card_sdiff_add_card_inter (G.erase (bcol x0)) (G.filter dropG)
   have hin : (G.erase (bcol x0) ∩ G.filter dropG).card ≤ (G.filter dropG).card := card_le_card inter_subset_right
   have her : (G.erase (bcol x0)).card = G.card - (if bcol x0 ∈ G then 1 else 0) := by
     by_cases hm : bcol x0 ∈ G; rw [card_erase_of_mem hm, if_pos hm]; rw [erase_eq_of_notMem hm, if_neg hm, Nat.sub_zero]
   dsimp only [rem]; rw [if_pos rfl, hx0_d0]; omega
 have hb_disj : ∀ v : Fin 13, ¬ (bcol v ∈ G ∧ bcol v ∈ M) := fun v ⟨h1, h2⟩ => by
   have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
 have hsolve_01 : ∀ (hd : List (Fin 7 × Finset (Fin 13))),
     hd.length ≤ 1 →
     (∀ p ∈ hd, p.1 ∈ M ∧ ∀ v ∈ p.2, v ∈ D1 ∧ v ∉ mkU L c3 p.1 ∧ pen v p.1 = 0 ∧ p.2 = {v}) →
     (∀ v ∈ D1, rem v ≤ (hd.filter fun p => decide (v ∈ p.2)).length) →
     (hd.length = 1 → rem x1 ≤ 2 ∧ (∀ c ∈ G, dropG c → G.card = 2 ∧ bcol x0 ∉ G ∧ bcol x1 ∉ G) ∧
       (G.card = 3 → (∀ u ∈ Act, ∀ c : Fin 7, pen u c = 0) ∧ rem x1 = 1 ∧ rem x0 ≤ 1)) →
     _ := fun hd hhd_le1 hhd_ok hD1_cov hhd1_facts => by
   let used0 : Finset (Fin 7) := hd.toFinset.image Prod.fst
   have hused0_le : used0.card ≤ hd.length := (card_image_le).trans (List.toFinset_card_le hd)
   have hM_left : ∀ S : Finset (Fin 7), S ⊆ M → (M \ S).card = M.card - S.card := fun S hS => by
     have hsp := card_sdiff_add_card_inter M S; rw [inter_eq_right.mpr hS] at hsp; omega
   by_cases hrx0_0 : rem x0 = 0
   · have hG3 : G.card = 3 := by
       have hle : (G.filter fun c => x0 ∈ A_G c).card ≤ G.card := card_le_card (filter_subset _ _)
       dsimp only [rem] at hrx0_0; rw [if_pos rfl, hx0_d0] at hrx0_0
       rcases hs23 with hG2 | hG3 <;> omega
     have hrx1_le2 : rem x1 ≤ 2 := by rw [hrem_x1, hG3]; split_ifs <;> omega
     let S1 := (M \ used0).filter fun c => x1 ∉ mkU L c3 c ∧ (hd.length = 0 ∨ pen x1 c = 0)
     have hS1_ge : rem x1 ≤ S1.card := by
       by_cases hlen0 : hd.length = 0
       · have hu0 : used0 = ∅ := card_eq_zero.mp (by omega)
         have hsub : M.erase (bcol x1) ⊆ S1 := fun c hc => by
           obtain ⟨hne, hcM⟩ := mem_erase.mp hc
           exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcM, by rw [hu0]; exact notMem_empty _⟩,
             fun hU => hne ((hforb0 x1 hx1A hx1_d0 c).mp hU), Or.inl hlen0⟩
         have hle := card_le_card hsub
         by_cases hm : bcol x1 ∈ M
         · rw [card_erase_of_mem hm] at hle
           have hnotG : bcol x1 ∉ G := fun h => hb_disj x1 ⟨h, hm⟩
           rw [hrem_x1, hG3, if_neg hnotG]; omega
         · rw [erase_eq_of_notMem hm] at hle; omega
       · have hlen1 : hd.length = 1 := by omega
         obtain ⟨_, _, hG3f⟩ := hhd1_facts hlen1
         obtain ⟨hpen0, hrx1_1, _⟩ := hG3f hG3
         have hsub : (M \ used0).erase (bcol x1) ⊆ S1 := fun c hc => by
           obtain ⟨hne, hcM⟩ := mem_erase.mp hc
           exact mem_filter.mpr ⟨hcM, fun hU => hne ((hforb0 x1 hx1A hx1_d0 c).mp hU), Or.inr (hpen0 x1 hx1A c)⟩
         have hle := card_le_card hsub
         have hsp := card_sdiff_add_card_inter M used0
         have hin : (M ∩ used0).card ≤ used0.card := card_le_card inter_subset_right
         have h2 : 2 ≤ (M \ used0).card := by omega
         have h1 : 1 ≤ ((M \ used0).erase (bcol x1)).card := by
           by_cases hm : bcol x1 ∈ M \ used0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
         omega
     let tail : List (Fin 7 × Finset (Fin 13)) := (S1.toList.take (rem x1)).map fun c => (c, ({x1} : Finset (Fin 13)))
     let pre : List (Fin 7 × Finset (Fin 13)) := hd ++ tail
     have htlen : tail.length = rem x1 := by simp [tail, List.length_take, length_toList, Nat.min_eq_left hS1_ge]
     have htmem : ∀ p ∈ tail, p.1 ∈ S1 ∧ p.2 = {x1} := fun p hp => by
       obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp; exact ⟨mem_toList.mp (List.mem_of_mem_take hc), rfl⟩
     refine sched_0edge_list L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G pre (by rw [List.length_append, htlen]; omega) ?_ ?_ A_G ?_ hG_forb ?_ ?_ hGcap_0
     · rw [List.map_append, List.nodup_append]
       refine ⟨?_, ?_, fun c hc1 d hc2 hcd => ?_⟩
       · cases hd with
         | nil => simp
         | cons p t =>
           have : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hhd_le1; omega)
           rw [this]; simp
       · have heq : tail.map Prod.fst = S1.toList.take (rem x1) := by simp [tail, Function.comp_def]
         rw [heq]; exact (S1.nodup_toList).sublist (List.take_sublist _ _)
       · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc1; obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hc2
         exact (mem_sdiff.mp (mem_filter.mp (htmem q hq).1).1).2 ((hcd.trans hqeq.symm) ▸ mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩)
     · intro p hp hm
       rcases List.mem_append.mp hp with h1 | h2
       · have := (mem_filter.mp hm).2; have := (mem_filter.mp (hhd_ok p h1).1).2; omega
       · have := (mem_filter.mp hm).2; have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (htmem p h2).1).1).1).2; omega
     · intro p hp v hv
       rcases List.mem_append.mp hp with h1 | h2
       · exact ((hhd_ok p h1).2 v hv).2.1
       · rw [(htmem p h2).2] at hv; rw [mem_singleton.mp hv]; exact (mem_filter.mp (htmem p h2).1).2.1
     · intro v hvP
       by_cases hvA : v ∈ Act
       · by_cases hv0 : v = x0
         · rw [hv0, if_pos rfl, hx0_d0]; dsimp only [rem] at hrx0_0; rw [if_pos rfl, hx0_d0] at hrx0_0; omega
         · by_cases hv1 : v = x1
           · rw [hv1, if_neg hx01.symm, hx1_d0]
             have hfil : rem x1 ≤ (pre.filter fun p => decide (x1 ∈ p.2)).length := by
               rw [List.filter_append, List.length_append]
               have ht : (tail.filter fun p => decide (x1 ∈ p.2)).length = rem x1 := by
                 rw [List.filter_eq_self.mpr (fun p hp => decide_eq_true ((htmem p hp).2 ▸ mem_singleton_self x1)), htlen]
               omega
             dsimp only [rem] at hfil; rw [if_neg hx01.symm, hx1_d0] at hfil; omega
           · have hvD : v ∈ D1 := mem_erase.mpr ⟨hv1, mem_erase.mpr ⟨hv0, hvA⟩⟩
             have hcov := hD1_cov v hvD
             have hfil : (hd.filter fun p => decide (v ∈ p.2)).length ≤ (pre.filter fun p => decide (v ∈ p.2)).length := by
               rw [List.filter_append, List.length_append]; omega
             dsimp only [rem] at hcov; rw [if_neg hv0] at hcov; rw [if_neg hv0]; omega
       · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hvP, by omega⟩)
         split_ifs <;> omega
     · intro i v hv
       by_cases hi : i.1 < hd.length
       · have hget : pre.get i = hd.get ⟨i.1, hi⟩ := by simp [pre, List.get_eq_getElem, List.getElem_append_left hi]
         have hpm := hhd_ok (pre.get i) (hget ▸ List.get_mem hd ⟨i.1, hi⟩)
         obtain ⟨hvD, hvU, hpen0, hp_eq⟩ := hpm.2 v hv
         have hi0 : i.1 = 0 := by omega
         have hpf0 : ((pre.take i.1).filter fun p => decide (v ∉ mkU L c3 p.1)).length = 0 := by rw [hi0]; simp
         have hav := hav_lb v (mem_filter.mp (mem_erase.mp (mem_erase.mp hvD).2).2).1 (pre.get i).1 hvU
         rw [hx_oth v (mem_erase.mp (mem_erase.mp hvD).2).2 (mem_erase.mp (mem_erase.mp hvD).2).1 (mem_erase.mp hvD).1,
             (mem_filter.mp hpm.1).2, hpen0] at hav
         rw [hp_eq, card_singleton, hpf0]; omega
       · have hmem_t : pre.get i ∈ tail := by
           have : pre.get i = tail.get ⟨i.1 - hd.length, by have := i.2; simp only [pre, List.length_append] at this; omega⟩ := by
             simp [pre, List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt hi)]
           rw [this]; exact List.get_mem tail _
         obtain ⟨hcS, hp_eq⟩ := htmem (pre.get i) hmem_t
         rw [hp_eq] at hv; rw [mem_singleton.mp hv, hp_eq, card_singleton, if_neg hx01.symm, hx1_d0]
         obtain ⟨hcM, hx1U, h0or⟩ := mem_filter.mp hcS
         have hav := hav_lb x1 hx1P (pre.get i).1 hx1U
         rw [hx1_d0, (mem_filter.mp (mem_sdiff.mp hcM).1).2] at hav
         have hp1 := hpen_le1 x1 hx1A (pre.get i).1
         have hpf_le : ((pre.take i.1).filter fun p => decide (x1 ∉ mkU L c3 p.1)).length ≤ i.1 := by
           have := List.length_filter_le (fun p : Fin 7 × Finset (Fin 13) => decide (x1 ∉ mkU L c3 p.1)) (pre.take i.1)
           rw [List.length_take] at this; omega
         have hi_lt : i.1 < hd.length + rem x1 := by have := i.2; simp only [pre, List.length_append, htlen] at this; exact this
         rcases h0or with hlen0 | hpen0
         · omega
         · rw [hpen0] at hav; omega
   ·
     have hrx0_pos : 1 ≤ rem x0 := by omega
     have hrx1_pos : 1 ≤ rem x1 := by rw [hrem_x1]; rcases hs23 with h | h <;> (split_ifs <;> omega)
     let Spair_base := (M \ used0).filter fun c => x0 ∉ mkU L c3 c ∧ x1 ∉ mkU L c3 c
     let Spair := if hd.length = 0 then Spair_base
       else Spair_base.filter fun c => pen x0 c = 0 ∧ pen x1 c = 0
     have hSpair_pos : 0 < Spair.card := by
       by_cases hlen0 : hd.length = 0
       · dsimp only [Spair]; rw [if_pos hlen0]
         have hu0 : used0 = ∅ := card_eq_zero.mp (by omega)
         have hsub : (M.erase (bcol x0)).erase (bcol x1) ⊆ Spair_base := fun c hc => by
           obtain ⟨h1, hc'⟩ := mem_erase.mp hc; obtain ⟨h0, hcM⟩ := mem_erase.mp hc'
           exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcM, by rw [hu0]; exact notMem_empty _⟩,
             fun hU => h0 ((hforb0 x0 hx0A hx0_d0 c).mp hU), fun hU => h1 ((hforb0 x1 hx1A hx1_d0 c).mp hU)⟩
         have hle := card_le_card hsub
         have h1 : M.card - 2 ≤ ((M.erase (bcol x0)).erase (bcol x1)).card := by
           have ha : M.card - 1 ≤ (M.erase (bcol x0)).card := by
             by_cases hm : bcol x0 ∈ M; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
           have hb : (M.erase (bcol x0)).card - 1 ≤ ((M.erase (bcol x0)).erase (bcol x1)).card := by
             by_cases hm : bcol x1 ∈ M.erase (bcol x0); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
           omega
         omega
       · have hlen1 : hd.length = 1 := by omega
         dsimp only [Spair]; rw [if_neg hlen0]
         obtain ⟨_, _, hG3f⟩ := hhd1_facts hlen1
         let PenBoth := univ.filter fun c : Fin 7 => c ≠ bcol x0 ∧ c ≠ bcol x1 ∧ (pen x0 c = 1 ∨ pen x1 c = 1)
         have hPB1 : PenBoth.card ≤ 1 := hpen_pair x0 hx0A x1 hx1A hx01
         rcases hs23 with hG2 | hG3
         · have hM5 := (hM5 hG2).1
           have hsub : (((M \ used0).erase (bcol x0)).erase (bcol x1)) \ PenBoth ⊆
               Spair_base.filter fun c => pen x0 c = 0 ∧ pen x1 c = 0 := fun c hc => by
             obtain ⟨hc1, hnpb⟩ := mem_sdiff.mp hc
             obtain ⟨hn1, hc2⟩ := mem_erase.mp hc1; obtain ⟨hn0, hcM⟩ := mem_erase.mp hc2
             refine mem_filter.mpr ⟨mem_filter.mpr ⟨hcM, fun h => hn0 ((hforb0 x0 hx0A hx0_d0 c).mp h),
               fun h => hn1 ((hforb0 x1 hx1A hx1_d0 c).mp h)⟩, ?_, ?_⟩
             · have hp := hpen_le1 x0 hx0A c; by_contra hne; exact hnpb (mem_filter.mpr ⟨mem_univ _, hn0, hn1, Or.inl (by omega)⟩)
             · have hp := hpen_le1 x1 hx1A c; by_contra hne; exact hnpb (mem_filter.mpr ⟨mem_univ _, hn0, hn1, Or.inr (by omega)⟩)
           have hle := card_le_card hsub
           have hsp1 := card_sdiff_add_card_inter M used0
           have hin1 : (M ∩ used0).card ≤ used0.card := card_le_card inter_subset_right
           have h4 : 4 ≤ (M \ used0).card := by omega
           have h2 : 2 ≤ (((M \ used0).erase (bcol x0)).erase (bcol x1)).card := by
             have ha : (M \ used0).card - 1 ≤ ((M \ used0).erase (bcol x0)).card := by
               by_cases hm : bcol x0 ∈ M \ used0; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
             have hb : ((M \ used0).erase (bcol x0)).card - 1 ≤ (((M \ used0).erase (bcol x0)).erase (bcol x1)).card := by
               by_cases hm : bcol x1 ∈ (M \ used0).erase (bcol x0); rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
             omega
           have hsp2 := card_sdiff_add_card_inter (((M \ used0).erase (bcol x0)).erase (bcol x1)) PenBoth
           have hin2 : ((((M \ used0).erase (bcol x0)).erase (bcol x1)) ∩ PenBoth).card ≤ PenBoth.card := card_le_card inter_subset_right
           omega
         · obtain ⟨hpen0, _, _⟩ := hG3f hG3
           have hb0G : bcol x0 ∈ G := by
             have hdr0 : (G.filter dropG).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc => by
               have := ((hhd1_facts hlen1).2.1 c (mem_filter.mp hc).1 (mem_filter.mp hc).2).1; omega)
             by_contra hnot; rw [hG3, hdr0, if_neg hnot] at hrem_x0_ub; omega
           have hb0_notM : bcol x0 ∉ M := fun hm => hb_disj x0 ⟨hb0G, hm⟩
           have hsub : (M \ used0).erase (bcol x1) ⊆ Spair_base.filter fun c => pen x0 c = 0 ∧ pen x1 c = 0 := fun c hc => by
             obtain ⟨hn1, hcM⟩ := mem_erase.mp hc
             refine mem_filter.mpr ⟨mem_filter.mpr ⟨hcM, fun hU => hb0_notM ((hforb0 x0 hx0A hx0_d0 c).mp hU ▸ (mem_sdiff.mp hcM).1),
               fun hU => hn1 ((hforb0 x1 hx1A hx1_d0 c).mp hU)⟩, hpen0 x0 hx0A c, hpen0 x1 hx1A c⟩
           have hle := card_le_card hsub
           have hsp1 := card_sdiff_add_card_inter M used0
           have hin1 : (M ∩ used0).card ≤ used0.card := card_le_card inter_subset_right
           have h2 : 2 ≤ (M \ used0).card := by omega
           have h1 : 1 ≤ ((M \ used0).erase (bcol x1)).card := by
             by_cases hm : bcol x1 ∈ M \ used0
             · rw [card_erase_of_mem hm]; omega
             · rw [erase_eq_of_notMem hm]; omega
           omega
     obtain ⟨cp, hcp⟩ := card_pos.mp hSpair_pos
     have hcp_base : cp ∈ Spair_base := by
       dsimp only [Spair] at hcp; split_ifs at hcp; exact hcp; exact (mem_filter.mp hcp).1
     have hcp_pen0 : hd.length ≠ 0 → pen x0 cp = 0 ∧ pen x1 cp = 0 := fun hne => by
       dsimp only [Spair] at hcp; rw [if_neg hne] at hcp; exact (mem_filter.mp hcp).2
     obtain ⟨hcp_Ms, hx0_cp, hx1_cp⟩ := mem_filter.mp hcp_base
     obtain ⟨hcpM, hcp_nused0⟩ := mem_sdiff.mp hcp_Ms
     let S1_rem := ((M \ used0).erase cp).filter fun c => x1 ∉ mkU L c3 c ∧ pen x1 c = 0
     have hS1_rem_ge : rem x1 - 1 ≤ S1_rem.card := by
       have hsp_u := card_sdiff_add_card_inter M used0
       have hin_u : (M ∩ used0).card ≤ used0.card := card_le_card inter_subset_right
       have hM_er : M.card - hd.length - 1 ≤ ((M \ used0).erase cp).card := by
         rw [card_erase_of_mem hcp_Ms]; omega
       let Bad1 := (if bcol x1 ∈ M then ({bcol x1} : Finset (Fin 7)) else ∅) ∪ univ.filter fun c : Fin 7 => pen x1 c = 1
       have hsub : ((M \ used0).erase cp) \ Bad1 ⊆ S1_rem := fun c hc => by
         obtain ⟨hc1, hnb⟩ := mem_sdiff.mp hc
         have hcM : c ∈ M := (mem_sdiff.mp (mem_erase.mp hc1).2).1
         refine mem_filter.mpr ⟨hc1, fun hU => ?_, ?_⟩
         · have hceq := (hforb0 x1 hx1A hx1_d0 c).mp hU
           exact hnb (mem_union_left _ (by rw [if_pos (hceq ▸ hcM)]; exact mem_singleton.mpr hceq))
         · have hp := hpen_le1 x1 hx1A c; by_contra hne; exact hnb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
       have hle := card_le_card hsub
       have hsp := card_sdiff_add_card_inter ((M \ used0).erase cp) Bad1
       have hB1_le : Bad1.card ≤ (if bcol x1 ∈ M then 1 else 0) + 1 := by
         refine (card_union_le _ _).trans (Nat.add_le_add ?_ (hpen_uniq x1 hx1A))
         by_cases hm : bcol x1 ∈ M
         · simp only [if_pos hm, card_singleton, le_rfl]
         · simp only [if_neg hm, card_empty, le_rfl]
       have hin : (((M \ used0).erase cp) ∩ Bad1).card ≤ Bad1.card := card_le_card inter_subset_right
       rcases hs23 with hG2 | hG3
       · have hM5 := (hM5 hG2).1
         by_cases hlen0 : hd.length = 0
         · by_cases h1G : bcol x1 ∈ G
           · have h1nM : bcol x1 ∉ M := fun h => hb_disj x1 ⟨h1G, h⟩
             rw [hrem_x1, hG2, if_pos h1G]; rw [if_neg h1nM] at hB1_le; omega
           · rw [hrem_x1, hG2, if_neg h1G]; split_ifs at hB1_le <;> omega
         · have hlen1 : hd.length = 1 := by omega
           have hrx1_2 := (hhd1_facts hlen1).1
           split_ifs at hB1_le <;> omega
       · by_cases hlen0 : hd.length = 0
         · by_cases h1G : bcol x1 ∈ G
           · have h1nM : bcol x1 ∉ M := fun h => hb_disj x1 ⟨h1G, h⟩
             rw [hrem_x1, hG3, if_pos h1G]; rw [if_neg h1nM] at hB1_le; omega
           · rw [hrem_x1, hG3, if_neg h1G]; omega
         · have hlen1 : hd.length = 1 := by omega
           have hrx1_1 := ((hhd1_facts hlen1).2.2 hG3).2.1; omega
     let l1 := S1_rem.toList.take (rem x1 - 1)
     have hl1_len : l1.length = rem x1 - 1 := by simp [l1, List.length_take, length_toList, Nat.min_eq_left hS1_rem_ge]
     let used1 : Finset (Fin 7) := insert cp (used0 ∪ l1.toFinset)
     have hused1_le : used1.card ≤ 1 + hd.length + (rem x1 - 1) := by
       have h1 : used1.card ≤ (used0 ∪ l1.toFinset).card + 1 := card_insert_le cp (used0 ∪ l1.toFinset)
       have h2 := card_union_le used0 l1.toFinset
       have h3 := List.toFinset_card_le l1; rw [hl1_len] at h3; omega
     let S0_rem := (M \ used1).filter fun c => x0 ∉ mkU L c3 c ∧ pen x0 c = 0
     have hS0_rem_ge : rem x0 - 1 ≤ S0_rem.card := by
       by_cases hrx0_1 : rem x0 ≤ 1
       · omega
       ·
         have hsp_u := card_sdiff_add_card_inter M used1
         have hin_u : (M ∩ used1).card ≤ used1.card := card_le_card inter_subset_right
         let Bad0 := (if bcol x0 ∈ M then ({bcol x0} : Finset (Fin 7)) else ∅) ∪ univ.filter fun c : Fin 7 => pen x0 c = 1
         have hsub : (M \ used1) \ Bad0 ⊆ S0_rem := fun c hc => by
           obtain ⟨hc1, hnb⟩ := mem_sdiff.mp hc
           have hcM : c ∈ M := (mem_sdiff.mp hc1).1
           refine mem_filter.mpr ⟨hc1, fun hU => ?_, ?_⟩
           · have hceq := (hforb0 x0 hx0A hx0_d0 c).mp hU
             exact hnb (mem_union_left _ (by rw [if_pos (hceq ▸ hcM)]; exact mem_singleton.mpr hceq))
           · have hp := hpen_le1 x0 hx0A c; by_contra hne; exact hnb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
         have hle := card_le_card hsub
         have hsp := card_sdiff_add_card_inter (M \ used1) Bad0
         have hin : ((M \ used1) ∩ Bad0).card ≤ Bad0.card := card_le_card inter_subset_right
         have hpen0_drop : 1 ≤ (G.filter dropG).card → (univ.filter fun c : Fin 7 => pen x0 c = 1).card = 0 := fun hdr => by
           obtain ⟨cg, hcg⟩ := card_pos.mp hdr
           obtain ⟨hcgG, ⟨v1, hv1D, hp1⟩, hno1⟩ := mem_filter.mp hcg
           have h0 := (hpenG_uniq v1 (mem_erase.mp (mem_erase.mp hv1D).2).2 cg hcgG hp1 hno1).1 x0 hx0A (mem_erase.mp (mem_erase.mp hv1D).2).1.symm
           exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc => by have := (mem_filter.mp hc).2; rw [h0 c] at this; omega)
         rcases hs23 with hG2 | hG3
         · have hM5 := (hM5 hG2).1
           by_cases hdr : 1 ≤ (G.filter dropG).card
           ·
             have hp0 := hpen0_drop hdr
             have hB0_le : Bad0.card ≤ if bcol x0 ∈ M then 1 else 0 := by
               refine (card_union_le _ _).trans ?_; rw [hp0, add_zero]
               by_cases hm : bcol x0 ∈ M
               · simp only [if_pos hm, card_singleton, le_rfl]
               · simp only [if_neg hm, card_empty, le_rfl]
             by_cases hlen0 : hd.length = 0
             · by_cases h1G : bcol x1 ∈ G
               · obtain ⟨cg, hcg⟩ := card_pos.mp hdr
                 obtain ⟨hcgG, _, hno1⟩ := mem_filter.mp hcg
                 have hne_cg : bcol x1 ≠ cg := hno1 x1 hx1A
                 have hG_eq : G = {cg, bcol x1} := by
                   symm; refine eq_of_subset_of_card_le (insert_subset hcgG (singleton_subset_iff.mpr h1G)) (by rw [card_pair hne_cg.symm, hG2])
                 have hb0nG : bcol x0 ∉ G := fun h => by
                   rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
                   · exact hno1 x0 hx0A h1
                   · exact hb_inj_G x0 hx0A x1 hx1A hx01 (show bcol x0 ∈ G from hG_eq.symm ▸ mem_insert_of_mem h2) (mem_singleton.mp h2)
                 rw [hG2, if_neg hb0nG] at hrem_x0_ub
                 rw [hrem_x1, hG2, if_pos h1G] at hused1_le
                 split_ifs at hB0_le <;> omega
               · rw [hrem_x1, hG2, if_neg h1G] at hused1_le
                 by_cases h0G : bcol x0 ∈ G
                 · have h0nM : bcol x0 ∉ M := fun h => hb_disj x0 ⟨h0G, h⟩
                   rw [hG2, if_pos h0G] at hrem_x0_ub; rw [if_neg h0nM] at hB0_le; omega
                 · rw [hG2, if_neg h0G] at hrem_x0_ub; split_ifs at hB0_le <;> omega
             · obtain ⟨cg, hcg⟩ := card_pos.mp hdr
               obtain ⟨_, hb0nG, hb1nG⟩ := (hhd1_facts (by omega)).2.1 cg (mem_filter.mp hcg).1 (mem_filter.mp hcg).2
               rw [hG2, if_neg hb0nG] at hrem_x0_ub; rw [hrem_x1, hG2, if_neg hb1nG] at hused1_le
               split_ifs at hB0_le <;> omega
           ·
             have hdr0 : (G.filter dropG).card = 0 := by omega
             have h0G : bcol x0 ∈ G := by by_contra h; rw [hG2, hdr0, if_neg h] at hrem_x0_ub; omega
             have h0nM : bcol x0 ∉ M := fun h => hb_disj x0 ⟨h0G, h⟩
             rw [hG2, hdr0, if_pos h0G] at hrem_x0_ub
             have hB0_le : Bad0.card ≤ 1 := by
               refine (card_union_le _ _).trans ?_; rw [if_neg h0nM, card_empty, zero_add]; exact hpen_uniq x0 hx0A
             by_cases hlen0 : hd.length = 0
             · have hrx1_3 : rem x1 ≤ 3 := by rw [hrem_x1, hG2]; split_ifs <;> omega
               omega
             · have hlen1 : hd.length = 1 := by omega
               have hrx1_2 := (hhd1_facts hlen1).1; omega
         ·
           have hdr : 1 ≤ (G.filter dropG).card := by
             by_contra h; have : (G.filter dropG).card = 0 := by omega
             rw [hG3, this] at hrem_x0_ub; split_ifs at hrem_x0_ub <;> omega
           have hlen0 : hd.length = 0 := by
             by_contra hne; obtain ⟨cg, hcg⟩ := card_pos.mp hdr
             have := ((hhd1_facts (by omega)).2.1 cg (mem_filter.mp hcg).1 (mem_filter.mp hcg).2).1; omega
           have h0G : bcol x0 ∈ G := by by_contra h; rw [hG3, if_neg h] at hrem_x0_ub; omega
           have h0nM : bcol x0 ∉ M := fun h => hb_disj x0 ⟨h0G, h⟩
           have hp0 := hpen0_drop hdr
           have hB0_le : Bad0.card ≤ 0 :=
             (card_union_le _ _).trans (by rw [if_neg h0nM, card_empty, hp0])
           rw [hG3, if_pos h0G] at hrem_x0_ub
           have hrx1_2 : rem x1 ≤ 2 := by rw [hrem_x1, hG3]; split_ifs <;> omega
           omega
     let l0 := S0_rem.toList.take (rem x0 - 1)
     have hl0_len : l0.length = rem x0 - 1 := by simp [l0, List.length_take, length_toList, Nat.min_eq_left hS0_rem_ge]
     let tail1 : List (Fin 7 × Finset (Fin 13)) := l1.map fun c => (c, ({x1} : Finset (Fin 13)))
     let tail0 : List (Fin 7 × Finset (Fin 13)) := l0.map fun c => (c, ({x0} : Finset (Fin 13)))
     let pre : List (Fin 7 × Finset (Fin 13)) := hd ++ [(cp, ({x0, x1} : Finset (Fin 13)))] ++ tail1 ++ tail0
     have hl1_mem : ∀ c ∈ l1, c ∈ S1_rem := fun c hc => mem_toList.mp (List.mem_of_mem_take hc)
     have hl0_mem : ∀ c ∈ l0, c ∈ S0_rem := fun c hc => mem_toList.mp (List.mem_of_mem_take hc)
     have hlen : pre.length + G.card ≤ 7 := by
       simp only [pre, List.length_append, List.length_cons, List.length_nil, tail1, tail0, List.length_map, hl1_len, hl0_len]
       rcases hs23 with hG2 | hG3
       · by_cases hlen0 : hd.length = 0
         ·
           by_cases hdr : 1 ≤ (G.filter dropG).card
           · by_cases h1G : bcol x1 ∈ G
             · obtain ⟨cg, hcg⟩ := card_pos.mp hdr
               obtain ⟨hcgG, _, hno1⟩ := mem_filter.mp hcg
               have hG_eq : G = {cg, bcol x1} := by
                 symm; refine eq_of_subset_of_card_le (insert_subset hcgG (singleton_subset_iff.mpr h1G)) (by rw [card_pair (hno1 x1 hx1A).symm, hG2])
               have hb0nG : bcol x0 ∉ G := fun h => by
                 rw [hG_eq] at h; rcases mem_insert.mp h with h1 | h2
                 · exact hno1 x0 hx0A h1
                 · exact hb_inj_G x0 hx0A x1 hx1A hx01 (show bcol x0 ∈ G from hG_eq.symm ▸ mem_insert_of_mem h2) (mem_singleton.mp h2)
               rw [hG2, if_neg hb0nG] at hrem_x0_ub; rw [hrem_x1, hG2, if_pos h1G]; omega
             · rw [hrem_x1, hG2, if_neg h1G]; rw [hG2] at hrem_x0_ub; split_ifs at hrem_x0_ub <;> omega
           · have hdr0 : (G.filter dropG).card = 0 := by omega
             rw [hG2, hdr0] at hrem_x0_ub; rw [hrem_x1, hG2]; split_ifs at hrem_x0_ub ⊢ <;> omega
         · have hlen1 : hd.length = 1 := by omega
           have hrx1_2 := (hhd1_facts hlen1).1
           by_cases hdr : 1 ≤ (G.filter dropG).card
           · obtain ⟨cg, hcg⟩ := card_pos.mp hdr
             obtain ⟨_, hb0nG, _⟩ := (hhd1_facts hlen1).2.1 cg (mem_filter.mp hcg).1 (mem_filter.mp hcg).2
             rw [hG2, if_neg hb0nG] at hrem_x0_ub; omega
           · have hdr0 : (G.filter dropG).card = 0 := by omega
             rw [hG2, hdr0] at hrem_x0_ub; split_ifs at hrem_x0_ub <;> omega
       · by_cases hlen0 : hd.length = 0
         · rw [hG3] at hrem_x0_ub; rw [hrem_x1, hG3]; split_ifs at hrem_x0_ub ⊢ <;> omega
         · have hlen1 : hd.length = 1 := by omega
           obtain ⟨_, hrx1_1, hrx0_1⟩ := (hhd1_facts hlen1).2.2 hG3; omega
     refine sched_0edge_list L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G pre hlen ?_ ?_ A_G ?_ hG_forb ?_ ?_ hGcap_0
     ·
       have hmap : pre.map Prod.fst = hd.map Prod.fst ++ [cp] ++ l1 ++ l0 := by
         simp [pre, tail1, tail0, Function.comp_def]
       rw [hmap, List.nodup_append, List.nodup_append, List.nodup_append]
       refine ⟨⟨⟨?_, List.nodup_singleton _, fun c hc1 d hc2 hcd => ?_⟩,
           (S1_rem.nodup_toList).sublist (List.take_sublist _ _), fun c hc1 d hc2 hcd => ?_⟩,
           (S0_rem.nodup_toList).sublist (List.take_sublist _ _), fun c hc1 d hc2 hcd => ?_⟩
       · cases hd with
         | nil => simp
         | cons p t =>
           have : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hhd_le1; omega)
           rw [this]; simp
       · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc1
         have hpc : p.1 = cp := hcd.trans (List.mem_singleton.mp hc2)
         exact hcp_nused0 (hpc ▸ mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩)
       · have hS1 := hl1_mem d hc2; obtain ⟨hd_necp, hd_nu0⟩ := mem_erase.mp (mem_filter.mp hS1).1
         rcases List.mem_append.mp hc1 with h1 | h2
         · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
           exact (mem_sdiff.mp hd_nu0).2 (hcd ▸ mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩)
         · exact hd_necp (hcd.symm.trans (List.mem_singleton.mp h2))
       · have hS0 := (mem_sdiff.mp (mem_filter.mp (hl0_mem d hc2)).1).2
         rcases List.mem_append.mp hc1 with h12 | h3
         · rcases List.mem_append.mp h12 with h1 | h2
           · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
             exact hS0 (hcd ▸ mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩)))
           · exact hS0 ((hcd.symm.trans (List.mem_singleton.mp h2)) ▸ mem_insert_self cp _)
         · exact hS0 (hcd ▸ mem_insert_of_mem (mem_union_right _ (List.mem_toFinset.mpr h3)))
     · intro p hp hm
       have hG0 := (mem_filter.mp hm).2
       simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with ((h1 | rfl) | h2) | h3
       · have := (mem_filter.mp (hhd_ok p h1).1).2; omega
       · dsimp only at hG0; have := (mem_filter.mp hcpM).2; omega
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
         dsimp only at hG0; have := (mem_filter.mp (mem_sdiff.mp (mem_erase.mp (mem_filter.mp (hl1_mem c hc)).1).2).1).2; omega
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h3
         dsimp only at hG0; have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (hl0_mem c hc)).1).1).2; omega
     · intro p hp v hv
       simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with ((h1 | rfl) | h2) | h3
       · exact ((hhd_ok p h1).2 v hv).2.1
       · rcases mem_insert.mp hv with rfl | hv'
         · exact hx0_cp
         · rw [mem_singleton.mp hv']; exact hx1_cp
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
         rw [mem_singleton.mp hv]; exact (mem_filter.mp (hl1_mem c hc)).2.1
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h3
         rw [mem_singleton.mp hv]; exact (mem_filter.mp (hl0_mem c hc)).2.1
     · intro v hvP
       by_cases hvA : v ∈ Act
       · by_cases hv0 : v = x0
         · rw [hv0, if_pos rfl, hx0_d0]
           have hfil : 1 + (rem x0 - 1) ≤ (pre.filter fun p => decide (x0 ∈ p.2)).length := by
             simp only [pre, List.filter_append, List.length_append]
             have hc : ([(cp, ({x0, x1} : Finset (Fin 13)))].filter fun p => decide (x0 ∈ p.2)).length = 1 := by simp
             have ht0 : (tail0.filter fun p => decide (x0 ∈ p.2)).length = rem x0 - 1 := by
               rw [List.filter_eq_self.mpr (fun p hp => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp; simp),
                   List.length_map, hl0_len]
             omega
           dsimp only [rem] at hfil; rw [if_pos rfl, hx0_d0] at hfil; omega
         · by_cases hv1 : v = x1
           · rw [hv1, if_neg hx01.symm, hx1_d0]
             have hfil : 1 + (rem x1 - 1) ≤ (pre.filter fun p => decide (x1 ∈ p.2)).length := by
               simp only [pre, List.filter_append, List.length_append]
               have hc : ([(cp, ({x0, x1} : Finset (Fin 13)))].filter fun p => decide (x1 ∈ p.2)).length = 1 := by simp
               have ht1 : (tail1.filter fun p => decide (x1 ∈ p.2)).length = rem x1 - 1 := by
                 rw [List.filter_eq_self.mpr (fun p hp => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp; simp),
                     List.length_map, hl1_len]
               omega
             dsimp only [rem] at hfil; rw [if_neg hx01.symm, hx1_d0] at hfil; omega
           · have hvD : v ∈ D1 := mem_erase.mpr ⟨hv1, mem_erase.mpr ⟨hv0, hvA⟩⟩
             have hcov := hD1_cov v hvD
             have hfil : (hd.filter fun p => decide (v ∈ p.2)).length ≤ (pre.filter fun p => decide (v ∈ p.2)).length := by
               simp only [pre, List.filter_append, List.length_append]; omega
             dsimp only [rem] at hcov; rw [if_neg hv0] at hcov; rw [if_neg hv0]; omega
       · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hvP, by omega⟩)
         split_ifs <;> omega
     ·
       intro i v hv
       have hpf_le : ((pre.take i.1).filter fun p => decide (v ∉ mkU L c3 p.1)).length ≤ i.1 := by
         have := List.length_filter_le (fun p : Fin 7 × Finset (Fin 13) => decide (v ∉ mkU L c3 p.1)) (pre.take i.1)
         rw [List.length_take] at this; omega
       by_cases h1 : i.1 < hd.length
       · have hget : pre.get i = hd.get ⟨i.1, h1⟩ := by
           simp only [pre, List.get_eq_getElem, List.append_assoc, List.getElem_append_left h1]
         have hpm := hhd_ok (pre.get i) (hget ▸ List.get_mem hd ⟨i.1, h1⟩)
         obtain ⟨hvD, hvU, hpen0, hp_eq⟩ := hpm.2 v hv
         have hi0 : i.1 = 0 := by omega
         have hav := hav_lb v (mem_filter.mp (mem_erase.mp (mem_erase.mp hvD).2).2).1 (pre.get i).1 hvU
         rw [hx_oth v (mem_erase.mp (mem_erase.mp hvD).2).2 (mem_erase.mp (mem_erase.mp hvD).2).1 (mem_erase.mp hvD).1,
             (mem_filter.mp hpm.1).2, hpen0] at hav
         rw [hp_eq, card_singleton]; omega
       · by_cases h2 : i.1 = hd.length
         · have hget : pre.get i = (cp, ({x0, x1} : Block13)) := by
             have : pre = hd ++ ((cp, ({x0, x1} : Block13)) :: (tail1 ++ tail0)) := by simp [pre]
             simp only [this, List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt h1)]
             have hz : i.1 - hd.length = 0 := by omega
             simp [hz]
           rw [hget] at hv ⊢; dsimp only at hv ⊢
           rw [card_pair hx01]
           rcases mem_insert.mp hv with hve | hv'
           · rw [hve] at hpf_le; rw [hve, if_pos rfl, hx0_d0]
             have hav := hav_lb x0 hx0P cp hx0_cp; rw [hx0_d0, (mem_filter.mp hcpM).2] at hav
             have hp1 := hpen_le1 x0 hx0A cp
             by_cases hlen0 : hd.length = 0
             · omega
             · have := (hcp_pen0 hlen0).1; omega
           · rw [mem_singleton.mp hv'] at hpf_le; rw [mem_singleton.mp hv', if_neg hx01.symm, hx1_d0]
             have hav := hav_lb x1 hx1P cp hx1_cp; rw [hx1_d0, (mem_filter.mp hcpM).2] at hav
             have hp1 := hpen_le1 x1 hx1A cp
             by_cases hlen0 : hd.length = 0
             · omega
             · have := (hcp_pen0 hlen0).2; omega
         · by_cases h3 : i.1 < hd.length + 1 + tail1.length
           · have hmem1 : pre.get i ∈ tail1 := by
               have heq : pre = (hd ++ [(cp, ({x0, x1} : Block13))]) ++ (tail1 ++ tail0) := by simp [pre]
               have hge : (hd ++ [(cp, ({x0, x1} : Block13))]).length ≤ i.1 := by simp; omega
               have hlt : i.1 - (hd ++ [(cp, ({x0, x1} : Block13))]).length < tail1.length := by simp; omega
               have hget : pre.get i = tail1.get ⟨i.1 - (hd ++ [(cp, ({x0, x1} : Block13))]).length, hlt⟩ := by
                 simp only [heq, List.get_eq_getElem, List.getElem_append_right hge, List.getElem_append_left hlt]
               rw [hget]; exact List.get_mem tail1 _
             obtain ⟨c, hc, hpeq⟩ := List.mem_map.mp hmem1
             rw [← hpeq] at hv ⊢; dsimp only at hv ⊢
             rw [mem_singleton.mp hv] at hpf_le; rw [mem_singleton.mp hv, card_singleton, if_neg hx01.symm, hx1_d0]
             obtain ⟨hcM, hx1U, hpen0⟩ := mem_filter.mp (hl1_mem c hc)
             have hav := hav_lb x1 hx1P c hx1U
             rw [hx1_d0, (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hcM).2).1).2, hpen0] at hav
             have hi_le2 : i.1 ≤ 2 := by
               have htl : tail1.length = rem x1 - 1 := by simp [tail1, hl1_len]
               by_cases hlen0 : hd.length = 0
               · have hrx1_3 : rem x1 ≤ 3 := by rw [hrem_x1]; rcases hs23 with h | h <;> (split_ifs <;> omega)
                 omega
               · have := (hhd1_facts (by omega)).1; omega
             omega
           · have hmem0 : pre.get i ∈ tail0 := by
               have heq : pre = (hd ++ [(cp, ({x0, x1} : Block13))] ++ tail1) ++ tail0 := rfl
               have hge : (hd ++ [(cp, ({x0, x1} : Block13))] ++ tail1).length ≤ i.1 := by simp; omega
               have hlt : i.1 - (hd ++ [(cp, ({x0, x1} : Block13))] ++ tail1).length < tail0.length := by
                 have := i.2; simp only [pre, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
               have hget : pre.get i = tail0.get ⟨i.1 - (hd ++ [(cp, ({x0, x1} : Block13))] ++ tail1).length, hlt⟩ := by
                 simp only [heq, List.get_eq_getElem, List.getElem_append_right hge]
               rw [hget]; exact List.get_mem tail0 _
             obtain ⟨c, hc, hpeq⟩ := List.mem_map.mp hmem0
             rw [← hpeq] at hv ⊢; dsimp only at hv ⊢
             rw [mem_singleton.mp hv] at hpf_le; rw [mem_singleton.mp hv, card_singleton, if_pos rfl, hx0_d0]
             obtain ⟨hcM, hx0U, hpen0⟩ := mem_filter.mp (hl0_mem c hc)
             have hav := hav_lb x0 hx0P c hx0U
             rw [hx0_d0, (mem_filter.mp (mem_sdiff.mp hcM).1).2, hpen0] at hav; omega
 by_cases hD1_emp : D1 = ∅
 · exact hsolve_01 [] (by simp) (fun _ h => absurd h (List.not_mem_nil))
     (fun v hvD => by rw [hD1_emp] at hvD; exact absurd hvD (notMem_empty _)) (by simp)
 · obtain ⟨v2, hv2eq⟩ := card_eq_one.mp (show D1.card = 1 by
     have := card_pos.mpr (nonempty_iff_ne_empty.mpr hD1_emp); omega)
   have hv2D : v2 ∈ D1 := hv2eq ▸ mem_singleton_self v2
   have hv2_ne1 := (mem_erase.mp hv2D).1
   have hv2_ne0 := (mem_erase.mp (mem_erase.mp hv2D).2).1
   have hv2A := (mem_erase.mp (mem_erase.mp hv2D).2).2
   have hv2_d1 : mkD3 L v2 = 1 := hx_oth v2 hv2A hv2_ne0 hv2_ne1
   have hfeq_v2 : G.filter (fun c => v2 ∈ A_G c) = G.filter fun c => v2 ∉ mkU L c3 c := by
     ext c; simp only [mem_filter]; exact ⟨fun ⟨hcG, h⟩ => ⟨hcG, (hAG_ne0 c hcG v2 hv2A hv2_ne0).mp h⟩,
       fun ⟨hcG, h⟩ => ⟨hcG, (hAG_ne0 c hcG v2 hv2A hv2_ne0).mpr h⟩⟩
   by_cases hgf0 : (G.filter fun c => v2 ∉ mkU L c3 c).card = 0
   ·
     obtain ⟨hG2, _, hpen0, hv2_notM, hoth_M⟩ := hgf0_imp v2 hv2A hv2_d1 hgf0
     have hM5 := (hM5 hG2).1
     obtain ⟨hb0M, _⟩ := hoth_M x0 hx0A hv2_ne0.symm
     obtain ⟨hb1M, _⟩ := hoth_M x1 hx1A hv2_ne1.symm
     change bcol x0 ∈ M at hb0M
     change bcol x1 ∈ M at hb1M
     have hdrop0 : ∀ c ∈ G, ¬ dropG c := fun c _ ⟨⟨v, hvD, hp⟩, _⟩ => by rw [hpen0 v (mem_erase.mp (mem_erase.mp hvD).2).2 c] at hp; omega
     have hrem_x0_1 : rem x0 = 1 := by
       have hfeq : G.filter (fun c => x0 ∈ A_G c) = G := by
         ext c; simp only [mem_filter, and_iff_left_iff_imp]; intro hcG
         dsimp only [A_G]; rw [if_neg (hdrop0 c hcG)]
         exact mem_filter.mpr ⟨hx0A, fun hU => hb_disj x0 ⟨((hforb0 x0 hx0A hx0_d0 c).mp hU) ▸ hcG, hb0M⟩⟩
       dsimp only [rem]; rw [if_pos rfl, hx0_d0, hfeq, hG2]
     have hrem_x1_2 : rem x1 = 2 := by rw [hrem_x1, hG2, if_neg (fun h => hb_disj x1 ⟨h, hb1M⟩)]
     obtain ⟨c_init, hci⟩ := card_pos.mp (show 0 < (M.erase (bcol x1)).card by rw [card_erase_of_mem hb1M, hM5]; omega)
     obtain ⟨hci_neb1, hciM⟩ := mem_erase.mp hci
     have hm1_pos : 0 < (((M.erase c_init).erase (bcol x1)).erase (bcol x0)).card := by
       have h1 : 4 ≤ (M.erase c_init).card := by rw [card_erase_of_mem hciM, hM5]
       have h2 : 3 ≤ ((M.erase c_init).erase (bcol x1)).card := by
         rw [card_erase_of_mem (mem_erase.mpr ⟨hci_neb1.symm, hb1M⟩)]; omega
       by_cases hm : bcol x0 ∈ (M.erase c_init).erase (bcol x1)
       · rw [card_erase_of_mem hm]; omega
       · rw [erase_eq_of_notMem hm]; omega
     obtain ⟨m1, hm1⟩ := card_pos.mp hm1_pos
     obtain ⟨hm1_neb0, hm1_1⟩ := mem_erase.mp hm1
     obtain ⟨hm1_neb1, hm1_2⟩ := mem_erase.mp hm1_1
     obtain ⟨hm1_neci, hm1M⟩ := mem_erase.mp hm1_2
     have he0 : ({x1, v2} : Block13) ∈ L.filter fun e => e.card = 2 :=
       pair_L2_of_d3_0 L hsize hcov hb4 hL4_P_le1 hx1P (mem_filter.mp hv2A).1 hv2_ne1.symm hx1_d0
     have hci_notG : c_init ∉ G := fun h => by have := (mem_filter.mp h).2; have := (mem_filter.mp hciM).2; omega
     have hx1_ci : x1 ∉ mkU L c3 c_init := fun h => hci_neb1 ((hforb0 x1 hx1A hx1_d0 c_init).mp h)
     have hv2_ci : v2 ∉ mkU L c3 c_init := hv2_notM c_init hciM
     have hGcap_1 : ∀ c ∈ G, ∀ v ∈ A_G c,
         (A_G c).card + (((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - (if v ∈ ({x1, v2} : Block13) then 1 else 0)) - 1) +
           (if (v = x1 ∧ v2 ∉ mkU L c3 c) ∨ (v = v2 ∧ x1 ∉ mkU L c3 c) then 1 else 0) ≤ (mkRv L v \ mkU L c3 c).card := by
       intro c hcG v hv; have h0 := hGcap_0 c hcG v hv
       by_cases hv1 : v = x1
       · rw [hv1, hx1_d0] at h0 ⊢; rw [if_neg hx01.symm] at h0 ⊢; rw [if_pos (mem_insert_self _ _)]; split_ifs <;> omega
       · by_cases hv2' : v = v2
         · rw [hv2', hv2_d1] at h0 ⊢; rw [if_neg hv2_ne0] at h0 ⊢; rw [if_pos (mem_insert_of_mem (mem_singleton_self _))]; split_ifs <;> omega
         · have hnot_in : v ∉ ({x1, v2} : Block13) := fun h => by
             rcases mem_insert.mp h with h1 | h2; exact hv1 h1; exact hv2' (mem_singleton.mp h2)
           have hnot_or : ¬ ((v = x1 ∧ v2 ∉ mkU L c3 c) ∨ (v = v2 ∧ x1 ∉ mkU L c3 c)) := fun h => by
             rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv1 h1; exact hv2' h1
           rw [if_neg hnot_in, if_neg hnot_or, Nat.sub_zero, add_zero]; exact h0
     refine sched_1edge_list L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P x1 v2 he0 c_init hx1_ci hv2_ci G hci_notG
       [(bcol x1, {v2}), (m1, {x0, x1})] (by simp; omega) (by simp [hm1_neb1.symm])
       (fun p hp hm => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl
         · dsimp only at hm; have := (mem_filter.mp hm).2; have := (mem_filter.mp hb1M).2; omega
         · dsimp only at hm; have := (mem_filter.mp hm).2; have := (mem_filter.mp hm1M).2; omega)
       (fun p hp => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl; exact hci_neb1.symm; exact hm1_neci)
       A_G
       (fun p hp v hv => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl
         · rw [mem_singleton.mp hv]; exact hv2_notM (bcol x1) hb1M
         · rcases mem_insert.mp hv with hve | hv'
           · rw [hve]; exact fun hU => hm1_neb0 ((hforb0 x0 hx0A hx0_d0 m1).mp hU)
           · rw [mem_singleton.mp hv']; exact fun hU => hm1_neb1 ((hforb0 x1 hx1A hx1_d0 m1).mp hU))
       hG_forb
       (fun v hvP => by
         by_cases hvA : v ∈ Act
         · by_cases hv0 : v = x0
           · rw [hv0, if_pos rfl, hx0_d0, if_neg (by simp [hx01, hv2_ne0.symm])]
             have h1 : 0 < (([(bcol x1, ({v2} : Finset (Fin 13))), (m1, {x0, x1})]).filter fun p => decide (x0 ∈ p.2)).length :=
               List.length_pos_of_mem (a := (m1, {x0, x1})) (List.mem_filter.mpr ⟨by simp, decide_eq_true (mem_insert_self x0 {x1})⟩)
             dsimp only [rem] at hrem_x0_1; rw [if_pos rfl, hx0_d0] at hrem_x0_1; omega
           · by_cases hv1 : v = x1
             · rw [hv1, if_neg hx01.symm, hx1_d0, if_pos (mem_insert_self _ _)]
               have h1 : 0 < (([(bcol x1, ({v2} : Finset (Fin 13))), (m1, {x0, x1})]).filter fun p => decide (x1 ∈ p.2)).length :=
                 List.length_pos_of_mem (a := (m1, {x0, x1})) (List.mem_filter.mpr ⟨by simp, decide_eq_true (mem_insert_of_mem (mem_singleton_self x1))⟩)
               dsimp only [rem] at hrem_x1_2; rw [if_neg hx01.symm, hx1_d0] at hrem_x1_2; omega
             · have hv2' : v = v2 := mem_singleton.mp (hv2eq ▸ mem_erase.mpr ⟨hv1, mem_erase.mpr ⟨hv0, hvA⟩⟩)
               rw [hv2', if_neg hv2_ne0, hv2_d1, if_pos (mem_insert_of_mem (mem_singleton_self _))]
               have h1 : 0 < (([(bcol x1, ({v2} : Finset (Fin 13))), (m1, {x0, x1})]).filter fun p => decide (v2 ∈ p.2)).length :=
                 List.length_pos_of_mem (a := (bcol x1, {v2})) (List.mem_filter.mpr ⟨by simp, decide_eq_true (mem_singleton_self v2)⟩)
               omega
         · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hvP, by omega⟩)
           split_ifs <;> omega)
       (fun i v hv => by
         rcases i with ⟨i, hi⟩; simp only [List.length_cons, List.length_nil] at hi; interval_cases i
         · simp only [List.get_eq_getElem, List.getElem_cons_zero] at hv ⊢
           rw [mem_singleton.mp hv, card_singleton, if_neg hv2_ne0, hv2_d1,
               if_pos (mem_insert_of_mem (mem_singleton_self _)),
               if_neg (by intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv2_ne1 h1; exact h2 (hbcol_mem x1 hx1P))]
           have hav := hav_lb v2 (mem_filter.mp hv2A).1 (bcol x1) (hv2_notM (bcol x1) hb1M)
           rw [hv2_d1, (mem_filter.mp hb1M).2, hpen0 v2 hv2A (bcol x1)] at hav; omega
         · simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at hv ⊢
           rw [card_pair hx01]
           rcases mem_insert.mp hv with hve | hv'
           · rw [hve, if_pos rfl, hx0_d0, if_neg (by simp [hx01, hv2_ne0.symm]),
                 if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hx01 h; exact hv2_ne0 h.symm)]
             have hpf1 : (([((bcol x1), ({v2} : Finset (Fin 13)))]).filter fun p => decide (x0 ∉ mkU L c3 p.1)).length ≤ 1 := by
               have := List.length_filter_le (fun p : Fin 7 × Finset (Fin 13) => decide (x0 ∉ mkU L c3 p.1)) [(bcol x1, {v2})]; simpa using this
             have hav := hav_lb x0 hx0P m1 (fun hU => hm1_neb0 ((hforb0 x0 hx0A hx0_d0 m1).mp hU))
             rw [hx0_d0, (mem_filter.mp hm1M).2, hpen0 x0 hx0A m1] at hav; simp only [List.take_succ_cons, List.take_zero] at *; omega
           · rw [mem_singleton.mp hv', if_neg hx01.symm, hx1_d0, if_pos (mem_insert_self _ _)]
             have hpf0 : (([((bcol x1), ({v2} : Finset (Fin 13)))]).filter fun p => decide (x1 ∉ mkU L c3 p.1)).length = 0 := by
               simp only [List.filter_cons, hbcol_mem x1 hx1P, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil]
             have hav := hav_lb x1 hx1P m1 (fun hU => hm1_neb1 ((hforb0 x1 hx1A hx1_d0 m1).mp hU))
             rw [hx1_d0, (mem_filter.mp hm1M).2, hpen0 x1 hx1A m1] at hav
             simp only [List.take_succ_cons, List.take_zero] at *; split_ifs <;> omega)
       hGcap_1
   ·
     by_cases hrv2_0 : rem v2 = 0
     · exact hsolve_01 [] (by simp) (fun _ h => absurd h (List.not_mem_nil))
         (fun v hvD => by have hvv : v = v2 := mem_singleton.mp (hv2eq ▸ hvD); rw [hvv, hrv2_0]; omega) (by simp)
     ·
       have hgf1 : (G.filter fun c => v2 ∉ mkU L c3 c).card = 1 := by
         dsimp only [rem] at hrv2_0; rw [if_neg hv2_ne0, hv2_d1, hfeq_v2] at hrv2_0; omega
       have hrv2_1 : rem v2 = 1 := by dsimp only [rem]; rw [if_neg hv2_ne0, hv2_d1, hfeq_v2, hgf1]
       have hm2_pos : 0 < (M.filter fun c => v2 ∉ mkU L c3 c ∧ pen v2 c = 0).card := by
         have hforbG : (G.filter fun c => v2 ∈ mkU L c3 c).card = G.card - 1 := by
           have := card_filter_add_card_filter_not (s := G) (p := fun c => v2 ∈ mkU L c3 c); omega
         have hforbM : (M.filter fun c => v2 ∈ mkU L c3 c).card ≤ 2 - (G.card - 1) := by
           have hdj : Disjoint (G.filter fun c => v2 ∈ mkU L c3 c) (M.filter fun c => v2 ∈ mkU L c3 c) :=
             disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp (mem_filter.mp h1).1).2; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
           have hsub : (G.filter fun c => v2 ∈ mkU L c3 c) ∪ (M.filter fun c => v2 ∈ mkU L c3 c) ⊆
               univ.filter fun c : Fin 7 => v2 ∈ mkU L c3 c :=
             union_subset (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
               (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
           have hle := card_le_card hsub; rw [card_union_of_disjoint hdj] at hle
           have hfc := hforb_cnt v2 (mem_filter.mp hv2A).1; rw [hv2_d1] at hfc; omega
         have hsub : M \ ((M.filter fun c => v2 ∈ mkU L c3 c) ∪ univ.filter fun c : Fin 7 => pen v2 c = 1) ⊆
             M.filter fun c => v2 ∉ mkU L c3 c ∧ pen v2 c = 0 := fun c hc => by
           obtain ⟨hcM, hnb⟩ := mem_sdiff.mp hc
           refine mem_filter.mpr ⟨hcM, fun hU => hnb (mem_union_left _ (mem_filter.mpr ⟨hcM, hU⟩)), ?_⟩
           have hp := hpen_le1 v2 hv2A c; by_contra hne; exact hnb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
         have hle := card_le_card hsub
         have hsp := card_sdiff_add_card_inter M ((M.filter fun c => v2 ∈ mkU L c3 c) ∪ univ.filter fun c : Fin 7 => pen v2 c = 1)
         have hun : (M ∩ ((M.filter fun c => v2 ∈ mkU L c3 c) ∪ univ.filter fun c : Fin 7 => pen v2 c = 1)).card ≤
             (M.filter fun c => v2 ∈ mkU L c3 c).card + (univ.filter fun c : Fin 7 => pen v2 c = 1).card :=
           (card_le_card inter_subset_right).trans (card_union_le _ _)
         have hpu := hpen_uniq v2 hv2A
         rcases hs23 with hG2 | hG3; have := (hM5 hG2).1; omega; omega
       obtain ⟨m2, hm2⟩ := card_pos.mp hm2_pos
       obtain ⟨hm2M, hv2_m2, hpen_v2⟩ := mem_filter.mp hm2
       have hdrop_imp : ∀ c ∈ G, dropG c → G.card = 2 ∧ bcol x0 ∉ G ∧ bcol x1 ∉ G := fun c hcG ⟨⟨v, hvD, hp⟩, hno⟩ => by
         have hve : v = v2 := mem_singleton.mp (hv2eq ▸ hvD); rw [hve] at hp
         rcases hmode with ⟨h0, _⟩ | ⟨_, hinj, hiff, _⟩ | ⟨_, h0, _⟩
         · rw [h0 v2 (mem_filter.mp hv2A).1 c] at hp; omega
         · have hb2G : bcol v2 ∈ G := by
             by_contra hnot
             have hfeq : G.filter (fun g => v2 ∉ mkU L c3 g) = G := filter_eq_self.mpr fun g hgG hvU =>
               hnot (((hiff g (mem_filter.mp hgG).2 v2 (mem_filter.mp hv2A).1).mp hvU) ▸ hgG)
             rw [hfeq] at hgf1; rcases hs23 with h | h <;> omega
           have hG2 : G.card = 2 := by
             have hsub : G.erase (bcol v2) ⊆ G.filter fun g => v2 ∉ mkU L c3 g := fun g hg => by
               obtain ⟨hne, hgG⟩ := mem_erase.mp hg
               exact mem_filter.mpr ⟨hgG, fun hvU => hne ((hiff g (mem_filter.mp hgG).2 v2 (mem_filter.mp hv2A).1).mp hvU)⟩
             have hle := card_le_card hsub; rw [card_erase_of_mem hb2G] at hle; rcases hs23 with h | h <;> omega
           have hG_eq : G = {bcol v2, c} := by
             symm; refine eq_of_subset_of_card_le (insert_subset hb2G (singleton_subset_iff.mpr hcG)) (by rw [card_pair (hno v2 hv2A), hG2])
           refine ⟨hG2, fun h0G => ?_, fun h1G => ?_⟩
           · rw [hG_eq] at h0G; rcases mem_insert.mp h0G with h1 | h2
             · exact hinj x0 hx0P v2 (mem_filter.mp hv2A).1 hv2_ne0.symm h1
             · exact hno x0 hx0A (mem_singleton.mp h2)
           · rw [hG_eq] at h1G; rcases mem_insert.mp h1G with h1 | h2
             · exact hinj x1 hx1P v2 (mem_filter.mp hv2A).1 hv2_ne1.symm h1
             · exact hno x1 hx1A (mem_singleton.mp h2)
         · rw [h0 v2 (mem_filter.mp hv2A).1 c] at hp; omega
       exact hsolve_01 [(m2, {v2})] (by simp)
         (fun p hp => by simp at hp; rw [hp]; exact ⟨hm2M, fun v hv => by rw [mem_singleton.mp hv]; exact ⟨hv2D, hv2_m2, hpen_v2, rfl⟩⟩)
         (fun v hvD => by
           have hvv : v = v2 := mem_singleton.mp (hv2eq ▸ hvD)
           rw [hvv, hrv2_1]
           exact List.length_pos_of_mem (a := (m2, {v2})) (List.mem_filter.mpr ⟨by simp, decide_eq_true (mem_singleton_self v2)⟩))
         (fun _ => ⟨by
             rcases hs23 with hG2 | hG3
             · by_cases h1G : bcol x1 ∈ G
               · exfalso; rcases hx_ordG h1G with h0G | ⟨cg, hcgG, hpcg, hnocg⟩
                 · exact hgf1_not2G hG2 x0 hx0A x1 hx1A v2 hv2A hx01 hv2_ne0.symm hv2_ne1.symm hv2_d1 hgf1 ⟨h0G, h1G⟩
                 · have hG_eq : G = {cg, bcol x1} := by
                     symm; refine eq_of_subset_of_card_le (insert_subset hcgG (singleton_subset_iff.mpr h1G)) (by rw [card_pair (hnocg x1 hx1A).symm, hG2])
                   rcases hmode with ⟨h0, _⟩ | ⟨_, hinj, hiff, _⟩ | ⟨_, h0, _⟩
                   · rw [h0 x0 hx0P cg] at hpcg; omega
                   · have hfeq : G.filter (fun c => v2 ∉ mkU L c3 c) = G := filter_eq_self.mpr fun c hcG hvU => by
                       have hbc := (hiff c (mem_filter.mp hcG).2 v2 (mem_filter.mp hv2A).1).mp hvU
                       rw [hG_eq] at hcG; rcases mem_insert.mp hcG with h1 | h2
                       · exact hnocg v2 hv2A (hbc.symm.trans h1)
                       · exact hinj v2 (mem_filter.mp hv2A).1 x1 hx1P hv2_ne1 (hbc.symm.trans (mem_singleton.mp h2))
                     rw [hfeq, hG2] at hgf1; omega
                   · rw [h0 x0 hx0P cg] at hpcg; omega
               · rw [hrem_x1, hG2, if_neg h1G]
             · rw [hrem_x1, hG3]; split_ifs <;> omega,
           hdrop_imp, fun hG3 => by
             rcases hmode with ⟨_, _, hiff, _⟩ | ⟨_, _, hiff, _⟩ |
                 ⟨_, hpen0, c0, c_free, hc0f, hwc0, hb_ne_cf, _, hb_inj, hG_iff_ncf, _, _⟩
             · exfalso
               have hsub : G.erase (bcol v2) ⊆ G.filter fun c => v2 ∉ mkU L c3 c := fun c hc => by
                 obtain ⟨hne, hcG⟩ := mem_erase.mp hc
                 exact mem_filter.mpr ⟨hcG, fun hU => hne ((hiff c (mem_filter.mp hcG).2 v2 (mem_filter.mp hv2A).1).mp hU)⟩
               have hle := (card_le_card hsub).trans (le_of_eq hgf1)
               by_cases hm : bcol v2 ∈ G
               · rw [card_erase_of_mem hm, hG3] at hle; omega
               · rw [erase_eq_of_notMem hm, hG3] at hle; omega
             · exfalso
               have hsub : G.erase (bcol v2) ⊆ G.filter fun c => v2 ∉ mkU L c3 c := fun c hc => by
                 obtain ⟨hne, hcG⟩ := mem_erase.mp hc
                 exact mem_filter.mpr ⟨hcG, fun hU => hne ((hiff c (mem_filter.mp hcG).2 v2 (mem_filter.mp hv2A).1).mp hU)⟩
               have hle := (card_le_card hsub).trans (le_of_eq hgf1)
               by_cases hm : bcol v2 ∈ G
               · rw [card_erase_of_mem hm, hG3] at hle; omega
               · rw [erase_eq_of_notMem hm, hG3] at hle; omega
             · have hcfG : c_free ∈ G := by
                 by_contra hncf
                 have hsub : G.erase (bcol v2) ⊆ G.filter fun c => v2 ∉ mkU L c3 c := fun c hc => by
                   obtain ⟨hne, hcG⟩ := mem_erase.mp hc
                   exact mem_filter.mpr ⟨hcG, fun hU => hne ((hG_iff_ncf c (mem_filter.mp hcG).2 (fun h => hncf (h ▸ hcG)) v2 (mem_filter.mp hv2A).1).mp hU)⟩
                 have hle := (card_le_card hsub).trans (le_of_eq hgf1)
                 by_cases hm : bcol v2 ∈ G
                 · rw [card_erase_of_mem hm, hG3] at hle; omega
                 · rw [erase_eq_of_notMem hm, hG3] at hle; omega
               have hb2G : bcol v2 ∈ G := by
                 by_contra hnot
                 have hsub : G.erase c_free ⊆ G.filter fun c => v2 ∉ mkU L c3 c := fun c hc => by
                   obtain ⟨hne, hcG⟩ := mem_erase.mp hc
                   exact mem_filter.mpr ⟨hcG, fun hU => hnot ((hG_iff_ncf c (mem_filter.mp hcG).2 hne v2 (mem_filter.mp hv2A).1).mp hU ▸ hcG)⟩
                 have hle := (card_le_card hsub).trans (le_of_eq hgf1); rw [card_erase_of_mem hcfG, hG3] at hle; omega
               have hb1nG : bcol x1 ∉ G := fun hb1G => by
                 have hb0G : bcol x0 ∈ G := by
                   rcases hx_ordG hb1G with h | ⟨cg, _, hp, _⟩; exact h; rw [hpen0 x0 hx0P cg] at hp; omega
                 have hsub : ({c_free, bcol v2, bcol x0, bcol x1} : Finset (Fin 7)) ⊆ G :=
                   insert_subset hcfG (insert_subset hb2G (insert_subset hb0G (singleton_subset_iff.mpr hb1G)))
                 have hne_cf : c_free ≠ bcol v2 ∧ c_free ≠ bcol x0 ∧ c_free ≠ bcol x1 :=
                   ⟨(hb_ne_cf v2 (mem_filter.mp hv2A).1).symm, (hb_ne_cf x0 hx0P).symm, (hb_ne_cf x1 hx1P).symm⟩
                 have h20 : bcol v2 ≠ bcol x0 := hb_inj_G v2 hv2A x0 hx0A hv2_ne0 hb2G
                 have h21 : bcol v2 ≠ bcol x1 := hb_inj_G v2 hv2A x1 hx1A hv2_ne1 hb2G
                 have h01' : bcol x0 ≠ bcol x1 := hb_inj_G x0 hx0A x1 hx1A hx01 hb0G
                 have hc4 : ({c_free, bcol v2, bcol x0, bcol x1} : Finset (Fin 7)).card = 4 := by
                   rw [card_insert_of_notMem (by simp [hne_cf.1, hne_cf.2.1, hne_cf.2.2]),
                       card_insert_of_notMem (by simp [h20, h21]), card_pair h01']
                 have := (card_le_card hsub); omega
               have hdrop0' : (G.filter dropG).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc => by
                 obtain ⟨_, ⟨v, hvD, hp⟩, _⟩ := mem_filter.mp hc; rw [hpen0 v (mem_filter.mp (mem_erase.mp (mem_erase.mp hvD).2).2).1 c] at hp; omega)
               refine ⟨fun u huA c => hpen0 u (mem_filter.mp huA).1 c, by rw [hrem_x1, hG3, if_neg hb1nG], ?_⟩
               rw [hG3, hdrop0'] at hrem_x0_ub; split_ifs at hrem_x0_ub <;> omega⟩)
private lemma precover_P_ge_3_s23_n0_3 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hP_d4 : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), mkD4 L v = 1)
   (w : Fin 7 → ℕ) (bcol : Fin 13 → Fin 7) (pen : Fin 13 → Fin 7 → ℕ)
   (hsum_w : ∑ c : Fin 7, w c ≤ 5)
   (hbcol_mem : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), v ∈ mkU L c3 (bcol v))
   (hforb_cnt : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1),
     (univ.filter fun c : Fin 7 => v ∈ mkU L c3 c).card ≤ 1 + mkD3 L v)
   (hav_lb : ∀ v ∈ univ.filter (fun w : Fin 13 => mkD4 L w ≤ 1), ∀ c : Fin 7, v ∉ mkU L c3 c →
     6 - 2 * mkD3 L v - 3 * w c - pen v c ≤ (mkRv L v \ mkU L c3 c).card)
   (hmode :
     let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
     ((∀ v ∈ P, ∀ c, pen v c = 0) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      (P.card = 4 → ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v)) ∨
     (P.card = 3 ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
      (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
      ∃ c_a c_b : Fin 7, c_a ≠ c_b ∧
        ∀ v ∈ P, ∀ c : Fin 7, pen v c = if (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) then 1 else 0) ∨
     (P.card = 3 ∧
      (∀ v ∈ P, ∀ c, pen v c = 0) ∧
      ∃ c0 c_free : Fin 7, c0 ≠ c_free ∧ 1 ≤ w c0 ∧
        (∀ v ∈ P, bcol v ≠ c_free) ∧
        (P.filter fun v => bcol v = c0).card ≤ 2 ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u = bcol v → bcol u = c0) ∧
        (∀ c : Fin 7, w c = 0 → c ≠ c_free → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
        (w c0 = 1 → ∀ v ∈ P, v ∈ mkU L c3 c0 ↔ bcol v = c0) ∧
        (w c_free = 0 → ∀ v ∈ P, v ∈ mkU L c3 c_free → 1 ≤ mkD3 L v)))
   (hs23 : (univ.filter fun c : Fin 7 => w c = 0).card = 2 ∨
           (univ.filter fun c : Fin 7 => w c = 0).card = 3)
   (hAct3 : ((univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1).card = 3)
   (hall_d0 : ∀ v ∈ (univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).filter fun v => mkD3 L v ≤ 1, mkD3 L v = 0) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
 let Act := P.filter fun v => mkD3 L v ≤ 1
 let G := univ.filter fun c : Fin 7 => w c = 0
 let M := univ.filter fun c : Fin 7 => w c = 1
 change G.card = 2 ∨ G.card = 3 at hs23
 change Act.card = 3 at hAct3
 change ∀ v ∈ Act, mkD3 L v = 0 at hall_d0
 obtain ⟨hM3, hM5, hpen_le1, hpen_uniq, hforb0, hb_inj_G, hpenG_uniq, _, _, hpen_pair, _, hpen_disj_v⟩ :=
   s23_mode_props L c3 w bcol pen hsum_w hbcol_mem hforb_cnt hmode hs23
 change 3 ≤ M.card at hM3
 change G.card = 2 → M.card = 5 ∧ ∀ c : Fin 7, c ∉ G → w c = 1 at hM5
 have hx0_ex : ∃ x0 ∈ Act,
     (∀ v ∈ Act, v ≠ x0 → ∀ c ∈ G, pen v c = 1 → ∃ u ∈ Act, bcol u = c) ∧
     ((∀ c ∈ G, ∀ v ∈ Act, pen v c = 1 → ∃ u ∈ Act, bcol u = c) → (∃ v ∈ Act, bcol v ∈ G) → bcol x0 ∈ G) := by
   by_cases hp : ∃ v ∈ Act, ∃ c ∈ G, pen v c = 1 ∧ ∀ u ∈ Act, bcol u ≠ c
   · obtain ⟨v, hvA, cg, hcgG, hpcg, hnocg⟩ := hp
     refine ⟨v, hvA, fun w hwA hne c hcG hpw => ?_, fun hall _ => ?_⟩
     · have h0 := (hpenG_uniq v hvA cg hcgG hpcg hnocg).1 w hwA hne c; omega
     · exfalso; obtain ⟨u, huA, hbu⟩ := hall cg hcgG v hvA hpcg; exact hnocg u huA hbu
   · push Not at hp
     by_cases hg : ∃ v ∈ Act, bcol v ∈ G
     · obtain ⟨v, hvA, hbvG⟩ := hg
       exact ⟨v, hvA, fun w hwA _ c hcG hpw => hp w hwA c hcG hpw, fun _ _ => hbvG⟩
     · obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < Act.card)
       exact ⟨v, hvA, fun w hwA _ c hcG hpw => hp w hwA c hcG hpw, fun _ h => absurd h hg⟩
 obtain ⟨x0, hx0A, hx0_noGpen, hx0_prefG⟩ := hx0_ex
 have hx0P : x0 ∈ P := (mem_filter.mp hx0A).1
 obtain ⟨a, b, hab, hAer⟩ := card_eq_two.mp (show (Act.erase x0).card = 2 by rw [card_erase_of_mem hx0A, hAct3])
 have ha_er := mem_erase.mp (hAer ▸ mem_insert_self a {b})
 have hb_er := mem_erase.mp (hAer ▸ mem_insert_of_mem (mem_singleton_self b))
 obtain ⟨x1, x2, hx12, hx1A, hx2A, hx01, hx02, hAct_eq, hx12_ord⟩ :
     ∃ x1 x2 : Fin 13, x1 ≠ x2 ∧ x1 ∈ Act ∧ x2 ∈ Act ∧ x0 ≠ x1 ∧ x0 ≠ x2 ∧
       Act = {x0, x1, x2} ∧ (bcol x2 ∈ G → bcol x1 ∈ G) := by
   by_cases h : bcol b ∈ G ∧ bcol a ∉ G
   · refine ⟨b, a, hab.symm, hb_er.2, ha_er.2, hb_er.1.symm, ha_er.1.symm, ?_, fun _ => h.1⟩
     rw [← insert_erase hx0A, hAer, pair_comm]
   · refine ⟨a, b, hab, ha_er.2, hb_er.2, ha_er.1.symm, hb_er.1.symm, ?_, fun hbG => by by_contra haG; exact h ⟨hbG, haG⟩⟩
     rw [← insert_erase hx0A, hAer]
 have hx1P : x1 ∈ P := (mem_filter.mp hx1A).1
 have hx2P : x2 ∈ P := (mem_filter.mp hx2A).1
 let A_G : Fin 7 → Finset (Fin 13) := fun c => Act.filter fun u => u ∉ mkU L c3 c
 have hG_forb : ∀ c ∈ G, ∀ v ∈ A_G c, v ∉ mkU L c3 c := fun _ _ _ hv => (mem_filter.mp hv).2
 have hGcap : ∀ c ∈ G, ∀ v ∈ A_G c,
     (A_G c).card + ((if v = x0 then 3 - 2 * mkD3 L v else 4 - 2 * mkD3 L v) - 1) ≤ (mkRv L v \ mkU L c3 c).card := by
   intro c hcG v hv
   obtain ⟨hvA, hvU⟩ := mem_filter.mp hv
   have hav := hav_lb v (mem_filter.mp hvA).1 c hvU; rw [hall_d0 v hvA, (mem_filter.mp hcG).2] at hav
   have hp1 := hpen_le1 v hvA c
   have hAc3 : (A_G c).card ≤ 3 := (card_le_card (filter_subset _ _)).trans (by omega)
   by_cases hv0 : v = x0
   · rw [hv0] at hp1; rw [hv0] at hav ⊢; rw [if_pos rfl, hall_d0 x0 hx0A]; omega
   · rw [if_neg hv0, hall_d0 v hvA]
     by_cases hp : pen v c = 0
     · omega
     · obtain ⟨u, huA, hbu⟩ := hx0_noGpen v hvA hv0 c hcG (by omega)
       have hsub : A_G c ⊆ Act.erase u := fun y hy =>
         mem_erase.mpr ⟨fun h => (mem_filter.mp hy).2 (h ▸ (hbu ▸ hbcol_mem u (mem_filter.mp huA).1)), (mem_filter.mp hy).1⟩
       have hAc2 : (A_G c).card ≤ 2 := (card_le_card hsub).trans (by rw [card_erase_of_mem huA, hAct3])
       omega
 have hgfree : ∀ v ∈ Act, (G.filter fun c => v ∈ A_G c).card = G.card - (if bcol v ∈ G then 1 else 0) := fun v hvA => by
   have hfeq : G.filter (fun c => v ∈ A_G c) = G.erase (bcol v) := by
     ext c; simp only [A_G, mem_filter, mem_erase]
     exact ⟨fun ⟨hcG, _, hvU⟩ => ⟨fun h => hvU ((hforb0 v hvA (hall_d0 v hvA) c).mpr h), hcG⟩,
       fun ⟨hne, hcG⟩ => ⟨hcG, hvA, fun hvU => hne ((hforb0 v hvA (hall_d0 v hvA) c).mp hvU)⟩⟩
   rw [hfeq]; by_cases hm : bcol v ∈ G
   · rw [card_erase_of_mem hm, if_pos hm]
   · rw [erase_eq_of_notMem hm, if_neg hm, Nat.sub_zero]
 let rem : Fin 13 → ℕ := fun v => (if v = x0 then 3 else 4) - (G.card - (if bcol v ∈ G then 1 else 0))
 have hrem_x2_le2 : rem x2 ≤ 2 := by
   rcases hs23 with hG2 | hG3
   · by_cases h2G : bcol x2 ∈ G
     · exfalso
       have h1G : bcol x1 ∈ G := hx12_ord h2G
       have h12b : bcol x1 ≠ bcol x2 := hb_inj_G x1 hx1A x2 hx2A hx12 h1G
       have hG_eq : G = {bcol x1, bcol x2} := by
         symm; refine eq_of_subset_of_card_le (insert_subset h1G (singleton_subset_iff.mpr h2G)) (by rw [card_pair h12b, hG2])
       have hall_hit : ∀ c ∈ G, ∀ v ∈ Act, pen v c = 1 → ∃ u ∈ Act, bcol u = c := fun c hcG _ _ _ => by
         rw [hG_eq] at hcG; rcases mem_insert.mp hcG with rfl | h'
         · exact ⟨x1, hx1A, rfl⟩
         · exact ⟨x2, hx2A, (mem_singleton.mp h').symm⟩
       have h0G : bcol x0 ∈ G := hx0_prefG hall_hit ⟨x1, hx1A, h1G⟩
       rw [hG_eq] at h0G; rcases mem_insert.mp h0G with h1 | h2
       · exact hb_inj_G x0 hx0A x1 hx1A hx01 (h1 ▸ h1G) h1
       · exact hb_inj_G x0 hx0A x2 hx2A hx02 (mem_singleton.mp h2 ▸ h2G) (mem_singleton.mp h2)
     · dsimp only [rem]; rw [if_neg hx02.symm, hG2, if_neg h2G]
   · dsimp only [rem]; rw [if_neg hx02.symm, hG3]; split_ifs <;> omega
 have hb_disj : ∀ v : Fin 13, ¬ (bcol v ∈ G ∧ bcol v ∈ M) := fun v ⟨h1, h2⟩ => by
   have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
 have hpick_pref : ∀ (S : Finset (Fin 7)) (Q : Fin 7 → Prop), 0 < S.card →
     ∃ c ∈ S, (∃ y ∈ S, Q y) → Q c := fun S Q hpos => by
   by_cases hq : ∃ y ∈ S, Q y
   · obtain ⟨y, hyS, hQy⟩ := hq; exact ⟨y, hyS, fun _ => hQy⟩
   · obtain ⟨c, hcS⟩ := card_pos.mp hpos; exact ⟨c, hcS, fun h => absurd h hq⟩
 let M_12 := (M.erase (bcol x1)).erase (bcol x2)
 have hM12_pos : 0 < M_12.card := by
   have h1 : M.card - 1 ≤ (M.erase (bcol x1)).card := by
     by_cases hm : bcol x1 ∈ M
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   have h2 : (M.erase (bcol x1)).card - 1 ≤ M_12.card := by
     dsimp only [M_12]
     by_cases hm : bcol x2 ∈ M.erase (bcol x1)
     · rw [card_erase_of_mem hm]
     · rw [erase_eq_of_notMem hm]; omega
   omega
 obtain ⟨c0, hc0_M12, hc0_pref⟩ := hpick_pref M_12 (fun c => pen x0 c = 1 ∨ pen x1 c = 1 ∨ pen x2 c = 1) hM12_pos
 obtain ⟨hc0_nb2, hc0_1⟩ := mem_erase.mp hc0_M12
 obtain ⟨hc0_nb1, hc0M⟩ := mem_erase.mp hc0_1
 have hrem_x2_ge1 : 1 ≤ rem x2 := by dsimp only [rem]; rw [if_neg hx02.symm]; rcases hs23 with h | h <;> (split_ifs <;> omega)
 have hrem_x1_ge1 : 1 ≤ rem x1 := by dsimp only [rem]; rw [if_neg hx01.symm]; rcases hs23 with h | h <;> (split_ifs <;> omega)
 have hfinish : ∀ (pre : List (Fin 7 × Finset (Fin 13))),
     pre.length + G.card ≤ 7 → (pre.map Prod.fst).Nodup → (∀ p ∈ pre, p.1 ∈ M) →
     (∀ p ∈ pre, ∀ v ∈ p.2, v ≠ x0 → v ≠ x1 → v ≠ x2 → False) →
     (∀ p ∈ pre, ∀ v ∈ p.2, v ∉ mkU L c3 p.1) →
     rem x0 ≤ (pre.filter fun p => decide (x0 ∈ p.2)).length →
     rem x1 ≤ (pre.filter fun p => decide (x1 ∈ p.2)).length →
     rem x2 ≤ (pre.filter fun p => decide (x2 ∈ p.2)).length →
     (∀ i : Fin pre.length, ∀ v ∈ (pre.get i).2,
       (pre.get i).2.card + min i.1 ((if v = x0 then 3 else 4) - 1) ≤ (mkRv L v \ mkU L c3 (pre.get i).1).card) →
     _ := fun pre hlen hnd hM hsub hforb hc0 hc1 hc2 hcap =>
   sched_0edge_list L hsize hlin hcov hb4 c3 hP_d4 x0 hx0P G pre hlen hnd
     (fun p hp hm => by have := (mem_filter.mp hm).2; have := (mem_filter.mp (hM p hp)).2; omega)
     A_G hforb hG_forb
     (fun v hvP => by
       by_cases hvA : v ∈ Act
       · rw [hgfree v hvA, hall_d0 v hvA]
         have hve : v ∈ ({x0, x1, x2} : Block13) := hAct_eq ▸ hvA
         rcases mem_insert.mp hve with hve | hv'
         · rw [hve, if_pos rfl]; dsimp only [rem] at hc0; rw [if_pos rfl] at hc0; omega
         · rcases mem_insert.mp hv' with hve | hv''
           · rw [hve, if_neg hx01.symm]; dsimp only [rem] at hc1; rw [if_neg hx01.symm] at hc1; omega
           · rw [mem_singleton.mp hv'', if_neg hx02.symm]; dsimp only [rem] at hc2; rw [if_neg hx02.symm] at hc2; omega
       · have hd2 : 2 ≤ mkD3 L v := by by_contra hlt; push Not at hlt; exact hvA (mem_filter.mpr ⟨hvP, by omega⟩)
         split_ifs <;> omega)
     (fun i v hv => by
       have hpf : ((pre.take i.1).filter fun p => decide (v ∉ mkU L c3 p.1)).length ≤ i.1 := by
         have := List.length_filter_le (fun p : Fin 7 × Finset (Fin 13) => decide (v ∉ mkU L c3 p.1)) (pre.take i.1)
         rw [List.length_take] at this; omega
       have hvA : v ∈ Act := by
         by_cases h0 : v = x0; exact h0 ▸ hx0A
         by_cases h1 : v = x1; exact h1 ▸ hx1A
         by_cases h2 : v = x2; exact h2 ▸ hx2A
         exact absurd (hsub _ (List.get_mem pre i) v hv h0 h1 h2) id
       have hc := hcap i v hv; rw [hall_d0 v hvA]; split_ifs at hc ⊢ <;> omega)
     hGcap
 by_cases hr2 : rem x2 = 2
 ·
   have hr1_ge2 : 2 ≤ rem x1 := by
     rcases hs23 with hG2 | hG3
     · dsimp only [rem]; rw [if_neg hx01.symm, hG2]; split_ifs <;> omega
     · have h2G : bcol x2 ∈ G := by by_contra h; dsimp only [rem] at hr2; rw [if_neg hx02.symm, hG3, if_neg h] at hr2; omega
       have h1G := hx12_ord h2G
       dsimp only [rem]; rw [if_neg hx01.symm, hG3, if_pos h1G]
   let S1 := (M_12.erase c0).filter fun c => pen x1 c = 0 ∧ pen x2 c = 0
   have hS1_pos : 0 < S1.card := by
     let PB := univ.filter fun c : Fin 7 => c ≠ bcol x1 ∧ c ≠ bcol x2 ∧ (pen x1 c = 1 ∨ pen x2 c = 1)
     have hPB1 : PB.card ≤ 1 := hpen_pair x1 hx1A x2 hx2A hx12
     have hsub : (M_12.erase c0) \ PB ⊆ S1 := fun c hc => by
       obtain ⟨hc1, hnpb⟩ := mem_sdiff.mp hc
       have hne2 := (mem_erase.mp (mem_erase.mp hc1).2).1
       have hne1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hc1).2).2).1
       refine mem_filter.mpr ⟨hc1, ?_, ?_⟩
       · have hp := hpen_le1 x1 hx1A c; by_contra hne; exact hnpb (mem_filter.mpr ⟨mem_univ _, hne1, hne2, Or.inl (by omega)⟩)
       · have hp := hpen_le1 x2 hx2A c; by_contra hne; exact hnpb (mem_filter.mpr ⟨mem_univ _, hne1, hne2, Or.inr (by omega)⟩)
     have hle := card_le_card hsub
     have hsp := card_sdiff_add_card_inter (M_12.erase c0) PB
     have hin : ((M_12.erase c0) ∩ PB).card ≤ PB.card := card_le_card inter_subset_right
     rcases hs23 with hG2 | hG3
     · have hM5 := (hM5 hG2).1
       have hM12_ge3 : 3 ≤ M_12.card := by
         have ha : M.card - 1 ≤ (M.erase (bcol x1)).card := by
           by_cases hm : bcol x1 ∈ M
           · rw [card_erase_of_mem hm]
           · rw [erase_eq_of_notMem hm]; omega
         have hb : (M.erase (bcol x1)).card - 1 ≤ M_12.card := by
           dsimp only [M_12]
           by_cases hm : bcol x2 ∈ M.erase (bcol x1)
           · rw [card_erase_of_mem hm]
           · rw [erase_eq_of_notMem hm]; omega
         omega
       rw [card_erase_of_mem hc0_M12] at hsp; omega
     · have h2G : bcol x2 ∈ G := by by_contra h; dsimp only [rem] at hr2; rw [if_neg hx02.symm, hG3, if_neg h] at hr2; omega
       have h1G := hx12_ord h2G
       have hM12_eq : M_12 = M := by
         dsimp only [M_12]; rw [erase_eq_of_notMem (fun h => hb_disj x1 ⟨h1G, h⟩), erase_eq_of_notMem (fun h => hb_disj x2 ⟨h2G, h⟩)]
       have hM12c : (M_12.erase c0).card = M.card - 1 := by rw [card_erase_of_mem hc0_M12, hM12_eq]
       omega
   obtain ⟨c1, hc1_S1, hc1_pref⟩ := hpick_pref S1 (fun c => pen x0 c = 1) hS1_pos
   obtain ⟨hc1_er, hpen1_c1, hpen2_c1⟩ := mem_filter.mp hc1_S1
   obtain ⟨hc1_ne0, hc1_M12⟩ := mem_erase.mp hc1_er
   obtain ⟨hc1_nb2, hc1_1⟩ := mem_erase.mp hc1_M12
   obtain ⟨hc1_nb1, hc1M⟩ := mem_erase.mp hc1_1
   by_cases hr1_3 : rem x1 = 3
   ·
     have hG2 : G.card = 2 := by
       rcases hs23 with h | h; exact h; dsimp only [rem] at hr1_3; rw [if_neg hx01.symm, h] at hr1_3; split_ifs at hr1_3 <;> omega
     have hM5 := (hM5 hG2).1
     have h1G : bcol x1 ∈ G := by by_contra h; dsimp only [rem] at hr1_3; rw [if_neg hx01.symm, hG2, if_neg h] at hr1_3; omega
     have h1nM : bcol x1 ∉ M := fun h => hb_disj x1 ⟨h1G, h⟩
     let S2 := ((M.erase c0).erase c1).filter fun c => pen x1 c = 0
     have hS2_pos : 0 < S2.card := by
       have hM3' : ((M.erase c0).erase c1).card = 3 := by
         rw [card_erase_of_mem (mem_erase.mpr ⟨hc1_ne0, hc1M⟩), card_erase_of_mem hc0M, hM5]
       have hsub : ((M.erase c0).erase c1) \ (univ.filter fun c : Fin 7 => pen x1 c = 1) ⊆ S2 := fun c hc => by
         obtain ⟨hc1', hnp⟩ := mem_sdiff.mp hc; have hp := hpen_le1 x1 hx1A c
         refine mem_filter.mpr ⟨hc1', ?_⟩; by_contra hne; exact hnp (mem_filter.mpr ⟨mem_univ _, by omega⟩)
       have hle := card_le_card hsub
       have hsp := card_sdiff_add_card_inter ((M.erase c0).erase c1) (univ.filter fun c : Fin 7 => pen x1 c = 1)
       have hin : (((M.erase c0).erase c1) ∩ univ.filter fun c : Fin 7 => pen x1 c = 1).card ≤ 1 :=
         (card_le_card inter_subset_right).trans (hpen_uniq x1 hx1A)
       omega
     obtain ⟨c2, hc2_S2, hc2_pref⟩ := hpick_pref S2 (fun c => pen x0 c = 1) hS2_pos
     obtain ⟨hc2_er, hpen1_c2⟩ := mem_filter.mp hc2_S2
     obtain ⟨hc2_ne1, hc2_er2⟩ := mem_erase.mp hc2_er
     obtain ⟨hc2_ne0, hc2M⟩ := mem_erase.mp hc2_er2
     let M_rem := ((M.erase c0).erase c1).erase c2
     have hMrem2 : M_rem.card = 2 := by
       rw [card_erase_of_mem (mem_erase.mpr ⟨hc2_ne1, mem_erase.mpr ⟨hc2_ne0, hc2M⟩⟩),
           card_erase_of_mem (mem_erase.mpr ⟨hc1_ne0, hc1M⟩), card_erase_of_mem hc0M, hM5]
     let S0 := M_rem.filter fun c => x0 ∉ mkU L c3 c ∧ pen x0 c = 0
     have hS0_ge : rem x0 ≤ S0.card := by
       have hMrem_p0 : ∀ c ∈ M_rem, pen x0 c = 0 := fun c hc => by
         by_contra hne
         have hpc : pen x0 c = 1 := by have := hpen_le1 x0 hx0A c; omega
         have hp1c : pen x1 c = 0 := hpen_disj_v x0 hx0A x1 hx1A hx01 c hpc
         have hc_S2 : c ∈ S2 := mem_filter.mpr ⟨(mem_erase.mp hc).2, hp1c⟩
         have hc2_p1 : pen x0 c2 = 1 := hc2_pref ⟨c, hc_S2, hpc⟩
         have h2 : 2 ≤ (univ.filter fun y : Fin 7 => pen x0 y = 1).card :=
           (card_pair (mem_erase.mp hc).1).symm.trans_le (card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _, hpc⟩)
             (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hc2_p1⟩))))
         have := hpen_uniq x0 hx0A; omega
       by_cases h0G : bcol x0 ∈ G
       · have h0nM : bcol x0 ∉ M := fun h => hb_disj x0 ⟨h0G, h⟩
         have heq : S0 = M_rem := filter_eq_self.mpr fun c hc =>
           ⟨fun hU => h0nM ((hforb0 x0 hx0A (hall_d0 x0 hx0A) c).mp hU ▸ (mem_erase.mp (mem_erase.mp (mem_erase.mp hc).2).2).2),
            hMrem_p0 c hc⟩
         dsimp only [rem]; rw [if_pos rfl, hG2, if_pos h0G, heq, hMrem2]
       · have hsub : M_rem.erase (bcol x0) ⊆ S0 := fun c hc => by
           obtain ⟨hne, hcM⟩ := mem_erase.mp hc
           exact mem_filter.mpr ⟨hcM, fun hU => hne ((hforb0 x0 hx0A (hall_d0 x0 hx0A) c).mp hU), hMrem_p0 c hcM⟩
         have hle := card_le_card hsub
         have h1 : 1 ≤ (M_rem.erase (bcol x0)).card := by
           by_cases hm : bcol x0 ∈ M_rem; rw [card_erase_of_mem hm, hMrem2]; rw [erase_eq_of_notMem hm, hMrem2]; omega
         dsimp only [rem]; rw [if_pos rfl, hG2, if_neg h0G]; omega
     let l0 := S0.toList.take (rem x0)
     have hl0_len : l0.length = rem x0 := by simp [l0, List.length_take, length_toList, Nat.min_eq_left hS0_ge]
     let pre : List (Fin 7 × Finset (Fin 13)) := [(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2}), (c2, {x1})] ++ l0.map fun c => (c, ({x0} : Finset (Fin 13)))
     have hrx0_le2 : rem x0 ≤ 2 := by dsimp only [rem]; rw [if_pos rfl, hG2]; split_ifs <;> omega
     refine hfinish pre (by simp [pre, hl0_len]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     · have hmap : pre.map Prod.fst = [c0, c1, c2] ++ l0 := by simp [pre, Function.comp_def]
       rw [hmap, List.nodup_append]
       refine ⟨by simp [hc1_ne0.symm, hc2_ne0.symm, hc2_ne1.symm], (S0.nodup_toList).sublist (List.take_sublist _ _), fun a ha b hb hab => ?_⟩
       have hbM := (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hb))).1
       simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
       rcases ha with rfl | rfl | rfl
       · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp hbM).2).2).1 hab.symm
       · exact (mem_erase.mp (mem_erase.mp hbM).2).1 hab.symm
       · exact (mem_erase.mp hbM).1 hab.symm
     · intro p hp; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl | rfl) | h2
       · exact hc0M
       · exact hc1M
       · exact hc2M
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
         exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))).1).2).2).2
     · intro p hp v hv h0 h1 h2; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl | rfl) | h3
       · rcases mem_insert.mp hv with rfl | h'; exact h1 rfl; exact h2 (mem_singleton.mp h')
       · rcases mem_insert.mp hv with rfl | h'; exact h1 rfl; exact h2 (mem_singleton.mp h')
       · exact h1 (mem_singleton.mp hv)
       · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h3; exact h0 (mem_singleton.mp hv)
     · intro p hp v hv; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl | rfl) | h3
       · rcases mem_insert.mp hv with hve | h'
         · rw [hve]; exact fun h => hc0_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c0).mp h)
         · rw [mem_singleton.mp h']; exact fun h => hc0_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c0).mp h)
       · rcases mem_insert.mp hv with hve | h'
         · rw [hve]; exact fun h => hc1_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c1).mp h)
         · rw [mem_singleton.mp h']; exact fun h => hc1_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c1).mp h)
       · rw [mem_singleton.mp hv]; exact fun h => h1nM ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c2).mp h ▸ hc2M)
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h3; rw [mem_singleton.mp hv]
         exact (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))).2.1
     · dsimp only [pre]; rw [List.filter_append, List.length_append]
       have ht : ((l0.map fun c => (c, ({x0} : Finset (Fin 13)))).filter fun p => decide (x0 ∈ p.2)).length = rem x0 := by
         rw [List.filter_eq_self.mpr (fun p hp => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp; simp), List.length_map, hl0_len]
       omega
     · dsimp only [pre]; rw [List.filter_append, List.length_append, hr1_3]
       have h3 : (([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2}), (c2, {x1})]).filter fun p => decide (x1 ∈ p.2)).length = 3 := by
         rw [List.filter_eq_self.mpr (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> simp)]; rfl
       omega
     · dsimp only [pre]; rw [List.filter_append, List.length_append, hr2]
       have h2 : 2 ≤ (([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2}), (c2, {x1})]).filter fun p => decide (x2 ∈ p.2)).length := by
         have ha : ([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2})].filter fun p => decide (x2 ∈ p.2)).length = 2 := by
           rw [List.filter_eq_self.mpr (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp)]; rfl
         have hcat : [(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2}), (c2, {x1})] = [(c0, {x1, x2}), (c1, {x1, x2})] ++ [(c2, {x1})] := rfl
         rw [hcat, List.filter_append, List.length_append, ha]; omega
       omega
     · intro i v hv
       rcases i with ⟨i, hi⟩
       by_cases h0 : i = 0
       · subst h0; have hget : pre.get ⟨0, hi⟩ = (c0, {x1, x2}) := rfl; rw [hget] at hv ⊢; dsimp only at hv ⊢
         rw [card_pair hx12]; rcases mem_insert.mp hv with hve | hv'
         · rw [hve, if_neg hx01.symm]; have hav := hav_lb x1 hx1P c0 (fun h => hc0_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c0).mp h))
           have hp1 := hpen_le1 x1 hx1A c0; rw [hall_d0 x1 hx1A, (mem_filter.mp hc0M).2] at hav; omega
         · rw [mem_singleton.mp hv', if_neg hx02.symm]; have hav := hav_lb x2 hx2P c0 (fun h => hc0_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c0).mp h))
           have hp1 := hpen_le1 x2 hx2A c0; rw [hall_d0 x2 hx2A, (mem_filter.mp hc0M).2] at hav; omega
       · by_cases h1 : i = 1
         · subst h1; have hget : pre.get ⟨1, hi⟩ = (c1, {x1, x2}) := rfl; rw [hget] at hv ⊢; dsimp only at hv ⊢
           rw [card_pair hx12]; rcases mem_insert.mp hv with hve | hv'
           · rw [hve, if_neg hx01.symm]; have hav := hav_lb x1 hx1P c1 (fun h => hc1_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c1).mp h))
             rw [hall_d0 x1 hx1A, (mem_filter.mp hc1M).2, hpen1_c1] at hav; omega
           · rw [mem_singleton.mp hv', if_neg hx02.symm]; have hav := hav_lb x2 hx2P c1 (fun h => hc1_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c1).mp h))
             rw [hall_d0 x2 hx2A, (mem_filter.mp hc1M).2, hpen2_c1] at hav; omega
         · by_cases h2 : i = 2
           · subst h2; have hget : pre.get ⟨2, hi⟩ = (c2, {x1}) := rfl; rw [hget] at hv ⊢; dsimp only at hv ⊢
             rw [mem_singleton.mp hv, card_singleton, if_neg hx01.symm]
             have hav := hav_lb x1 hx1P c2 (fun h => h1nM ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c2).mp h ▸ hc2M))
             rw [hall_d0 x1 hx1A, (mem_filter.mp hc2M).2, hpen1_c2] at hav; omega
           · have hge : 3 ≤ i := by omega
             have hmem : pre.get ⟨i, hi⟩ ∈ l0.map fun c => (c, ({x0} : Finset (Fin 13))) := by
               have h1' : pre.get ⟨i, hi⟩ = (l0.map fun c => (c, ({x0} : Finset (Fin 13)))).get ⟨i - 3, by simp [pre] at hi ⊢; omega⟩ := by
                 simp only [pre, List.get_eq_getElem, List.getElem_append_right (by simp; omega : ([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2}), (c2, {x1})]).length ≤ i)]; rfl
               rw [h1']; exact List.get_mem _ _
             obtain ⟨c, hc, hpeq⟩ := List.mem_map.mp hmem
             rw [← hpeq] at hv ⊢; dsimp only at hv ⊢
             rw [mem_singleton.mp hv, card_singleton, if_pos rfl]
             obtain ⟨hcMr, hx0U, hp0⟩ := mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))
             have hav := hav_lb x0 hx0P c hx0U
             rw [hall_d0 x0 hx0A, (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hcMr).2).2).2).2, hp0] at hav; omega
   ·
     have hr1_2 : rem x1 = 2 := by
       have : rem x1 ≤ 3 := by dsimp only [rem]; rw [if_neg hx01.symm]; rcases hs23 with h | h <;> (split_ifs <;> omega)
       omega
     let M_rem := (M.erase c0).erase c1
     let S0 := M_rem.filter fun c => x0 ∉ mkU L c3 c ∧ pen x0 c = 0
     have hS0_ge : rem x0 ≤ S0.card := by
       have hMrem_card : M_rem.card = M.card - 2 := by
         rw [card_erase_of_mem (mem_erase.mpr ⟨hc1_ne0, hc1M⟩), card_erase_of_mem hc0M]; omega
       rcases hs23 with hG2 | hG3
       · have hM5 := (hM5 hG2).1
         let Bad0 := (if bcol x0 ∈ M then ({bcol x0} : Finset (Fin 7)) else ∅) ∪ univ.filter fun c : Fin 7 => pen x0 c = 1
         have hsub : M_rem \ Bad0 ⊆ S0 := fun c hc => by
           obtain ⟨hcM, hnb⟩ := mem_sdiff.mp hc
           have hcM' : c ∈ M := (mem_erase.mp (mem_erase.mp hcM).2).2
           refine mem_filter.mpr ⟨hcM, fun hU => ?_, ?_⟩
           · have hceq := (hforb0 x0 hx0A (hall_d0 x0 hx0A) c).mp hU
             exact hnb (mem_union_left _ (by rw [if_pos (hceq ▸ hcM')]; exact mem_singleton.mpr hceq))
           · have hp := hpen_le1 x0 hx0A c; by_contra hne; exact hnb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
         have hle := card_le_card hsub
         have hsp := card_sdiff_add_card_inter M_rem Bad0
         have hin : (M_rem ∩ Bad0).card ≤ Bad0.card := card_le_card inter_subset_right
         by_cases h0G : bcol x0 ∈ G
         · have h0nM : bcol x0 ∉ M := fun h => hb_disj x0 ⟨h0G, h⟩
           have hB1 : Bad0.card ≤ 1 := by
             refine (card_union_le _ _).trans ?_; rw [if_neg h0nM, card_empty, zero_add]; exact hpen_uniq x0 hx0A
           dsimp only [rem]; rw [if_pos rfl, hG2, if_pos h0G]; omega
         · have hB2 : Bad0.card ≤ 2 := by
             refine (card_union_le _ _).trans (Nat.add_le_add ?_ (hpen_uniq x0 hx0A))
             by_cases hm : bcol x0 ∈ M
             · rw [if_pos hm, card_singleton]
             · rw [if_neg hm, card_empty]; omega
           dsimp only [rem]; rw [if_pos rfl, hG2, if_neg h0G]; omega
       ·
         by_cases h0G : bcol x0 ∈ G
         · have h0nM : bcol x0 ∉ M := fun h => hb_disj x0 ⟨h0G, h⟩
           have h2G : bcol x2 ∈ G := by by_contra h; dsimp only [rem] at hr2; rw [if_neg hx02.symm, hG3, if_neg h] at hr2; omega
           have h1G := hx12_ord h2G
           have hM12_eq : M_12 = M := by
             dsimp only [M_12]; rw [erase_eq_of_notMem (fun h => hb_disj x1 ⟨h1G, h⟩), erase_eq_of_notMem (fun h => hb_disj x2 ⟨h2G, h⟩)]
           have hMrem_p0 : ∀ c ∈ M_rem, pen x0 c = 0 := fun c hc => by
             by_contra hne
             have hpc : pen x0 c = 1 := by have := hpen_le1 x0 hx0A c; omega
             have hc_S1 : c ∈ S1 := mem_filter.mpr ⟨by dsimp only [M_rem] at hc; rw [hM12_eq]; exact (mem_erase.mp hc).2,
               hpen_disj_v x0 hx0A x1 hx1A hx01 c hpc, hpen_disj_v x0 hx0A x2 hx2A hx02 c hpc⟩
             have hc1_p1 : pen x0 c1 = 1 := hc1_pref ⟨c, hc_S1, hpc⟩
             have h2 : 2 ≤ (univ.filter fun y : Fin 7 => pen x0 y = 1).card :=
               (card_pair (mem_erase.mp hc).1).symm.trans_le (card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _, hpc⟩)
                 (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hc1_p1⟩))))
             have := hpen_uniq x0 hx0A; omega
           have heq : S0 = M_rem := filter_eq_self.mpr fun c hc =>
             ⟨fun hU => h0nM ((hforb0 x0 hx0A (hall_d0 x0 hx0A) c).mp hU ▸ (mem_erase.mp (mem_erase.mp hc).2).2), hMrem_p0 c hc⟩
           dsimp only [rem]; rw [if_pos rfl, hG3, if_pos h0G, heq, hMrem_card]; omega
         · dsimp only [rem]; rw [if_pos rfl, hG3, if_neg h0G]; omega
     let l0 := S0.toList.take (rem x0)
     have hl0_len : l0.length = rem x0 := by simp [l0, List.length_take, length_toList, Nat.min_eq_left hS0_ge]
     let pre : List (Fin 7 × Finset (Fin 13)) := [(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2})] ++ l0.map fun c => (c, ({x0} : Finset (Fin 13)))
     have hlen : pre.length + G.card ≤ 7 := by
       simp only [pre, List.length_append, List.length_cons, List.length_nil, List.length_map, hl0_len]
       dsimp only [rem]; rw [if_pos rfl]; rcases hs23 with h | h <;> (split_ifs <;> omega)
     refine hfinish pre hlen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     · have hmap : pre.map Prod.fst = [c0, c1] ++ l0 := by simp [pre, Function.comp_def]
       rw [hmap, List.nodup_append]
       refine ⟨by simp [hc1_ne0.symm], (S0.nodup_toList).sublist (List.take_sublist _ _), fun a ha b hb hab => ?_⟩
       have hbM := (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hb))).1
       simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
       rcases ha with rfl | rfl
       · exact (mem_erase.mp (mem_erase.mp hbM).2).1 hab.symm
       · exact (mem_erase.mp hbM).1 hab.symm
     · intro p hp; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl) | h2
       · exact hc0M
       · exact hc1M
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
         exact (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))).1).2).2
     · intro p hp v hv h0 h1 h2; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl) | h3
       · rcases mem_insert.mp hv with rfl | h'; exact h1 rfl; exact h2 (mem_singleton.mp h')
       · rcases mem_insert.mp hv with rfl | h'; exact h1 rfl; exact h2 (mem_singleton.mp h')
       · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h3; exact h0 (mem_singleton.mp hv)
     · intro p hp v hv; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl) | h3
       · rcases mem_insert.mp hv with hve | h'
         · rw [hve]; exact fun h => hc0_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c0).mp h)
         · rw [mem_singleton.mp h']; exact fun h => hc0_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c0).mp h)
       · rcases mem_insert.mp hv with hve | h'
         · rw [hve]; exact fun h => hc1_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c1).mp h)
         · rw [mem_singleton.mp h']; exact fun h => hc1_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c1).mp h)
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h3; rw [mem_singleton.mp hv]
         exact (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))).2.1
     · dsimp only [pre]; rw [List.filter_append, List.length_append]
       have ht : ((l0.map fun c => (c, ({x0} : Finset (Fin 13)))).filter fun p => decide (x0 ∈ p.2)).length = rem x0 := by
         rw [List.filter_eq_self.mpr (fun p hp => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp; simp), List.length_map, hl0_len]
       omega
     · dsimp only [pre]; rw [List.filter_append, List.length_append, hr1_2]
       have h2 : (([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2})]).filter fun p => decide (x1 ∈ p.2)).length = 2 := by
         rw [List.filter_eq_self.mpr (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp)]; rfl
       omega
     · dsimp only [pre]; rw [List.filter_append, List.length_append, hr2]
       have h2 : (([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2})]).filter fun p => decide (x2 ∈ p.2)).length = 2 := by
         rw [List.filter_eq_self.mpr (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp)]; rfl
       omega
     · intro i v hv
       rcases i with ⟨i, hi⟩
       by_cases h0 : i = 0
       · subst h0; have hget : pre.get ⟨0, hi⟩ = (c0, {x1, x2}) := rfl; rw [hget] at hv ⊢; dsimp only at hv ⊢
         rw [card_pair hx12]; rcases mem_insert.mp hv with hve | hv'
         · rw [hve, if_neg hx01.symm]; have hav := hav_lb x1 hx1P c0 (fun h => hc0_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c0).mp h))
           have hp1 := hpen_le1 x1 hx1A c0; rw [hall_d0 x1 hx1A, (mem_filter.mp hc0M).2] at hav; omega
         · rw [mem_singleton.mp hv', if_neg hx02.symm]; have hav := hav_lb x2 hx2P c0 (fun h => hc0_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c0).mp h))
           have hp1 := hpen_le1 x2 hx2A c0; rw [hall_d0 x2 hx2A, (mem_filter.mp hc0M).2] at hav; omega
       · by_cases h1 : i = 1
         · subst h1; have hget : pre.get ⟨1, hi⟩ = (c1, {x1, x2}) := rfl; rw [hget] at hv ⊢; dsimp only at hv ⊢
           rw [card_pair hx12]; rcases mem_insert.mp hv with hve | hv'
           · rw [hve, if_neg hx01.symm]; have hav := hav_lb x1 hx1P c1 (fun h => hc1_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c1).mp h))
             rw [hall_d0 x1 hx1A, (mem_filter.mp hc1M).2, hpen1_c1] at hav; omega
           · rw [mem_singleton.mp hv', if_neg hx02.symm]; have hav := hav_lb x2 hx2P c1 (fun h => hc1_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c1).mp h))
             rw [hall_d0 x2 hx2A, (mem_filter.mp hc1M).2, hpen2_c1] at hav; omega
         · have hmem : pre.get ⟨i, hi⟩ ∈ l0.map fun c => (c, ({x0} : Finset (Fin 13))) := by
             have h1' : pre.get ⟨i, hi⟩ = (l0.map fun c => (c, ({x0} : Finset (Fin 13)))).get ⟨i - 2, by simp [pre] at hi ⊢; omega⟩ := by
               simp only [pre, List.get_eq_getElem, List.getElem_append_right (by simp; omega : ([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1, x2})]).length ≤ i)]; rfl
             rw [h1']; exact List.get_mem _ _
           obtain ⟨c, hc, hpeq⟩ := List.mem_map.mp hmem
           rw [← hpeq] at hv ⊢; dsimp only at hv ⊢
           rw [mem_singleton.mp hv, card_singleton, if_pos rfl]
           obtain ⟨hcMr, hx0U, hp0⟩ := mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))
           have hav := hav_lb x0 hx0P c hx0U
           rw [hall_d0 x0 hx0A, (mem_filter.mp (mem_erase.mp (mem_erase.mp hcMr).2).2).2, hp0] at hav; omega
 ·
   have hr2_1 : rem x2 = 1 := by omega
   have hG3 : G.card = 3 := by
     rcases hs23 with h | h; dsimp only [rem] at hr2_1; rw [if_neg hx02.symm, h] at hr2_1; split_ifs at hr2_1 <;> omega; exact h
   by_cases hr1_2 : rem x1 = 2
   ·
     have h1G : bcol x1 ∈ G := by by_contra h; dsimp only [rem] at hr1_2; rw [if_neg hx01.symm, hG3, if_neg h] at hr1_2; omega
     have h1nM : bcol x1 ∉ M := fun h => hb_disj x1 ⟨h1G, h⟩
     obtain ⟨c1, hc1_er, hc1_pref⟩ := hpick_pref (M.erase c0) (fun c => pen x0 c = 1) (by rw [card_erase_of_mem hc0M]; omega)
     obtain ⟨hc1_ne0, hc1M⟩ := mem_erase.mp hc1_er
     let M_rem := (M.erase c0).erase c1
     let S0 := M_rem.filter fun c => x0 ∉ mkU L c3 c ∧ pen x0 c = 0
     have hS0_ge : rem x0 ≤ S0.card := by
       by_cases h0G : bcol x0 ∈ G
       · have h0nM : bcol x0 ∉ M := fun h => hb_disj x0 ⟨h0G, h⟩
         have hMrem_p0 : ∀ c ∈ M_rem, pen x0 c = 0 := fun c hc => by
           by_contra hne
           have hpc : pen x0 c = 1 := by have := hpen_le1 x0 hx0A c; omega
           have hc1_p1 : pen x0 c1 = 1 := hc1_pref ⟨c, (mem_erase.mp hc).2, hpc⟩
           have h2 : 2 ≤ (univ.filter fun y : Fin 7 => pen x0 y = 1).card :=
             (card_pair (mem_erase.mp hc).1).symm.trans_le (card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _, hpc⟩)
               (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hc1_p1⟩))))
           have := hpen_uniq x0 hx0A; omega
         have heq : S0 = M_rem := filter_eq_self.mpr fun c hc =>
           ⟨fun hU => h0nM ((hforb0 x0 hx0A (hall_d0 x0 hx0A) c).mp hU ▸ (mem_erase.mp (mem_erase.mp hc).2).2), hMrem_p0 c hc⟩
         have hcard : 1 ≤ M_rem.card := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc1_ne0, hc1M⟩), card_erase_of_mem hc0M]; omega
         dsimp only [rem]; rw [if_pos rfl, hG3, if_pos h0G, heq]; omega
       · dsimp only [rem]; rw [if_pos rfl, hG3, if_neg h0G]; omega
     let l0 := S0.toList.take (rem x0)
     have hl0_len : l0.length = rem x0 := by simp [l0, List.length_take, length_toList, Nat.min_eq_left hS0_ge]
     let pre : List (Fin 7 × Finset (Fin 13)) := [(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1})] ++ l0.map fun c => (c, ({x0} : Finset (Fin 13)))
     have hrx0_le1 : rem x0 ≤ 1 := by dsimp only [rem]; rw [if_pos rfl, hG3]; split_ifs <;> omega
     refine hfinish pre (by simp [pre, hl0_len]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     · have hmap : pre.map Prod.fst = [c0, c1] ++ l0 := by simp [pre, Function.comp_def]
       rw [hmap, List.nodup_append]
       refine ⟨by simp [hc1_ne0.symm], (S0.nodup_toList).sublist (List.take_sublist _ _), fun a ha b hb hab => ?_⟩
       have hbM := (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hb))).1
       simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
       rcases ha with rfl | rfl
       · exact (mem_erase.mp (mem_erase.mp hbM).2).1 hab.symm
       · exact (mem_erase.mp hbM).1 hab.symm
     · intro p hp; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl) | h2
       · exact hc0M
       · exact hc1M
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
         exact (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))).1).2).2
     · intro p hp v hv h0 h1 h2; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl) | h3
       · rcases mem_insert.mp hv with rfl | h'; exact h1 rfl; exact h2 (mem_singleton.mp h')
       · exact h1 (mem_singleton.mp hv)
       · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h3; exact h0 (mem_singleton.mp hv)
     · intro p hp v hv; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with (rfl | rfl) | h3
       · rcases mem_insert.mp hv with hve | h'
         · rw [hve]; exact fun h => hc0_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c0).mp h)
         · rw [mem_singleton.mp h']; exact fun h => hc0_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c0).mp h)
       · rw [mem_singleton.mp hv]; exact fun h => h1nM ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c1).mp h ▸ hc1M)
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h3; rw [mem_singleton.mp hv]
         exact (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))).2.1
     · dsimp only [pre]; rw [List.filter_append, List.length_append]
       have ht : ((l0.map fun c => (c, ({x0} : Finset (Fin 13)))).filter fun p => decide (x0 ∈ p.2)).length = rem x0 := by
         rw [List.filter_eq_self.mpr (fun p hp => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp; simp), List.length_map, hl0_len]
       omega
     · dsimp only [pre]; rw [List.filter_append, List.length_append, hr1_2]
       have h2 : (([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1})]).filter fun p => decide (x1 ∈ p.2)).length = 2 := by
         rw [List.filter_eq_self.mpr (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp)]; rfl
       omega
     · rw [hr2_1]; exact List.length_pos_of_mem (a := (c0, {x1, x2})) (List.mem_filter.mpr ⟨by simp [pre], decide_eq_true (mem_insert_of_mem (mem_singleton_self x2))⟩)
     · intro i v hv
       rcases i with ⟨i, hi⟩
       by_cases h0 : i = 0
       · subst h0; have hget : pre.get ⟨0, hi⟩ = (c0, {x1, x2}) := rfl; rw [hget] at hv ⊢; dsimp only at hv ⊢
         rw [card_pair hx12]; rcases mem_insert.mp hv with hve | hv'
         · rw [hve, if_neg hx01.symm]; have hav := hav_lb x1 hx1P c0 (fun h => hc0_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c0).mp h))
           have hp1 := hpen_le1 x1 hx1A c0; rw [hall_d0 x1 hx1A, (mem_filter.mp hc0M).2] at hav; omega
         · rw [mem_singleton.mp hv', if_neg hx02.symm]; have hav := hav_lb x2 hx2P c0 (fun h => hc0_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c0).mp h))
           have hp1 := hpen_le1 x2 hx2A c0; rw [hall_d0 x2 hx2A, (mem_filter.mp hc0M).2] at hav; omega
       · by_cases h1 : i = 1
         · subst h1; have hget : pre.get ⟨1, hi⟩ = (c1, {x1}) := rfl; rw [hget] at hv ⊢; dsimp only at hv ⊢
           rw [mem_singleton.mp hv, card_singleton, if_neg hx01.symm]
           have hav := hav_lb x1 hx1P c1 (fun h => h1nM ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c1).mp h ▸ hc1M))
           have hp1 := hpen_le1 x1 hx1A c1; rw [hall_d0 x1 hx1A, (mem_filter.mp hc1M).2] at hav; omega
         · have hmem : pre.get ⟨i, hi⟩ ∈ l0.map fun c => (c, ({x0} : Finset (Fin 13))) := by
             have h1' : pre.get ⟨i, hi⟩ = (l0.map fun c => (c, ({x0} : Finset (Fin 13)))).get ⟨i - 2, by simp [pre] at hi ⊢; omega⟩ := by
               simp only [pre, List.get_eq_getElem, List.getElem_append_right (by simp; omega : ([(c0, ({x1, x2} : Finset (Fin 13))), (c1, {x1})]).length ≤ i)]; rfl
             rw [h1']; exact List.get_mem _ _
           obtain ⟨c, hc, hpeq⟩ := List.mem_map.mp hmem
           rw [← hpeq] at hv ⊢; dsimp only at hv ⊢
           rw [mem_singleton.mp hv, card_singleton, if_pos rfl]
           obtain ⟨hcMr, hx0U, hp0⟩ := mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))
           have hav := hav_lb x0 hx0P c hx0U
           rw [hall_d0 x0 hx0A, (mem_filter.mp (mem_erase.mp (mem_erase.mp hcMr).2).2).2, hp0] at hav; omega
   ·
     have hr1_1 : rem x1 = 1 := by
       have : rem x1 ≤ 2 := by dsimp only [rem]; rw [if_neg hx01.symm, hG3]; split_ifs <;> omega
       omega
     let S0 := (M.erase c0).filter fun c => x0 ∉ mkU L c3 c ∧ pen x0 c = 0
     have hS0_ge : rem x0 ≤ S0.card := by
       by_cases h0G : bcol x0 ∈ G
       · have h0nM : bcol x0 ∉ M := fun h => hb_disj x0 ⟨h0G, h⟩
         have hsub : (M.erase c0) \ (univ.filter fun c : Fin 7 => pen x0 c = 1) ⊆ S0 := fun c hc => by
           obtain ⟨hcM, hnp⟩ := mem_sdiff.mp hc; have hp := hpen_le1 x0 hx0A c
           refine mem_filter.mpr ⟨hcM, fun hU => h0nM ((hforb0 x0 hx0A (hall_d0 x0 hx0A) c).mp hU ▸ (mem_erase.mp hcM).2), ?_⟩
           by_contra hne; exact hnp (mem_filter.mpr ⟨mem_univ _, by omega⟩)
         have hle := card_le_card hsub
         have hsp := card_sdiff_add_card_inter (M.erase c0) (univ.filter fun c : Fin 7 => pen x0 c = 1)
         have hin : ((M.erase c0) ∩ univ.filter fun c : Fin 7 => pen x0 c = 1).card ≤ 1 :=
           (card_le_card inter_subset_right).trans (hpen_uniq x0 hx0A)
         rw [card_erase_of_mem hc0M] at hsp
         dsimp only [rem]; rw [if_pos rfl, hG3, if_pos h0G]; omega
       · dsimp only [rem]; rw [if_pos rfl, hG3, if_neg h0G]; omega
     let l0 := S0.toList.take (rem x0)
     have hl0_len : l0.length = rem x0 := by simp [l0, List.length_take, length_toList, Nat.min_eq_left hS0_ge]
     let pre : List (Fin 7 × Finset (Fin 13)) := [(c0, ({x1, x2} : Finset (Fin 13)))] ++ l0.map fun c => (c, ({x0} : Finset (Fin 13)))
     have hrx0_le1 : rem x0 ≤ 1 := by dsimp only [rem]; rw [if_pos rfl, hG3]; split_ifs <;> omega
     refine hfinish pre (by simp [pre, hl0_len]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     · have hmap : pre.map Prod.fst = [c0] ++ l0 := by simp [pre, Function.comp_def]
       rw [hmap, List.nodup_append]
       refine ⟨List.nodup_singleton _, (S0.nodup_toList).sublist (List.take_sublist _ _), fun a ha b hb hab => ?_⟩
       exact (mem_erase.mp (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hb))).1).1 (hab.symm.trans (List.mem_singleton.mp ha))
     · intro p hp; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | h2
       · exact hc0M
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
         exact (mem_erase.mp (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))).1).2
     · intro p hp v hv h0 h1 h2; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | h3
       · rcases mem_insert.mp hv with rfl | h'; exact h1 rfl; exact h2 (mem_singleton.mp h')
       · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h3; exact h0 (mem_singleton.mp hv)
     · intro p hp v hv; simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | h3
       · rcases mem_insert.mp hv with hve | h'
         · rw [hve]; exact fun h => hc0_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c0).mp h)
         · rw [mem_singleton.mp h']; exact fun h => hc0_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c0).mp h)
       · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h3; rw [mem_singleton.mp hv]
         exact (mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))).2.1
     · dsimp only [pre]; rw [List.filter_append, List.length_append]
       have ht : ((l0.map fun c => (c, ({x0} : Finset (Fin 13)))).filter fun p => decide (x0 ∈ p.2)).length = rem x0 := by
         rw [List.filter_eq_self.mpr (fun p hp => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp; simp), List.length_map, hl0_len]
       omega
     · rw [hr1_1]; exact List.length_pos_of_mem (a := (c0, {x1, x2})) (List.mem_filter.mpr ⟨by simp [pre], decide_eq_true (mem_insert_self x1 {x2})⟩)
     · rw [hr2_1]; exact List.length_pos_of_mem (a := (c0, {x1, x2})) (List.mem_filter.mpr ⟨by simp [pre], decide_eq_true (mem_insert_of_mem (mem_singleton_self x2))⟩)
     · intro i v hv
       rcases i with ⟨i, hi⟩
       by_cases h0 : i = 0
       · subst h0; have hget : pre.get ⟨0, hi⟩ = (c0, {x1, x2}) := rfl; rw [hget] at hv ⊢; dsimp only at hv ⊢
         rw [card_pair hx12]; rcases mem_insert.mp hv with hve | hv'
         · rw [hve, if_neg hx01.symm]; have hav := hav_lb x1 hx1P c0 (fun h => hc0_nb1 ((hforb0 x1 hx1A (hall_d0 x1 hx1A) c0).mp h))
           have hp1 := hpen_le1 x1 hx1A c0; rw [hall_d0 x1 hx1A, (mem_filter.mp hc0M).2] at hav; omega
         · rw [mem_singleton.mp hv', if_neg hx02.symm]; have hav := hav_lb x2 hx2P c0 (fun h => hc0_nb2 ((hforb0 x2 hx2A (hall_d0 x2 hx2A) c0).mp h))
           have hp1 := hpen_le1 x2 hx2A c0; rw [hall_d0 x2 hx2A, (mem_filter.mp hc0M).2] at hav; omega
       · have hmem : pre.get ⟨i, hi⟩ ∈ l0.map fun c => (c, ({x0} : Finset (Fin 13))) := by
           have h1' : pre.get ⟨i, hi⟩ = (l0.map fun c => (c, ({x0} : Finset (Fin 13)))).get ⟨i - 1, by simp [pre] at hi ⊢; omega⟩ := by
             simp only [pre, List.get_eq_getElem, List.getElem_append_right (by simp; omega : ([(c0, ({x1, x2} : Finset (Fin 13)))]).length ≤ i)]; rfl
           rw [h1']; exact List.get_mem _ _
         obtain ⟨c, hc, hpeq⟩ := List.mem_map.mp hmem
         rw [← hpeq] at hv ⊢; dsimp only at hv ⊢
         rw [mem_singleton.mp hv, card_singleton, if_pos rfl]
         obtain ⟨hcMr, hx0U, hp0⟩ := mem_filter.mp (mem_toList.mp (List.mem_of_mem_take hc))
         have hav := hav_lb x0 hx0P c hx0U
         rw [hall_d0 x0 hx0A, (mem_filter.mp (mem_erase.mp hcMr).2).2, hp0] at hav; omega
private lemma inflate_surj_col {α : Type*} [Fintype α] [DecidableEq α] (adj : α → α → Prop)
   (m : ℕ) (hm : m ≤ Fintype.card α) :
   ∀ {k : ℕ}, k ≤ m → ∀ c : α → Fin k,
     (∀ a b, a ≠ b → adj a b → c a ≠ c b) → Function.Surjective c →
     ∃ c' : α → Fin m, (∀ a b, a ≠ b → adj a b → c' a ≠ c' b) ∧ Function.Surjective c' := by
 intro k hk
 obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
 induction d generalizing k with
 | zero => intro c hc hs; exact ⟨c, hc, hs⟩
 | succ d ih =>
   intro c hc hs
   have hlt : k < Fintype.card α := by omega
   have hnotinj : ¬ Function.Injective c := fun hinj => by
     have := Fintype.card_le_of_injective c hinj
     rw [Fintype.card_fin] at this; omega
   simp only [Function.Injective, not_forall] at hnotinj
   obtain ⟨a0, b0, hab_eq, hab_ne⟩ := hnotinj
   let c1 : α → Fin (k + 1) := fun x =>
     if x = b0 then ⟨k, Nat.lt_succ_self k⟩ else ⟨(c x).1, Nat.lt_succ_of_lt (c x).2⟩
   have hc1 : ∀ a b, a ≠ b → adj a b → c1 a ≠ c1 b := fun a b hne hadj heq => by
     dsimp only [c1] at heq
     by_cases ha : a = b0 <;> by_cases hb : b = b0
     · exact hne (ha.trans hb.symm)
     · rw [if_pos ha, if_neg hb] at heq
       have := congrArg Fin.val heq; dsimp only at this; have := (c b).2; omega
     · rw [if_neg ha, if_pos hb] at heq
       have := congrArg Fin.val heq; dsimp only at this; have := (c a).2; omega
     · rw [if_neg ha, if_neg hb] at heq
       exact hc a b hne hadj (Fin.ext (by simpa using congrArg Fin.val heq))
   have hs1 : Function.Surjective c1 := fun y => by
     by_cases hy : y.1 = k
     · exact ⟨b0, Fin.ext (by simp [c1, hy])⟩
     · have hylt : y.1 < k := by have := y.2; omega
       obtain ⟨x, hx⟩ := hs ⟨y.1, hylt⟩
       by_cases hxb : x = b0
       · refine ⟨a0, Fin.ext ?_⟩
         simp only [c1, if_neg hab_ne]
         have hca : c a0 = ⟨y.1, hylt⟩ := hab_eq.trans (hxb ▸ hx)
         exact congrArg Fin.val hca
       · refine ⟨x, Fin.ext ?_⟩
         simp only [c1, if_neg hxb]
         exact congrArg Fin.val hx
   have hm' : k + 1 + d ≤ Fintype.card α := by omega
   obtain ⟨c', hc', hs'⟩ := ih (k := k + 1) hm' (Nat.le_add_right _ _) c1 hc1 hs1
   refine ⟨fun x => ⟨(c' x).1, by have := (c' x).2; omega⟩, ?_, ?_⟩
   · intro a b hne hadj heq
     exact hc' a b hne hadj (Fin.ext (by simpa using congrArg Fin.val heq))
   · intro y
     obtain ⟨x, hx⟩ := hs' ⟨y.1, by have := y.2; omega⟩
     exact ⟨x, Fin.ext (by simpa using congrArg Fin.val hx)⟩
private lemma surj_7_of_col7 (L : Finset Block13)
   (hL3_10 : 10 ≤ (mkL3 L).card)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
   ∃ c7 : ↑(mkL3 L) → Fin 7,
     (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) ∧ Function.Surjective c7 := by
 let img := (univ : Finset ↑(mkL3 L)).image c3
 let e : ↑img ≃ Fin img.card := img.equivFin
 let c0 : ↑(mkL3 L) → Fin img.card := fun A => e ⟨c3 A, mem_image.mpr ⟨A, mem_univ A, rfl⟩⟩
 have hc0 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c0 A ≠ c0 B := fun A B hne hi heq =>
   hc3 A B hne hi (congrArg Subtype.val (e.injective heq))
 have hs0 : Function.Surjective c0 := fun y => by
   obtain ⟨A, _, hA⟩ := mem_image.mp (e.symm y).2
   exact ⟨A, by dsimp only [c0]; have : (⟨c3 A, mem_image.mpr ⟨A, mem_univ A, rfl⟩⟩ : ↑img) = e.symm y := Subtype.ext hA; rw [this, Equiv.apply_symm_apply]⟩
 have himg_le7 : img.card ≤ 7 := (card_le_univ img).trans (by rw [Fintype.card_fin])
 have h7_le : 7 ≤ Fintype.card ↑(mkL3 L) := by rw [Fintype.card_coe]; omega
 exact inflate_surj_col (fun A B : ↑(mkL3 L) => (A.1 ∩ B.1).Nonempty) 7 h7_le himg_le7 c0 hc0 hs0
private lemma precover_of_P_ge_3_k7 (L : Finset Block13)
   (hsize : ∀ a ∈ L, 2 ≤ a.card)
   (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
   (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
   (hb4 : ∀ b ∈ L, b.card ≤ 4)
   (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
   (hP_ge3 : 3 ≤ (univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
   (hsurj : Function.Surjective c3) :
   ∃ m : ℕ, ∃ hm : 0 < m, ∃ xs : Fin m → Fin 13, ∃ N0 : Fin 7 → Finset Block13,
     (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
     (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
     (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
     (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
     ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ univ.biUnion N0).card) ∧
     (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
       (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - 7) ≤
       ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ univ.biUnion N0).card) := by
 let P := univ.filter fun v : Fin 13 => mkD4 L v ≤ 1
 obtain ⟨hP_d4, hP_34, _, _, _, hL4_P_le1⟩ := P_ge_3_struct L hsize hlin hcov hb4 hn4 hP_ge3
 obtain ⟨w, bcol, pen, hsum_w, hbcol_mem', hforb_cnt, hav_lb, hmode⟩ :=
   avail_lb_P L hsize hlin hcov hb4 hL3_12 hn4 hP_ge3 c3 hc3 hsurj
 have hbcol_mem : ∀ v ∈ P, v ∈ mkU L c3 (bcol v) := fun v hv => (hbcol_mem' v hv).2
 let G := univ.filter fun c : Fin 7 => w c = 0
 have hG_ge2 : 2 ≤ G.card := by
   have hcomp : ((univ : Finset (Fin 7)) \ G).card ≤ ∑ c : Fin 7, w c := by
     calc ((univ : Finset (Fin 7)) \ G).card
         = ∑ _c ∈ (univ : Finset (Fin 7)) \ G, 1 := by simp
       _ ≤ ∑ c ∈ (univ : Finset (Fin 7)) \ G, w c :=
           sum_le_sum fun c hc => by
             have hne : w c ≠ 0 := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ c, h⟩)
             omega
       _ ≤ ∑ c : Fin 7, w c := sum_le_sum_of_subset (subset_univ _)
   rw [card_sdiff_of_subset (subset_univ G), card_univ, Fintype.card_fin] at hcomp; omega
 by_cases hs4 : 4 ≤ G.card
 · exact precover_P_ge_3_s_ge_4 L hsize hlin hcov hb4 c3 hP_d4 hP_34 w bcol pen hsum_w hforb_cnt hav_lb
     (by rcases hmode with h | h | ⟨h1, h2, c0, cf, hne, hw, _, _, huniq, hG, _, hcf, _⟩
         · exact Or.inl h
         · exact Or.inr (Or.inl h)
         · exact Or.inr (Or.inr ⟨h1, h2, c0, cf, hne, hw, huniq, hG, hcf⟩)) hs4
 · have hs23 : G.card = 2 ∨ G.card = 3 := by omega
   let Act := P.filter fun v => mkD3 L v ≤ 1
   have hAct_le4 : Act.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by rcases hP_34 with h | h <;> change P.card = _ at h <;> omega)
   by_cases hAct4 : Act.card = 4
   · have hP4 : P.card = 4 := by
       have hle := card_le_card (filter_subset (fun v => mkD3 L v ≤ 1) P)
       change Act.card ≤ P.card at hle
       rcases hP_34 with h | h <;> change P.card = _ at h <;> omega
     rcases hmode with ⟨hpen0, hb_inj, hG_iff, hsum_d3⟩ | ⟨hP3, _⟩ | ⟨hP3, _⟩
     · have hAct_eq_P : Act = P := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
       have hle1_P : ∀ v ∈ P, mkD3 L v ≤ 1 := fun v hv => by
         have hvA : v ∈ Act := hAct_eq_P.symm ▸ hv
         exact (mem_filter.mp hvA).2
       have hcomp : ((univ : Finset (Fin 7)) \ G).card ≤ ∑ c : Fin 7, w c := by
         calc ((univ : Finset (Fin 7)) \ G).card
             = ∑ _c ∈ (univ : Finset (Fin 7)) \ G, 1 := by simp
           _ ≤ ∑ c ∈ (univ : Finset (Fin 7)) \ G, w c :=
               sum_le_sum fun c hc => by
                 have hne : w c ≠ 0 := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ c, h⟩)
                 omega
           _ ≤ ∑ c : Fin 7, w c := sum_le_sum_of_subset (subset_univ _)
       rw [card_sdiff_of_subset (subset_univ G), card_univ, Fintype.card_fin] at hcomp
       have hsum_le4 : ∑ c : Fin 7, w c ≤ 4 := by
         have h1 : ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v := hsum_d3 hP4
         have h2 : ∑ v ∈ P, mkD3 L v ≤ ∑ _v ∈ P, 1 := sum_le_sum hle1_P
         rw [sum_const, smul_eq_mul, hP4] at h2; omega
       have hG3 : G.card = 3 := by omega
       have hd3_1 : ∀ v ∈ P, mkD3 L v = 1 := fun v hv => by
         have h1 := hle1_P v hv
         by_contra hne
         have h0 : mkD3 L v = 0 := by omega
         have hsp := add_sum_erase P (fun u => mkD3 L u) hv
         have hrest : ∑ u ∈ P.erase v, mkD3 L u ≤ ∑ _u ∈ P.erase v, 1 :=
           sum_le_sum fun u hu => hle1_P u (mem_erase.mp hu).2
         rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hP4] at hrest
         have hd3_ge : ∑ c : Fin 7, w c ≤ ∑ u ∈ P, mkD3 L u := hsum_d3 hP4; omega
       exact precover_P_ge_3_s23_P4 L hsize hlin hcov hb4 c3 hP_d4 hP4 w bcol
         (fun v hv c hvU => by have := hav_lb v hv c hvU; rw [hpen0 v hv c] at this; omega)
         hb_inj hG_iff hG3 hd3_1
     · change P.card = 3 at hP3; omega
     · change P.card = 3 at hP3; omega
   · have hmode_short :
         let P := univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
         ((∀ v ∈ P, ∀ c, pen v c = 0) ∧
          (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
          (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
          (P.card = 4 → ∑ c : Fin 7, w c ≤ ∑ v ∈ P, mkD3 L v)) ∨
         (P.card = 3 ∧
          (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u ≠ bcol v) ∧
          (∀ c : Fin 7, w c = 0 → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
          ∃ c_a c_b : Fin 7, c_a ≠ c_b ∧
            ∀ v ∈ P, ∀ c : Fin 7, pen v c = if (bcol v = c_a ∧ c = c_b) ∨ (bcol v = c_b ∧ c = c_a) then 1 else 0) ∨
         (P.card = 3 ∧
          (∀ v ∈ P, ∀ c, pen v c = 0) ∧
          ∃ c0 c_free : Fin 7, c0 ≠ c_free ∧ 1 ≤ w c0 ∧
            (∀ v ∈ P, bcol v ≠ c_free) ∧
            (P.filter fun v => bcol v = c0).card ≤ 2 ∧
            (∀ u ∈ P, ∀ v ∈ P, u ≠ v → bcol u = bcol v → bcol u = c0) ∧
            (∀ c : Fin 7, w c = 0 → c ≠ c_free → ∀ v ∈ P, v ∈ mkU L c3 c ↔ c = bcol v) ∧
            (w c0 = 1 → ∀ v ∈ P, v ∈ mkU L c3 c0 ↔ bcol v = c0) ∧
            (w c_free = 0 → ∀ v ∈ P, v ∈ mkU L c3 c_free → 1 ≤ mkD3 L v)) := by
       rcases hmode with h | h | ⟨h1, h2, c0, cf, hne, hw, hbn, hfc, huniq, hG, hwc0, hcf, _⟩
       · exact Or.inl h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr ⟨h1, h2, c0, cf, hne, hw, hbn, hfc, huniq, hG, hwc0, hcf⟩)
     have hAct_le3 : Act.card ≤ 3 := by omega
     let N0 := Act.filter fun v => mkD3 L v = 0
     have hN0_le3 : N0.card ≤ 3 := (card_le_card (filter_subset _ _)).trans hAct_le3
     by_cases hn0_0 : N0.card = 0
     · have hAct_n0 : ∀ v ∈ Act, mkD3 L v = 1 := fun v hv => by
         have h1 := (mem_filter.mp hv).2
         by_contra hne
         have h0 : mkD3 L v = 0 := by omega
         have hpos : 0 < N0.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h0⟩⟩
         omega
       exact precover_P_ge_3_s23_n0_0 L hsize hlin hcov hb4 c3 hP_d4 (by omega) w bcol pen hsum_w hbcol_mem hforb_cnt hav_lb hmode hs23 hAct_le3 hAct_n0
     · by_cases hn0_1 : N0.card = 1
       · obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hn0_1
         have hu0N : u0 ∈ N0 := hu0_eq ▸ mem_singleton_self u0
         obtain ⟨hu0A, hu0_d0⟩ := mem_filter.mp hu0N
         have hoth_d1 : ∀ v ∈ Act, v ≠ u0 → mkD3 L v = 1 := fun v hv hne => by
           have h1 := (mem_filter.mp hv).2
           by_contra hne1
           have h0 : mkD3 L v = 0 := by omega
           have hvN : v ∈ N0 := mem_filter.mpr ⟨hv, h0⟩
           rw [hu0_eq] at hvN; exact hne (mem_singleton.mp hvN)
         exact precover_P_ge_3_s23_n0_1 L hsize hlin hcov hb4 c3 hP_d4 hL4_P_le1 w bcol pen hsum_w hbcol_mem hforb_cnt hav_lb hmode_short hs23 hAct_le3 u0 hu0A hu0_d0 hoth_d1
       · by_cases hn0_2 : N0.card = 2
         · obtain ⟨u0, u1, h01, hN0_eq⟩ := card_eq_two.mp hn0_2
           obtain ⟨hu0A, hu0_d0⟩ := mem_filter.mp (hN0_eq ▸ mem_insert_self u0 {u1})
           obtain ⟨hu1A, hu1_d0⟩ := mem_filter.mp (hN0_eq ▸ mem_insert_of_mem (mem_singleton_self u1))
           have hoth_d1 : ∀ v ∈ Act, v ≠ u0 → v ≠ u1 → mkD3 L v = 1 := fun v hv hne0 hne1 => by
             have h1 := (mem_filter.mp hv).2
             by_contra hne
             have h0 : mkD3 L v = 0 := by omega
             have hvN : v ∈ N0 := mem_filter.mpr ⟨hv, h0⟩
             rw [hN0_eq] at hvN
             rcases mem_insert.mp hvN with h | h
             · exact hne0 h
             · exact hne1 (mem_singleton.mp h)
           exact precover_P_ge_3_s23_n0_2 L hsize hlin hcov hb4 c3 hP_d4 hL4_P_le1 w bcol pen hsum_w hbcol_mem hforb_cnt hav_lb hmode_short hs23 hAct_le3 u0 u1 h01 hu0A hu1A hu0_d0 hu1_d0 hoth_d1
         · have hn0_3 : N0.card = 3 := by omega
           have hAct3 : Act.card = 3 := by
             have hle := card_le_card (filter_subset (fun v => mkD3 L v = 0) Act)
             change N0.card ≤ Act.card at hle; omega
           have hN0_eq_Act : N0 = Act := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
           have hall_d0 : ∀ v ∈ Act, mkD3 L v = 0 := fun v hv => by
             have hvN : v ∈ N0 := hN0_eq_Act.symm ▸ hv
             exact (mem_filter.mp hvN).2
           exact precover_P_ge_3_s23_n0_3 L hsize hlin hcov hb4 c3 hP_d4 w bcol pen hsum_w hbcol_mem hforb_cnt hav_lb hmode_short hs23 hAct3 hall_d0
lemma close_P_ge_3_k7 (L : Finset Block13)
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
       (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
       ∀ B, B ⊆ univ.filter (fun v =>
           k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
         B.Nonempty →
         ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
           fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
   (hL3_10 : 10 ≤ (mkL3 L).card) (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
   (hP_ge3 : 3 ≤ (univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card)
   (c3 : ↑(mkL3 L) → Fin 7)
   (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
 obtain ⟨c7, hc7, hsurj⟩ := surj_7_of_col7 L hL3_10 c3 hc3
 obtain ⟨m, hm, xs, N0, hxs_cov, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hcov_star, hcov_rest⟩ :=
   precover_of_P_ge_3_k7 L hsize hlin hcov hb4 hL3_12 hn4 hP_ge3 c7 hc7 hsurj
 exact close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm c7 hc7 xs hxs_cov
   N0 hN0_sub hN0_match hN0_disjB hN0_pdisj hcov_star hcov_rest
   (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
end E19H44H2R1Sec3
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
 let L3 := L.filter fun b => 3 ≤ b.card
 (∀ a ∈ L, 2 ≤ a.card) →
 (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
 (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
 10 ≤ L3.card → L3.card ≤ 12 → (∀ b ∈ L, b.card ≤ 4) →
 (L.filter fun b => b.card = 4).card = 7 →
 (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
   b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
   Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
 (¬ ∃ c3 : ↑L3 → Fin 7,
   (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
   5 ≤ (Finset.univ.filter fun j : Fin 7 =>
     ∃ b ∈ L.filter (fun a => a.card = 4), (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card) →
 3 ≤ (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1).card →
 ∃ c3 : ↑L3 → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
 let L3 := L.filter fun b => 3 ≤ b.card
 (∀ a ∈ L, 2 ≤ a.card) →
 (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
 (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
 (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
   (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
   ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
     (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
     (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
     (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
     (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
     ∀ B, B ⊆ Finset.univ.filter (fun v =>
         k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
       B.Nonempty →
       ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
         fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
 10 ≤ L3.card → L3.card ≤ 12 → 33 ≤ L.card → L.card ≤ 39 →
 12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
 (L.filter fun b => b.card = 4).card = 7 →
 (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
   b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
   Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
 (¬ ∃ c3 : ↑L3 → Fin 7,
   (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
   5 ≤ (Finset.univ.filter fun j : Fin 7 =>
     ∃ b ∈ L.filter (fun a => a.card = 4), (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card) →
 (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1).card ≤ 2 →
 ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
 intro h1 h2 L L3 hsize hlin hcov hMcore h10 h12 hLlo hLhi hW12 hb4 hn4 hno34 hk7
 by_cases hP3 : 3 ≤ (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1).card
 · obtain ⟨c3, hc3⟩ := h1 L hsize hlin hcov h10 h12 hb4 hn4 hno34 hk7 hP3
   exact (E19H44H2R1Sec3.close_P_ge_3_k7 L hsize hlin hcov hb4 hMcore h10 h12 hn4 hP3 c3 hc3).elim
 · exact h2 L hsize hlin hcov hMcore h10 h12 hLlo hLhi hW12 hb4 hn4 hno34 hk7 (by omega)
end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
end
