import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3` (`n = 13`, `n_4 = 0`, `Δ_3 = 6`, Case C2 ∧ ¬ C3)
-/


namespace E19H1Infra

open Finset E19BatchAEngine
open scoped Classical

/-- Star structure for `H1` (`Δ_3 = 6`, `v0` in 6 triples covering all 13 vertices). -/
structure H1Star (L : Finset (Finset (Fin 13))) where
  v0 : Fin 13
  starTri : Fin 6 → (Finset (Fin 13))
  colOf : Fin 13 → Fin 6
  hstar_mem : ∀ c : Fin 6, starTri c ∈ L.filter fun b => 3 ≤ b.card
  hstar_v0 : ∀ c : Fin 6, v0 ∈ starTri c
  hstar_inj : Function.Injective starTri
  hstar_all : ∀ b ∈ L.filter fun b => 3 ≤ b.card, v0 ∈ b → ∃ c : Fin 6, starTri c = b
  hcol_mem : ∀ v : Fin 13, v ≠ v0 → v ∈ starTri (colOf v)
  hcol_unique : ∀ v : Fin 13, v ≠ v0 → ∀ c : Fin 6, v ∈ starTri c → colOf v = c

lemma build_H1Star (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (v0 : Fin 13)
    (hv0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v0 ∈ b).card = 6) :
    Nonempty (H1Star L) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Star := L3.filter fun b => v0 ∈ b
  have hStar6 : Star.card = 6 := hv0
  let eqv : Fin 6 ≃ ↑Star := (Fintype.equivFinOfCardEq ((Fintype.card_coe Star).trans hStar6)).symm
  let starTri : Fin 6 → (Finset (Fin 13)) := fun c => (eqv c).1
  have hpw : (Star : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v0) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v0, x} : (Finset (Fin 13))) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
      b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hbi_eq : Star.biUnion (fun b => b.erase v0) = univ.erase v0 := by
    refine eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩) ?_
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
    have h2 : ∑ b ∈ Star, (b.erase v0).card = 12 := by
      calc _ = ∑ _b ∈ Star, 2 := sum_congr rfl fun b hb => by
              have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
              have h2 := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1
              rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
        _ = 12 := by rw [sum_const, smul_eq_mul, hStar6]
    omega
  have hcov_v : ∀ v : Fin 13, v ≠ v0 → ∃ c : Fin 6, v ∈ starTri c := by
    intro v hne
    have hvmem : v ∈ Star.biUnion (fun b => b.erase v0) := hbi_eq.symm ▸ mem_erase.mpr ⟨hne, mem_univ v⟩
    obtain ⟨b, hbStar, hvb⟩ := mem_biUnion.mp hvmem
    exact ⟨eqv.symm ⟨b, hbStar⟩, by dsimp only [starTri]; rw [Equiv.apply_symm_apply]; exact (mem_erase.mp hvb).2⟩
  let colOf : Fin 13 → Fin 6 := fun v => if h : v ≠ v0 then (hcov_v v h).choose else 0
  have huniq : ∀ v : Fin 13, v ≠ v0 → ∀ c : Fin 6, v ∈ starTri c → colOf v = c := by
    intro v hne c hvc
    have h1 : v ∈ starTri (colOf v) := by dsimp only [colOf]; rw [dif_pos hne]; exact (hcov_v v hne).choose_spec
    by_contra hcne
    have hbne : starTri (colOf v) ≠ starTri c := fun h => hcne (eqv.injective (Subtype.ext h))
    have hdisj := hpw (eqv (colOf v)).2 (eqv c).2 hbne
    exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hne, h1⟩) (mem_erase.mpr ⟨hne, hvc⟩)
  exact ⟨⟨v0, starTri, colOf,
    fun c => (mem_filter.mp (eqv c).2).1,
    fun c => (mem_filter.mp (eqv c).2).2,
    fun a b h => eqv.injective (Subtype.ext h),
    fun b hb hv0b => ⟨eqv.symm ⟨b, mem_filter.mpr ⟨hb, hv0b⟩⟩, by dsimp only [starTri]; rw [Equiv.apply_symm_apply]⟩,
    fun v hne => by dsimp only [colOf]; rw [dif_pos hne]; exact (hcov_v v hne).choose_spec,
    huniq⟩⟩

def H1Star.hit {L : Finset (Finset (Fin 13))} (H : H1Star L) (t : (Finset (Fin 13))) : Finset (Fin 6) :=
  t.image H.colOf

def H1Star.avail {L : Finset (Finset (Fin 13))} (H : H1Star L) (t : (Finset (Fin 13))) : Finset (Fin 6) :=
  Finset.univ \ H.hit t

lemma H1Star.hit_card_eq_three {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (t : (Finset (Fin 13))) (ht : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.hit t).card = 3 := by
  have htL3 : t ∈ L.filter fun b => 3 ≤ b.card := (mem_filter.mp ht).1
  have htL : t ∈ L := (mem_filter.mp htL3).1
  have ht3 : t.card = 3 := by have := (mem_filter.mp htL3).2; have := hb3 t htL; omega
  have hv0not : H.v0 ∉ t := (mem_filter.mp ht).2
  rw [H1Star.hit, card_image_of_injOn]
  · exact ht3
  · intro x hx y hy hxy
    by_contra hne
    have hxne : x ≠ H.v0 := fun h => hv0not (h ▸ hx)
    have hyne : y ≠ H.v0 := fun h => hv0not (h ▸ hy)
    have hxS := H.hcol_mem x hxne
    have hyS : y ∈ H.starTri (H.colOf x) := hxy ▸ H.hcol_mem y hyne
    have hne_st : t ≠ H.starTri (H.colOf x) := fun h => hv0not (h ▸ H.hstar_v0 _)
    have hsub : ({x, y} : (Finset (Fin 13))) ⊆ t ∩ H.starTri (H.colOf x) :=
      insert_subset (mem_inter.mpr ⟨hx, hxS⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy, hyS⟩))
    have hle := (card_le_card hsub).trans (hlin t htL _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
    rw [card_pair hne] at hle; omega

lemma H1Star.avail_card_eq_three {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (t : (Finset (Fin 13))) (ht : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.avail t).card = 3 := by
  rw [H1Star.avail, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    H.hit_card_eq_three hlin hb3 t ht]

lemma H1Star.disjoint_starTri_iff {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (t : (Finset (Fin 13))) (hv0not : H.v0 ∉ t) (c : Fin 6) :
    Disjoint t (H.starTri c) ↔ c ∈ H.avail t := by
  simp only [H1Star.avail, H1Star.hit, mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and]
  constructor
  · intro hdisj x hxt hcx
    have hxne : x ≠ H.v0 := fun h => hv0not (h ▸ hxt)
    exact disjoint_left.mp hdisj hxt (hcx ▸ H.hcol_mem x hxne)
  · intro hnot
    refine disjoint_left.mpr fun x hxt hxs => ?_
    have hxne : x ≠ H.v0 := fun h => hv0not (h ▸ hxt)
    exact hnot x hxt (H.hcol_unique x hxne c hxs)

/-- Linearity bound: at most 4 triples in `T` can hit two distinct star pairs `c₁ ≠ c₂`! -/
lemma H1Star.card_hit_two_le_four {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (c₁ c₂ : Fin 6) (hne : c₁ ≠ c₂) :
    (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
      fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t).card ≤ 4 := by
  let T := (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b
  let F := T.filter fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t
  let P1 := (H.starTri c₁).erase H.v0
  let P2 := (H.starTri c₂).erase H.v0
  have hP1 : P1.card = 2 := by
    have h1 := (mem_filter.mp (H.hstar_mem c₁)).2
    have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c₁)).1
    rw [card_erase_of_mem (H.hstar_v0 c₁)]; omega
  have hP2 : P2.card = 2 := by
    have h1 := (mem_filter.mp (H.hstar_mem c₂)).2
    have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c₂)).1
    rw [card_erase_of_mem (H.hstar_v0 c₂)]; omega
  have hpair : ∀ t ∈ F, ∃ p ∈ P1 ×ˢ P2, p.1 ∈ t ∧ p.2 ∈ t := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hv0not : H.v0 ∉ t := (mem_filter.mp htT).2
    obtain ⟨x1, hx1t, hx1c⟩ := mem_image.mp (mem_filter.mp ht).2.1
    obtain ⟨x2, hx2t, hx2c⟩ := mem_image.mp (mem_filter.mp ht).2.2
    have hx1ne : x1 ≠ H.v0 := fun h => hv0not (h ▸ hx1t)
    have hx2ne : x2 ≠ H.v0 := fun h => hv0not (h ▸ hx2t)
    exact ⟨(x1, x2), mem_product.mpr ⟨mem_erase.mpr ⟨hx1ne, hx1c ▸ H.hcol_mem x1 hx1ne⟩,
      mem_erase.mpr ⟨hx2ne, hx2c ▸ H.hcol_mem x2 hx2ne⟩⟩, hx1t, hx2t⟩
  have hle : F.card ≤ (P1 ×ˢ P2).card := by
    refine card_le_card_of_injOn (fun t => if h : t ∈ F then (hpair t h).choose else (H.v0, H.v0))
      (fun t ht => by
        have ht' : t ∈ F := mem_coe.mp ht
        dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hpair t ht').choose_spec.1)
      (fun t1 h1 t2 h2 heq => by
        have h1' : t1 ∈ F := mem_coe.mp h1
        have h2' : t2 ∈ F := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra htne
        let p := (hpair t1 h1').choose
        have hp1 : p ∈ P1 ×ˢ P2 := (hpair t1 h1').choose_spec.1
        have hp_in1 : p.1 ∈ t1 ∧ p.2 ∈ t1 := (hpair t1 h1').choose_spec.2
        have hp_in2 : p.1 ∈ t2 ∧ p.2 ∈ t2 := by
          have h := (hpair t2 h2').choose_spec.2
          rwa [← heq] at h
        have hp_ne : p.1 ≠ p.2 := by
          intro hpeq
          have h1c := H.hcol_unique p.1 (mem_erase.mp (mem_product.mp hp1).1).1 c₁ (mem_erase.mp (mem_product.mp hp1).1).2
          have h2c := H.hcol_unique p.2 (mem_erase.mp (mem_product.mp hp1).2).1 c₂ (mem_erase.mp (mem_product.mp hp1).2).2
          exact hne (h1c.symm.trans (hpeq ▸ h2c))
        have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hp_in1.1, hp_in2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp_in1.2, hp_in2.2⟩))
        have hlin12 := hlin t1 (mem_filter.mp (mem_filter.mp (mem_filter.mp h1').1).1).1
          t2 (mem_filter.mp (mem_filter.mp (mem_filter.mp h2').1).1).1 htne
        have hc := (card_le_card hsub).trans hlin12
        rw [card_pair hp_ne] at hc; omega)
  rw [card_product, hP1, hP2] at hle
  exact hle

/-- 10-line Hall-6 Theorem for `H1`: ANY 6-subset `T6 ⊆ T` with no Pasch and no color hit by all 6
has a bijection `f : ↑T6 ≃ Fin 6` with `f t ∈ H.avail t`! -/
lemma H1Star.hall6_of_not_C2_not_C3 {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (T6 : Finset (Finset (Fin 13)))
    (hT6_sub : T6 ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT6_card : T6.card = 6)
    (hnoC2 : ∀ c : Fin 6, ∃ t ∈ T6, c ∈ H.avail t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), (T6.filter fun t => H.hit t = S3).card ≤ 3) :
    ∃ f : ↑T6 ≃ Fin 6, ∀ t : ↑T6, f t ∈ H.avail t.1 := by
  have hhall : ∀ A : Finset ↑T6, A.card ≤ (A.biUnion fun t => H.avail t.1).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := A.biUnion fun t => H.avail t.1
    have hU_ge3 : 3 ≤ U.card := by
      have hsub : H.avail t0.1 ⊆ U := subset_biUnion_of_mem (fun t : ↑T6 => H.avail t.1) ht0A
      rw [← H.avail_card_eq_three hlin hb3 t0.1 (hT6_sub t0.2)]
      exact card_le_card hsub
    have hA_le6 : A.card ≤ 6 := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe, hT6_card])
    by_contra hlt
    have hU_lt : U.card < A.card := by change ¬ (A.card ≤ U.card) at hlt; omega
    have hU_cases : U.card = 3 ∨ U.card = 4 ∨ U.card = 5 := by omega
    rcases hU_cases with hU3 | hU4 | hU5
    · -- |U| = 3, |A| >= 4: every t in A has avail t = U => hit t = univ \ U => Pasch (C3)!
      have hsub : A.image Subtype.val ⊆ T6.filter fun t => H.hit t = Finset.univ \ U := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨t'.2, ?_⟩
        have hav_eq : H.avail t'.1 = U := eq_of_subset_of_card_le
          (subset_biUnion_of_mem (fun x : ↑T6 => H.avail x.1) ht'A)
          (by rw [hU3, H.avail_card_eq_three hlin hb3 t'.1 (hT6_sub t'.2)])
        rw [← hav_eq, H1Star.avail, Finset.sdiff_sdiff_eq_self (subset_univ _)]
      have hc := (card_le_card hsub).trans (hnoC3 (Finset.univ \ U))
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 4, |A| >= 5: |univ \ U| = 2 => 5 triples hit 2 star pairs => contradiction!
      have hcomp2 : (Finset.univ \ U).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU4]
      obtain ⟨c₁, c₂, hcne, hcomp_eq⟩ := card_eq_two.mp hcomp2
      have hsub : A.image Subtype.val ⊆
          ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
            fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have hnotU : ∀ c ∈ Finset.univ \ U, c ∈ H.hit t'.1 := by
          intro c hc
          have hcnotU := (mem_sdiff.mp hc).2
          have hcnotav : c ∉ H.avail t'.1 := fun h => hcnotU (mem_biUnion.mpr ⟨t', ht'A, h⟩)
          simp only [H1Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav
          exact hcnotav
        refine mem_filter.mpr ⟨hT6_sub t'.2,
          hnotU c₁ (hcomp_eq ▸ mem_insert_self c₁ {c₂}),
          hnotU c₂ (hcomp_eq ▸ mem_insert_of_mem (mem_singleton_self c₂))⟩
      have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin hb3 c₁ c₂ hcne)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 5, |A| = 6 => A = univ => single color c0 outside U is missed by ALL of T6 => C2!
      have hA6 : A.card = 6 := by omega
      have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A)
        (by rw [card_univ, Fintype.card_coe, hT6_card, hA6])
      have hcomp1 : (Finset.univ \ U).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU5]
      obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hcomp1
      obtain ⟨t, htT6, hc0av⟩ := hnoC2 c0
      have hc0U : c0 ∈ U := mem_biUnion.mpr ⟨⟨t, htT6⟩, hAuniv ▸ mem_univ _, hc0av⟩
      have hc0notU : c0 ∉ U := (mem_sdiff.mp (hc0_eq ▸ mem_singleton_self c0)).2
      exact hc0notU hc0U
  obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun t : ↑T6 => H.avail t.1)).mp hhall
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, hT6_card, Fintype.card_fin]⟩
  exact ⟨Equiv.ofBijective f hbij, hfav⟩


/-- Build an `H1Star L` with a prescribed star bijection `starTri : Fin 6 → (Finset (Fin 13))` at `v0`. -/
lemma build_H1Star_from_star (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (v0 : Fin 13)
    (hv0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v0 ∈ b).card = 6)
    (star : Fin 6 → (Finset (Fin 13)))
    (hstar_inj : Function.Injective star)
    (hstar_mem : ∀ c : Fin 6, star c ∈ L.filter fun b => 3 ≤ b.card ∧ v0 ∈ b) :
    ∃ H : H1Star L, H.v0 = v0 ∧ H.starTri = star := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Star := L3.filter fun b => v0 ∈ b
  have hStar6 : Star.card = 6 := hv0
  have hstar_in : ∀ c : Fin 6, star c ∈ Star := fun c => by
    have hm := mem_filter.mp (hstar_mem c)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm.1, hm.2.1⟩, hm.2.2⟩
  have hstar_surj : Finset.univ.image star = Star := eq_of_subset_of_card_le
    (fun b hb => by obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact hstar_in c)
    (by rw [card_image_of_injective _ hstar_inj, card_univ, Fintype.card_fin, hStar6])
  have hpw : (Star : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v0) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v0, x} : (Finset (Fin 13))) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
      b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hbi_eq : Star.biUnion (fun b => b.erase v0) = Finset.univ.erase v0 := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩
    · rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
      have hsum : ∑ b ∈ Star, (b.erase v0).card = 12 := by
        calc _ = ∑ _b ∈ Star, 2 := sum_congr rfl fun b hb => by
                have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
                have h2 := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1
                rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
          _ = 12 := by rw [sum_const, smul_eq_mul, hStar6]
      omega
  have hcov_v : ∀ x : Fin 13, x ≠ v0 → ∃ c : Fin 6, x ∈ star c := fun x hxne => by
    have hxbi : x ∈ Star.biUnion (fun b => b.erase v0) := hbi_eq ▸ mem_erase.mpr ⟨hxne, mem_univ x⟩
    obtain ⟨b, hbStar, hxb⟩ := mem_biUnion.mp hxbi
    obtain ⟨c, _, rfl⟩ := mem_image.mp (hstar_surj.symm ▸ hbStar)
    exact ⟨c, (mem_erase.mp hxb).2⟩
  let colOf : Fin 13 → Fin 6 := fun x => if h : x ≠ v0 then (hcov_v x h).choose else 0
  refine ⟨⟨v0, star, colOf,
    fun c => (mem_filter.mp (hstar_in c)).1,
    fun c => (mem_filter.mp (hstar_in c)).2,
    hstar_inj,
    fun b hb hv0b => by
      have hbStar : b ∈ Star := mem_filter.mpr ⟨hb, hv0b⟩
      obtain ⟨c, _, rfl⟩ := mem_image.mp (hstar_surj.symm ▸ hbStar)
      exact ⟨c, rfl⟩,
    fun x hxne => by dsimp only [colOf]; rw [dif_pos hxne]; exact (hcov_v x hxne).choose_spec,
    fun x hxne c hxc => by
      have hc1 : x ∈ star (colOf x) := by dsimp only [colOf]; rw [dif_pos hxne]; exact (hcov_v x hxne).choose_spec
      by_contra hne
      have hdisj := hpw (hstar_in (colOf x)) (hstar_in c) (fun h => hne (hstar_inj h))
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hxne, hc1⟩) (mem_erase.mpr ⟨hxne, hxc⟩)⟩,
    rfl, rfl⟩

/-- Bridge: for any `t ∈ T` (so `H.v0 ∉ t`), `H.hit t` corresponds bijectively via `H.starTri`
to `Star.filter (fun s => (t ∩ s).Nonempty)`. -/
lemma H1Star.star_hit_eq_image {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (t : (Finset (Fin 13))) (hv0t : H.v0 ∉ t) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b).filter (fun s => (t ∩ s).Nonempty) =
      (H.hit t).image H.starTri := by
  ext s
  constructor
  · intro hs
    have hs1 := (mem_filter.mp hs).1
    obtain ⟨x, hx⟩ := (mem_filter.mp hs).2
    obtain ⟨c, rfl⟩ := H.hstar_all s (mem_filter.mp hs1).1 (mem_filter.mp hs1).2
    have hxt := (mem_inter.mp hx).1; have hxs := (mem_inter.mp hx).2
    have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
    exact mem_image.mpr ⟨c, (H.hcol_unique x hxne c hxs) ▸ mem_image_of_mem H.colOf hxt, rfl⟩
  · intro hs
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩, ?_⟩
    obtain ⟨x, hxt, hxc⟩ := mem_image.mp hc
    have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
    exact ⟨x, mem_inter.mpr ⟨hxt, hxc ▸ H.hcol_mem x hxne⟩⟩

lemma H1Star.hit_mem_iff_nonempty {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (t : (Finset (Fin 13))) (hv0t : H.v0 ∉ t) (c : Fin 6) :
    c ∈ H.hit t ↔ (t ∩ H.starTri c).Nonempty := by
  have h1 := H.disjoint_starTri_iff t hv0t c
  rw [H1Star.avail, mem_sdiff] at h1
  simp only [mem_univ, true_and] at h1
  rw [← not_disjoint_iff_nonempty_inter]
  tauto

end E19H1Infra

namespace E19H1Closers1

open Finset E19BatchAEngine E19H1Infra
open scoped Classical

lemma _root_.E19H1Infra.H1Star.hv0_star_prop {L : Finset (Finset (Fin 13))} (H : H1Star L) :
    ∃ b ∈ L, 3 ≤ b.card ∧ H.v0 ∈ b ∧ ∀ x : Fin 13, x ≠ H.v0 →
      ∃ s ∈ L, 3 ≤ s.card ∧ H.v0 ∈ s ∧ x ∈ s :=
  ⟨H.starTri 0, (mem_filter.mp (H.hstar_mem 0)).1, (mem_filter.mp (H.hstar_mem 0)).2, H.hstar_v0 0,
    fun x hx => ⟨H.starTri (H.colOf x), (mem_filter.mp (H.hstar_mem _)).1,
      (mem_filter.mp (H.hstar_mem _)).2, H.hstar_v0 _, H.hcol_mem x hx⟩⟩

lemma _root_.E19H1Infra.H1Star.d3_v0_eq_six {L : Finset (Finset (Fin 13))} (H : H1Star L) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b).card = 6 := by
  have heq : ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b) = Finset.univ.image H.starTri := by
    ext b; simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hb, hv0⟩; exact H.hstar_all b (mem_filter.mpr hb) hv0
    · rintro ⟨c, rfl⟩; exact ⟨mem_filter.mp (H.hstar_mem c), H.hstar_v0 c⟩
  rw [heq, card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin]

lemma _root_.E19H1Infra.H1Star.d3_ge_one {L : Finset (Finset (Fin 13))} (H : H1Star L) (v : Fin 13) :
    1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  by_cases hv : v = H.v0
  · subst hv; rw [H.d3_v0_eq_six]; omega
  · exact card_pos.mpr ⟨H.starTri (H.colOf v), mem_filter.mpr ⟨H.hstar_mem _, H.hcol_mem v hv⟩⟩

lemma _root_.E19H1Infra.H1Star.card_inter_erase_v0_le_three {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c1 c2 : Fin 6) (hne : c1 ≠ c2)
    (t1 t2 : (Finset (Fin 13)))
    (ht1 : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (ht2 : t2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (htne : t1 ≠ t2) :
    (((H.starTri c1 ∪ t1) ∩ (H.starTri c2 ∪ t2)).erase H.v0).card ≤ 3 := by
  have ht1L : t1 ∈ L := (mem_filter.mp (mem_filter.mp ht1).1).1
  have ht2L : t2 ∈ L := (mem_filter.mp (mem_filter.mp ht2).1).1
  have hs1L : H.starTri c1 ∈ L := (mem_filter.mp (H.hstar_mem c1)).1
  have hs2L : H.starTri c2 ∈ L := (mem_filter.mp (H.hstar_mem c2)).1
  have hsub : ((H.starTri c1 ∪ t1) ∩ (H.starTri c2 ∪ t2)).erase H.v0 ⊆
      (H.starTri c1 ∩ t2) ∪ (t1 ∩ H.starTri c2) ∪ (t1 ∩ t2) := by
    intro x hx
    have hxne : x ≠ H.v0 := (mem_erase.mp hx).1
    obtain ⟨h1, h2⟩ := mem_inter.mp (mem_erase.mp hx).2
    rcases mem_union.mp h1 with h1s | h1t <;> rcases mem_union.mp h2 with h2s | h2t
    · exfalso
      exact hne ((H.hcol_unique x hxne c1 h1s).symm.trans (H.hcol_unique x hxne c2 h2s))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_inter.mpr ⟨h1s, h2t⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_inter.mpr ⟨h1t, h2s⟩))))
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨h1t, h2t⟩))
  have h12 : (H.starTri c1 ∩ t2).card ≤ 1 :=
    hlin _ hs1L t2 ht2L (fun h => (mem_filter.mp ht2).2 (h ▸ H.hstar_v0 c1))
  have h21 : (t1 ∩ H.starTri c2).card ≤ 1 :=
    hlin t1 ht1L _ hs2L (fun h => (mem_filter.mp ht1).2 (h.symm ▸ H.hstar_v0 c2))
  have htt : (t1 ∩ t2).card ≤ 1 := hlin t1 ht1L t2 ht2L htne
  calc _ ≤ ((H.starTri c1 ∩ t2) ∪ (t1 ∩ H.starTri c2) ∪ (t1 ∩ t2)).card := card_le_card hsub
    _ ≤ ((H.starTri c1 ∩ t2) ∪ (t1 ∩ H.starTri c2)).card + (t1 ∩ t2).card := card_union_le _ _
    _ ≤ (H.starTri c1 ∩ t2).card + (t1 ∩ H.starTri c2).card + (t1 ∩ t2).card := by
        have := card_union_le (H.starTri c1 ∩ t2) (t1 ∩ H.starTri c2); omega
    _ ≤ 3 := by omega


end E19H1Closers1



namespace E19H1Closers1

open Finset E19BatchAEngine E19H1Infra
open scoped Classical

/-- Helper 1 for C2 (`r = 4`, `need_rem ≤ 2` everywhere, at most 2 vertices with `need_rem = 2`):
Every color in `Fin 4` has load `≤ 3`! -/
private lemma r4_load_le3_of_ge2_le2
    (Sch : Fin 13 → Finset (Fin 4)) (forbid : Fin 13 → Finset (Fin 4)) (need_rem : Fin 13 → ℕ)
    (Fset : Fin 4 → Finset (Fin 13))
    (hSch_c : ∀ v, (Sch v).card = need_rem v)
    (hforb_mem : ∀ v c, c ∈ forbid v → 0 < need_rem v → v ∈ Fset c)
    (hforb_le2 : ∀ v, 0 < need_rem v → (forbid v).card ≤ 2)
    (hFcard : ∀ c, (Fset c).card ≤ 5)
    (hFinter : ∀ c1 c2, c1 ≠ c2 → (Fset c1 ∩ Fset c2).card ≤ 3)
    (hsum10 : ∑ v : Fin 13, need_rem v ≤ 10)
    (hnr_le2 : ∀ v, need_rem v ≤ 2)
    (hge2_le2 : (Finset.univ.filter fun v : Fin 13 => 2 ≤ need_rem v).card ≤ 2)
    (hcut : ∀ c_hi c_lo : Fin 4,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin 4), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    (c : Fin 4) :
    (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by omega
  have hsum_all := sum_load_eq_sum_need Sch need_rem hSch_c
  have hex_lo : ∃ c_lo : Fin 4, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 2 := by
    by_contra hno; push Not at hno
    have hge13 : 13 ≤ ∑ c' : Fin 4, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
      rw [← add_sum_erase Finset.univ _ (mem_univ c)]
      have hrest : 9 ≤ ∑ c' ∈ Finset.univ.erase c, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
        calc 9 = ∑ _c' ∈ Finset.univ.erase c, 3 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          _ ≤ _ := sum_le_sum fun c' _ => by have := hno c'; omega
      omega
    omega
  obtain ⟨c_lo, hlo⟩ := hex_lo
  obtain ⟨R, hcR, hclonotR, hRge3, hRcut⟩ := hcut c c_lo (by omega)
  have hRle3 : R.card ≤ 3 := by
    have hsub : R ⊆ Finset.univ.erase c_lo := fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have hR_cases : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 := by have := card_pos.mpr ⟨c, hcR⟩; omega
  rcases hR_cases with hR1 | hR2 | hR3
  · have hB3 : (Finset.univ \ R).card = 3 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hR1]
    have hsub : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ⊆
        Finset.univ.filter fun v : Fin 13 => 2 ≤ need_rem v := by
      intro v hv
      have hvSch : c ∈ Sch v := (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
      have hB_le : 3 ≤ (Sch v \ R).card + (forbid v).card := by
        have hsub2 : Finset.univ \ R ⊆ (Sch v \ R) ∪ forbid v := fun c' hc' => by
          rcases hRcut c hcR v hvSch c' (mem_sdiff.mp hc').2 with h1 | h2
          · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h1, (mem_sdiff.mp hc').2⟩))
          · exact mem_union.mpr (Or.inr h2)
        have := (card_le_card hsub2).trans (card_union_le _ _); rw [hB3] at this; exact this
      have hfb := hforb_le2 v hnr_pos
      obtain ⟨c', hc'⟩ := card_pos.mp (by omega : 0 < (Sch v \ R).card)
      have hne_c : c' ≠ c := fun h => (mem_sdiff.mp hc').2 (h ▸ hcR)
      have hge2 : 2 ≤ need_rem v := by
        rw [← hSch_c v]
        exact (by rw [card_pair hne_c] : ({c', c} : Finset (Fin 4)).card = 2) ▸
          card_le_card (insert_subset (mem_sdiff.mp hc').1 (singleton_subset_iff.mpr hvSch))
      exact mem_filter.mpr ⟨mem_univ v, hge2⟩
    have := (card_le_card hsub).trans hge2_le2; omega
  · have hB2 : (Finset.univ \ R).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hR2]
    obtain ⟨b1, b2, hbne, hBeq⟩ := card_eq_two.mp hB2
    have hsumR_ge7 : 7 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      have hrest : 3 ≤ ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        calc 3 = ∑ _x ∈ R.erase c, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR2]
          _ ≤ _ := sum_le_sum fun x hx => by have := hRge3 x (mem_of_mem_erase hx); omega
      omega
    rw [sum_load_over_sub] at hsumR_ge7
    have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤
        (if v ∈ Fset b1 ∩ Fset b2 then 1 else 0) + (if 2 ≤ need_rem v then 1 else 0) := by
      intro v
      by_cases h0 : (Sch v ∩ R).card = 0
      · omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
      have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
      have hnr2 := hnr_le2 v
      have hb1notR : b1 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_self b1 {b2})).2
      have hb2notR : b2 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self b2))).2
      by_cases hmemB : v ∈ Fset b1 ∩ Fset b2
      · rw [if_pos hmemB]
        have hle_nr : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
        split_ifs <;> omega
      · rw [if_neg hmemB]
        have hex_out : ∃ c' ∈ Sch v, c' ∉ R := by
          by_cases hf1 : b1 ∈ forbid v
          · by_cases hf2 : b2 ∈ forbid v
            · exfalso; exact hmemB (mem_inter.mpr ⟨hforb_mem v b1 hf1 hnr_pos, hforb_mem v b2 hf2 hnr_pos⟩)
            · exact ⟨b2, (hRcut x hxR v hxSch b2 hb2notR).resolve_right hf2, hb2notR⟩
          · exact ⟨b1, (hRcut x hxR v hxSch b1 hb1notR).resolve_right hf1, hb1notR⟩
        obtain ⟨c', hc'Sch, hc'notR⟩ := hex_out
        have hle_nr := card_le_card (insert_subset hc'Sch (inter_subset_left : Sch v ∩ R ⊆ Sch v))
        rw [card_insert_of_notMem (fun h => hc'notR (mem_inter.mp h).2), hSch_c v] at hle_nr
        split_ifs <;> omega
    have hsum_ub : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 5 := by
      calc _ ≤ ∑ v : Fin 13, ((if v ∈ Fset b1 ∩ Fset b2 then 1 else 0) + (if 2 ≤ need_rem v then 1 else 0)) :=
                sum_le_sum fun v _ => hpt v
        _ = (Fset b1 ∩ Fset b2).card + (Finset.univ.filter fun v : Fin 13 => 2 ≤ need_rem v).card := by
              rw [sum_add_distrib, ← card_filter, ← card_filter]; congr 1; congr 1; ext v; simp
        _ ≤ 3 + 2 := Nat.add_le_add (hFinter b1 b2 hbne) hge2_le2
        _ = 5 := rfl
    omega
  · have hsumR_ge10 : 10 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      have hrest : 6 ≤ ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        calc 6 = ∑ _x ∈ R.erase c, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR3]
          _ ≤ _ := sum_le_sum fun x hx => by have := hRge3 x (mem_of_mem_erase hx); omega
      omega
    have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
      have hsub : insert c_lo R ⊆ Finset.univ := subset_univ _
      have hle := sum_le_sum_of_subset_of_nonneg
        (f := fun x : Fin 4 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert hclonotR, hsum_all] at hle; omega
    rw [sum_load_over_sub] at hsumR_ge10
    have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤
        (if v ∈ Fset c_lo then 1 else 0) + (if 2 ≤ need_rem v then 1 else 0) := by
      intro v
      by_cases h0 : (Sch v ∩ R).card = 0
      · omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
      have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
      have hnotSch : c_lo ∉ Sch v := fun h => by
        have hpos : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
        omega
      have hforb : c_lo ∈ forbid v := (hRcut x hxR v hxSch c_lo hclonotR).resolve_left hnotSch
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
      rw [if_pos (hforb_mem v c_lo hforb hnr_pos)]
      have hle_nr : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
      have hnr2 := hnr_le2 v
      split_ifs <;> omega
    have hsum_ub : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 7 := by
      calc _ ≤ ∑ v : Fin 13, ((if v ∈ Fset c_lo then 1 else 0) + (if 2 ≤ need_rem v then 1 else 0)) :=
                sum_le_sum fun v _ => hpt v
        _ = (Fset c_lo).card + (Finset.univ.filter fun v : Fin 13 => 2 ≤ need_rem v).card := by
              rw [sum_add_distrib, ← card_filter, ← card_filter]; congr 1; congr 1; ext v; simp
        _ ≤ 5 + 2 := Nat.add_le_add (hFcard c_lo) hge2_le2
        _ = 7 := rfl
    omega

/-- Helper 2 for C2 (`r = 4`, `n_1 = 3`, `n_2 ≤ 2`, `∑ (need_rem v - 1) ≤ 4`):
Every color in `Fin 4` has load `≤ 3`! -/
private lemma r4_load_le3_of_n1_eq3
    (Sch : Fin 13 → Finset (Fin 4)) (forbid : Fin 13 → Finset (Fin 4))
    (d3 need_rem : Fin 13 → ℕ) (Fset : Fin 4 → Finset (Fin 13))
    (hSch_c : ∀ v, (Sch v).card = need_rem v)
    (hforb_mem : ∀ v c, c ∈ forbid v → 0 < need_rem v → v ∈ Fset c)
    (hforb_le_d3 : ∀ v, (forbid v).card ≤ d3 v)
    (hd3_active : ∀ v, 0 < need_rem v → d3 v = 1 ∨ d3 v = 2)
    (hFcard : ∀ c, (Fset c).card ≤ 5)
    (hsum10 : ∑ v : Fin 13, need_rem v ≤ 10)
    (hn2_le2 : (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card ≤ 2)
    (hsum_ex : ∑ v : Fin 13, (need_rem v - 1) ≤ 4)
    (hcut : ∀ c_hi c_lo : Fin 4,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin 4), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    (c : Fin 4) :
    (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 3 := by
  by_contra hgt
  let Ac := Finset.univ.filter fun v : Fin 13 => c ∈ Sch v
  have hge4 : 4 ≤ Ac.card := by change 4 ≤ (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card; omega
  have hsum_all := sum_load_eq_sum_need Sch need_rem hSch_c
  have hex_lo : ∃ c_lo : Fin 4, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 2 := by
    by_contra hno; push Not at hno
    have hge13 : 13 ≤ ∑ c' : Fin 4, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
      rw [← add_sum_erase Finset.univ _ (mem_univ c)]
      have hrest : 9 ≤ ∑ c' ∈ Finset.univ.erase c, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
        calc 9 = ∑ _c' ∈ Finset.univ.erase c, 3 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          _ ≤ _ := sum_le_sum fun c' _ => by have := hno c'; omega
      change 13 ≤ Ac.card + _; omega
    omega
  obtain ⟨c_lo, hlo⟩ := hex_lo
  obtain ⟨R, hcR, hclonotR, hRge3, hRcut⟩ := hcut c c_lo (by change _ + 2 ≤ Ac.card; omega)
  have hRle3 : R.card ≤ 3 := by
    have hsub : R ⊆ Finset.univ.erase c_lo := fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have hR_cases : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 := by have := card_pos.mpr ⟨c, hcR⟩; omega
  rcases hR_cases with hR1 | hR2 | hR3
  · have hB3 : (Finset.univ \ R).card = 3 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hR1]
    have hpt : ∀ v ∈ Ac, (if d3 v = 1 then 2 else 1) ≤ need_rem v - 1 := by
      intro v hv
      have hvSch : c ∈ Sch v := (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
      have hB_le : 3 ≤ (Sch v \ R).card + (forbid v).card := by
        have hsub2 : Finset.univ \ R ⊆ (Sch v \ R) ∪ forbid v := fun c' hc' => by
          rcases hRcut c hcR v hvSch c' (mem_sdiff.mp hc').2 with h1 | h2
          · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h1, (mem_sdiff.mp hc').2⟩))
          · exact mem_union.mpr (Or.inr h2)
        have := (card_le_card hsub2).trans (card_union_le _ _); rw [hB3] at this; exact this
      have hfb := hforb_le_d3 v
      have hle_nr := card_le_card (insert_subset hvSch (sdiff_subset : Sch v \ R ⊆ Sch v))
      rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hcR), hSch_c v] at hle_nr
      rcases hd3_active v hnr_pos with h1 | h2
      · rw [if_pos h1]; omega
      · rw [if_neg (by omega)]; omega
    have h2 : ∑ v ∈ Ac, (if d3 v = 1 then 2 else 1) = Ac.card + (Ac.filter fun v => d3 v = 1).card := by
      have : ∀ v ∈ Ac, (if d3 v = 1 then 2 else 1) = 1 + (if d3 v = 1 then 1 else 0) :=
        fun v _ => by split_ifs <;> rfl
      rw [sum_congr rfl this, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
    have h3 : (Ac.filter fun v => d3 v = 2).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans hn2_le2
    have h4 : (Ac.filter fun v => d3 v = 1).card + (Ac.filter fun v => d3 v = 2).card = Ac.card := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
      congr 1; ext v; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hv
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩
        rcases hd3_active v hnr_pos with h1 | h2; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, h2⟩
    have hsum1 := sum_le_sum hpt
    have hle_all : ∑ v ∈ Ac, (need_rem v - 1) ≤ ∑ v : Fin 13, (need_rem v - 1) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  · have hB2 : (Finset.univ \ R).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hR2]
    have hsumR_ge7 : 7 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      have hrest : 3 ≤ ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        calc 3 = ∑ _x ∈ R.erase c, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR2]
          _ ≤ _ := sum_le_sum fun x hx => by have := hRge3 x (mem_of_mem_erase hx); change Ac.card - 1 ≤ _ at this; omega
      change 7 ≤ Ac.card + _; omega
    rw [sum_load_over_sub] at hsumR_ge7
    have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤ (if d3 v = 2 then 1 else 0) + (need_rem v - 1) := by
      intro v
      by_cases h0 : (Sch v ∩ R).card = 0
      · omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
      have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
      rcases hd3_active v hnr_pos with h1 | h2
      · rw [if_neg (by omega)]
        have hfb1 : (forbid v).card ≤ 1 := by have := hforb_le_d3 v; omega
        have hB_le : 2 ≤ (Sch v \ R).card + (forbid v).card := by
          have hsub2 : Finset.univ \ R ⊆ (Sch v \ R) ∪ forbid v := fun c' hc' => by
            rcases hRcut x hxR v hxSch c' (mem_sdiff.mp hc').2 with h1' | h2'
            · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h1', (mem_sdiff.mp hc').2⟩))
            · exact mem_union.mpr (Or.inr h2')
          have := (card_le_card hsub2).trans (card_union_le _ _); rw [hB2] at this; exact this
        have hsp := card_sdiff_add_card_inter (Sch v) R
        rw [hSch_c v] at hsp; omega
      · rw [if_pos h2]
        have hle_nr : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
        omega
    have hsum_ub : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 6 := by
      calc _ ≤ ∑ v : Fin 13, ((if d3 v = 2 then 1 else 0) + (need_rem v - 1)) := sum_le_sum fun v _ => hpt v
        _ = (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card + ∑ v : Fin 13, (need_rem v - 1) := by
              rw [sum_add_distrib, ← card_filter]
        _ ≤ 2 + 4 := Nat.add_le_add hn2_le2 hsum_ex
        _ = 6 := rfl
    omega
  · have hsumR_ge10 : 10 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      have hrest : 6 ≤ ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        calc 6 = ∑ _x ∈ R.erase c, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR3]
          _ ≤ _ := sum_le_sum fun x hx => by have := hRge3 x (mem_of_mem_erase hx); change Ac.card - 1 ≤ _ at this; omega
      change 10 ≤ Ac.card + _; omega
    have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
      have hsub : insert c_lo R ⊆ Finset.univ := subset_univ _
      have hle := sum_le_sum_of_subset_of_nonneg
        (f := fun x : Fin 4 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert hclonotR, hsum_all] at hle; omega
    rw [sum_load_over_sub] at hsumR_ge10
    have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤ (if v ∈ Fset c_lo then 1 else 0) + (need_rem v - 1) := by
      intro v
      by_cases h0 : (Sch v ∩ R).card = 0
      · omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
      have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
      have hnotSch : c_lo ∉ Sch v := fun h => by
        have hpos : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
        omega
      have hforb : c_lo ∈ forbid v := (hRcut x hxR v hxSch c_lo hclonotR).resolve_left hnotSch
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
      rw [if_pos (hforb_mem v c_lo hforb hnr_pos)]
      have hle_nr : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
      omega
    have hsum_ub : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 9 := by
      calc _ ≤ ∑ v : Fin 13, ((if v ∈ Fset c_lo then 1 else 0) + (need_rem v - 1)) := sum_le_sum fun v _ => hpt v
        _ = (Fset c_lo).card + ∑ v : Fin 13, (need_rem v - 1) := by
              rw [sum_add_distrib, ← card_filter]; congr 1; congr 1; ext v; simp
        _ ≤ 5 + 4 := Nat.add_le_add (hFcard c_lo) hsum_ex
        _ = 9 := rfl
    omega

/-- Helper 3 for C2 (`r = 3`, `∑ need_rem ≤ 7`, every `d3 = 2` has `need_rem ≤ 1`):
At any color `c : Fin 3` with load `≥ 4`, at most `3` vertices in `A c` have `d3 v = 2`! -/
private lemma r3_d2_load_le3
    (Sch : Fin 13 → Finset (Fin 3)) (forbid : Fin 13 → Finset (Fin 3))
    (d3 need_rem : Fin 13 → ℕ) (Fset : Fin 3 → Finset (Fin 13))
    (hSch_c : ∀ v, (Sch v).card = need_rem v)
    (hforb_mem : ∀ v c, c ∈ forbid v → 0 < need_rem v → v ∈ Fset c)
    (hd2_le1 : ∀ v, d3 v = 2 → need_rem v ≤ 1)
    (hFcard : ∀ c, (Fset c).card ≤ 5)
    (hFinter : ∀ c1 c2, c1 ≠ c2 → (Fset c1 ∩ Fset c2).card ≤ 3)
    (hsum7 : ∑ v : Fin 13, need_rem v ≤ 7)
    (hcut : ∀ c_hi c_lo : Fin 3,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin 3), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    (c : Fin 3)
    (hge4 : 4 ≤ (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card) :
    ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => d3 v = 2).card ≤ 3 := by
  by_contra hgt3
  have h4 : 4 ≤ ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => d3 v = 2).card := by omega
  have hsum_all := sum_load_eq_sum_need Sch need_rem hSch_c
  have hex_lo : ∃ c_lo : Fin 3, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 1 := by
    by_contra hno; push Not at hno
    have hge8 : 8 ≤ ∑ c' : Fin 3, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
      rw [← add_sum_erase Finset.univ _ (mem_univ c)]
      have hrest : 4 ≤ ∑ c' ∈ Finset.univ.erase c, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
        calc 4 = ∑ _c' ∈ Finset.univ.erase c, 2 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          _ ≤ _ := sum_le_sum fun c' _ => by have := hno c'; omega
      omega
    omega
  obtain ⟨c_lo, hlo⟩ := hex_lo
  obtain ⟨R, hcR, hclonotR, hRge3, hRcut⟩ := hcut c c_lo (by omega)
  have hRle2 : R.card ≤ 2 := by
    have hsub : R ⊆ Finset.univ.erase c_lo := fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have hR1 : R.card = 1 := by
    by_contra hne1
    have hR2 : R.card = 2 := by have := card_pos.mpr ⟨c, hcR⟩; omega
    obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2]; omega : 0 < (R.erase c).card)
    have hsum_R : 7 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      have h1 := hRge3 c2 (mem_of_mem_erase hc2)
      have h2 : (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v).card ≤
          ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card :=
        single_le_sum (f := fun x : Fin 3 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
          (fun _ _ => Nat.zero_le _) hc2
      omega
    have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
      have hsub : insert c_lo R ⊆ Finset.univ := subset_univ _
      have hle := sum_le_sum_of_subset_of_nonneg
        (f := fun x : Fin 3 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert hclonotR, hsum_all] at hle; omega
    have hdisj : Disjoint ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => d3 v = 2)
        (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v) := by
      refine disjoint_left.mpr fun v hv1 hv2 => ?_
      have hvSch1 : c ∈ Sch v := (mem_filter.mp (mem_filter.mp hv1).1).2
      have hvSch2 : c2 ∈ Sch v := (mem_filter.mp hv2).2
      have hnr_ge2 : 2 ≤ need_rem v := by
        rw [← hSch_c v]
        exact (by rw [card_pair (mem_erase.mp hc2).1.symm] : ({c, c2} : Finset (Fin 3)).card = 2) ▸
          card_le_card (insert_subset hvSch1 (singleton_subset_iff.mpr hvSch2))
      have := hd2_le1 v (mem_filter.mp hv1).2; omega
    have hge7 : 7 ≤ (((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => d3 v = 2) ∪
        Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v).card := by
      rw [card_union_of_disjoint hdisj]
      have := hRge3 c2 (mem_of_mem_erase hc2); omega
    have hsub5 : ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => d3 v = 2) ∪
        (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v) ⊆ Fset c_lo := by
      intro v hv
      have hmemR : ∃ x ∈ R, x ∈ Sch v := by
        rcases mem_union.mp hv with h1 | h2
        · exact ⟨c, hcR, (mem_filter.mp (mem_filter.mp h1).1).2⟩
        · exact ⟨c2, mem_of_mem_erase hc2, (mem_filter.mp h2).2⟩
      obtain ⟨x, hxR, hxv⟩ := hmemR
      have hnotSch : c_lo ∉ Sch v := fun h => by
        have hpos : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
        omega
      have hforb : c_lo ∈ forbid v := (hRcut x hxR v hxv c_lo hclonotR).resolve_left hnotSch
      exact hforb_mem v c_lo hforb (by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxv⟩)
    have := (card_le_card hsub5).trans (hFcard c_lo); omega
  have hB2 : (Finset.univ \ R).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hR1]
  obtain ⟨b1, b2, hbne, hBeq⟩ := card_eq_two.mp hB2
  have hsub3 : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter (fun v => d3 v = 2) ⊆
      Fset b1 ∩ Fset b2 := by
    intro v hv
    have hvSch : c ∈ Sch v := (mem_filter.mp (mem_filter.mp hv).1).2
    have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
    have hnr1 : need_rem v = 1 := by have := hd2_le1 v (mem_filter.mp hv).2; omega
    have hSch_eq : Sch v = {c} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hvSch) (by rw [card_singleton, hSch_c v, hnr1])).symm
    have hb1notR : b1 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_self b1 {b2})).2
    have hb2notR : b2 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self b2))).2
    have hb1notS : b1 ∉ Sch v := by rw [hSch_eq, mem_singleton]; exact fun h => hb1notR (h ▸ hcR)
    have hb2notS : b2 ∉ Sch v := by rw [hSch_eq, mem_singleton]; exact fun h => hb2notR (h ▸ hcR)
    have hf1 : b1 ∈ forbid v := (hRcut c hcR v hvSch b1 hb1notR).resolve_left hb1notS
    have hf2 : b2 ∈ forbid v := (hRcut c hcR v hvSch b2 hb2notR).resolve_left hb2notS
    exact mem_inter.mpr ⟨hforb_mem v b1 hf1 hnr_pos, hforb_mem v b2 hf2 hnr_pos⟩
  have := (card_le_card hsub3).trans (hFinter b1 b2 hbne); omega

/-- Clean Case C2 closer (`r = 3` for `|T| = 7`, `r = 4` for `|T| = 6`), putting `c0` LAST! -/
lemma close_of_c2_k6 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (H : H1Star L)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (hforbid_le : ∀ v : Fin 13, (Finset.univ.filter fun c : Fin 6 => v ∈ S c).card ≤
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (c0 : Fin 6)
    (hSc0_eq : S c0 = H.starTri c0)
    {r : ℕ} (rem : Fin r → Fin 6) (hrem_inj : Function.Injective rem)
    (hrem_ne : ∀ t : Fin r, rem t ≠ c0)
    (hrem_v0 : ∀ t : Fin r, H.v0 ∈ S (rem t))
    (hrem_card : ∀ t : Fin r, (S (rem t)).card ≤ 6)
    (hrem_inter : ∀ t1 t2 : Fin r, t1 ≠ t2 → ((S (rem t1) ∩ S (rem t2)).erase H.v0).card ≤ 3)
    (tight2 : Finset (Fin 13)) (htight2 : tight2.card ≤ 2)
    (A0 : Finset (Fin 13))
    (d3 need need_rem : Fin 13 → ℕ)
    (hd3_def : ∀ v : Fin 13, d3 v = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (hneed_def : ∀ v : Fin 13, need v = if d3 v ≤ 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0)
    (hneed_rem_def : ∀ v : Fin 13, need_rem v = need v - (if v ∈ A0 then 1 else 0))
    (hA0_sub : A0 ⊆ (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2) \ S c0)
    (hA0_card : A0.card ≤ 6)
    (hA0_tight : A0.card = 6 → (A0 ∩ tight2).Nonempty)
    (hrem_feas : ∀ v : Fin 13,
      need_rem v + (Finset.univ.filter fun t : Fin r => v ∈ S (rem t)).card ≤ r)
    (hrem_need_ge1 : ∀ v ∈ A0, 1 ≤ need v)
    (hlow2_cnt : (Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ need_rem v = 2).card ≤ 2)
    (hnr2_le : ∀ v : Fin 13, d3 v = 2 → need_rem v ≤ 2)
    (hnr1_le : ∀ v : Fin 13, d3 v = 1 → need_rem v ≤ 3)
    (hcases :
      (r = 3 ∧ ∑ v : Fin 13, need_rem v ≤ 7 ∧ ∀ v : Fin 13, d3 v = 2 → need_rem v ≤ 1) ∨
      (r = 4 ∧ ∑ v : Fin 13, need_rem v ≤ 10 ∧
        (((∀ v : Fin 13, need_rem v ≤ 2) ∧
          (Finset.univ.filter fun v : Fin 13 => 2 ≤ need_rem v).card ≤ 2) ∨
         ((Finset.univ.filter fun v : Fin 13 => d3 v = 2).card ≤ 2 ∧
          ∑ v : Fin 13, (need_rem v - 1) ≤ 4) ∨
         (∀ v : Fin 13, d3 v = 2 → need_rem v = 0)))) :
    False := by
  let forbid : Fin 13 → Finset (Fin r) := fun v => Finset.univ.filter fun t : Fin r => v ∈ S (rem t)
  have hforb_le_d3 : ∀ v : Fin 13, (forbid v).card ≤ d3 v := fun v => by
    have hsub : (forbid v).image rem ⊆ Finset.univ.filter fun c : Fin 6 => v ∈ S c := by
      intro c hc; obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
    have := (card_le_card hsub).trans (hforbid_le v)
    rw [card_image_of_injective _ hrem_inj, ← hd3_def v] at this
    exact this
  have hd3_active : ∀ v : Fin 13, 0 < need_rem v → d3 v = 1 ∨ d3 v = 2 := fun v hpos => by
    have h1 : 1 ≤ d3 v := hd3_def v ▸ H.d3_ge_one v
    have h2 : d3 v ≤ 2 := by
      by_contra hgt; rw [hneed_rem_def v, hneed_def v, if_neg hgt] at hpos; omega
    omega
  have hforb_mem : ∀ v c, c ∈ forbid v → 0 < need_rem v → v ∈ (S (rem c)).erase H.v0 := fun v c hfc hpos => by
    have hvne : v ≠ H.v0 := fun h => by
      have hd6 : d3 H.v0 = 6 := hd3_def H.v0 ▸ H.d3_v0_eq_six
      rcases hd3_active v hpos with h1 | h2 <;> (rw [h] at *; omega)
    exact mem_erase.mpr ⟨hvne, (mem_filter.mp hfc).2⟩
  obtain ⟨Sch, ord, hSch_c, hSch_d, hord_anti, hcut⟩ :=
    exists_global_balanced_schedule forbid need_rem hrem_feas
  have hsum_all := sum_load_eq_sum_need Sch need_rem hSch_c
  let cols : Fin (r + 1) → Fin 6 := fun t => if h : t.1 < r then rem (ord ⟨t.1, h⟩) else c0
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [cols, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (ord.injective (hrem_inj hab)))
    · simp only [cols, dif_pos ha, dif_neg hb] at hab; exact absurd hab (hrem_ne _)
    · simp only [cols, dif_neg ha, dif_pos hb] at hab; exact absurd hab.symm (hrem_ne _)
    · exact Fin.ext (by have := a.2; have := b.2; omega)
  let A : Fin (r + 1) → Finset (Fin 13) := fun t =>
    if h : t.1 < r then Finset.univ.filter fun v : Fin 13 => ord ⟨t.1, h⟩ ∈ Sch v else A0
  have hneed_eq : ∀ v : Fin 13, (Finset.univ.filter fun t : Fin (r + 1) => v ∈ A t).card = need v := by
    intro v
    let F_rem := Finset.univ.filter fun t : Fin r => ord t ∈ Sch v
    let emb : Fin r ↪ Fin (r + 1) := ⟨fun t => ⟨t.1, Nat.lt_succ_of_lt t.2⟩,
      fun a b h => Fin.ext (Fin.mk.inj h)⟩
    have heq : (Finset.univ.filter fun t : Fin (r + 1) => v ∈ A t) =
        F_rem.map emb ∪ (if v ∈ A0 then {⟨r, Nat.lt_succ_self r⟩} else ∅) := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, F_rem, emb]
      by_cases ht : t.1 < r
      · simp only [A, dif_pos ht, mem_filter, mem_univ, true_and]
        constructor
        · intro hv; left; exact ⟨⟨t.1, ht⟩, hv, Fin.ext rfl⟩
        · rintro (⟨j, hj, hjt⟩ | h2)
          · have h1 : j.1 = t.1 := congrArg Fin.val hjt
            have : j = ⟨t.1, ht⟩ := Fin.ext h1
            subst this; exact hj
          · split_ifs at h2 with hv0
            · rw [mem_singleton] at h2; have h1 : t.1 = r := congrArg Fin.val h2; omega
            · exact absurd h2 (notMem_empty _)
      · have hteq : t = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (show t.1 = r by have := t.2; omega)
        subst hteq
        simp only [A, dif_neg (lt_irrefl r)]
        constructor
        · intro hv; right; rw [if_pos hv]; exact mem_singleton_self _
        · rintro (⟨j, _, hjr⟩ | h2)
          · have h1 : j.1 = r := congrArg Fin.val hjr; have := j.2; omega
          · split_ifs at h2 with hv0
            · exact hv0
            · exact absurd h2 (notMem_empty _)
    have hdisj : Disjoint (F_rem.map emb) (if v ∈ A0 then {⟨r, Nat.lt_succ_self r⟩} else ∅) := by
      split_ifs
      · rw [disjoint_singleton_right, mem_map]
        rintro ⟨j, _, hjr⟩; have h1 : j.1 = r := congrArg Fin.val hjr; have := j.2; omega
      · exact disjoint_empty_right _
    have hFrem_card : F_rem.card = need_rem v := by
      have hbij : F_rem.card = (Sch v).card :=
        card_bij (fun t _ => ord t) (fun t ht => (mem_filter.mp ht).2)
          (fun a _ b _ h => ord.injective h)
          (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, ord.apply_symm_apply c⟩)
      rw [hbij, hSch_c v]
    rw [heq, card_union_of_disjoint hdisj, card_map, hFrem_card]
    by_cases hvA0 : v ∈ A0
    · rw [if_pos hvA0, card_singleton]
      have hge1 := hrem_need_ge1 v hvA0
      rw [hneed_rem_def v, if_pos hvA0]; omega
    · rw [if_neg hvA0, card_empty]; rw [hneed_rem_def v, if_neg hvA0]; omega
  have hcard_lt_r : ∀ v : Fin 13,
      (Finset.univ.filter fun t' : Fin (r + 1) => t'.1 < r ∧ v ∈ A t').card = need_rem v := by
    intro v
    have hbij : (Finset.univ.filter fun t' : Fin (r + 1) => t'.1 < r ∧ v ∈ A t').card = (Sch v).card :=
      card_bij (fun x hx => ord ⟨x.1, (mem_filter.mp hx).2.1⟩)
        (fun x hx => by
          have h1 := (mem_filter.mp hx).2.1; have h2 := (mem_filter.mp hx).2.2
          simp only [A, dif_pos h1, mem_filter, mem_univ, true_and] at h2; exact h2)
        (fun a _ b _ h => Fin.ext (Fin.mk.inj (ord.injective h)))
        (fun c hc => ⟨⟨(ord.symm c).1, Nat.lt_succ_of_lt (ord.symm c).2⟩,
          mem_filter.mpr ⟨mem_univ _, (ord.symm c).2, by
            simp only [A, dif_pos (ord.symm c).2, mem_filter, mem_univ, true_and]; simpa using hc⟩,
          by simp⟩)
    rw [hbij, hSch_c v]
  let score : Fin (r + 1) → Fin 13 → ℕ := fun t v =>
    if h : t.1 < r then
      if t.1 = 0 then (12 - 2 * d3 v - 5)
      else (12 - 2 * d3 v - 5) - (need_rem v - 1)
    else (12 - 2 * d3 v - 2) - need_rem v
  have hscore_le : ∀ t : Fin (r + 1), ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin (r + 1) => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t v hv
    by_cases ht : t.1 < r
    · have hvSch : ord ⟨t.1, ht⟩ ∈ Sch v := by
        simp only [A, dif_pos ht, mem_filter, mem_univ, true_and] at hv; exact hv
      have hvnotS : v ∉ S (rem (ord ⟨t.1, ht⟩)) := fun hm =>
        disjoint_left.mp (hSch_d v) hvSch (mem_filter.mpr ⟨mem_univ _, hm⟩)
      have hvne : v ≠ H.v0 := fun h => hvnotS (h ▸ hrem_v0 _)
      have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop
        (S (rem (ord ⟨t.1, ht⟩))) (hrem_v0 _) v hvne hvnotS
      rw [← hd3_def v] at hav
      have hSc_le := hrem_card (ord ⟨t.1, ht⟩)
      rw [show cols t = rem (ord ⟨t.1, ht⟩) from dif_pos ht]
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
      dsimp only [score]; rw [dif_pos ht]
      by_cases ht0 : t.1 = 0
      · rw [if_pos ht0]
        have hpf0 : (Finset.univ.filter fun t' : Fin (r + 1) => t'.1 < t.1 ∧ v ∈ A t').card = 0 := by
          rw [ht0, card_eq_zero]; ext x; simp
        rw [hpf0]; rcases hd3_active v hnr_pos with h1 | h2 <;> omega
      · rw [if_neg ht0]
        have hsub : (Finset.univ.filter fun t' : Fin (r + 1) => t'.1 < t.1 ∧ v ∈ A t') ⊆
            (Finset.univ.filter fun t' : Fin (r + 1) => t'.1 < r ∧ v ∈ A t').erase t := fun x hx =>
          mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2.1; omega,
            mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩⟩
        have hpf := card_le_card hsub
        rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ht, hv⟩), hcard_lt_r v] at hpf
        rcases hd3_active v hnr_pos with h1 | h2
        · have := hnr1_le v h1; change need_rem v ≤ 3 at this; omega
        · have := hnr2_le v h2; change need_rem v ≤ 2 at this; omega
    · have hteq : t.1 = r := by have := t.2; omega
      have hvA0 : v ∈ A0 := by simp only [A, dif_neg ht] at hv; exact hv
      have hvnotS : v ∉ S c0 := (mem_sdiff.mp (hA0_sub hvA0)).2
      have hv0S : H.v0 ∈ S c0 := hSc0_eq ▸ H.hstar_v0 c0
      have hvne : v ≠ H.v0 := fun h => hvnotS (h ▸ hv0S)
      have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop
        (S c0) hv0S v hvne hvnotS
      rw [← hd3_def v] at hav
      have hSc0_card : (S c0).card = 3 := by
        rw [hSc0_eq]
        have h1 := (mem_filter.mp (H.hstar_mem c0)).2
        have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c0)).1
        omega
      rw [show cols t = c0 from dif_neg ht]
      have hdv2 : d3 v ≤ 2 := (mem_filter.mp (mem_sdiff.mp (hA0_sub hvA0)).1).2
      have hdv1 : 1 ≤ d3 v := hd3_def v ▸ H.d3_ge_one v
      have hpf : (Finset.univ.filter fun t' : Fin (r + 1) => t'.1 < t.1 ∧ v ∈ A t').card = need_rem v := by
        rw [hteq]; exact hcard_lt_r v
      dsimp only [score]; rw [dif_neg ht, hpf]
      have hnr_le : need_rem v ≤ 12 - 2 * d3 v - 2 := by
        rw [hneed_rem_def v, hneed_def v, if_pos hdv2, if_pos hvA0]; omega
      omega
  have hscore_cnt : ∀ t : Fin (r + 1), ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b := by
    intro t b
    by_cases ht : t.1 < r
    · let c := ord ⟨t.1, ht⟩
      have hAt_eq : A t = Finset.univ.filter fun v : Fin 13 => c ∈ Sch v := dif_pos ht
      have hsc_ge2 : ∀ v ∈ A t, 2 ≤ score t v := by
        intro v hv
        have hvSch : c ∈ Sch v := by rw [hAt_eq] at hv; exact (mem_filter.mp hv).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
        dsimp only [score]; rw [dif_pos ht]
        rcases hd3_active v hnr_pos with h1 | h2
        · have := hnr1_le v h1; change need_rem v ≤ 3 at this; split_ifs <;> omega
        · have := hnr2_le v h2; change need_rem v ≤ 2 at this; split_ifs <;> omega
      by_cases hb1 : b ≤ 1
      · have hemp : ((A t).filter fun v => score t v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv; have := hsc_ge2 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          have hsub : ((A t).filter fun v => score t v ≤ 2) ⊆
              Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ need_rem v = 2 := by
            intro v hv
            have hvA := (mem_filter.mp hv).1; have hle2 := (mem_filter.mp hv).2
            have hvSch : c ∈ Sch v := by rw [hAt_eq] at hvA; exact (mem_filter.mp hvA).2
            have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
            dsimp only [score] at hle2; rw [dif_pos ht] at hle2
            refine mem_filter.mpr ⟨mem_univ v, ?_⟩
            rcases hd3_active v hnr_pos with h1 | h2
            · have := hnr1_le v h1; change need_rem v ≤ 3 at this; split_ifs at hle2 <;> omega
            · have := hnr2_le v h2; change need_rem v ≤ 2 at this; split_ifs at hle2 <;> omega
          exact (card_le_card hsub).trans hlow2_cnt
        · by_cases hAt3 : (A t).card ≤ 3
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
          · have hAt4 : 4 ≤ (A t).card := by omega
            rcases hcases with ⟨rfl, hsum7, hd2_le1⟩ | ⟨rfl, hsum10, hr4⟩
            · -- r = 3: t.1 = 0, |(A t).filter (d3 = 2)| <= 3, and (A t).card <= 5!
              change ∑ v : Fin 13, need_rem v ≤ 7 at hsum7
              change ∀ v : Fin 13, d3 v = 2 → need_rem v ≤ 1 at hd2_le1
              have ht0 : t.1 = 0 := by
                by_contra hne0
                have h0_ge : (A ⟨0, by omega⟩).card ≥ (A t).card := by
                  simp only [A, dif_pos (show 0 < 3 by omega), dif_pos ht]
                  exact hord_anti ⟨0, by omega⟩ ⟨t.1, ht⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
                have hne_c : ord ⟨0, by omega⟩ ≠ c := fun h => hne0 (Fin.mk.inj (ord.injective h)).symm
                have hsum_ge : (A ⟨0, by omega⟩).card + (A t).card ≤
                    ∑ c' : Fin 3, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
                  rw [← add_sum_erase Finset.univ _ (mem_univ (ord ⟨0, by omega⟩))]
                  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hne_c.symm, mem_univ c⟩)]
                  simp only [A, dif_pos (show 0 < 3 by omega), dif_pos ht, c]; omega
                omega
              have hd2_le3 : ((A t).filter fun v => d3 v = 2).card ≤ 3 := by
                rw [hAt_eq]
                exact r3_d2_load_le3 Sch forbid d3 need_rem (fun x => (S (rem x)).erase H.v0)
                  hSch_c hforb_mem hd2_le1
                  (fun x => by rw [card_erase_of_mem (hrem_v0 x)]; have := hrem_card x; omega)
                  (fun x1 x2 hne => by
                    have heq : (S (rem x1)).erase H.v0 ∩ (S (rem x2)).erase H.v0 =
                        (S (rem x1) ∩ S (rem x2)).erase H.v0 := by
                      ext v; simp only [mem_inter, mem_erase]
                      exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
                    rw [heq]; exact hrem_inter x1 x2 hne)
                  hsum7 hcut c (hAt_eq ▸ hAt4)
              by_cases hb4 : b ≤ 4
              · have hsub : ((A t).filter fun v => score t v ≤ b) ⊆ (A t).filter fun v => d3 v = 2 := by
                  intro v hv
                  have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
                  have hvSch : c ∈ Sch v := by rw [hAt_eq] at hvA; exact (mem_filter.mp hvA).2
                  have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
                  dsimp only [score] at hsc; rw [dif_pos ht, if_pos ht0] at hsc
                  rcases hd3_active v hnr_pos with h1 | h2
                  · omega
                  · exact mem_filter.mpr ⟨hvA, h2⟩
                exact (card_le_card hsub).trans (by omega)
              · have hAt_le5 : (A t).card ≤ 5 := by
                  have hpart : A t = ((A t).filter fun v => d3 v = 1) ∪ ((A t).filter fun v => d3 v = 2) := by
                    ext v; simp only [mem_union, mem_filter]
                    constructor
                    · intro hv
                      have hnr_pos : 0 < need_rem v := by
                        rw [hAt_eq] at hv; rw [← hSch_c v]; exact card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩
                      rcases hd3_active v hnr_pos with h1 | h2; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, h2⟩
                    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
                  have hdisj : Disjoint ((A t).filter fun v => d3 v = 1) ((A t).filter fun v => d3 v = 2) :=
                    disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                  have hcard_p : (A t).card = ((A t).filter fun v => d3 v = 1).card + ((A t).filter fun v => d3 v = 2).card := by
                    conv_lhs => rw [hpart]
                    exact card_union_of_disjoint hdisj
                  have hsum_lb : 2 * ((A t).filter fun v => d3 v = 1).card + ((A t).filter fun v => d3 v = 2).card ≤
                      ∑ v ∈ A t, need_rem v := by
                    conv_rhs => rw [hpart]
                    rw [sum_union hdisj]
                    have s1 : 2 * ((A t).filter fun v => d3 v = 1).card ≤
                        ∑ v ∈ (A t).filter fun v => d3 v = 1, need_rem v := by
                      calc _ = ∑ _v ∈ (A t).filter fun v => d3 v = 1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                        _ ≤ _ := sum_le_sum fun v hv => by
                              have h1 := (mem_filter.mp hv).2
                              rw [hneed_rem_def v, hneed_def v, if_pos (by omega), h1]; split_ifs <;> omega
                    have s2 : ((A t).filter fun v => d3 v = 2).card ≤
                        ∑ v ∈ (A t).filter fun v => d3 v = 2, need_rem v := by
                      calc _ = ∑ _v ∈ (A t).filter fun v => d3 v = 2, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                        _ ≤ _ := sum_le_sum fun v hv => by
                              have hvA := (mem_filter.mp hv).1; rw [hAt_eq] at hvA
                              rw [← hSch_c v]; exact card_pos.mpr ⟨c, (mem_filter.mp hvA).2⟩
                    omega
                  have hle7 : ∑ v ∈ A t, need_rem v ≤ 7 :=
                    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans hsum7
                  omega
                exact (card_le_card (filter_subset _ _)).trans (by omega)
            · -- r = 4!
              change ∑ v : Fin 13, need_rem v ≤ 10 at hsum10
              rcases hr4 with ⟨hnr_le2, hge2_le2⟩ | ⟨hn2_le2, hsum_ex⟩ | hno_n2
              · exfalso
                change ∀ v : Fin 13, need_rem v ≤ 2 at hnr_le2
                change (Finset.univ.filter fun v : Fin 13 => 2 ≤ need_rem v).card ≤ 2 at hge2_le2
                have hle3 := r4_load_le3_of_ge2_le2 Sch forbid need_rem (fun x => (S (rem x)).erase H.v0)
                  hSch_c hforb_mem (fun v hpos => by
                    rcases hd3_active v hpos with h1 | h2 <;> (have := hforb_le_d3 v; omega))
                  (fun x => by rw [card_erase_of_mem (hrem_v0 x)]; have := hrem_card x; omega)
                  (fun x1 x2 hne => by
                    have heq : (S (rem x1)).erase H.v0 ∩ (S (rem x2)).erase H.v0 =
                        (S (rem x1) ∩ S (rem x2)).erase H.v0 := by
                      ext v; simp only [mem_inter, mem_erase]
                      exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
                    rw [heq]; exact hrem_inter x1 x2 hne)
                  hsum10 hnr_le2 hge2_le2 hcut c
                rw [hAt_eq] at hAt4; omega
              · exfalso
                change (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card ≤ 2 at hn2_le2
                change ∑ v : Fin 13, (need_rem v - 1) ≤ 4 at hsum_ex
                have hle3 := r4_load_le3_of_n1_eq3 Sch forbid d3 need_rem (fun x => (S (rem x)).erase H.v0)
                  hSch_c hforb_mem hforb_le_d3 hd3_active
                  (fun x => by rw [card_erase_of_mem (hrem_v0 x)]; have := hrem_card x; omega)
                  hsum10 hn2_le2 hsum_ex hcut c
                rw [hAt_eq] at hAt4; omega
              · -- Zero d3=2 vertices with need_rem > 0 => all v in A t have d3 = 1!
                change ∀ v : Fin 13, d3 v = 2 → need_rem v = 0 at hno_n2
                have hall_d1 : ∀ v ∈ A t, d3 v = 1 := fun v hv => by
                  have hnr_pos : 0 < need_rem v := by
                    rw [hAt_eq] at hv; rw [← hSch_c v]; exact card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩
                  rcases hd3_active v hnr_pos with h1 | h2
                  · exact h1
                  · have := hno_n2 v h2; omega
                have hnr_ge2 : ∀ v ∈ A t, 2 ≤ need_rem v := fun v hv => by
                  have h1 := hall_d1 v hv
                  rw [hneed_rem_def v, hneed_def v, if_pos (by omega), h1]; split_ifs <;> omega
                have hnr_ge3 : ∀ v ∈ A t, v ∉ tight2 → 3 ≤ need_rem v := fun v hv hnt => by
                  have h1 := hall_d1 v hv
                  rw [hneed_rem_def v, hneed_def v, if_pos (by omega), h1, if_neg hnt]; split_ifs <;> omega
                have hsum_at : ∑ v ∈ A t, need_rem v ≤ 10 :=
                  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans hsum10
                have hAt_le4 : (A t).card ≤ 4 := by
                  have hpart : (A t).card = ((A t).filter (· ∈ tight2)).card + ((A t).filter (· ∉ tight2)).card :=
                    (card_filter_add_card_filter_not _).symm
                  have ht_le2 : ((A t).filter (· ∈ tight2)).card ≤ 2 :=
                    (card_le_card (fun v hv => (mem_filter.mp hv).2)).trans htight2
                  have hlb : 2 * ((A t).filter (· ∈ tight2)).card + 3 * ((A t).filter (· ∉ tight2)).card ≤
                      ∑ v ∈ A t, need_rem v := by
                    rw [← sum_filter_add_sum_filter_not (A t) (· ∈ tight2) need_rem]
                    have s1 : 2 * ((A t).filter (· ∈ tight2)).card ≤ ∑ v ∈ (A t).filter (· ∈ tight2), need_rem v := by
                      calc _ = ∑ _v ∈ (A t).filter (· ∈ tight2), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                        _ ≤ _ := sum_le_sum fun v hv => hnr_ge2 v (mem_filter.mp hv).1
                    have s2 : 3 * ((A t).filter (· ∉ tight2)).card ≤ ∑ v ∈ (A t).filter (· ∉ tight2), need_rem v := by
                      calc _ = ∑ _v ∈ (A t).filter (· ∉ tight2), 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                        _ ≤ _ := sum_le_sum fun v hv => hnr_ge3 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
                    omega
                  omega
                by_cases hb3_eq : b = 3
                · subst hb3_eq
                  have hsub : ((A t).filter fun v => score t v ≤ 3) ⊆ (A t).filter fun v => need_rem v = 3 := by
                    intro v hv
                    have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
                    have h1 := hall_d1 v hvA
                    have hnr3 := hnr1_le v h1; change need_rem v ≤ 3 at hnr3
                    have hnr2 := hnr_ge2 v hvA
                    dsimp only [score] at hsc; rw [dif_pos ht] at hsc
                    refine mem_filter.mpr ⟨hvA, ?_⟩
                    split_ifs at hsc <;> omega
                  have hcnt3_le2 : ((A t).filter fun v => need_rem v = 3).card ≤ 2 := by
                    have hpart : (A t).card = ((A t).filter fun v => need_rem v = 3).card +
                        ((A t).filter fun v => ¬ (need_rem v = 3)).card :=
                      (card_filter_add_card_filter_not _).symm
                    have hlb : 3 * ((A t).filter fun v => need_rem v = 3).card +
                        2 * ((A t).filter fun v => ¬ (need_rem v = 3)).card ≤ ∑ v ∈ A t, need_rem v := by
                      rw [← sum_filter_add_sum_filter_not (A t) (fun v => need_rem v = 3) need_rem]
                      have s1 : 3 * ((A t).filter fun v => need_rem v = 3).card ≤
                          ∑ v ∈ (A t).filter fun v => need_rem v = 3, need_rem v := by
                        calc _ = ∑ _v ∈ (A t).filter fun v => need_rem v = 3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                          _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
                      have s2 : 2 * ((A t).filter fun v => ¬ (need_rem v = 3)).card ≤
                          ∑ v ∈ (A t).filter fun v => ¬ (need_rem v = 3), need_rem v := by
                        calc _ = ∑ _v ∈ (A t).filter fun v => ¬ (need_rem v = 3), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                          _ ≤ _ := sum_le_sum fun v hv => hnr_ge2 v (mem_filter.mp hv).1
                      omega
                    omega
                  exact (card_le_card hsub).trans (by omega)
                · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · have hAt_eq : A t = A0 := dif_neg ht
      rw [hAt_eq]
      have hsc_ge5 : ∀ v ∈ A0, 5 ≤ score t v := by
        intro v hv
        have hdv2 : d3 v ≤ 2 := (mem_filter.mp (mem_sdiff.mp (hA0_sub hv)).1).2
        have hdv1 : 1 ≤ d3 v := hd3_def v ▸ H.d3_ge_one v
        dsimp only [score]; rw [dif_neg ht]
        rw [hneed_rem_def v, hneed_def v, if_pos hdv2, if_pos hv]
        split_ifs <;> omega
      have hsc_ge6 : ∀ v ∈ A0, v ∈ tight2 → 6 ≤ score t v := by
        intro v hv hvt
        have hdv2 : d3 v ≤ 2 := (mem_filter.mp (mem_sdiff.mp (hA0_sub hv)).1).2
        have hdv1 : 1 ≤ d3 v := hd3_def v ▸ H.d3_ge_one v
        dsimp only [score]; rw [dif_neg ht]
        rw [hneed_rem_def v, hneed_def v, if_pos hdv2, if_pos hv, if_pos hvt]; omega
      by_cases hb4 : b ≤ 4
      · have hemp : (A0.filter fun v => score t v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv; have := hsc_ge5 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb5 : b = 5
        · subst hb5
          by_cases h6 : A0.card = 6
          · obtain ⟨u, hu⟩ := hA0_tight h6
            have huA0 := (mem_inter.mp hu).1; have hut := (mem_inter.mp hu).2
            have hsub : (A0.filter fun v => score t v ≤ 5) ⊆ A0.erase u := fun v hv => by
              have hvA0 := (mem_filter.mp hv).1; have hle5 := (mem_filter.mp hv).2
              refine mem_erase.mpr ⟨fun h => ?_, hvA0⟩
              subst h; have := hsc_ge6 v hvA0 hut; omega
            have := card_le_card hsub
            rw [card_erase_of_mem huA0, h6] at this; exact this
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
  exact close_of_k6_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
    tight2 htight2 A (fun v => by rw [hneed_eq v, hneed_def v, hd3_def v]) score hscore_le hscore_cnt

end E19H1Closers1


/-
# H1 Case C2 Colorings and Closer (`h1_c2_color.lean`)

Surjective 5-colorings for `C2 ∧ ¬ C3` (`|T| = 6` and `|T| = 7`),
exact degree algebra, and top-level `close_of_H1_C2`.
-/

namespace E19H1C2Six

open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical


/- ### Basic C2 star-pair partition and counting lemmas -/

lemma c2_star_pair {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (c0 : Fin 6) :
    ∃ a b : Fin 13, a ≠ b ∧ a ≠ H.v0 ∧ b ≠ H.v0 ∧ (H.starTri c0).erase H.v0 = {a, b} := by
  have h2 : ((H.starTri c0).erase H.v0).card = 2 := by
    have h1 := H.hstar_mem c0
    have hge := (mem_filter.mp h1).2
    have hle := hb3 _ (mem_filter.mp h1).1
    rw [card_erase_of_mem (H.hstar_v0 c0)]; omega
  obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp h2
  have ha : a ∈ (H.starTri c0).erase H.v0 := heq ▸ mem_insert_self a {b}
  have hb : b ∈ (H.starTri c0).erase H.v0 := heq ▸ mem_insert_of_mem (mem_singleton_self b)
  exact ⟨a, b, hab, (mem_erase.mp ha).1, (mem_erase.mp hb).1, heq⟩

lemma c2_hit_mem_pair {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c0 : Fin 6) (a b : Fin 13) (hab : a ≠ b) (heq : (H.starTri c0).erase H.v0 = {a, b})
    (t : (Finset (Fin 13))) (htL : t ∈ L) (hv0 : H.v0 ∉ t) (hc0 : c0 ∈ H.hit t) :
    (a ∈ t ∧ b ∉ t) ∨ (b ∈ t ∧ a ∉ t) := by
  obtain ⟨x, hxt, hxc⟩ := mem_image.mp hc0
  have hxne : x ≠ H.v0 := fun h => hv0 (h ▸ hxt)
  have hxmem : x ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hxne, hxc ▸ H.hcol_mem x hxne⟩
  rw [heq, mem_insert, mem_singleton] at hxmem
  have hnotboth : ¬ (a ∈ t ∧ b ∈ t) := fun ⟨hat, hbt⟩ => by
    have haS : a ∈ H.starTri c0 := (mem_erase.mp (heq ▸ mem_insert_self a {b})).2
    have hbS : b ∈ H.starTri c0 := (mem_erase.mp (heq ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have hsub : ({a, b} : (Finset (Fin 13))) ⊆ t ∩ H.starTri c0 :=
      insert_subset (mem_inter.mpr ⟨hat, haS⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbt, hbS⟩))
    have hne : t ≠ H.starTri c0 := fun h => hv0 (h ▸ H.hstar_v0 c0)
    have hle := (card_le_card hsub).trans (hlin t htL _ (mem_filter.mp (H.hstar_mem c0)).1 hne)
    rw [card_pair hab] at hle; omega
  rcases hxmem with rfl | rfl
  · exact Or.inl ⟨hxt, fun hb => hnotboth ⟨hxt, hb⟩⟩
  · exact Or.inr ⟨hxt, fun ha => hnotboth ⟨ha, hxt⟩⟩

lemma c2_side_disj_erase {L : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (t1 t2 : (Finset (Fin 13))) (ht1 : t1 ∈ L) (ht2 : t2 ∈ L)
    (hne : t1 ≠ t2) (hv1 : v ∈ t1) (hv2 : v ∈ t2) :
    Disjoint (t1.erase v) (t2.erase v) := by
  refine disjoint_left.mpr fun x hx1 hx2 => ?_
  have hsub : ({v, x} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
    insert_subset (mem_inter.mpr ⟨hv1, hv2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
  have hle := (card_le_card hsub).trans (hlin t1 ht1 t2 ht2 hne)
  rw [card_pair (mem_erase.mp hx1).1.symm] at hle; omega

lemma c2_side_hit_deg_le2 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (c : Fin 6) (hc_ne : c ≠ c0) :
    ((T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t).card ≤ 2 := by
  let S := (T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t
  let P := (H.starTri c).erase H.v0
  have hP2 : P.card = 2 := by
    have h1 := H.hstar_mem c; have := (mem_filter.mp h1).2; have := hb3 _ (mem_filter.mp h1).1
    rw [card_erase_of_mem (H.hstar_v0 c)]; omega
  have hpick : ∀ t ∈ S, ∃ x ∈ P, x ∈ t.erase a := by
    intro t ht
    have htT := (mem_filter.mp (mem_filter.mp ht).1).1
    have hv0 : H.v0 ∉ t := (mem_filter.mp (hT_sub htT)).2
    obtain ⟨x, hxt, hxc⟩ := mem_image.mp (mem_filter.mp ht).2
    have hxne : x ≠ H.v0 := fun h => hv0 (h ▸ hxt)
    have hxP : x ∈ P := mem_erase.mpr ⟨hxne, hxc ▸ H.hcol_mem x hxne⟩
    have hxne_a : x ≠ a := fun h => by
      have ha_c0 : H.colOf a = c0 := H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2
      exact hc_ne (hxc.symm.trans (h ▸ ha_c0))
    exact ⟨x, hxP, mem_erase.mpr ⟨hxne_a, hxt⟩⟩
  have hle : S.card ≤ P.card := card_le_card_of_injOn
    (fun t => if h : t ∈ S then (hpick t h).choose else H.v0)
    (fun t ht => by
      have ht' : t ∈ S := mem_coe.mp ht
      dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hpick t ht').choose_spec.1)
    (fun t1 h1 t2 h2 heq => by
      have h1' : t1 ∈ S := mem_coe.mp h1; have h2' : t2 ∈ S := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      have ht1L : t1 ∈ L := by
        have h := hT_sub (mem_filter.mp (mem_filter.mp h1').1).1
        rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
      have ht2L : t2 ∈ L := by
        have h := hT_sub (mem_filter.mp (mem_filter.mp h2').1).1
        rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
      have hdisj := c2_side_disj_erase hlin a t1 t2 ht1L ht2L hne
        (mem_filter.mp (mem_filter.mp h1').1).2 (mem_filter.mp (mem_filter.mp h2').1).2
      exact disjoint_left.mp hdisj (hpick t1 h1').choose_spec.2 (heq ▸ (hpick t2 h2').choose_spec.2))
  change S.card ≤ 2; omega

lemma c2_side_sum_hit_deg {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0) :
    ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0,
      ((T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t).card =
      2 * (T.filter fun t => a ∈ t).card := by
  let Ta := T.filter fun t => a ∈ t
  calc ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0, (Ta.filter fun t => c ∈ H.hit t).card
      = ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0, ∑ t ∈ Ta, if c ∈ H.hit t then 1 else 0 :=
          sum_congr rfl fun _ _ => card_filter _ _
    _ = ∑ t ∈ Ta, ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0, if c ∈ H.hit t then 1 else 0 := sum_comm
    _ = ∑ t ∈ Ta, ((H.hit t).erase c0).card := sum_congr rfl fun t ht => by
          rw [← card_filter]
          congr 1; ext c; simp only [mem_filter, mem_erase, mem_univ, and_true]
    _ = ∑ _t ∈ Ta, 2 := sum_congr rfl fun t ht => by
          have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by
            rw [← hL3]; exact hT_sub (mem_filter.mp ht).1
          have h3 := H.hit_card_eq_three hlin hb3 t ht'
          have hc0_hit : c0 ∈ H.hit t := mem_image.mpr ⟨a, (mem_filter.mp ht).2,
            H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2⟩
          rw [card_erase_of_mem hc0_hit, h3]
    _ = 2 * Ta.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma c2_side_card_le5 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0) :
    (T.filter fun t => a ∈ t).card ≤ 5 := by
  have hsum := c2_side_sum_hit_deg hL3 hlin hb3 H T hT_sub c0 a ha_mem
  have hle : ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0,
      ((T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t).card ≤ 10 := by
    calc _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin 6)).erase c0, 2 :=
            sum_le_sum fun c hc => c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_sub c0 a ha_mem c (mem_erase.mp hc).1
      _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  omega

lemma c2_side_exact_deg2_of_five {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (h5 : (T.filter fun t => a ∈ t).card = 5)
    (c : Fin 6) (hc_ne : c ≠ c0) :
    ((T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t).card = 2 := by
  have hsum := c2_side_sum_hit_deg hL3 hlin hb3 H T hT_sub c0 a ha_mem
  rw [h5] at hsum
  have hle_all : ∀ c' ∈ (Finset.univ : Finset (Fin 6)).erase c0,
      ((T.filter fun t => a ∈ t).filter fun t => c' ∈ H.hit t).card ≤ 2 :=
    fun c' hc' => c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_sub c0 a ha_mem c' (mem_erase.mp hc').1
  have hc_mem : c ∈ (Finset.univ : Finset (Fin 6)).erase c0 := mem_erase.mpr ⟨hc_ne, mem_univ c⟩
  rw [← add_sum_erase _ _ hc_mem] at hsum
  have hrest : ∑ c' ∈ ((Finset.univ : Finset (Fin 6)).erase c0).erase c,
      ((T.filter fun t => a ∈ t).filter fun t => c' ∈ H.hit t).card ≤ 8 := by
    calc _ ≤ ∑ _c' ∈ ((Finset.univ : Finset (Fin 6)).erase c0).erase c, 2 :=
            sum_le_sum fun c' hc' => hle_all c' (mem_of_mem_erase hc')
      _ = 8 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem hc_mem, card_erase_of_mem (mem_univ c0),
              card_univ, Fintype.card_fin]
  have hc_le := hle_all c hc_mem
  omega

lemma c2_cross_inter_le2 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (a b : Fin 13) (hnotboth : ∀ ta ∈ T, a ∈ ta → b ∉ ta)
    (tb : (Finset (Fin 13))) (htbT : tb ∈ T) (hbtb : b ∈ tb) (hatb : a ∉ tb) :
    ((T.filter fun ta => a ∈ ta).filter fun ta => (ta ∩ tb).Nonempty).card ≤ 2 := by
  let S := (T.filter fun ta => a ∈ ta).filter fun ta => (ta ∩ tb).Nonempty
  have htb3 : tb.card = 3 := by
    have h := hT_sub htbT; rw [hL3, mem_filter, mem_filter] at h
    have := hb3 tb h.1.1; omega
  have hcard_er : (tb.erase b).card = 2 := by rw [card_erase_of_mem hbtb, htb3]
  have hpick : ∀ ta ∈ S, ∃ x ∈ tb.erase b, x ∈ ta.erase a := by
    intro ta hta
    obtain ⟨x, hx⟩ := (mem_filter.mp hta).2
    have hxta := (mem_inter.mp hx).1; have hxtb := (mem_inter.mp hx).2
    have hxne_a : x ≠ a := fun h => hatb (h ▸ hxtb)
    have htaT := (mem_filter.mp (mem_filter.mp hta).1).1
    have ha_ta := (mem_filter.mp (mem_filter.mp hta).1).2
    have hxne_b : x ≠ b := fun h => hnotboth ta htaT ha_ta (h ▸ hxta)
    exact ⟨x, mem_erase.mpr ⟨hxne_b, hxtb⟩, mem_erase.mpr ⟨hxne_a, hxta⟩⟩
  have hle : S.card ≤ (tb.erase b).card := card_le_card_of_injOn
    (fun ta => if h : ta ∈ S then (hpick ta h).choose else a)
    (fun ta hta => by
      have hta' : ta ∈ S := mem_coe.mp hta
      dsimp only; rw [dif_pos hta']; exact mem_coe.mpr (hpick ta hta').choose_spec.1)
    (fun t1 h1 t2 h2 heq => by
      have h1' : t1 ∈ S := mem_coe.mp h1; have h2' : t2 ∈ S := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      have ht1L : t1 ∈ L := by
        have h := hT_sub (mem_filter.mp (mem_filter.mp h1').1).1
        rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
      have ht2L : t2 ∈ L := by
        have h := hT_sub (mem_filter.mp (mem_filter.mp h2').1).1
        rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
      have hdisj := c2_side_disj_erase hlin a t1 t2 ht1L ht2L hne
        (mem_filter.mp (mem_filter.mp h1').1).2 (mem_filter.mp (mem_filter.mp h2').1).2
      exact disjoint_left.mp hdisj (hpick t1 h1').choose_spec.2 (heq ▸ (hpick t2 h2').choose_spec.2))
  change S.card ≤ 2; omega

lemma c2_pair_avail_nonempty {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (t1 t2 : (Finset (Fin 13))) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T)
    (hc1 : c0 ∈ H.hit t1) (hc2 : c0 ∈ H.hit t2) :
    (H.avail t1 ∩ H.avail t2).Nonempty := by
  have ht1' : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht1
  have ht2' : t2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht2
  have h1 := H.hit_card_eq_three hlin hb3 t1 ht1'
  have h2 := H.hit_card_eq_three hlin hb3 t2 ht2'
  have hi : 1 ≤ (H.hit t1 ∩ H.hit t2).card := card_pos.mpr ⟨c0, mem_inter.mpr ⟨hc1, hc2⟩⟩
  have hu : (H.hit t1 ∪ H.hit t2).card ≤ 5 := by have := card_union_add_card_inter (H.hit t1) (H.hit t2); omega
  have heq : H.avail t1 ∩ H.avail t2 = Finset.univ \ (H.hit t1 ∪ H.hit t2) := by
    ext c; simp only [H1Star.avail, mem_inter, mem_sdiff, mem_univ, true_and, mem_union]; tauto
  rw [heq]
  exact card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)

/-- In a side `Ta` (all through `a`), if `t1, t2 ∈ Ta` are distinct with `H.hit t1 = H.hit t2 = {c0, u, v}`,
then any `tb ∈ Tb` with `H.hit tb ≠ {c0, u, v}` intersects AT MOST ONE of `t1, t2`! -/
lemma c2_clone2_inter_le1 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a b : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (hb_mem : b ∈ (H.starTri c0).erase H.v0) (_hab : a ≠ b)
    (hnotboth : ∀ ta ∈ T, a ∈ ta → b ∉ ta)
    (t1 t2 tb : (Finset (Fin 13))) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T) (htb : tb ∈ T)
    (ha1 : a ∈ t1) (ha2 : a ∈ t2) (hbtb : b ∈ tb) (hatb : a ∉ tb)
    (hne12 : t1 ≠ t2) (hhit12 : H.hit t1 = H.hit t2) (hhit_ne : H.hit tb ≠ H.hit t1) :
    Disjoint t1 tb ∨ Disjoint t2 tb := by
  by_contra h
  push Not at h
  obtain ⟨x1, hx1⟩ := not_disjoint_iff.mp h.1
  obtain ⟨x2, hx2⟩ := not_disjoint_iff.mp h.2
  have hx1t1 := hx1.1; have hx1tb := hx1.2
  have hx2t2 := hx2.1; have hx2tb := hx2.2
  have hx1_nea : x1 ≠ a := fun h => hatb (h ▸ hx1tb)
  have hx2_nea : x2 ≠ a := fun h => hatb (h ▸ hx2tb)
  have hx1_neb : x1 ≠ b := fun h => hnotboth t1 ht1 ha1 (h ▸ hx1t1)
  have hx2_neb : x2 ≠ b := fun h => hnotboth t2 ht2 ha2 (h ▸ hx2t2)
  have ht1L : t1 ∈ L := by have h := hT_sub ht1; rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
  have ht2L : t2 ∈ L := by have h := hT_sub ht2; rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
  have hdisj12 := c2_side_disj_erase hlin a t1 t2 ht1L ht2L hne12 ha1 ha2
  have hx12_ne : x1 ≠ x2 := fun heq =>
    disjoint_left.mp hdisj12 (mem_erase.mpr ⟨hx1_nea, hx1t1⟩) (heq ▸ mem_erase.mpr ⟨hx2_nea, hx2t2⟩)
  have htb3 : tb.card = 3 := by
    have h' := hT_sub htb; rw [hL3, mem_filter, mem_filter] at h'; have := hb3 tb h'.1.1; omega
  have htb_eq : tb = {b, x1, x2} := (eq_of_subset_of_card_le
    (insert_subset hbtb (insert_subset hx1tb (singleton_subset_iff.mpr hx2tb)))
    (by rw [card_insert_of_notMem (by simp [hx1_neb.symm, hx2_neb.symm]), card_pair hx12_ne, htb3])).symm
  have hsub : H.hit tb ⊆ H.hit t1 := by
    intro c hc
    obtain ⟨z, hztb, rfl⟩ := mem_image.mp hc
    rw [htb_eq, mem_insert, mem_insert, mem_singleton] at hztb
    rcases hztb with hzb | hzx1 | hzx2
    · rw [hzb]
      have hcb : H.colOf b = c0 := H.hcol_unique b (mem_erase.mp hb_mem).1 c0 (mem_erase.mp hb_mem).2
      have hca : H.colOf a = c0 := H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2
      rw [hcb, ← hca]; exact mem_image_of_mem H.colOf ha1
    · rw [hzx1]; exact mem_image_of_mem H.colOf hx1t1
    · rw [hzx2, hhit12]; exact mem_image_of_mem H.colOf hx2t2
  have htb' : tb ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub htb
  have ht1' : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht1
  have heq_hit : H.hit tb = H.hit t1 := eq_of_subset_of_card_le hsub
    (by rw [H.hit_card_eq_three hlin hb3 t1 ht1', H.hit_card_eq_three hlin hb3 tb htb'])
  exact hhit_ne heq_hit

/- ### Part 1: Surjective 5-coloring for `C2 ∧ ¬ C3, |T| = 6` -/

/-- For `C2 ∧ ¬ C3, |T| = 6`, find 1 disjoint pair `(p1a, p1b)` + `cp ∈ H.avail p1a ∩ H.avail p1b`
and a bijection `f : (T \ {p1a, p1b}) ≃ (Fin 6 \ {c0, cp})` with `f t ∈ H.avail t`! -/
lemma exists_surj5_coloring_C2_six {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b) (hT6 : T.card = 6)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 3) :
    ∃ (p1 p2 : (Finset (Fin 13))) (cp : Fin 6)
      (f : ↑((T.erase p1).erase p2) ≃ ↑(((Finset.univ : Finset (Fin 6)).erase c0).erase cp)),
      p1 ∈ T ∧ p2 ∈ T ∧ p1 ≠ p2 ∧ Disjoint p1 p2 ∧ cp ≠ c0 ∧
      cp ∈ H.avail p1 ∧ cp ∈ H.avail p2 ∧ ∀ t, (f t).1 ∈ H.avail t.1 := by
  obtain ⟨a, b, hab, hav0, hbv0, hst_eq⟩ := c2_star_pair H hb3 c0
  have ha_mem : a ∈ (H.starTri c0).erase H.v0 := hst_eq ▸ mem_insert_self a {b}
  have hb_mem : b ∈ (H.starTri c0).erase H.v0 := hst_eq ▸ mem_insert_of_mem (mem_singleton_self b)
  let Ta := T.filter fun t => a ∈ t
  let Tb := T.filter fun t => b ∈ t
  have hpart : ∀ t ∈ T, (a ∈ t ∧ b ∉ t) ∨ (b ∈ t ∧ a ∉ t) := fun t ht => by
    have htL : t ∈ L := by have h := hT_sub ht; rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
    have hv0 : H.v0 ∉ t := (mem_filter.mp (hT_sub ht)).2
    exact c2_hit_mem_pair H hlin c0 a b hab hst_eq t htL hv0 (hC2 t ht)
  have hdisj_ab : Disjoint Ta Tb := disjoint_left.mpr fun t h1 h2 => by
    rcases hpart t (mem_filter.mp h1).1 with ⟨_, hnb⟩ | ⟨_, hna⟩
    · exact hnb (mem_filter.mp h2).2
    · exact hna (mem_filter.mp h1).2
  have hun_ab : Ta ∪ Tb = T := by
    ext t; simp only [Ta, Tb, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ht; rcases hpart t ht with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact Or.inl ⟨ht, ha⟩
      · exact Or.inr ⟨ht, hb⟩
  have hcard_ab : Ta.card + Tb.card = 6 := by rw [← card_union_of_disjoint hdisj_ab, hun_ab, hT6]
  have hTa_le5 : Ta.card ≤ 5 := c2_side_card_le5 hL3 hlin hb3 H T hT_sub c0 a ha_mem
  have hTb_le5 : Tb.card ≤ 5 := c2_side_card_le5 hL3 hlin hb3 H T hT_sub c0 b hb_mem
  have hnotboth_a : ∀ t ∈ T, a ∈ t → b ∉ t := fun t ht ha => (hpart t ht).elim And.right (fun h => absurd ha h.2)
  have hnotboth_b : ∀ t ∈ T, b ∈ t → a ∉ t := fun t ht hb => (hpart t ht).elim (fun h => absurd hb h.2) And.right
  -- Step 1: Find a disjoint pair (p1, p2) in Ta × Tb that intersects EVERY 3-clone K3 ⊆ T!
  have hex_pair : ∃ p1 ∈ Ta, ∃ p2 ∈ Tb, Disjoint p1 p2 ∧
      ∀ S3 : Finset (Fin 6), (((T.erase p1).erase p2).filter fun t => H.hit t = S3).card ≤ 2 := by
    -- Helper: given ANY 3-clone K3 = T.filter (H.hit · = S3), |K3 ∩ Ta| <= 2 and |K3 ∩ Tb| <= 2!
    have hK3_split : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card = 3 →
        ((T.filter fun t => H.hit t = S3) ∩ Ta).card ≤ 2 ∧
        ((T.filter fun t => H.hit t = S3) ∩ Tb).card ≤ 2 := by
      intro S3 h3
      obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < (T.filter fun t => H.hit t = S3).card)
      have ht0T := (mem_filter.mp ht0).1; have hS3 := (mem_filter.mp ht0).2
      have ht0' : t0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht0T
      have hS3_card : S3.card = 3 := hS3 ▸ H.hit_card_eq_three hlin hb3 t0 ht0'
      obtain ⟨c1, hc1S, hc1ne⟩ : ∃ c1 ∈ S3, c1 ≠ c0 := by
        obtain ⟨c1, hc1⟩ := card_pos.mp (by rw [card_erase_of_mem (hS3 ▸ hC2 t0 ht0T), hS3_card]; omega : 0 < (S3.erase c0).card)
        exact ⟨c1, (mem_erase.mp hc1).2, (mem_erase.mp hc1).1⟩
      refine ⟨(card_le_card fun t ht => mem_filter.mpr ⟨(mem_inter.mp ht).2,
          (mem_filter.mp (mem_inter.mp ht).1).2.symm ▸ hc1S⟩).trans
          (c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_sub c0 a ha_mem c1 hc1ne),
        (card_le_card fun t ht => mem_filter.mpr ⟨(mem_inter.mp ht).2,
          (mem_filter.mp (mem_inter.mp ht).1).2.symm ▸ hc1S⟩).trans
          (c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_sub c0 b hb_mem c1 hc1ne)⟩
    by_cases hhas1 : ∃ S1 : Finset (Fin 6), (T.filter fun t => H.hit t = S1).card = 3
    · obtain ⟨S1, hS1⟩ := hhas1
      let K1 := T.filter fun t => H.hit t = S1
      by_cases hhas2 : ∃ S2 : Finset (Fin 6), S2 ≠ S1 ∧ (T.filter fun t => H.hit t = S2).card = 3
      · obtain ⟨S2, hS2ne, hS2⟩ := hhas2
        let K2 := T.filter fun t => H.hit t = S2
        have hdisj12 : Disjoint K1 K2 := disjoint_left.mpr fun t h1 h2 =>
          hS2ne ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2)
        have hT_eq : K1 ∪ K2 = T := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
          (by rw [card_union_of_disjoint hdisj12, hS1, hS2, hT6])
        have h1s := hK3_split S1 hS1; have h2s := hK3_split S2 hS2
        change (K1 ∩ Ta).card ≤ 2 ∧ (K1 ∩ Tb).card ≤ 2 at h1s
        change (K2 ∩ Ta).card ≤ 2 ∧ (K2 ∩ Tb).card ≤ 2 at h2s
        have hK1_sum : (K1 ∩ Ta).card + (K1 ∩ Tb).card = 3 := by
          rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, hun_ab, inter_eq_left.mpr (filter_subset _ _), hS1]
        have hK2_sum : (K2 ∩ Ta).card + (K2 ∩ Tb).card = 3 := by
          rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, hun_ab, inter_eq_left.mpr (filter_subset _ _), hS2]
        -- Either (K1 ∩ Ta).card = 2 (pick tb ∈ K2 ∩ Tb, disjoint from one of K1 ∩ Ta!)
        -- or (K1 ∩ Tb).card = 2 (pick ta ∈ K2 ∩ Ta, disjoint from one of K1 ∩ Tb!)
        have hpair12 : ∃ p1 ∈ Ta, ∃ p2 ∈ Tb, Disjoint p1 p2 ∧ (p1 ∈ K1 ∧ p2 ∈ K2 ∨ p1 ∈ K2 ∧ p2 ∈ K1) := by
          by_cases h1a : (K1 ∩ Ta).card = 2
          · obtain ⟨t1, t2, hne, h12⟩ := card_eq_two.mp h1a
            have ht1 : t1 ∈ K1 ∩ Ta := h12 ▸ mem_insert_self t1 {t2}
            have ht2 : t2 ∈ K1 ∩ Ta := h12 ▸ mem_insert_of_mem (mem_singleton_self t2)
            obtain ⟨tb, htb⟩ := card_pos.mp (by omega : 0 < (K2 ∩ Tb).card)
            have htbT := (mem_filter.mp (mem_inter.mp htb).2).1
            have hbtb := (mem_filter.mp (mem_inter.mp htb).2).2
            rcases c2_clone2_inter_le1 hL3 hlin hb3 H T hT_sub c0 a b ha_mem hb_mem hab hnotboth_a
                t1 t2 tb (mem_filter.mp (mem_inter.mp ht1).1).1 (mem_filter.mp (mem_inter.mp ht2).1).1 htbT
                (mem_filter.mp (mem_inter.mp ht1).2).2 (mem_filter.mp (mem_inter.mp ht2).2).2 hbtb
                (hnotboth_b tb htbT hbtb) hne
                ((mem_filter.mp (mem_inter.mp ht1).1).2.trans (mem_filter.mp (mem_inter.mp ht2).1).2.symm)
                (by rw [(mem_filter.mp (mem_inter.mp htb).1).2, (mem_filter.mp (mem_inter.mp ht1).1).2]; exact hS2ne)
              with hd1 | hd2
            · exact ⟨t1, (mem_inter.mp ht1).2, tb, (mem_inter.mp htb).2, hd1, Or.inl ⟨(mem_inter.mp ht1).1, (mem_inter.mp htb).1⟩⟩
            · exact ⟨t2, (mem_inter.mp ht2).2, tb, (mem_inter.mp htb).2, hd2, Or.inl ⟨(mem_inter.mp ht2).1, (mem_inter.mp htb).1⟩⟩
          · have h1b : (K1 ∩ Tb).card = 2 := by omega
            obtain ⟨t1, t2, hne, h12⟩ := card_eq_two.mp h1b
            have ht1 : t1 ∈ K1 ∩ Tb := h12 ▸ mem_insert_self t1 {t2}
            have ht2 : t2 ∈ K1 ∩ Tb := h12 ▸ mem_insert_of_mem (mem_singleton_self t2)
            obtain ⟨ta, hta⟩ := card_pos.mp (by omega : 0 < (K2 ∩ Ta).card)
            have htaT := (mem_filter.mp (mem_inter.mp hta).2).1
            have hata := (mem_filter.mp (mem_inter.mp hta).2).2
            rcases c2_clone2_inter_le1 hL3 hlin hb3 H T hT_sub c0 b a hb_mem ha_mem hab.symm hnotboth_b
                t1 t2 ta (mem_filter.mp (mem_inter.mp ht1).1).1 (mem_filter.mp (mem_inter.mp ht2).1).1 htaT
                (mem_filter.mp (mem_inter.mp ht1).2).2 (mem_filter.mp (mem_inter.mp ht2).2).2 hata
                (hnotboth_a ta htaT hata) hne
                ((mem_filter.mp (mem_inter.mp ht1).1).2.trans (mem_filter.mp (mem_inter.mp ht2).1).2.symm)
                (by rw [(mem_filter.mp (mem_inter.mp hta).1).2, (mem_filter.mp (mem_inter.mp ht1).1).2]; exact hS2ne)
              with hd1 | hd2
            · exact ⟨ta, (mem_inter.mp hta).2, t1, (mem_inter.mp ht1).2, hd1.symm, Or.inr ⟨(mem_inter.mp hta).1, (mem_inter.mp ht1).1⟩⟩
            · exact ⟨ta, (mem_inter.mp hta).2, t2, (mem_inter.mp ht2).2, hd2.symm, Or.inr ⟨(mem_inter.mp hta).1, (mem_inter.mp ht2).1⟩⟩
        obtain ⟨p1, hp1a, p2, hp2b, hdisj, hhit12⟩ := hpair12
        refine ⟨p1, hp1a, p2, hp2b, hdisj, fun S3 => ?_⟩
        by_cases h1 : S3 = S1
        · subst h1
          rcases hhit12 with ⟨hp1K1, _⟩ | ⟨_, hp2K1⟩
          · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K1.erase p1 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp1K1, hS1])
          · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K1.erase p2 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp2K1, hS1])
        · by_cases h2 : S3 = S2
          · subst h2
            rcases hhit12 with ⟨_, hp2K2⟩ | ⟨hp1K2, _⟩
            · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K2.erase p2 := fun t ht =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
                  mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp2K2, hS2])
            · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K2.erase p1 := fun t ht =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                  mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp1K2, hS2])
          · have hem : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) = ∅ := by
              ext t; simp only [mem_filter, notMem_empty, iff_false, not_and]
              intro ht heq
              have htT : t ∈ T := (mem_erase.mp (mem_erase.mp ht).2).2
              rw [← hT_eq, mem_union] at htT
              rcases htT with hm1 | hm2
              · exact h1 (heq.symm.trans (mem_filter.mp hm1).2)
              · exact h2 (heq.symm.trans (mem_filter.mp hm2).2)
            rw [hem, card_empty]; omega
      · -- Exactly ONE 3-clone K1! Pick p1 ∈ Ta, p2 ∈ Tb disjoint with p1 ∈ K1 ∨ p2 ∈ K1!
        push Not at hhas2
        have h1s := hK3_split S1 hS1
        change (K1 ∩ Ta).card ≤ 2 ∧ (K1 ∩ Tb).card ≤ 2 at h1s
        have hK1_sum : (K1 ∩ Ta).card + (K1 ∩ Tb).card = 3 := by
          rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, hun_ab, inter_eq_left.mpr (filter_subset _ _), hS1]
        have hex1 : ∃ p1 ∈ Ta, ∃ p2 ∈ Tb, Disjoint p1 p2 ∧ (p1 ∈ K1 ∨ p2 ∈ K1) := by
          by_cases hTa3 : 3 ≤ Ta.card
          · obtain ⟨p2, hp2⟩ := card_pos.mp (by omega : 0 < (K1 ∩ Tb).card)
            have hp2T := (mem_filter.mp (mem_inter.mp hp2).2).1
            have hbp2 := (mem_filter.mp (mem_inter.mp hp2).2).2
            have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_sub a b hnotboth_a p2 hp2T hbp2 (hnotboth_b p2 hp2T hbp2)
            change (Ta.filter fun ta => (ta ∩ p2).Nonempty).card ≤ 2 at hinter
            have hpos : 0 < (Ta.filter fun ta => Disjoint ta p2).card := by
              have hsp : (Ta \ (Ta.filter fun ta => (ta ∩ p2).Nonempty)).card =
                  Ta.card - (Ta.filter fun ta => (ta ∩ p2).Nonempty).card := card_sdiff_of_subset (filter_subset _ _)
              have heq : Ta \ (Ta.filter fun ta => (ta ∩ p2).Nonempty) = Ta.filter fun ta => Disjoint ta p2 := by
                ext ta; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
              rw [heq] at hsp
              omega
            obtain ⟨p1, hp1⟩ := card_pos.mp hpos
            exact ⟨p1, (mem_filter.mp hp1).1, p2, (mem_inter.mp hp2).2, (mem_filter.mp hp1).2, Or.inr (mem_inter.mp hp2).1⟩
          · have hTb3 : 3 ≤ Tb.card := by omega
            obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < (K1 ∩ Ta).card)
            have hp1T := (mem_filter.mp (mem_inter.mp hp1).2).1
            have hap1 := (mem_filter.mp (mem_inter.mp hp1).2).2
            have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_sub b a hnotboth_b p1 hp1T hap1 (hnotboth_a p1 hp1T hap1)
            change (Tb.filter fun tb => (tb ∩ p1).Nonempty).card ≤ 2 at hinter
            have hpos : 0 < (Tb.filter fun tb => Disjoint tb p1).card := by
              have hsp : (Tb \ (Tb.filter fun tb => (tb ∩ p1).Nonempty)).card =
                  Tb.card - (Tb.filter fun tb => (tb ∩ p1).Nonempty).card := card_sdiff_of_subset (filter_subset _ _)
              have heq : Tb \ (Tb.filter fun tb => (tb ∩ p1).Nonempty) = Tb.filter fun tb => Disjoint tb p1 := by
                ext tb; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
              rw [heq] at hsp
              omega
            obtain ⟨p2, hp2⟩ := card_pos.mp hpos
            exact ⟨p1, (mem_inter.mp hp1).2, p2, (mem_filter.mp hp2).1, (mem_filter.mp hp2).2.symm, Or.inl (mem_inter.mp hp1).1⟩
        obtain ⟨p1, hp1a, p2, hp2b, hdisj, hhitK1⟩ := hex1
        refine ⟨p1, hp1a, p2, hp2b, hdisj, fun S3 => ?_⟩
        by_cases h1 : S3 = S1
        · subst h1
          rcases hhitK1 with hp1K1 | hp2K1
          · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K1.erase p1 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp1K1, hS1])
          · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K1.erase p2 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp2K1, hS1])
        · have hne3 := hhas2 S3 h1
          have hle3 := hnoC3 S3
          exact (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans (by omega)
    · -- Zero 3-clones! Any disjoint pair works!
      push Not at hhas1
      have hex0 : ∃ p1 ∈ Ta, ∃ p2 ∈ Tb, Disjoint p1 p2 := by
        by_cases hTa3 : 3 ≤ Ta.card
        · obtain ⟨p2, hp2⟩ := card_pos.mp (by omega : 0 < Tb.card)
          have hp2T := (mem_filter.mp hp2).1; have hbp2 := (mem_filter.mp hp2).2
          have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_sub a b hnotboth_a p2 hp2T hbp2 (hnotboth_b p2 hp2T hbp2)
          have hpos : 0 < (Ta.filter fun ta => Disjoint ta p2).card := by
            have hsp := card_filter_add_card_filter_not (s := Ta) (p := fun ta => (ta ∩ p2).Nonempty)
            have heq : (Ta.filter fun ta => ¬ (ta ∩ p2).Nonempty) = Ta.filter fun ta => Disjoint ta p2 := by
              ext ta; simp only [mem_filter, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
            rw [heq] at hsp; have hcard_eq : (Ta.filter fun ta => (ta ∩ p2).Nonempty).card ≤ 2 := by convert hinter
            omega
          obtain ⟨p1, hp1⟩ := card_pos.mp hpos
          exact ⟨p1, (mem_filter.mp hp1).1, p2, hp2, (mem_filter.mp hp1).2⟩
        · have hTb3 : 3 ≤ Tb.card := by omega
          obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < Ta.card)
          have hp1T := (mem_filter.mp hp1).1; have hap1 := (mem_filter.mp hp1).2
          have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_sub b a hnotboth_b p1 hp1T hap1 (hnotboth_a p1 hp1T hap1)
          have hpos : 0 < (Tb.filter fun tb => Disjoint tb p1).card := by
            have hsp := card_filter_add_card_filter_not (s := Tb) (p := fun tb => (tb ∩ p1).Nonempty)
            have heq : (Tb.filter fun tb => ¬ (tb ∩ p1).Nonempty) = Tb.filter fun tb => Disjoint tb p1 := by
              ext tb; simp only [mem_filter, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
            rw [heq] at hsp; have hcard_eq : (Tb.filter fun tb => (tb ∩ p1).Nonempty).card ≤ 2 := by convert hinter
            omega
          obtain ⟨p2, hp2⟩ := card_pos.mp hpos
          exact ⟨p1, hp1, p2, (mem_filter.mp hp2).1, (mem_filter.mp hp2).2.symm⟩
      obtain ⟨p1, hp1a, p2, hp2b, hdisj⟩ := hex0
      refine ⟨p1, hp1a, p2, hp2b, hdisj, fun S3 => ?_⟩
      have hne3 := hhas1 S3; have hle3 := hnoC3 S3
      exact (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans (by omega)
  -- Step 2: Hall-5 on Option ↑((T.erase p1).erase p2) into R5 = univ.erase c0!
  obtain ⟨p1, hp1a, p2, hp2b, hdisj, hnoK3_rem⟩ := hex_pair
  have hp1T : p1 ∈ T := (mem_filter.mp hp1a).1
  have hp2T : p2 ∈ T := (mem_filter.mp hp2b).1
  have hp12_ne : p1 ≠ p2 := fun h => disjoint_left.mp hdisj_ab hp1a (h ▸ hp2b)
  let Rem := (T.erase p1).erase p2
  have hRem4 : Rem.card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp12_ne.symm, hp2T⟩), card_erase_of_mem hp1T, hT6]
  let R5 : Finset (Fin 6) := Finset.univ.erase c0
  have hR5_card : R5.card = 5 := by rw [card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  let listOf : Option ↑Rem → Finset ↑R5 := fun o =>
    match o with
    | none => R5.attach.filter fun c => c.1 ∈ H.avail p1 ∩ H.avail p2
    | some t => R5.attach.filter fun c => c.1 ∈ H.avail t.1
  have hhall : ∀ A : Finset (Option ↑Rem), A.card ≤ (A.biUnion listOf).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    let U : Finset (Fin 6) := (A.biUnion listOf).image Subtype.val
    have hU_card : U.card = (A.biUnion listOf).card := card_image_of_injective _ Subtype.val_injective
    have hU_sub : U ⊆ R5 := fun c hc => by obtain ⟨c', _, rfl⟩ := mem_image.mp hc; exact c'.2
    have hA_le5 : A.card ≤ 5 := (card_le_card (subset_univ A)).trans
      (by rw [card_univ, Fintype.card_option, Fintype.card_coe, hRem4])
    have hav_sub_R5 : ∀ t ∈ T, H.avail t ⊆ R5 := fun t ht c hc =>
      mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hc).2 (heq ▸ hC2 t ht), mem_univ c⟩
    have hav_in_U : ∀ t : ↑Rem, some t ∈ A → H.avail t.1 ⊆ U := fun t ht c hc => by
      have hcR5 := hav_sub_R5 t.1 (mem_erase.mp (mem_erase.mp t.2).2).2 hc
      exact mem_image.mpr ⟨⟨c, hcR5⟩, mem_biUnion.mpr ⟨some t, ht, mem_filter.mpr ⟨mem_attach _ _, hc⟩⟩, rfl⟩
    by_cases hA1 : A.card = 1
    · obtain ⟨o, ho⟩ := card_eq_one.mp hA1
      cases o with
      | none =>
        obtain ⟨c, hc⟩ := c2_pair_avail_nonempty hL3 hlin hb3 H T hT_sub c0 p1 p2 hp1T hp2T (hC2 p1 hp1T) (hC2 p2 hp2T)
        have hcR5 := hav_sub_R5 p1 hp1T (mem_inter.mp hc).1
        have hpos : 0 < (A.biUnion listOf).card := card_pos.mpr
          ⟨⟨c, hcR5⟩, mem_biUnion.mpr ⟨none, ho ▸ mem_singleton_self _, mem_filter.mpr ⟨mem_attach _ _, hc⟩⟩⟩
        omega
      | some t =>
        have htT := (mem_erase.mp (mem_erase.mp t.2).2).2
        have ht' : t.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub htT
        have hle := card_le_card (hav_in_U t (ho ▸ mem_singleton_self _))
        rw [H.avail_card_eq_three hlin hb3 t.1 ht'] at hle; omega
    · -- A.card >= 2 => A contains at least one `some t`, so U.card >= 3!
      have hex_some : ∃ t : ↑Rem, some t ∈ A := by
        by_contra hno; push Not at hno
        have hsub : A ⊆ {none} := fun o ho => by
          cases o with
          | none => exact mem_singleton_self none
          | some t => exact absurd ho (hno t)
        have := card_le_card hsub; rw [card_singleton] at this; omega
      obtain ⟨t0, ht0A⟩ := hex_some
      have ht0T := (mem_erase.mp (mem_erase.mp t0.2).2).2
      have ht0' : t0.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht0T
      have hU_ge3 : 3 ≤ U.card := by
        have := card_le_card (hav_in_U t0 ht0A)
        rw [H.avail_card_eq_three hlin hb3 t0.1 ht0'] at this; exact this
      by_contra hlt
      have hU_lt : U.card < A.card := by omega
      have hU_cases : U.card = 3 ∨ U.card = 4 := by omega
      rcases hU_cases with hU3 | hU4
      · -- |U| = 3, |A| >= 4 => at least 3 `some t` in A, all with avail = U => hit = univ \ U => contradicts hnoK3_rem!
        let As := Rem.attach.filter fun t => some t ∈ A
        have hAs_ge3 : 3 ≤ As.card := by
          have hsub : A ⊆ insert none (As.image some) := fun o ho => by
            cases o with
            | none => exact mem_insert_self _ _
            | some t => exact mem_insert_of_mem (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_attach _ _, ho⟩, rfl⟩)
          have := (card_le_card hsub).trans (card_insert_le _ _)
          rw [card_image_of_injective _ (Option.some_injective _)] at this; omega
        have hsub : As.image Subtype.val ⊆ Rem.filter fun t => H.hit t = Finset.univ \ U := by
          intro t ht; obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
          have htT := (mem_erase.mp (mem_erase.mp t'.2).2).2
          have ht' : t'.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub htT
          have heq_av : H.avail t'.1 = U := eq_of_subset_of_card_le (hav_in_U t' (mem_filter.mp ht'A).2)
            (by rw [hU3, H.avail_card_eq_three hlin hb3 t'.1 ht'])
          exact mem_filter.mpr ⟨t'.2, by rw [← heq_av, H1Star.avail, Finset.sdiff_sdiff_eq_self (subset_univ _)]⟩
        have hc := (card_le_card hsub).trans (hnoK3_rem (Finset.univ \ U))
        rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
      · -- |U| = 4, |A| = 5 => A = univ, single c1 ∈ R5 \ U hits all 4 of Rem and >= 1 of {p1, p2} => 5 <= 4!
        have hA5 : A.card = 5 := by omega
        have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A)
          (by rw [card_univ, Fintype.card_option, Fintype.card_coe, hRem4, hA5])
        have hdiff1 : (R5 \ U).card = 1 := by rw [card_sdiff_of_subset hU_sub, hR5_card, hU4]
        obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hdiff1
        have hc1_mem : c1 ∈ R5 \ U := hc1_eq ▸ mem_singleton_self c1
        have hc1_ne : c1 ≠ c0 := (mem_erase.mp (mem_sdiff.mp hc1_mem).1).1
        have hc1_notU : c1 ∉ U := (mem_sdiff.mp hc1_mem).2
        have hRem_hit : ∀ t ∈ Rem, c1 ∈ H.hit t := fun t ht => by
          by_contra hnot
          have hc1av : c1 ∈ H.avail t := mem_sdiff.mpr ⟨mem_univ c1, hnot⟩
          exact hc1_notU (hav_in_U ⟨t, ht⟩ (hAuniv ▸ mem_univ _) hc1av)
        have hp_hit : c1 ∈ H.hit p1 ∨ c1 ∈ H.hit p2 := by
          by_contra hnot; push Not at hnot
          have hc1_inter : c1 ∈ H.avail p1 ∩ H.avail p2 :=
            mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ c1, hnot.1⟩, mem_sdiff.mpr ⟨mem_univ c1, hnot.2⟩⟩
          have hc1R5 := (mem_sdiff.mp hc1_mem).1
          exact hc1_notU (mem_image.mpr ⟨⟨c1, hc1R5⟩,
            mem_biUnion.mpr ⟨none, hAuniv ▸ mem_univ _, mem_filter.mpr ⟨mem_attach _ _, hc1_inter⟩⟩, rfl⟩)
        let p_hit := if c1 ∈ H.hit p1 then p1 else p2
        have hp_hit_mem : p_hit ∈ T ∧ p_hit ∉ Rem ∧ c1 ∈ H.hit p_hit := by
          by_cases h : c1 ∈ H.hit p1
          · simp only [p_hit, if_pos h]; exact ⟨hp1T, fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl, h⟩
          · simp only [p_hit, if_neg h]; exact ⟨hp2T, fun hm => (mem_erase.mp hm).1 rfl, hp_hit.resolve_left h⟩
        have hsub : insert p_hit Rem ⊆
            ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => c0 ∈ H.hit t ∧ c1 ∈ H.hit t := by
          intro t ht
          rcases mem_insert.mp ht with rfl | htR
          · exact mem_filter.mpr ⟨by rw [← hL3]; exact hT_sub hp_hit_mem.1, hC2 p_hit hp_hit_mem.1, hp_hit_mem.2.2⟩
          · have htT := (mem_erase.mp (mem_erase.mp htR).2).2
            exact mem_filter.mpr ⟨by rw [← hL3]; exact hT_sub htT, hC2 t htT, hRem_hit t htR⟩
        have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin hb3 c0 c1 hc1_ne.symm)
        rw [card_insert_of_notMem hp_hit_mem.2.1, hRem4] at hc; omega
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective listOf).mp hhall
  let cp : Fin 6 := (g none).1
  have hcp_ne : cp ≠ c0 := (mem_erase.mp (g none).2).1
  have hcp_av : cp ∈ H.avail p1 ∧ cp ∈ H.avail p2 := mem_inter.mp (mem_filter.mp (hgmem none)).2
  let ffun : ↑Rem → ↑(R5.erase cp) := fun t =>
    ⟨(g (some t)).1, mem_erase.mpr ⟨fun heq => by have h := hginj (Subtype.ext heq); simp at h, (g (some t)).2⟩⟩
  have hfinj : Function.Injective ffun := fun t1 t2 heq => by
    have hval := congrArg Subtype.val heq
    exact Option.some.inj (hginj (Subtype.ext hval))
  have hfbij : Function.Bijective ffun := (Fintype.bijective_iff_injective_and_card ffun).mpr
    ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hRem4, card_erase_of_mem (g none).2, hR5_card]⟩
  exact ⟨p1, p2, cp, Equiv.ofBijective ffun hfbij, hp1T, hp2T, hp12_ne, hdisj, hcp_ne,
    hcp_av.1, hcp_av.2, fun t => (mem_filter.mp (hgmem (some t))).2⟩


end E19H1C2Six


/-
# H1 Case C2 Colorings (|T| = 7) and Closer (`h1_c2_color.lean`)

Surjective 5-coloring for `C2 ∧ ¬ C3, |T| = 7`, exact degree algebra, and top-level `close_of_H1_C2`.
-/

namespace E19H1C2Seven

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H1C2Six
open scoped Classical


/- ### Part 2: Surjective 5-coloring for `C2 ∧ ¬ C3, |T| = 7` -/

/-- Helper: Hall matching for a subset `S ⊆ Ta` of size `k` into `R ⊆ univ.erase c0` of size `k`
for `k = 5` (`R = univ.erase c0`), `k = 4` (`R = (univ.erase c0).erase c1`), or `k = 3` (`R = H.avail b0`). -/
private lemma c2_side_hall_five {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (hTa5 : (T.filter fun t => a ∈ t).card = 5) :
    ∃ f : ↑(T.filter fun t => a ∈ t) ≃ ↑((Finset.univ : Finset (Fin 6)).erase c0),
      ∀ t, (f t).1 ∈ H.avail t.1 := by
  let Ta := T.filter fun t => a ∈ t
  let R5 : Finset (Fin 6) := Finset.univ.erase c0
  have hR5 : R5.card = 5 := by rw [card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  have hc0_Ta : ∀ t ∈ Ta, c0 ∈ H.hit t := fun t ht => mem_image.mpr ⟨a, (mem_filter.mp ht).2,
    H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2⟩
  let listOf : ↑Ta → Finset ↑R5 := fun t => R5.attach.filter fun c => c.1 ∈ H.avail t.1
  have hhall : ∀ A : Finset ↑Ta, A.card ≤ (A.biUnion listOf).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := (A.biUnion listOf).image Subtype.val
    have hU_card : U.card = (A.biUnion listOf).card := card_image_of_injective _ Subtype.val_injective
    have hU_sub : U ⊆ R5 := fun c hc => by obtain ⟨c', _, rfl⟩ := mem_image.mp hc; exact c'.2
    have hU_ge3 : 3 ≤ U.card := by
      have hsub : H.avail t0.1 ⊆ U := fun c hc => by
        have hcR5 : c ∈ R5 := mem_erase.mpr ⟨fun h => (mem_sdiff.mp hc).2 (h ▸ hc0_Ta t0.1 t0.2), mem_univ c⟩
        exact mem_image.mpr ⟨⟨c, hcR5⟩, mem_biUnion.mpr ⟨t0, ht0A, mem_filter.mpr ⟨mem_attach _ _, hc⟩⟩, rfl⟩
      have ht0' : t0.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by
        rw [← hL3, ← hT_def]; exact (mem_filter.mp t0.2).1
      exact (by rw [H.avail_card_eq_three hlin hb3 t0.1 ht0'] : 3 ≤ (H.avail t0.1).card).trans (card_le_card hsub)
    by_contra hlt
    have hU_lt5 : U.card < 5 := by
      have hAle5 : A.card ≤ 5 := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe, hTa5])
      omega
    have hdiff_pos : 0 < (R5 \ U).card := by rw [card_sdiff_of_subset hU_sub, hR5]; omega
    obtain ⟨c1, hc1⟩ := card_pos.mp hdiff_pos
    have hc1R5 := (mem_sdiff.mp hc1).1; have hc1notU := (mem_sdiff.mp hc1).2
    have hsub : A.image Subtype.val ⊆ Ta.filter fun t => c1 ∈ H.hit t := fun t ht => by
      obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
      refine mem_filter.mpr ⟨t'.2, ?_⟩
      by_contra hnot
      exact hc1notU (mem_image.mpr ⟨⟨c1, hc1R5⟩,
        mem_biUnion.mpr ⟨t', ht'A, mem_filter.mpr ⟨mem_attach _ _, mem_sdiff.mpr ⟨mem_univ c1, hnot⟩⟩⟩, rfl⟩)
    have hle := (card_le_card hsub).trans
      (c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_def.subset c0 a ha_mem c1 (mem_erase.mp hc1R5).1)
    rw [card_image_of_injective _ Subtype.val_injective] at hle; omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective listOf).mp hhall
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hTa5, hR5]⟩
  exact ⟨Equiv.ofBijective f hfbij, fun t => (mem_filter.mp (hfmem t)).2⟩

private lemma c2_side_hall_four {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (c0 c1 : Fin 6) (hc1ne : c1 ≠ c0) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (hTa5 : (T.filter fun t => a ∈ t).card = 5)
    (a1 : (Finset (Fin 13))) (ha1 : a1 ∈ T.filter fun t => a ∈ t) :
    ∃ f : ↑((T.filter fun t => a ∈ t).erase a1) ≃ ↑(((Finset.univ : Finset (Fin 6)).erase c0).erase c1),
      ∀ t, (f t).1 ∈ H.avail t.1 := by
  let Ta := T.filter fun t => a ∈ t
  let S := Ta.erase a1
  have hS4 : S.card = 4 := by rw [card_erase_of_mem ha1, hTa5]
  let R4 : Finset (Fin 6) := ((Finset.univ : Finset (Fin 6)).erase c0).erase c1
  have hR4 : R4.card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hc1ne, mem_univ c1⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  have hc0_Ta : ∀ t ∈ Ta, c0 ∈ H.hit t := fun t ht => mem_image.mpr ⟨a, (mem_filter.mp ht).2,
    H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2⟩
  let listOf : ↑S → Finset ↑R4 := fun t => R4.attach.filter fun c => c.1 ∈ H.avail t.1
  have hhall : ∀ A : Finset ↑S, A.card ≤ (A.biUnion listOf).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := (A.biUnion listOf).image Subtype.val
    have hU_card : U.card = (A.biUnion listOf).card := card_image_of_injective _ Subtype.val_injective
    have hU_sub : U ⊆ R4 := fun c hc => by obtain ⟨c', _, rfl⟩ := mem_image.mp hc; exact c'.2
    have hU_ge2 : 2 ≤ U.card := by
      have hsub : (H.avail t0.1).erase c1 ⊆ U := fun c hc => by
        have hcR4 : c ∈ R4 := mem_erase.mpr ⟨(mem_erase.mp hc).1,
          mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_erase.mp hc).2).2 (h ▸ hc0_Ta t0.1 (mem_erase.mp t0.2).2), mem_univ c⟩⟩
        exact mem_image.mpr ⟨⟨c, hcR4⟩, mem_biUnion.mpr ⟨t0, ht0A, mem_filter.mpr ⟨mem_attach _ _, (mem_erase.mp hc).2⟩⟩, rfl⟩
      have ht0' : t0.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by
        rw [← hL3, ← hT_def]; exact (mem_filter.mp (mem_erase.mp t0.2).2).1
      have h3 := H.avail_card_eq_three hlin hb3 t0.1 ht0'
      have hge2 : 2 ≤ ((H.avail t0.1).erase c1).card := by
        by_cases hm : c1 ∈ H.avail t0.1
        · rw [card_erase_of_mem hm, h3]
        · rw [erase_eq_of_notMem hm, h3]; omega
      exact hge2.trans (card_le_card hsub)
    by_contra hlt
    have hAle4 : A.card ≤ 4 := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe, hS4])
    have hdiff_pos : 0 < (R4 \ U).card := by rw [card_sdiff_of_subset hU_sub, hR4]; omega
    obtain ⟨c2, hc2⟩ := card_pos.mp hdiff_pos
    have hc2R4 := (mem_sdiff.mp hc2).1; have hc2notU := (mem_sdiff.mp hc2).2
    have hsub : A.image Subtype.val ⊆ Ta.filter fun t => c2 ∈ H.hit t := fun t ht => by
      obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
      refine mem_filter.mpr ⟨(mem_erase.mp t'.2).2, ?_⟩
      by_contra hnot
      exact hc2notU (mem_image.mpr ⟨⟨c2, hc2R4⟩,
        mem_biUnion.mpr ⟨t', ht'A, mem_filter.mpr ⟨mem_attach _ _, mem_sdiff.mpr ⟨mem_univ c2, hnot⟩⟩⟩, rfl⟩)
    have hle := (card_le_card hsub).trans
      (c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_def.subset c0 a ha_mem c2 (mem_erase.mp (mem_erase.mp hc2R4).2).1)
    rw [card_image_of_injective _ Subtype.val_injective] at hle; omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective listOf).mp hhall
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hS4, hR4]⟩
  exact ⟨Equiv.ofBijective f hfbij, fun t => (mem_filter.mp (hfmem t)).2⟩

private lemma c2_side_hall_three {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (c0 x y : Fin 6) (hxne : x ≠ c0) (hyne : y ≠ c0) (hxy : x ≠ y)
    (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (hTa4 : (T.filter fun t => a ∈ t).card = 4)
    (a1 : (Finset (Fin 13))) (ha1 : a1 ∈ T.filter fun t => a ∈ t)
    (hno_clone : ∀ u ∈ (T.filter fun t => a ∈ t).erase a1, ∀ v ∈ (T.filter fun t => a ∈ t).erase a1,
      u ≠ v → H.hit u = H.hit v → ¬ (H.hit u ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y))) :
    ∃ f : ↑((T.filter fun t => a ∈ t).erase a1) ≃ ↑((((Finset.univ : Finset (Fin 6)).erase c0).erase x).erase y),
      ∀ t, (f t).1 ∈ H.avail t.1 := by
  let Ta := T.filter fun t => a ∈ t
  let S := Ta.erase a1
  have hS3 : S.card = 3 := by rw [card_erase_of_mem ha1, hTa4]
  let R3 : Finset (Fin 6) := (((Finset.univ : Finset (Fin 6)).erase c0).erase x).erase y
  have hR3 : R3.card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_erase.mpr ⟨hyne, mem_univ y⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hxne, mem_univ x⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  have hc0_Ta : ∀ t ∈ Ta, c0 ∈ H.hit t := fun t ht => mem_image.mpr ⟨a, (mem_filter.mp ht).2,
    H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2⟩
  let listOf : ↑S → Finset ↑R3 := fun t => R3.attach.filter fun c => c.1 ∈ H.avail t.1
  have hhall : ∀ A : Finset ↑S, A.card ≤ (A.biUnion listOf).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := (A.biUnion listOf).image Subtype.val
    have hU_card : U.card = (A.biUnion listOf).card := card_image_of_injective _ Subtype.val_injective
    have hU_sub : U ⊆ R3 := fun c hc => by obtain ⟨c', _, rfl⟩ := mem_image.mp hc; exact c'.2
    have hU_ge1 : 1 ≤ U.card := by
      have hsub : ((H.avail t0.1).erase x).erase y ⊆ U := fun c hc => by
        have hcR3 : c ∈ R3 := mem_erase.mpr ⟨(mem_erase.mp hc).1, mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hc).2).1,
          mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hc).2).2).2
            (h ▸ hc0_Ta t0.1 (mem_erase.mp t0.2).2), mem_univ c⟩⟩⟩
        exact mem_image.mpr ⟨⟨c, hcR3⟩, mem_biUnion.mpr ⟨t0, ht0A, mem_filter.mpr ⟨mem_attach _ _,
          (mem_erase.mp (mem_erase.mp hc).2).2⟩⟩, rfl⟩
      have ht0' : t0.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by
        rw [← hL3, ← hT_def]; exact (mem_filter.mp (mem_erase.mp t0.2).2).1
      have h3 := H.avail_card_eq_three hlin hb3 t0.1 ht0'
      have hge1 : 1 ≤ (((H.avail t0.1).erase x).erase y).card := by
        have h1 : 2 ≤ ((H.avail t0.1).erase x).card := by
          by_cases hm : x ∈ H.avail t0.1
          · rw [card_erase_of_mem hm, h3]
          · rw [erase_eq_of_notMem hm, h3]; omega
        by_cases hm : y ∈ (H.avail t0.1).erase x
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      exact hge1.trans (card_le_card hsub)
    by_contra hlt
    have hAle3 : A.card ≤ 3 := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe, hS3])
    by_cases hA3 : A.card = 3
    · have hdiff_pos : 0 < (R3 \ U).card := by rw [card_sdiff_of_subset hU_sub, hR3]; omega
      obtain ⟨c1, hc1⟩ := card_pos.mp hdiff_pos
      have hc1R3 := (mem_sdiff.mp hc1).1; have hc1notU := (mem_sdiff.mp hc1).2
      have hsub : A.image Subtype.val ⊆ Ta.filter fun t => c1 ∈ H.hit t := fun t ht => by
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨(mem_erase.mp t'.2).2, ?_⟩
        by_contra hnot
        exact hc1notU (mem_image.mpr ⟨⟨c1, hc1R3⟩,
          mem_biUnion.mpr ⟨t', ht'A, mem_filter.mpr ⟨mem_attach _ _, mem_sdiff.mpr ⟨mem_univ c1, hnot⟩⟩⟩, rfl⟩)
      have hle := (card_le_card hsub).trans
        (c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_def.subset c0 a ha_mem c1
          (mem_erase.mp (mem_erase.mp (mem_erase.mp hc1R3).2).2).1)
      rw [card_image_of_injective _ Subtype.val_injective] at hle; omega
    · -- A.card = 2, U.card = 1 => both elements of A hit R3 \ U (size 2) AND c0 => identical hit ⊆ insert c0 R3!
      have hA2 : A.card = 2 := by omega
      have hU1 : U.card = 1 := by omega
      obtain ⟨u, v, huv, hAeq⟩ := card_eq_two.mp hA2
      have huA : u ∈ A := hAeq ▸ mem_insert_self u {v}
      have hvA : v ∈ A := hAeq ▸ mem_insert_of_mem (mem_singleton_self v)
      have hhit_eq : ∀ t : ↑S, t ∈ A → H.hit t.1 = insert c0 (R3 \ U) := fun t htA => by
        have hsub : insert c0 (R3 \ U) ⊆ H.hit t.1 := by
          intro c hc
          rcases mem_insert.mp hc with rfl | hcR
          · exact hc0_Ta t.1 (mem_erase.mp t.2).2
          · by_contra hnot
            exact (mem_sdiff.mp hcR).2 (mem_image.mpr ⟨⟨c, (mem_sdiff.mp hcR).1⟩,
              mem_biUnion.mpr ⟨t, htA, mem_filter.mpr ⟨mem_attach _ _, mem_sdiff.mpr ⟨mem_univ c, hnot⟩⟩⟩, rfl⟩)
        have hcard3 : (insert c0 (R3 \ U)).card = 3 := by
          have hc0not : c0 ∉ R3 \ U := fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_sdiff.mp h).1).2).2).1 rfl
          rw [card_insert_of_notMem hc0not, card_sdiff_of_subset hU_sub, hR3, hU1]
        have ht' : t.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by
          rw [← hL3, ← hT_def]; exact (mem_filter.mp (mem_erase.mp t.2).2).1
        exact (eq_of_subset_of_card_le hsub (by rw [H.hit_card_eq_three hlin hb3 t.1 ht', hcard3])).symm
      exact hno_clone u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h))
        ((hhit_eq u huA).trans (hhit_eq v hvA).symm)
        (by rw [hhit_eq u huA]; exact insert_subset_insert c0 sdiff_subset)
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective listOf).mp hhall
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hS3, hR3]⟩
  exact ⟨Equiv.ofBijective f hfbij, fun t => (mem_filter.mp (hfmem t)).2⟩

set_option maxHeartbeats 800000 in
/-- Core `4+3` pigeonhole witness lemma for `C2 ∧ ¬ C3, |T| = 7`. -/
private lemma c2_seven_pigeon43_witness {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 3)
    (a b : Fin 13) (hab : a ≠ b) (hst_eq : (H.starTri c0).erase H.v0 = {a, b})
    (hTa4 : (T.filter fun t => a ∈ t).card = 4)
    (hTb3 : (T.filter fun t => b ∈ t).card = 3) :
    ∃ (b0 b1 b2 : (Finset (Fin 13))) (x y : Fin 6) (a1 : (Finset (Fin 13))),
      b0 ∈ T.filter (fun t => b ∈ t) ∧ b1 ∈ T.filter (fun t => b ∈ t) ∧ b2 ∈ T.filter (fun t => b ∈ t) ∧
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      H.hit b0 = {c0, x, y} ∧ x ≠ c0 ∧ y ≠ c0 ∧ x ≠ y ∧
      x ∈ H.avail b1 ∧ y ∈ H.avail b2 ∧
      a1 ∈ T.filter (fun t => a ∈ t) ∧ Disjoint a1 b1 ∧ x ∈ H.avail a1 ∧
      ∀ u ∈ (T.filter fun t => a ∈ t).erase a1, ∀ v ∈ (T.filter fun t => a ∈ t).erase a1,
        u ≠ v → H.hit u = H.hit v → ¬ (H.hit u ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y)) := by
  let Ta := T.filter fun t => a ∈ t
  let Tb := T.filter fun t => b ∈ t
  change Ta.card = 4 at hTa4
  change Tb.card = 3 at hTb3
  have ha_mem : a ∈ (H.starTri c0).erase H.v0 := hst_eq ▸ mem_insert_self a {b}
  have hb_mem : b ∈ (H.starTri c0).erase H.v0 := hst_eq ▸ mem_insert_of_mem (mem_singleton_self b)
  have hpart : ∀ t ∈ T, (a ∈ t ∧ b ∉ t) ∨ (b ∈ t ∧ a ∉ t) := fun t ht => by
    have htL : t ∈ L := by have h := ht; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
    have hv0 : H.v0 ∉ t := by have h := ht; rw [hT_def, mem_filter] at h; exact h.2
    exact c2_hit_mem_pair H hlin c0 a b hab hst_eq t htL hv0 (hC2 t ht)
  have hnotboth_a : ∀ t ∈ T, a ∈ t → b ∉ t := fun t ht ha => (hpart t ht).elim And.right (fun h => absurd ha h.2)
  have hnotboth_b : ∀ t ∈ T, b ∈ t → a ∉ t := fun t ht hb => (hpart t ht).elim (fun h => absurd hb h.2) And.right
  have hhit_pair : ∀ t ∈ T, ∃ x y : Fin 6, x ≠ y ∧ x ≠ c0 ∧ y ≠ c0 ∧ H.hit t = {c0, x, y} := fun t ht => by
    have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht
    have h2 : ((H.hit t).erase c0).card = 2 := by
      rw [card_erase_of_mem (hC2 t ht), H.hit_card_eq_three hlin hb3 t ht']
    obtain ⟨x, y, hxy, heq⟩ := card_eq_two.mp h2
    have hx := mem_erase.mp (heq ▸ mem_insert_self x {y})
    have hy := mem_erase.mp (heq ▸ mem_insert_of_mem (mem_singleton_self y))
    refine ⟨x, y, hxy, hx.1, hy.1, ?_⟩
    rw [← insert_erase (hC2 t ht), heq]
  have hdeg_a_le2 : ∀ c : Fin 6, c ≠ c0 → (Ta.filter fun t => c ∈ H.hit t).card ≤ 2 :=
    fun c hc => c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_def.subset c0 a ha_mem c hc
  have hdeg_b_le2 : ∀ c : Fin 6, c ≠ c0 → (Tb.filter fun t => c ∈ H.hit t).card ≤ 2 :=
    fun c hc => c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_def.subset c0 b hb_mem c hc
  have hdisj_ab : Disjoint Ta Tb := disjoint_left.mpr fun t h1 h2 =>
    hnotboth_a t (mem_filter.mp h1).1 (mem_filter.mp h1).2 (mem_filter.mp h2).2
  -- Helper: given a 2-clone {u1, u2} ⊆ Ta (hit = S), NO other triple in Ta hits any color in S.erase c0!
  have hclone_a_excl : ∀ u1 ∈ Ta, ∀ u2 ∈ Ta, u1 ≠ u2 → H.hit u1 = H.hit u2 →
      ∀ t ∈ Ta, t ≠ u1 → t ≠ u2 → ∀ c ∈ (H.hit u1).erase c0, c ∉ H.hit t := by
    intro u1 hu1 u2 hu2 hne12 hh12 t ht hnt1 hnt2 c hc hct
    have hsub : ({u1, u2, t} : Finset (Finset (Fin 13))) ⊆ Ta.filter fun s => c ∈ H.hit s :=
      insert_subset (mem_filter.mpr ⟨hu1, (mem_erase.mp hc).2⟩)
        (insert_subset (mem_filter.mpr ⟨hu2, hh12 ▸ (mem_erase.mp hc).2⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht, hct⟩)))
    have h3 : ({u1, u2, t} : Finset (Finset (Fin 13))).card = 3 := by
      rw [card_insert_of_notMem (by simp [hne12, hnt1.symm]), card_pair hnt2.symm]
    have hle := (card_le_card hsub).trans (hdeg_a_le2 c (mem_erase.mp hc).1)
    omega
  -- Helper: if 2-clone {u1, u2} ⊆ Ta has H.hit u1 ⊆ insert c0 R3 and tb ∈ Tb has H.hit tb ≠ H.hit u1,
  -- then one of u1, u2 is disjoint from tb, has x ∈ avail, and Ta.erase a1 has NO 2-clone in insert c0 R3!
  have hpick_from_clone : ∀ (b0 b1 b2 : (Finset (Fin 13))) (x y : Fin 6),
      b0 ∈ Tb → b1 ∈ Tb → b2 ∈ Tb → b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 →
      H.hit b0 = {c0, x, y} → x ≠ c0 → y ≠ c0 → x ≠ y →
      x ∈ H.avail b1 → y ∈ H.avail b2 →
      ∀ u1 ∈ Ta, ∀ u2 ∈ Ta, u1 ≠ u2 → H.hit u1 = H.hit u2 →
      H.hit u1 ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y) →
      H.hit b1 ≠ H.hit u1 →
      ∃ a1 ∈ Ta, Disjoint a1 b1 ∧ x ∈ H.avail a1 ∧
        ∀ u ∈ Ta.erase a1, ∀ v ∈ Ta.erase a1, u ≠ v → H.hit u = H.hit v →
          ¬ (H.hit u ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y)) := by
    intro b0 b1 b2 x y hb0 hb1 hb2 h01 h02 h12 hh0 hxne hyne hxy hxb1 hyb2 u1 hu1 u2 hu2 hne12 hh12 hsub1 hne_b1
    have hb1T := (mem_filter.mp hb1).1; have hbb1 := (mem_filter.mp hb1).2
    have hdisj12 := c2_clone2_inter_le1 hL3 hlin hb3 H T hT_def.subset c0 a b ha_mem hb_mem hab hnotboth_a
      u1 u2 b1 (mem_filter.mp hu1).1 (mem_filter.mp hu2).1 hb1T
      (mem_filter.mp hu1).2 (mem_filter.mp hu2).2 hbb1 (hnotboth_b b1 hb1T hbb1) hne12 hh12 hne_b1
    -- For whichever a1 ∈ {u1, u2} is disjoint from b1:
    have hcheck : ∀ a1 ∈ ({u1, u2} : Finset (Finset (Fin 13))), Disjoint a1 b1 →
        a1 ∈ Ta ∧ Disjoint a1 b1 ∧ x ∈ H.avail a1 ∧
        ∀ u ∈ Ta.erase a1, ∀ v ∈ Ta.erase a1, u ≠ v → H.hit u = H.hit v →
          ¬ (H.hit u ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y)) := by
      intro a1 ha1 hd
      have ha1_hit : H.hit a1 = H.hit u1 := by
        rcases mem_insert.mp ha1 with rfl | h2
        · rfl
        · rw [mem_singleton.mp h2]; exact hh12.symm
      have ha1_Ta : a1 ∈ Ta := by rcases mem_insert.mp ha1 with rfl | h2; exact hu1; rw [mem_singleton.mp h2]; exact hu2
      have hxa1 : x ∈ H.avail a1 := mem_sdiff.mpr ⟨mem_univ x, fun hm => by
        have hm' := hsub1 (ha1_hit ▸ hm)
        simp only [mem_insert, mem_erase, mem_univ, and_true] at hm'
        rcases hm' with rfl | ⟨_, hnx, _⟩
        · exact hxne rfl
        · exact hnx rfl⟩
      refine ⟨ha1_Ta, hd, hxa1, fun u hu v hv huv hhuv hsub_u => ?_⟩
      -- u, v ∈ Ta.erase a1 with H.hit u = H.hit v ⊆ insert c0 R3:
      -- Cannot both be in {u1, u2} (since a1 ∈ {u1, u2} was erased!).
      -- So at least one (say w) is NOT in {u1, u2}, hence H.hit w is disjoint from (H.hit u1).erase c0 (2 colors in R3),
      -- leaving only 1 color in R3, impossible since |(H.hit w).erase c0| = 2!
      have hex_out : ∃ w ∈ Ta, w ≠ u1 ∧ w ≠ u2 ∧ H.hit w = H.hit u := by
        by_cases h1 : u ≠ u1 ∧ u ≠ u2
        · exact ⟨u, (mem_erase.mp hu).2, h1.1, h1.2, rfl⟩
        · have hv_out : v ≠ u1 ∧ v ≠ u2 := by
            rcases mem_insert.mp ha1 with rfl | ha1_u2
            · have hu_u2 : u = u2 := by
                have := (mem_erase.mp hu).1; push Not at h1; exact h1 this
              exact ⟨(mem_erase.mp hv).1, fun h => huv (hu_u2.trans h.symm)⟩
            · rw [mem_singleton.mp ha1_u2] at hu hv
              have hu_u1 : u = u1 := by
                have := (mem_erase.mp hu).1; by_contra h; exact h1 ⟨h, this⟩
              exact ⟨fun h => huv (hu_u1.trans h.symm), (mem_erase.mp hv).1⟩
          exact ⟨v, (mem_erase.mp hv).2, hv_out.1, hv_out.2, hhuv.symm⟩
      obtain ⟨w, hwTa, hwn1, hwn2, hhw⟩ := hex_out
      have hw_disj : Disjoint ((H.hit w).erase c0) ((H.hit u1).erase c0) :=
        disjoint_left.mpr fun c hc1 hc2 => hclone_a_excl u1 hu1 u2 hu2 hne12 hh12 w hwTa hwn1 hwn2 c hc2 (mem_erase.mp hc1).2
      have hsub_R3 : ((H.hit w).erase c0) ∪ ((H.hit u1).erase c0) ⊆
          (((Finset.univ : Finset (Fin 6)).erase c0).erase x).erase y := by
        intro c hc
        rcases mem_union.mp hc with h1 | h2
        · have hm := hsub_u (hhw ▸ (mem_erase.mp h1).2)
          exact (mem_insert.mp hm).resolve_left (mem_erase.mp h1).1
        · have hm := hsub1 (mem_erase.mp h2).2
          exact (mem_insert.mp hm).resolve_left (mem_erase.mp h2).1
      have hwT := (mem_filter.mp hwTa).1; have hu1T := (mem_filter.mp hu1).1
      have hw' : w ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hwT
      have hu1' : u1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hu1T
      have h4 : (((H.hit w).erase c0) ∪ ((H.hit u1).erase c0)).card = 4 := by
        rw [card_union_of_disjoint hw_disj, card_erase_of_mem (hC2 w hwT), card_erase_of_mem (hC2 u1 hu1T),
          H.hit_card_eq_three hlin hb3 w hw', H.hit_card_eq_three hlin hb3 u1 hu1']
      have hR3 : ((((Finset.univ : Finset (Fin 6)).erase c0).erase x).erase y).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_erase.mpr ⟨hyne, mem_univ y⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hxne, mem_univ x⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
      have := card_le_card hsub_R3; omega
    rcases hdisj12 with hd1 | hd2
    · exact ⟨u1, hcheck u1 (mem_insert_self _ _) hd1⟩
    · exact ⟨u2, hcheck u2 (mem_insert_of_mem (mem_singleton_self _)) hd2⟩
  -- Helper: if NO 2-clone in Ta lies inside insert c0 R3 and deg_a(x) <= 1, done in 5 lines!
  have hdeg1_win : ∀ (b0 b1 b2 : (Finset (Fin 13))) (x y : Fin 6),
      b0 ∈ Tb → b1 ∈ Tb → b2 ∈ Tb → b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 →
      H.hit b0 = {c0, x, y} → x ≠ c0 → y ≠ c0 → x ≠ y →
      x ∈ H.avail b1 → y ∈ H.avail b2 →
      (Ta.filter fun t => x ∈ H.hit t).card ≤ 1 →
      (∀ u ∈ Ta, ∀ v ∈ Ta, u ≠ v → H.hit u = H.hit v →
        ¬ (H.hit u ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y))) →
      ∃ a1 ∈ Ta, Disjoint a1 b1 ∧ x ∈ H.avail a1 ∧
        ∀ u ∈ Ta.erase a1, ∀ v ∈ Ta.erase a1, u ≠ v → H.hit u = H.hit v →
          ¬ (H.hit u ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y)) := by
    intro b0 b1 b2 x y hb0 hb1 hb2 h01 h02 h12 hh0 hxne hyne hxy hxb1 hyb2 hdx1 hnoc
    have hb1T := (mem_filter.mp hb1).1; have hbb1 := (mem_filter.mp hb1).2
    have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a b1 hb1T hbb1 (hnotboth_b b1 hb1T hbb1)
    change (Ta.filter fun ta => (ta ∩ b1).Nonempty).card ≤ 2 at hinter
    have hAx_ge3 : 3 ≤ (Ta.filter fun t => x ∈ H.avail t).card := by
      have hsp : (Ta \ (Ta.filter fun t => x ∈ H.hit t)).card =
          Ta.card - (Ta.filter fun t => x ∈ H.hit t).card := card_sdiff_of_subset (filter_subset _ _)
      have heq : Ta \ (Ta.filter fun t => x ∈ H.hit t) = Ta.filter fun t => x ∈ H.avail t := by
        ext t; simp only [mem_sdiff, mem_filter, not_and, H1Star.avail, mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
      rw [heq, hTa4] at hsp
      omega
    have hpos : 0 < ((Ta.filter fun t => x ∈ H.avail t).filter fun t => Disjoint t b1).card := by
      have hsp : ((Ta.filter fun t => x ∈ H.avail t) \ ((Ta.filter fun t => x ∈ H.avail t).filter fun t => (t ∩ b1).Nonempty)).card =
          (Ta.filter fun t => x ∈ H.avail t).card - ((Ta.filter fun t => x ∈ H.avail t).filter fun t => (t ∩ b1).Nonempty).card :=
        card_sdiff_of_subset (filter_subset _ _)
      have heq : (Ta.filter fun t => x ∈ H.avail t) \ ((Ta.filter fun t => x ∈ H.avail t).filter fun t => (t ∩ b1).Nonempty) =
          (Ta.filter fun t => x ∈ H.avail t).filter fun t => Disjoint t b1 := by
        ext t; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
      rw [heq] at hsp
      have hle2 : ((Ta.filter fun t => x ∈ H.avail t).filter fun t => (t ∩ b1).Nonempty).card ≤ 2 :=
        (card_le_card fun t ht => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1, (mem_filter.mp ht).2⟩).trans hinter
      omega
    obtain ⟨a1, ha1⟩ := card_pos.mp hpos
    exact ⟨a1, (mem_filter.mp (mem_filter.mp ha1).1).1, (mem_filter.mp ha1).2,
      (mem_filter.mp (mem_filter.mp ha1).1).2,
      fun u hu v hv huv hh => hnoc u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv hh⟩
  -- Split on whether Tb has a 2-clone!
  by_cases hTb_clone : ∃ b1 ∈ Tb, ∃ b2 ∈ Tb, b1 ≠ b2 ∧ H.hit b1 = H.hit b2
  · -- Case T1: Tb has a 2-clone {b1, b2} and a 3rd triple b0 with H.hit b0 = {c0, x, y} disjoint from H.hit b1 \ {c0}!
    obtain ⟨b1, hb1, b2, hb2, hb12, hh12⟩ := hTb_clone
    have hrem1 : ((Tb.erase b1).erase b2).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb2⟩), card_erase_of_mem hb1, hTb3]
    obtain ⟨b0, hb0_eq⟩ := card_eq_one.mp hrem1
    have hb0_mem : b0 ∈ (Tb.erase b1).erase b2 := hb0_eq ▸ mem_singleton_self b0
    have hb02 : b0 ≠ b2 := (mem_erase.mp hb0_mem).1
    have hb01 : b0 ≠ b1 := (mem_erase.mp (mem_erase.mp hb0_mem).2).1
    have hb0 : b0 ∈ Tb := (mem_erase.mp (mem_erase.mp hb0_mem).2).2
    obtain ⟨x, y, hxy, hxne, hyne, hh0⟩ := hhit_pair b0 (mem_filter.mp hb0).1
    -- Neither x nor y can be in H.hit b1 (else c hits b0, b1, b2 => deg_b(c) = 3 <= 2!)
    have hdisj_xy : x ∈ H.avail b1 ∧ y ∈ H.avail b1 ∧ x ∈ H.avail b2 ∧ y ∈ H.avail b2 := by
      have hnot : ∀ c ∈ ({x, y} : Finset (Fin 6)), c ∉ H.hit b1 := fun c hc hcb1 => by
        have hc0 : c ≠ c0 := by rcases mem_insert.mp hc with rfl | h2; exact hxne; rw [mem_singleton.mp h2]; exact hyne
        have hcb0 : c ∈ H.hit b0 := by rw [hh0]; exact mem_insert_of_mem hc
        have hsub : ({b0, b1, b2} : Finset (Finset (Fin 13))) ⊆ Tb.filter fun t => c ∈ H.hit t :=
          insert_subset (mem_filter.mpr ⟨hb0, hcb0⟩)
            (insert_subset (mem_filter.mpr ⟨hb1, hcb1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb2, hh12 ▸ hcb1⟩)))
        have h3 : ({b0, b1, b2} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hb01, hb02]), card_pair hb12]
        have := (card_le_card hsub).trans (hdeg_b_le2 c hc0); omega
      refine ⟨mem_sdiff.mpr ⟨mem_univ x, hnot x (mem_insert_self _ _)⟩,
        mem_sdiff.mpr ⟨mem_univ y, hnot y (mem_insert_of_mem (mem_singleton_self _))⟩,
        mem_sdiff.mpr ⟨mem_univ x, fun h => hnot x (mem_insert_self _ _) (hh12 ▸ h)⟩,
        mem_sdiff.mpr ⟨mem_univ y, fun h => hnot y (mem_insert_of_mem (mem_singleton_self _)) (hh12 ▸ h)⟩⟩
    by_cases hTa_c : ∃ u1 ∈ Ta, ∃ u2 ∈ Ta, u1 ≠ u2 ∧ H.hit u1 = H.hit u2 ∧
        H.hit u1 ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y)
    · obtain ⟨u1, hu1, u2, hu2, hne12, hhu12, hsub1⟩ := hTa_c
      have hne_b1 : H.hit b1 ≠ H.hit u1 := fun heq => by
        -- {b1, b2, u1, u2} would be 4 triples with identical hit = H.hit u1 => contradicts hnoC3!
        have hsub4 : ({b1, b2, u1, u2} : Finset (Finset (Fin 13))) ⊆ T.filter fun t => H.hit t = H.hit u1 :=
          insert_subset (mem_filter.mpr ⟨(mem_filter.mp hb1).1, heq⟩)
            (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hb2).1, hh12.symm.trans heq⟩)
              (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hu1).1, rfl⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hu2).1, hhu12.symm⟩))))
        have h4 : ({b1, b2, u1, u2} : Finset (Finset (Fin 13))).card = 4 := by
          have hb1u1 : b1 ≠ u1 := fun h => disjoint_left.mp hdisj_ab hu1 (h ▸ hb1)
          have hb1u2 : b1 ≠ u2 := fun h => disjoint_left.mp hdisj_ab hu2 (h ▸ hb1)
          have hb2u1 : b2 ≠ u1 := fun h => disjoint_left.mp hdisj_ab hu1 (h ▸ hb2)
          have hb2u2 : b2 ≠ u2 := fun h => disjoint_left.mp hdisj_ab hu2 (h ▸ hb2)
          rw [card_insert_of_notMem (by simp [hb12, hb1u1, hb1u2]),
            card_insert_of_notMem (by simp [hb2u1, hb2u2]), card_pair hne12]
        have := (card_le_card hsub4).trans (hnoC3 (H.hit u1)); omega
      obtain ⟨a1, ha1, hd, hxa1, hnc⟩ := hpick_from_clone b0 b1 b2 x y hb0 hb1 hb2 hb01 hb02 hb12
        hh0 hxne hyne hxy hdisj_xy.1 hdisj_xy.2.2.2 u1 hu1 u2 hu2 hne12 hhu12 hsub1 hne_b1
      exact ⟨b0, b1, b2, x, y, a1, hb0, hb1, hb2, hb01, hb02, hb12, hh0, hxne, hyne, hxy,
        hdisj_xy.1, hdisj_xy.2.2.2, ha1, hd, hxa1, hnc⟩
    · -- No 2-clone of Ta inside insert c0 R3! At least one of b1, b2 has a disjoint a1 ∈ A_x!
      push Not at hTa_c
      let Ax := Ta.filter fun t => x ∈ H.avail t
      have hAx_ge2 : 2 ≤ Ax.card := by
        have hsp : (Ta \ (Ta.filter fun t => x ∈ H.hit t)).card =
            Ta.card - (Ta.filter fun t => x ∈ H.hit t).card := card_sdiff_of_subset (filter_subset _ _)
        have heq : Ta \ (Ta.filter fun t => x ∈ H.hit t) = Ax := by
          ext t; simp only [mem_sdiff, mem_filter, not_and, Ax, H1Star.avail, mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
        rw [heq, hTa4] at hsp
        have hle := hdeg_a_le2 x hxne
        omega
      by_cases hex1 : ∃ a1 ∈ Ax, Disjoint a1 b1
      · obtain ⟨a1, ha1, hd⟩ := hex1
        exact ⟨b0, b1, b2, x, y, a1, hb0, hb1, hb2, hb01, hb02, hb12, hh0, hxne, hyne, hxy,
          hdisj_xy.1, hdisj_xy.2.2.2, (mem_filter.mp ha1).1, hd, (mem_filter.mp ha1).2,
          fun u hu v hv huv hh => hTa_c u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv hh⟩
      · by_cases hex2 : ∃ a1 ∈ Ax, Disjoint a1 b2
        · obtain ⟨a1, ha1, hd⟩ := hex2
          exact ⟨b0, b2, b1, x, y, a1, hb0, hb2, hb1, hb02, hb01, hb12.symm, hh0, hxne, hyne, hxy,
            hdisj_xy.2.2.1, hdisj_xy.2.1, (mem_filter.mp ha1).1, hd, (mem_filter.mp ha1).2,
            fun u hu v hv huv hh => hTa_c u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv hh⟩
        · -- Both b1 and b2 intersect ALL of Ax => |Ax| = 2, and Ax ∪ {b1, b2} is a 4-clone (C3)!
          exfalso
          push Not at hex1 hex2
          have hb1T := (mem_filter.mp hb1).1; have hbb1 := (mem_filter.mp hb1).2
          have hb2T := (mem_filter.mp hb2).1; have hbb2 := (mem_filter.mp hb2).2
          have hAx_le2 : Ax.card ≤ 2 :=
            (card_le_card fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, not_disjoint_iff_nonempty_inter.mp (hex1 t ht)⟩).trans
              (c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a b1 hb1T hbb1 (hnotboth_b b1 hb1T hbb1))
          have hAx2 : Ax.card = 2 := by omega
          obtain ⟨u1, u2, hne12, hAx_eq⟩ := card_eq_two.mp hAx2
          have hu1 : u1 ∈ Ax := hAx_eq ▸ mem_insert_self u1 {u2}
          have hu2 : u2 ∈ Ax := hAx_eq ▸ mem_insert_of_mem (mem_singleton_self u2)
          -- Every u ∈ Ax intersects BOTH b1 (outside a,b) and b2 (outside a,b), which are disjoint outside b!
          -- So u.erase a consists of 1 vertex from b1.erase b and 1 vertex from b2.erase b, hence H.hit u = H.hit b1!
          have hhit_eq_b1 : ∀ u ∈ Ax, H.hit u = H.hit b1 := fun u hu => by
            obtain ⟨z1, hz1⟩ := not_disjoint_iff.mp (hex1 u hu)
            obtain ⟨z2, hz2⟩ := not_disjoint_iff.mp (hex2 u hu)
            have hz1u := hz1.1; have hz1b1 := hz1.2
            have hz2u := hz2.1; have hz2b2 := hz2.2
            have huT := (mem_filter.mp (mem_filter.mp hu).1).1
            have hau := (mem_filter.mp (mem_filter.mp hu).1).2
            have hz1_nea : z1 ≠ a := fun h => hnotboth_b b1 hb1T hbb1 (h ▸ hz1b1)
            have hz2_nea : z2 ≠ a := fun h => hnotboth_b b2 hb2T hbb2 (h ▸ hz2b2)
            have hz1_neb : z1 ≠ b := fun h => hnotboth_a u huT hau (h ▸ hz1u)
            have hz2_neb : z2 ≠ b := fun h => hnotboth_a u huT hau (h ▸ hz2u)
            have hb1L : b1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hb1T; exact hb1T.1.1
            have hb2L : b2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hb2T; exact hb2T.1.1
            have hdisj_b12 := c2_side_disj_erase hlin b b1 b2 hb1L hb2L hb12 hbb1 hbb2
            have hz12 : z1 ≠ z2 := fun h => disjoint_left.mp hdisj_b12
              (mem_erase.mpr ⟨hz1_neb, hz1b1⟩) (h ▸ mem_erase.mpr ⟨hz2_neb, hz2b2⟩)
            have hu3 : u.card = 3 := by
              have h' := huT; rw [hT_def, hL3, mem_filter, mem_filter] at h'; have := hb3 u h'.1.1; omega
            have hu_eq : u = {a, z1, z2} := (eq_of_subset_of_card_le
              (insert_subset hau (insert_subset hz1u (singleton_subset_iff.mpr hz2u)))
              (by rw [card_insert_of_notMem (by simp [hz1_nea.symm, hz2_nea.symm]), card_pair hz12, hu3])).symm
            have hsub : H.hit u ⊆ H.hit b1 := fun c hc => by
              obtain ⟨z, hzu, rfl⟩ := mem_image.mp hc
              rw [hu_eq, mem_insert, mem_insert, mem_singleton] at hzu
              rcases hzu with hza | hzz1 | hzz2
              · rw [hza]
                have hca := H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2
                have hcb := H.hcol_unique b (mem_erase.mp hb_mem).1 c0 (mem_erase.mp hb_mem).2
                rw [hca, ← hcb]; exact mem_image_of_mem H.colOf hbb1
              · rw [hzz1]; exact mem_image_of_mem H.colOf hz1b1
              · rw [hzz2, hh12]; exact mem_image_of_mem H.colOf hz2b2
            have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
            have hb1' : b1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb1T
            exact eq_of_subset_of_card_le hsub (by rw [H.hit_card_eq_three hlin hb3 u hu', H.hit_card_eq_three hlin hb3 b1 hb1'])
          have hsub4 : ({b1, b2, u1, u2} : Finset (Finset (Fin 13))) ⊆ T.filter fun t => H.hit t = H.hit b1 :=
            insert_subset (mem_filter.mpr ⟨hb1T, rfl⟩)
              (insert_subset (mem_filter.mpr ⟨hb2T, hh12.symm⟩)
                (insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu1).1).1, hhit_eq_b1 u1 hu1⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu2).1).1, hhit_eq_b1 u2 hu2⟩))))
          have hb1u1 : b1 ≠ u1 := fun h => disjoint_left.mp hdisj_ab (mem_filter.mp hu1).1 (h ▸ hb1)
          have hb1u2 : b1 ≠ u2 := fun h => disjoint_left.mp hdisj_ab (mem_filter.mp hu2).1 (h ▸ hb1)
          have hb2u1 : b2 ≠ u1 := fun h => disjoint_left.mp hdisj_ab (mem_filter.mp hu1).1 (h ▸ hb2)
          have hb2u2 : b2 ≠ u2 := fun h => disjoint_left.mp hdisj_ab (mem_filter.mp hu2).1 (h ▸ hb2)
          have h4 : ({b1, b2, u1, u2} : Finset (Finset (Fin 13))).card = 4 := by
            rw [card_insert_of_notMem (by simp [hb12, hb1u1, hb1u2]),
              card_insert_of_notMem (by simp [hb2u1, hb2u2]), card_pair hne12]
          have := (card_le_card hsub4).trans (hnoC3 (H.hit b1)); omega
  · -- Case T2: Tb has NO 2-clone! (All 3 triples of Tb have pairwise distinct hit!)
    push Not at hTb_clone
    -- Helper: for ANY b0 ∈ Tb with H.hit b0 = {c0, x, y}, there exist b1 ≠ b2 in Tb.erase b0 with x ∈ av(b1), y ∈ av(b2)!
    have hassign_b : ∀ b0 ∈ Tb, ∀ x y : Fin 6, x ≠ c0 → y ≠ c0 → x ≠ y → H.hit b0 = {c0, x, y} →
        ∃ b1 ∈ Tb, ∃ b2 ∈ Tb, b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧ x ∈ H.avail b1 ∧ y ∈ H.avail b2 := by
      intro b0 hb0 x y hxne hyne hxy hh0
      have h2 : (Tb.erase b0).card = 2 := by rw [card_erase_of_mem hb0, hTb3]
      obtain ⟨p, q, hpq, hpeq⟩ := card_eq_two.mp h2
      have hp : p ∈ Tb.erase b0 := hpeq ▸ mem_insert_self p {q}
      have hq : q ∈ Tb.erase b0 := hpeq ▸ mem_insert_of_mem (mem_singleton_self q)
      have hpTb := (mem_erase.mp hp).2; have hqTb := (mem_erase.mp hq).2
      have h0p := (mem_erase.mp hp).1.symm; have h0q := (mem_erase.mp hq).1.symm
      -- Neither x nor y can be hit by BOTH p and q (else deg_b = 3 > 2)!
      have hnot_both_x : ¬ (x ∈ H.hit p ∧ x ∈ H.hit q) := fun ⟨h1, h2⟩ => by
        have hsub : ({b0, p, q} : Finset (Finset (Fin 13))) ⊆ Tb.filter fun t => x ∈ H.hit t :=
          insert_subset (mem_filter.mpr ⟨hb0, by rw [hh0]; simp⟩)
            (insert_subset (mem_filter.mpr ⟨hpTb, h1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hqTb, h2⟩)))
        have h3 : ({b0, p, q} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [h0p, h0q]), card_pair hpq]
        have := (card_le_card hsub).trans (hdeg_b_le2 x hxne); omega
      have hnot_both_y : ¬ (y ∈ H.hit p ∧ y ∈ H.hit q) := fun ⟨h1, h2⟩ => by
        have hsub : ({b0, p, q} : Finset (Finset (Fin 13))) ⊆ Tb.filter fun t => y ∈ H.hit t :=
          insert_subset (mem_filter.mpr ⟨hb0, by rw [hh0]; simp⟩)
            (insert_subset (mem_filter.mpr ⟨hpTb, h1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hqTb, h2⟩)))
        have h3 : ({b0, p, q} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [h0p, h0q]), card_pair hpq]
        have := (card_le_card hsub).trans (hdeg_b_le2 y hyne); omega
      -- Also neither p nor q can hit BOTH x and y (else H.hit p = {c0, x, y} = H.hit b0, contradicting hTb_clone)!
      have hnot_p_xy : ¬ (x ∈ H.hit p ∧ y ∈ H.hit p) := fun ⟨h1, h2⟩ => by
        have hpT := (mem_filter.mp hpTb).1
        have hsub : {c0, x, y} ⊆ H.hit p :=
          insert_subset (hC2 p hpT) (insert_subset h1 (singleton_subset_iff.mpr h2))
        have hp' : p ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hpT
        have h3 : ({c0, x, y} : Finset (Fin 6)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hxne.symm, hyne.symm]), card_pair hxy]
        exact hTb_clone b0 hb0 p hpTb h0p (hh0.trans (eq_of_subset_of_card_le hsub
          (by rw [H.hit_card_eq_three hlin hb3 p hp', h3])))
      have hnot_q_xy : ¬ (x ∈ H.hit q ∧ y ∈ H.hit q) := fun ⟨h1, h2⟩ => by
        have hqT := (mem_filter.mp hqTb).1
        have hsub : {c0, x, y} ⊆ H.hit q :=
          insert_subset (hC2 q hqT) (insert_subset h1 (singleton_subset_iff.mpr h2))
        have hq' : q ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hqT
        have h3 : ({c0, x, y} : Finset (Fin 6)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hxne.symm, hyne.symm]), card_pair hxy]
        exact hTb_clone b0 hb0 q hqTb h0q (hh0.trans (eq_of_subset_of_card_le hsub
          (by rw [H.hit_card_eq_three hlin hb3 q hq', h3])))
      by_cases hxp : x ∈ H.hit p
      · have hxq : x ∉ H.hit q := fun h => hnot_both_x ⟨hxp, h⟩
        have hyp : y ∉ H.hit p := fun h => hnot_p_xy ⟨hxp, h⟩
        exact ⟨q, hqTb, p, hpTb, h0q, h0p, hpq.symm, mem_sdiff.mpr ⟨mem_univ x, hxq⟩, mem_sdiff.mpr ⟨mem_univ y, hyp⟩⟩
      · by_cases hyq : y ∈ H.hit q
        · have hyp : y ∉ H.hit p := fun h => hnot_both_y ⟨h, hyq⟩
          have hxq : x ∉ H.hit q := fun h => hnot_q_xy ⟨h, hyq⟩
          exact ⟨q, hqTb, p, hpTb, h0q, h0p, hpq.symm, mem_sdiff.mpr ⟨mem_univ x, hxq⟩, mem_sdiff.mpr ⟨mem_univ y, hyp⟩⟩
        · exact ⟨p, hpTb, q, hqTb, h0p, h0q, hpq, mem_sdiff.mpr ⟨mem_univ x, hxp⟩, mem_sdiff.mpr ⟨mem_univ y, hyq⟩⟩
    -- Helper: if ANY b0 ∈ Tb has a 2-clone {u1, u2} ⊆ Ta inside insert c0 (H.avail b0), we win immediately!
    have hwin_if_clone_in_R3 : ∀ b0 ∈ Tb, ∀ x y : Fin 6, x ≠ c0 → y ≠ c0 → x ≠ y → H.hit b0 = {c0, x, y} →
        ∀ u1 ∈ Ta, ∀ u2 ∈ Ta, u1 ≠ u2 → H.hit u1 = H.hit u2 →
        H.hit u1 ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y) →
        ∃ (b0' b1' b2' : (Finset (Fin 13))) (x' y' : Fin 6) (a1 : (Finset (Fin 13))),
          b0' ∈ Tb ∧ b1' ∈ Tb ∧ b2' ∈ Tb ∧ b0' ≠ b1' ∧ b0' ≠ b2' ∧ b1' ≠ b2' ∧
          H.hit b0' = {c0, x', y'} ∧ x' ≠ c0 ∧ y' ≠ c0 ∧ x' ≠ y' ∧
          x' ∈ H.avail b1' ∧ y' ∈ H.avail b2' ∧
          a1 ∈ Ta ∧ Disjoint a1 b1' ∧ x' ∈ H.avail a1 ∧
          ∀ u ∈ Ta.erase a1, ∀ v ∈ Ta.erase a1, u ≠ v → H.hit u = H.hit v →
            ¬ (H.hit u ⊆ insert c0 (((Finset.univ.erase c0).erase x').erase y')) := by
      intro b0 hb0 x y hxne hyne hxy hh0 u1 hu1 u2 hu2 hne12 hh12 hsub1
      obtain ⟨b1, hb1, b2, hb2, h01, h02, h12, hxb1, hyb2⟩ := hassign_b b0 hb0 x y hxne hyne hxy hh0
      by_cases hne_b1 : H.hit b1 ≠ H.hit u1
      · obtain ⟨a1, ha1, hd, hxa1, hnc⟩ := hpick_from_clone b0 b1 b2 x y hb0 hb1 hb2 h01 h02 h12
          hh0 hxne hyne hxy hxb1 hyb2 u1 hu1 u2 hu2 hne12 hh12 hsub1 hne_b1
        exact ⟨b0, b1, b2, x, y, a1, hb0, hb1, hb2, h01, h02, h12, hh0, hxne, hyne, hxy, hxb1, hyb2, ha1, hd, hxa1, hnc⟩
      · -- H.hit b1 = H.hit u1 ⊆ insert c0 R3 => b1 misses BOTH x and y! And H.hit b2 ≠ H.hit u1!
        push Not at hne_b1
        have hne_b2 : H.hit b2 ≠ H.hit u1 := fun h => hTb_clone b1 hb1 b2 hb2 h12 (hne_b1.trans h.symm)
        have hyb1 : y ∈ H.avail b1 := mem_sdiff.mpr ⟨mem_univ y, fun hm => by
          have hm' := hsub1 (hne_b1 ▸ hm); simp only [mem_insert, mem_erase, mem_univ, and_true] at hm'
          rcases hm' with rfl | ⟨hny, _, _⟩
          · exact hyne rfl
          · exact hny rfl⟩
        -- Since b2 ≠ b0 and no 2-clone in Tb, b2 misses x or y; we already know y ∈ H.avail b2!
        -- So swap (x, y) -> (y, x) and (b1, b2) -> (b2, b1)!
        have hR3_sym : (((Finset.univ : Finset (Fin 6)).erase c0).erase y).erase x =
            (((Finset.univ : Finset (Fin 6)).erase c0).erase x).erase y := by
          ext c; simp only [mem_erase, mem_univ, and_true]; tauto
        have hh0_sym : H.hit b0 = {c0, y, x} := by rw [hh0]; ext c; simp only [mem_insert, mem_singleton]; tauto
        obtain ⟨a1, ha1, hd, hya1, hnc⟩ := hpick_from_clone b0 b2 b1 y x hb0 hb2 hb1 h02 h01 h12.symm
          hh0_sym hyne hxne hxy.symm hyb2 hxb1 u1 hu1 u2 hu2 hne12 hh12 (hR3_sym.symm ▸ hsub1) hne_b2
        exact ⟨b0, b2, b1, y, x, a1, hb0, hb2, hb1, h02, h01, h12.symm, hh0_sym, hyne, hxne, hxy.symm,
          hyb2, hxb1, ha1, hd, hya1, hnc⟩
    -- Now: if ANY b0 ∈ Tb has a 2-clone of Ta inside insert c0 (H.avail b0), we're DONE!
    by_cases hex_cl : ∃ b0 ∈ Tb, ∃ x y : Fin 6, x ≠ c0 ∧ y ≠ c0 ∧ x ≠ y ∧ H.hit b0 = {c0, x, y} ∧
        ∃ u1 ∈ Ta, ∃ u2 ∈ Ta, u1 ≠ u2 ∧ H.hit u1 = H.hit u2 ∧
        H.hit u1 ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y)
    · obtain ⟨b0, hb0, x, y, hxne, hyne, hxy, hh0, u1, hu1, u2, hu2, hne12, hh12, hsub1⟩ := hex_cl
      exact hwin_if_clone_in_R3 b0 hb0 x y hxne hyne hxy hh0 u1 hu1 u2 hu2 hne12 hh12 hsub1
    · -- Otherwise, for EVERY b0 ∈ Tb, Ta has ZERO 2-clones inside insert c0 (H.avail b0)!
      -- Suppose for contradiction NO valid (b0, b1, b2, x, y) has a disjoint a1 ∈ A_x!
      by_contra hfail
      -- Helper: for ANY valid (b0, b1, b2, x, y), b1 MUST intersect ALL of A_x = Ta.filter (x ∈ H.avail ·)!
      have hblock_all : ∀ b0 ∈ Tb, ∀ b1 ∈ Tb, ∀ b2 ∈ Tb, b0 ≠ b1 → b0 ≠ b2 → b1 ≠ b2 →
          ∀ x y : Fin 6, x ≠ c0 → y ≠ c0 → x ≠ y → H.hit b0 = {c0, x, y} →
          x ∈ H.avail b1 → y ∈ H.avail b2 →
          (∀ a1 ∈ Ta, x ∈ H.avail a1 → (a1 ∩ b1).Nonempty) ∧
          (Ta.filter fun t => x ∈ H.hit t).card = 2 := by
        intro b0 hb0 b1 hb1 b2 hb2 h01 h02 h12 x y hxne hyne hxy hh0 hxb1 hyb2
        have hnoc : ∀ u ∈ Ta, ∀ v ∈ Ta, u ≠ v → H.hit u = H.hit v →
            ¬ (H.hit u ⊆ insert c0 (((Finset.univ.erase c0).erase x).erase y)) := fun u hu v hv huv hh hsub =>
          hex_cl ⟨b0, hb0, x, y, hxne, hyne, hxy, hh0, u, hu, v, hv, huv, hh, hsub⟩
        have hall : ∀ a1 ∈ Ta, x ∈ H.avail a1 → (a1 ∩ b1).Nonempty := fun a1 ha1 hxa1 => by
          by_contra hem; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hem
          exact hfail ⟨b0, b1, b2, x, y, a1, hb0, hb1, hb2, h01, h02, h12, hh0, hxne, hyne, hxy,
            hxb1, hyb2, ha1, hem, hxa1, fun u hu v hv huv hh => hnoc u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv hh⟩
        have hdx2 : (Ta.filter fun t => x ∈ H.hit t).card = 2 := by
          have hle := hdeg_a_le2 x hxne
          by_contra hne2
          have hle1 : (Ta.filter fun t => x ∈ H.hit t).card ≤ 1 := by omega
          obtain ⟨a1, ha1, hd, hxa1, hnc⟩ := hdeg1_win b0 b1 b2 x y hb0 hb1 hb2 h01 h02 h12 hh0 hxne hyne hxy hxb1 hyb2 hle1 hnoc
          exact hfail ⟨b0, b1, b2, x, y, a1, hb0, hb1, hb2, h01, h02, h12, hh0, hxne, hyne, hxy, hxb1, hyb2, ha1, hd, hxa1, hnc⟩
        exact ⟨hall, hdx2⟩
      -- Also for ANY b0 ∈ Tb with H.hit b0 = {c0, x, y}, BOTH x and y appear as the first color in SOME valid assignment!
      -- Wait: hassign_b b0 x y gives x first, and hassign_b b0 y x gives y first!
      have hdeg_hit_Tb_eq2 : ∀ b0 ∈ Tb, ∀ c ∈ (H.hit b0).erase c0,
          (Ta.filter fun t => c ∈ H.hit t).card = 2 := by
        intro b0 hb0 c hc
        obtain ⟨x, y, hxy, hxne, hyne, hh0⟩ := hhit_pair b0 (mem_filter.mp hb0).1
        have hmem : c = x ∨ c = y := by
          have hm := (mem_erase.mp hc).2; rw [hh0] at hm
          rcases mem_insert.mp hm with rfl | h2
          · exact absurd rfl (mem_erase.mp hc).1
          · rcases mem_insert.mp h2 with rfl | h3
            · exact Or.inl rfl
            · exact Or.inr (mem_singleton.mp h3)
        rcases hmem with rfl | rfl
        · obtain ⟨b1, hb1, b2, hb2, h01, h02, h12, hxb1, hyb2⟩ := hassign_b b0 hb0 c y hxne hyne hxy hh0
          exact (hblock_all b0 hb0 b1 hb1 b2 hb2 h01 h02 h12 c y hxne hyne hxy hh0 hxb1 hyb2).2
        · have hh0' : H.hit b0 = {c0, c, x} := by rw [hh0]; ext z; simp only [mem_insert, mem_singleton]; tauto
          obtain ⟨b1, hb1, b2, hb2, h01, h02, h12, hyb1, hxb2⟩ := hassign_b b0 hb0 c x hyne hxne hxy.symm hh0'
          exact (hblock_all b0 hb0 b1 hb1 b2 hb2 h01 h02 h12 c x hyne hxne hxy.symm hh0' hyb1 hxb2).2
      -- Look at the union of colors hit by Tb in R5: S_b = Tb.biUnion (fun t => (H.hit t).erase c0)!
      -- Every c ∈ S_b has deg_a(c) = 2!
      -- Since ∑_{c ∈ R5} deg_a(c) = 2 * 4 = 8, |S_b| <= 4! And |S_b| >= 3 (since Tb has 3 distinct 2-subsets)!
      let Sb : Finset (Fin 6) := Tb.biUnion fun t => (H.hit t).erase c0
      have hSb_ge3 : 3 ≤ Sb.card := by
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < Tb.card)
        have h2 : (Tb.erase b0).card = 2 := by rw [card_erase_of_mem hb0, hTb3]
        obtain ⟨b1, _, _, h12⟩ := card_eq_two.mp h2
        have hb1 := (mem_erase.mp (h12 ▸ mem_insert_self b1 _)).2
        have h01 := (mem_erase.mp (h12 ▸ mem_insert_self b1 _)).1.symm
        obtain ⟨x, y, hxy, hxne, hyne, hh0⟩ := hhit_pair b0 (mem_filter.mp hb0).1
        have hne : (H.hit b1).erase c0 ≠ (H.hit b0).erase c0 := fun h => by
          have hb0T := (mem_filter.mp hb0).1; have hb1T := (mem_filter.mp hb1).1
          exact hTb_clone b0 hb0 b1 hb1 h01 (by rw [← insert_erase (hC2 b0 hb0T), ← insert_erase (hC2 b1 hb1T), h])
        have hsub : (H.hit b0).erase c0 ⊂ Sb := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_biUnion_of_mem (fun t => (H.hit t).erase c0) hb0, fun heq => hne ?_⟩
          have hb1T := (mem_filter.mp hb1).1; have hb0T := (mem_filter.mp hb0).1
          have hb1' : b1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb1T
          have hb0' : b0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb0T
          exact eq_of_subset_of_card_le ((subset_biUnion_of_mem _ hb1).trans heq.symm.subset)
            (by rw [card_erase_of_mem (hC2 b0 hb0T), card_erase_of_mem (hC2 b1 hb1T),
              H.hit_card_eq_three hlin hb3 b0 hb0', H.hit_card_eq_three hlin hb3 b1 hb1'])
        have hb0T := (mem_filter.mp hb0).1
        have hb0' : b0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb0T
        have h2' : ((H.hit b0).erase c0).card = 2 := by rw [card_erase_of_mem (hC2 b0 hb0T), H.hit_card_eq_three hlin hb3 b0 hb0']
        have := card_lt_card hsub; omega
      -- Now split on whether |Sb| = 3 (Tb is a triangle on 3 colors!) or |Sb| = 4 (Tb is a 3-edge path on 4 colors!)
      -- Wait: in BOTH cases we can check if Ta has a 2-clone or not!
      by_cases hSb3 : Sb.card = 3
      · -- Sb = {c1, c2, c3} (triangle of Tb on 3 colors!)
        -- Every c ∈ Sb has deg_b(c) = 2 (sum = 6 on 3 colors, each <= 2!) and deg_a(c) = 2!
        -- Therefore Tb covers ALL 6 vertices of Sb!
        -- Pick ANY a* ∈ Ta that hits TWO colors of Sb! (Wait: ∑_{c ∈ Sb} deg_a(c) = 6, so on 4 triples of Ta,
        -- at least 2 triples hit 2 colors of Sb!)
        have hex_a2 : ∃ a0 ∈ Ta, ((H.hit a0).erase c0 ∩ Sb).card = 2 := by
          have hsum : ∑ t ∈ Ta, ((H.hit t).erase c0 ∩ Sb).card = 6 := by
            calc ∑ t ∈ Ta, ((H.hit t).erase c0 ∩ Sb).card
                = ∑ t ∈ Ta, ∑ c ∈ Sb, if c ∈ (H.hit t).erase c0 then 1 else 0 := sum_congr rfl fun _ _ => by
                    rw [← card_filter]; congr 1; ext c; simp only [mem_inter, mem_filter]; exact and_comm
              _ = ∑ c ∈ Sb, ∑ t ∈ Ta, if c ∈ (H.hit t).erase c0 then 1 else 0 := sum_comm
              _ = ∑ c ∈ Sb, (Ta.filter fun t => c ∈ H.hit t).card := sum_congr rfl fun c hc => by
                    rw [← card_filter]; congr 1; ext t
                    have hcne : c ≠ c0 := by obtain ⟨b', _, hcb'⟩ := mem_biUnion.mp hc; exact (mem_erase.mp hcb').1
                    simp [hcne]
              _ = ∑ _c ∈ Sb, 2 := sum_congr rfl fun c hc => by
                    obtain ⟨b', hb', hcb'⟩ := mem_biUnion.mp hc; exact hdeg_hit_Tb_eq2 b' hb' c hcb'
              _ = 6 := by rw [sum_const, smul_eq_mul, hSb3]
          by_contra hno; push Not at hno
          have hle4 : ∑ t ∈ Ta, ((H.hit t).erase c0 ∩ Sb).card ≤ 4 := by
            calc _ ≤ ∑ _t ∈ Ta, 1 := sum_le_sum fun t ht => by
                    have htT := (mem_filter.mp ht).1
                    have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact htT
                    have hle2 : ((H.hit t).erase c0 ∩ Sb).card ≤ 2 := (card_le_card inter_subset_left).trans
                      (by rw [card_erase_of_mem (hC2 t htT), H.hit_card_eq_three hlin hb3 t ht'])
                    have hne2 := hno t ht; omega
              _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hTa4]
          omega
        obtain ⟨a0, ha0Ta, ha0_2⟩ := hex_a2
        have ha0T := (mem_filter.mp ha0Ta).1; have haa0 := (mem_filter.mp ha0Ta).2
        have ha0' : a0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ha0T
        have ha0_sub : (H.hit a0).erase c0 ⊆ Sb := by
          have h2 : ((H.hit a0).erase c0).card = 2 := by rw [card_erase_of_mem (hC2 a0 ha0T), H.hit_card_eq_three hlin hb3 a0 ha0']
          have heq := eq_of_subset_of_card_le inter_subset_left (by omega : ((H.hit a0).erase c0).card ≤ ((H.hit a0).erase c0 ∩ Sb).card)
          exact heq ▸ inter_subset_right
        -- Let {c1, c2} = (H.hit a0).erase c0 ⊆ Sb, and c3 be the 3rd color of Sb!
        -- In the triangle Tb on Sb, the unique triple b0 ∈ Tb missing c3 has H.hit b0 = {c0, c1, c2} = H.hit a0!
        -- Wait: each of the 3 colors in Sb has deg_b = 2, so the 3 triples of Tb miss the 3 distinct colors of Sb!
        have hSb_deg_b : ∀ c ∈ Sb, (Tb.filter fun t => c ∈ H.hit t).card = 2 := by
          have hsum_b : ∑ c ∈ Sb, (Tb.filter fun t => c ∈ H.hit t).card = 6 := by
            calc ∑ c ∈ Sb, (Tb.filter fun t => c ∈ H.hit t).card
                = ∑ c ∈ Sb, ∑ t ∈ Tb, if c ∈ H.hit t then 1 else 0 := sum_congr rfl fun _ _ => card_filter _ _
              _ = ∑ t ∈ Tb, ∑ c ∈ Sb, if c ∈ H.hit t then 1 else 0 := sum_comm
              _ = ∑ t ∈ Tb, ((H.hit t).erase c0).card := sum_congr rfl fun t ht => by
                    rw [← card_filter]; congr 1; ext c
                    simp only [mem_filter, mem_erase]
                    exact ⟨fun ⟨hcS, hct⟩ => ⟨by obtain ⟨b', _, hcb'⟩ := mem_biUnion.mp hcS; exact (mem_erase.mp hcb').1, hct⟩,
                      fun h => ⟨mem_biUnion.mpr ⟨t, ht, mem_erase.mpr h⟩, h.2⟩⟩
              _ = ∑ _t ∈ Tb, 2 := sum_congr rfl fun t ht => by
                    have htT := (mem_filter.mp ht).1
                    have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact htT
                    rw [card_erase_of_mem (hC2 t htT), H.hit_card_eq_three hlin hb3 t ht']
              _ = 6 := by rw [sum_const, smul_eq_mul, hTb3]
          intro c hc
          have hle_all : ∀ c' ∈ Sb, (Tb.filter fun t => c' ∈ H.hit t).card ≤ 2 := fun c' hc' =>
            hdeg_b_le2 c' (by obtain ⟨b', _, hcb'⟩ := mem_biUnion.mp hc'; exact (mem_erase.mp hcb').1)
          rw [← add_sum_erase _ _ hc] at hsum_b
          have hrest : ∑ c' ∈ Sb.erase c, (Tb.filter fun t => c' ∈ H.hit t).card ≤ 4 := by
            calc _ ≤ ∑ _c' ∈ Sb.erase c, 2 := sum_le_sum fun c' hc' => hle_all c' (mem_of_mem_erase hc')
              _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc, hSb3]
          have := hle_all c hc; omega
        -- Every vertex v of star pairs in Sb (outside v0) belongs to SOME triple of Tb!
        -- In fact, since a0 = {a, z1, z2} with col(z1), col(z2) ∈ Sb, each z_i lies in SOME b_i ∈ Tb!
        -- AND b0 (the unique triple in Tb missing c3) has H.hit b0 = H.hit a0, while b1, b2 miss c1, c2!
        -- Since b1 blocks A_{c1} (and a0 ∉ A_{c1} since c1 ∈ H.hit a0!), b1 ONLY intersects the 2 triples of A_{c1},
        -- so b1 is DISJOINT from a0! Similarly b2 blocks A_{c2} (a0 ∉ A_{c2}!), so b2 is DISJOINT from a0!
        -- Therefore BOTH z1 and z2 MUST lie in b0 => |a0 ∩ b0| >= 2, contradicting hlin!
        obtain ⟨c1, c2, hc12, hc1ne, hc2ne, hha0⟩ := hhit_pair a0 ha0T
        have hc1S : c1 ∈ Sb := ha0_sub (mem_erase.mpr ⟨hc1ne, by rw [hha0]; simp⟩)
        have hc2S : c2 ∈ Sb := ha0_sub (mem_erase.mpr ⟨hc2ne, by rw [hha0]; simp⟩)
        have hdiff1 : (Sb \ {c1, c2}).card = 1 := by
          rw [card_sdiff_of_subset (insert_subset hc1S (singleton_subset_iff.mpr hc2S)), hSb3, card_pair hc12]
        obtain ⟨c3, hc3_eq⟩ := card_eq_one.mp hdiff1
        have hc3S : c3 ∈ Sb := (mem_sdiff.mp (hc3_eq ▸ mem_singleton_self c3)).1
        have hc3_not : c3 ∉ ({c1, c2} : Finset (Fin 6)) := (mem_sdiff.mp (hc3_eq ▸ mem_singleton_self c3)).2
        have hc3ne1 : c3 ≠ c1 := fun h => hc3_not (h ▸ mem_insert_self _ _)
        have hc3ne2 : c3 ≠ c2 := fun h => hc3_not (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hc3ne0 : c3 ≠ c0 := by obtain ⟨b', _, hcb'⟩ := mem_biUnion.mp hc3S; exact (mem_erase.mp hcb').1
        -- Pick the unique triple b_i ∈ Tb missing c_i for each i ∈ {1, 2, 3}:
        have hex_miss : ∀ c ∈ Sb, ∃ t ∈ Tb, c ∈ H.avail t := fun c hc => by
          have h2 := hSb_deg_b c hc
          have hsp : (Tb \ (Tb.filter fun t => c ∈ H.hit t)).card =
              Tb.card - (Tb.filter fun t => c ∈ H.hit t).card := card_sdiff_of_subset (filter_subset _ _)
          rw [hTb3, h2] at hsp
          obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (Tb \ (Tb.filter fun t => c ∈ H.hit t)).card)
          exact ⟨t, (mem_sdiff.mp ht).1, mem_sdiff.mpr ⟨mem_univ c, fun hm => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, hm⟩)⟩⟩
        obtain ⟨b1, hb1, hc1b1⟩ := hex_miss c1 hc1S
        obtain ⟨b2, hb2, hc2b2⟩ := hex_miss c2 hc2S
        obtain ⟨b3, hb3_m, hc3b3⟩ := hex_miss c3 hc3S
        have hhit_miss : ∀ t ∈ Tb, ∀ c ∈ Sb, c ∈ H.avail t → H.hit t = insert c0 (Sb.erase c) := fun t ht c hc hca => by
          have htT := (mem_filter.mp ht).1
          have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact htT
          have hsub : H.hit t ⊆ insert c0 (Sb.erase c) := fun z hz => by
            by_cases hz0 : z = c0
            · exact hz0 ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hca).2 (h ▸ hz),
                mem_biUnion.mpr ⟨t, ht, mem_erase.mpr ⟨hz0, hz⟩⟩⟩)
          have h3 : (insert c0 (Sb.erase c)).card = 3 := by
            have hc0not : c0 ∉ Sb.erase c := fun h => by
              obtain ⟨b', _, hcb'⟩ := mem_biUnion.mp (mem_erase.mp h).2; exact (mem_erase.mp hcb').1 rfl
            rw [card_insert_of_notMem hc0not, card_erase_of_mem hc, hSb3]
          exact eq_of_subset_of_card_le hsub (by rw [H.hit_card_eq_three hlin hb3 t ht', h3])
        have hhb1 := hhit_miss b1 hb1 c1 hc1S hc1b1
        have hhb2 := hhit_miss b2 hb2 c2 hc2S hc2b2
        have hhb3 := hhit_miss b3 hb3_m c3 hc3S hc3b3
        have hSb_eq : Sb = {c1, c2, c3} := (eq_of_subset_of_card_le
          (insert_subset hc1S (insert_subset hc2S (singleton_subset_iff.mpr hc3S)))
          (by rw [card_insert_of_notMem (by simp [hc12, hc3ne1.symm]), card_pair hc3ne2.symm, hSb3])).symm
        have hhb3' : H.hit b3 = {c0, c1, c2} := by
          rw [hhb3, hSb_eq]; ext z
          simp only [mem_insert, mem_erase, mem_singleton]
          constructor
          · rintro (rfl | ⟨hz3, rfl | rfl | rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd rfl hz3
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨hc3ne1.symm, Or.inl rfl⟩
            · exact Or.inr ⟨hc3ne2.symm, Or.inr (Or.inl rfl)⟩
        have hb31 : b3 ≠ b1 := fun h => (mem_sdiff.mp hc1b1).2 (h ▸ (by rw [hhb3']; simp))
        have hb32 : b3 ≠ b2 := fun h => (mem_sdiff.mp hc2b2).2 (h ▸ (by rw [hhb3']; simp))
        have hb12 : b1 ≠ b2 := fun h => (mem_sdiff.mp hc1b1).2 (h ▸ (by rw [hhb2, hSb_eq]; simp [hc12]))
        -- From b3 = {c0, c1, c2}, b1 blocks A_{c1} (size 2) and b2 blocks A_{c2} (size 2)!
        have hblk1 := (hblock_all b3 hb3_m b1 hb1 b2 hb2 hb31 hb32 hb12 c1 c2 hc1ne hc2ne hc12 hhb3' hc1b1 hc2b2).1
        have hhb3_sw : H.hit b3 = {c0, c2, c1} := by rw [hhb3']; ext z; simp only [mem_insert, mem_singleton]; tauto
        have hblk2 := (hblock_all b3 hb3_m b2 hb2 b1 hb1 hb32 hb31 hb12.symm c2 c1 hc2ne hc1ne hc12.symm hhb3_sw hc2b2 hc1b1).1
        -- Since b1 intersects ALL 2 triples of A_{c1} and at most 2 triples of Ta, b1 is DISJOINT from a0 (since a0 ∉ A_{c1})!
        have ha0_disj_b1 : Disjoint a0 b1 := by
          have hb1T := (mem_filter.mp hb1).1; have hbb1 := (mem_filter.mp hb1).2
          have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a b1 hb1T hbb1 (hnotboth_b b1 hb1T hbb1)
          change (Ta.filter fun ta => (ta ∩ b1).Nonempty).card ≤ 2 at hinter
          have hA1_2 : (Ta.filter fun t => c1 ∈ H.avail t).card = 2 := by
            have hsp : (Ta \ (Ta.filter fun t => c1 ∈ H.hit t)).card =
                Ta.card - (Ta.filter fun t => c1 ∈ H.hit t).card := card_sdiff_of_subset (filter_subset _ _)
            have heq : Ta \ (Ta.filter fun t => c1 ∈ H.hit t) = Ta.filter fun t => c1 ∈ H.avail t := by
              ext t; simp only [mem_sdiff, mem_filter, not_and, H1Star.avail, mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
            have hd2 := hdeg_hit_Tb_eq2 b3 hb3_m c1 (mem_erase.mpr ⟨hc1ne, by rw [hhb3']; simp⟩)
            rw [heq, hTa4, hd2] at hsp; exact hsp
          have ha0_notA1 : a0 ∉ Ta.filter fun t => c1 ∈ H.avail t := fun hm =>
            (mem_sdiff.mp (mem_filter.mp hm).2).2 (by rw [hha0]; simp)
          by_contra hnd
          have hsub : insert a0 (Ta.filter fun t => c1 ∈ H.avail t) ⊆ Ta.filter fun t => (t ∩ b1).Nonempty :=
            insert_subset (mem_filter.mpr ⟨ha0Ta, not_disjoint_iff_nonempty_inter.mp hnd⟩)
              (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, hblk1 t (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩)
          have hc := (card_le_card hsub).trans hinter
          rw [card_insert_of_notMem ha0_notA1, hA1_2] at hc; omega
        have ha0_disj_b2 : Disjoint a0 b2 := by
          have hb2T := (mem_filter.mp hb2).1; have hbb2 := (mem_filter.mp hb2).2
          have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a b2 hb2T hbb2 (hnotboth_b b2 hb2T hbb2)
          change (Ta.filter fun ta => (ta ∩ b2).Nonempty).card ≤ 2 at hinter
          have hA2_2 : (Ta.filter fun t => c2 ∈ H.avail t).card = 2 := by
            have hsp : (Ta \ (Ta.filter fun t => c2 ∈ H.hit t)).card =
                Ta.card - (Ta.filter fun t => c2 ∈ H.hit t).card := card_sdiff_of_subset (filter_subset _ _)
            have heq : Ta \ (Ta.filter fun t => c2 ∈ H.hit t) = Ta.filter fun t => c2 ∈ H.avail t := by
              ext t; simp only [mem_sdiff, mem_filter, not_and, H1Star.avail, mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
            have hd2 := hdeg_hit_Tb_eq2 b3 hb3_m c2 (mem_erase.mpr ⟨hc2ne, by rw [hhb3']; simp⟩)
            rw [heq, hTa4, hd2] at hsp; exact hsp
          have ha0_notA2 : a0 ∉ Ta.filter fun t => c2 ∈ H.avail t := fun hm =>
            (mem_sdiff.mp (mem_filter.mp hm).2).2 (by rw [hha0]; simp)
          by_contra hnd
          have hsub : insert a0 (Ta.filter fun t => c2 ∈ H.avail t) ⊆ Ta.filter fun t => (t ∩ b2).Nonempty :=
            insert_subset (mem_filter.mpr ⟨ha0Ta, not_disjoint_iff_nonempty_inter.mp hnd⟩)
              (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, hblk2 t (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩)
          have hc := (card_le_card hsub).trans hinter
          rw [card_insert_of_notMem ha0_notA2, hA2_2] at hc; omega
        -- Every vertex x ∈ a0.erase a has colOf x ∈ {c1, c2} ⊆ Sb, and Tb covers BOTH vertices of starTri (colOf x)!
        -- Since x ∉ b1 and x ∉ b2, x MUST lie in b3! So a0.erase a ⊆ b3 => |a0 ∩ b3| >= 2, contradicting hlin!
        have ha0_er_sub : a0.erase a ⊆ b3 := by
          intro z hz
          have hza0 := (mem_erase.mp hz).2; have hzne_a := (mem_erase.mp hz).1
          have hzne_v0 : z ≠ H.v0 := fun h => by
            have hv0 : H.v0 ∉ a0 := by rw [hT_def, mem_filter] at ha0T; exact ha0T.2
            exact hv0 (h ▸ hza0)
          have hcz_mem : H.colOf z ∈ ({c1, c2} : Finset (Fin 6)) := by
            have hm : H.colOf z ∈ H.hit a0 := mem_image_of_mem H.colOf hza0
            rw [hha0] at hm
            exact (mem_insert.mp hm).resolve_left (fun h => by
              have hca := H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2
              have hz_star : z ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hzne_v0, h ▸ H.hcol_mem z hzne_v0⟩
              rw [hst_eq, mem_insert, mem_singleton] at hz_star
              exact hz_star.elim hzne_a (fun hzb => hnotboth_a a0 ha0T haa0 (hzb ▸ hza0)))
          -- The 2 triples of Tb hitting H.colOf z cover BOTH vertices of (H.starTri (H.colOf z)).erase H.v0!
          set c := H.colOf z with hc_def
          have hcz_mem' : c ∈ ({c1, c2} : Finset (Fin 6)) := hc_def ▸ hcz_mem
          have hcS : c ∈ Sb := by rcases mem_insert.mp hcz_mem' with rfl | h2; exact hc1S; rw [mem_singleton.mp h2]; exact hc2S
          have hcne0 : c ≠ c0 := by rcases mem_insert.mp hcz_mem' with rfl | h2; exact hc1ne; rw [mem_singleton.mp h2]; exact hc2ne
          let Sc := Tb.filter fun t => c ∈ H.hit t
          have hSc2 : Sc.card = 2 := hSb_deg_b c hcS
          -- Every t ∈ Sc contributes a distinct vertex of (H.starTri c).erase H.v0!
          have hcov_c : ∃ t ∈ Sc, z ∈ t := by
            let Pc := (H.starTri c).erase H.v0
            have hPc2 : Pc.card = 2 := by
              have h1 := H.hstar_mem c; have := (mem_filter.mp h1).2; have := hb3 _ (mem_filter.mp h1).1
              rw [card_erase_of_mem (H.hstar_v0 c)]; omega
            have hpick : ∀ t ∈ Sc, ∃ w ∈ Pc, w ∈ t.erase b := fun t ht => by
              have htT := (mem_filter.mp (mem_filter.mp ht).1).1
              have hv0 : H.v0 ∉ t := by rw [hT_def, mem_filter] at htT; exact htT.2
              obtain ⟨w, hwt, hwc⟩ := mem_image.mp (mem_filter.mp ht).2
              have hwne : w ≠ H.v0 := fun h => hv0 (h ▸ hwt)
              have hwneb : w ≠ b := fun h => hcne0 (hwc.symm.trans (h ▸ H.hcol_unique b (mem_erase.mp hb_mem).1 c0 (mem_erase.mp hb_mem).2))
              exact ⟨w, mem_erase.mpr ⟨hwne, hwc ▸ H.hcol_mem w hwne⟩, mem_erase.mpr ⟨hwneb, hwt⟩⟩
            let g : (Finset (Fin 13)) → Fin 13 := fun t => if h : t ∈ Sc then (hpick t h).choose else H.v0
            have hginj : Set.InjOn g Sc := fun t1 h1 t2 h2 heq => by
              have h1' : t1 ∈ Sc := mem_coe.mp h1; have h2' : t2 ∈ Sc := mem_coe.mp h2
              dsimp only [g] at heq; rw [dif_pos h1', dif_pos h2'] at heq
              by_contra hne
              have ht1L : t1 ∈ L := by
                have h := (mem_filter.mp (mem_filter.mp h1').1).1; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
              have ht2L : t2 ∈ L := by
                have h := (mem_filter.mp (mem_filter.mp h2').1).1; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
              have hdisj := c2_side_disj_erase hlin b t1 t2 ht1L ht2L hne
                (mem_filter.mp (mem_filter.mp h1').1).2 (mem_filter.mp (mem_filter.mp h2').1).2
              exact disjoint_left.mp hdisj (hpick t1 h1').choose_spec.2 (heq ▸ (hpick t2 h2').choose_spec.2)
            have him_eq : Sc.image g = Pc := eq_of_subset_of_card_le
              (fun w hw => by
                obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
                dsimp only [g]; rw [dif_pos ht]; exact (hpick t ht).choose_spec.1)
              (by rw [card_image_of_injOn hginj, hSc2, hPc2])
            have hzPc : z ∈ Pc := mem_erase.mpr ⟨hzne_v0, H.hcol_mem z hzne_v0⟩
            rw [← him_eq] at hzPc
            obtain ⟨t, htSc, hgt⟩ := mem_image.mp hzPc
            dsimp only [g] at hgt; rw [dif_pos htSc] at hgt
            exact ⟨t, htSc, (mem_erase.mp (hgt ▸ (hpick t htSc).choose_spec.2)).2⟩
          obtain ⟨t, htSc, hzt⟩ := hcov_c
          have htTb := (mem_filter.mp htSc).1
          have hTb_eq : Tb = {b1, b2, b3} := (eq_of_subset_of_card_le
            (insert_subset hb1 (insert_subset hb2 (singleton_subset_iff.mpr hb3_m)))
            (by rw [card_insert_of_notMem (by simp [hb12, hb31.symm]), card_pair hb32.symm, hTb3])).symm
          rw [hTb_eq, mem_insert, mem_insert, mem_singleton] at htTb
          rcases htTb with rfl | rfl | rfl
          · exact absurd hzt (disjoint_left.mp ha0_disj_b1 hza0)
          · exact absurd hzt (disjoint_left.mp ha0_disj_b2 hza0)
          · exact hzt
        have ha03 : a0.card = 3 := by
          have h' := ha0T; rw [hT_def, hL3, mem_filter, mem_filter] at h'; have := hb3 a0 h'.1.1; omega
        have hsub : a0.erase a ⊆ a0 ∩ b3 := fun z hz => mem_inter.mpr ⟨(mem_erase.mp hz).2, ha0_er_sub hz⟩
        have ha0L : a0 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ha0T; exact ha0T.1.1
        have hb3T := (mem_filter.mp hb3_m).1
        have hb3L : b3 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hb3T; exact hb3T.1.1
        have hne_a0b3 : a0 ≠ b3 := fun h => disjoint_left.mp hdisj_ab ha0Ta (h ▸ hb3_m)
        have hle := (card_le_card hsub).trans (hlin a0 ha0L b3 hb3L hne_a0b3)
        rw [card_erase_of_mem haa0, ha03] at hle; omega
      · -- |Sb| >= 4! Since ∑_{c ∈ R5} deg_a(c) = 8 and every c ∈ Sb has deg_a(c) = 2, |Sb| = 4!
        have hSb4 : Sb.card = 4 := by
          have hle : ∑ c ∈ Sb, (Ta.filter fun t => c ∈ H.hit t).card ≤ 8 := by
            have hsub_R5 : Sb ⊆ (Finset.univ : Finset (Fin 6)).erase c0 := fun c hc => by
              obtain ⟨b', _, hcb'⟩ := mem_biUnion.mp hc; exact mem_erase.mpr ⟨(mem_erase.mp hcb').1, mem_univ c⟩
            have hsum := c2_side_sum_hit_deg hL3 hlin hb3 H T hT_def.subset c0 a ha_mem
            rw [hTa4] at hsum
            exact (sum_le_sum_of_subset_of_nonneg hsub_R5 (fun _ _ _ => Nat.zero_le _)).trans (le_of_eq hsum)
          have h2S : ∑ c ∈ Sb, (Ta.filter fun t => c ∈ H.hit t).card = 2 * Sb.card := by
            calc _ = ∑ _c ∈ Sb, 2 := sum_congr rfl fun c hc => by
                    obtain ⟨b', hb', hcb'⟩ := mem_biUnion.mp hc; exact hdeg_hit_Tb_eq2 b' hb' c hcb'
              _ = 2 * Sb.card := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        -- In Sb (size 4), Tb has 3 distinct edges (sum of deg_b = 6, each <= 2, each >= 1) =>
        -- deg_b profile on Sb is (2, 2, 1, 1)! So Tb is a 3-edge path: b0 = {c1, c2}, b2 = {c2, c3}, b1 = {c3, c4}!
        have hex_deg1 : ∃ c1 ∈ Sb, (Tb.filter fun t => c1 ∈ H.hit t).card = 1 := by
          by_contra hno; push Not at hno
          have hge2 : ∀ c ∈ Sb, 2 ≤ (Tb.filter fun t => c ∈ H.hit t).card := fun c hc => by
            obtain ⟨b', hb', hcb'⟩ := mem_biUnion.mp hc
            have hpos : 0 < (Tb.filter fun t => c ∈ H.hit t).card := card_pos.mpr ⟨b', mem_filter.mpr ⟨hb', (mem_erase.mp hcb').2⟩⟩
            have hne1 := hno c hc; omega
          have hsum_b : ∑ c ∈ Sb, (Tb.filter fun t => c ∈ H.hit t).card = 6 := by
            calc _ = ∑ c ∈ Sb, ∑ t ∈ Tb, if c ∈ H.hit t then 1 else 0 := sum_congr rfl fun _ _ => card_filter _ _
              _ = ∑ t ∈ Tb, ∑ c ∈ Sb, if c ∈ H.hit t then 1 else 0 := sum_comm
              _ = ∑ t ∈ Tb, ((H.hit t).erase c0).card := sum_congr rfl fun t ht => by
                    rw [← card_filter]; congr 1; ext c; simp only [mem_filter, mem_erase]
                    exact ⟨fun ⟨hcS, hct⟩ => ⟨by obtain ⟨b', _, hcb'⟩ := mem_biUnion.mp hcS; exact (mem_erase.mp hcb').1, hct⟩,
                      fun h => ⟨mem_biUnion.mpr ⟨t, ht, mem_erase.mpr h⟩, h.2⟩⟩
              _ = ∑ _t ∈ Tb, 2 := sum_congr rfl fun t ht => by
                    have htT := (mem_filter.mp ht).1
                    have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact htT
                    rw [card_erase_of_mem (hC2 t htT), H.hit_card_eq_three hlin hb3 t ht']
              _ = 6 := by rw [sum_const, smul_eq_mul, hTb3]
          have hge8 : 8 ≤ ∑ c ∈ Sb, (Tb.filter fun t => c ∈ H.hit t).card := by
            calc 8 = ∑ _c ∈ Sb, 2 := by rw [sum_const, smul_eq_mul, hSb4]
              _ ≤ _ := sum_le_sum hge2
          omega
        obtain ⟨c1, hc1S, hdeg_c1⟩ := hex_deg1
        obtain ⟨b0, hb0_eq⟩ := card_eq_one.mp hdeg_c1
        have hb0_m : b0 ∈ Tb.filter fun t => c1 ∈ H.hit t := hb0_eq ▸ mem_singleton_self b0
        have hb0 : b0 ∈ Tb := (mem_filter.mp hb0_m).1
        have hc1b0 : c1 ∈ H.hit b0 := (mem_filter.mp hb0_m).2
        have hc1ne0 : c1 ≠ c0 := by obtain ⟨b', _, hcb'⟩ := mem_biUnion.mp hc1S; exact (mem_erase.mp hcb').1
        obtain ⟨x, y, hxy, hxne, hyne, hh0⟩ := hhit_pair b0 (mem_filter.mp hb0).1
        -- WLOG c1 = x, let c2 = y (the other color of b0):
        have hex_c2 : ∃ c2 : Fin 6, c2 ≠ c0 ∧ c2 ≠ c1 ∧ H.hit b0 = {c0, c1, c2} := by
          have hm : c1 ∈ ({c0, x, y} : Finset (Fin 6)) := hh0 ▸ hc1b0
          rcases mem_insert.mp hm with rfl | h2
          · exact absurd rfl hc1ne0
          · rcases mem_insert.mp h2 with rfl | h3
            · exact ⟨y, hyne, hxy.symm, hh0⟩
            · rw [mem_singleton.mp h3]; exact ⟨x, hxne, hxy, by rw [hh0]; ext z; simp only [mem_insert, mem_singleton]; tauto⟩
        obtain ⟨c2, hc2ne0, hc2ne1, hhb0⟩ := hex_c2
        -- Since |Tb.erase b0| = 2 and neither hits c1, they must cover Sb \ {c1} (size 3)!
        -- So they share a color c3 ∈ Sb \ {c1}, and one hits c2 (call it b2 = {c2, c3}) and one hits c4 (call it b1 = {c3, c4})!
        have hrem2 : (Tb.erase b0).card = 2 := by rw [card_erase_of_mem hb0, hTb3]
        obtain ⟨p, q, hpq, hpq_eq⟩ := card_eq_two.mp hrem2
        have hpTb := (mem_erase.mp (hpq_eq ▸ mem_insert_self p {q})).2
        have hqTb := (mem_erase.mp (hpq_eq ▸ mem_insert_of_mem (mem_singleton_self q))).2
        have h0p := (mem_erase.mp (hpq_eq ▸ mem_insert_self p {q})).1.symm
        have h0q := (mem_erase.mp (hpq_eq ▸ mem_insert_of_mem (mem_singleton_self q))).1.symm
        have hc1_notp : c1 ∉ H.hit p := fun h => h0p (mem_singleton.mp (hb0_eq ▸ mem_filter.mpr ⟨hpTb, h⟩)).symm
        have hc1_notq : c1 ∉ H.hit q := fun h => h0q (mem_singleton.mp (hb0_eq ▸ mem_filter.mpr ⟨hqTb, h⟩)).symm
        -- Can BOTH p and q miss c2? Then both lie in Sb \ {c1, c2} (size 2), so H.hit p = H.hit q, contradicting hTb_clone!
        have hc2_pq : c2 ∈ H.hit p ∨ c2 ∈ H.hit q := by
          by_contra hno; push Not at hno
          have hsub_p : (H.hit p).erase c0 ⊆ Sb \ {c1, c2} := fun c hc => mem_sdiff.mpr
            ⟨mem_biUnion.mpr ⟨p, hpTb, hc⟩, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hc1_notp (h ▸ (mem_erase.mp hc).2), fun h => hno.1 (h ▸ (mem_erase.mp hc).2)⟩⟩
          have hsub_q : (H.hit q).erase c0 ⊆ Sb \ {c1, c2} := fun c hc => mem_sdiff.mpr
            ⟨mem_biUnion.mpr ⟨q, hqTb, hc⟩, by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hc1_notq (h ▸ (mem_erase.mp hc).2), fun h => hno.2 (h ▸ (mem_erase.mp hc).2)⟩⟩
          have hc2S : c2 ∈ Sb := mem_biUnion.mpr ⟨b0, hb0, mem_erase.mpr ⟨hc2ne0, by rw [hhb0]; simp⟩⟩
          have h2 : (Sb \ {c1, c2}).card = 2 := by
            rw [card_sdiff_of_subset (insert_subset hc1S (singleton_subset_iff.mpr hc2S)), hSb4, card_pair hc2ne1.symm]
          have hpT := (mem_filter.mp hpTb).1; have hqT := (mem_filter.mp hqTb).1
          have hp' : p ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hpT
          have hq' : q ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hqT
          have hep := eq_of_subset_of_card_le hsub_p (by rw [card_erase_of_mem (hC2 p hpT), H.hit_card_eq_three hlin hb3 p hp', h2])
          have heq := eq_of_subset_of_card_le hsub_q (by rw [card_erase_of_mem (hC2 q hqT), H.hit_card_eq_three hlin hb3 q hq', h2])
          exact hTb_clone p hpTb q hqTb hpq (by rw [← insert_erase (hC2 p hpT), ← insert_erase (hC2 q hqT), hep, heq])
        -- Pick b2 (the one hitting c2) and b1 (the one missing c2 — since deg_b(c2) <= 2, at most ONE of p,q hits c2!)
        have hex_b21 : ∃ b2 ∈ Tb, ∃ b1 ∈ Tb, b0 ≠ b2 ∧ b0 ≠ b1 ∧ b2 ≠ b1 ∧
            c1 ∉ H.hit b2 ∧ c1 ∉ H.hit b1 ∧ c2 ∈ H.hit b2 ∧ c2 ∉ H.hit b1 := by
          have hnot_both_c2 : ¬ (c2 ∈ H.hit p ∧ c2 ∈ H.hit q) := fun ⟨h1, h2⟩ => by
            have hsub : ({b0, p, q} : Finset (Finset (Fin 13))) ⊆ Tb.filter fun t => c2 ∈ H.hit t :=
              insert_subset (mem_filter.mpr ⟨hb0, by rw [hhb0]; simp⟩)
                (insert_subset (mem_filter.mpr ⟨hpTb, h1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hqTb, h2⟩)))
            have h3 : ({b0, p, q} : Finset (Finset (Fin 13))).card = 3 := by
              rw [card_insert_of_notMem (by simp [h0p, h0q]), card_pair hpq]
            have := (card_le_card hsub).trans (hdeg_b_le2 c2 hc2ne0); omega
          rcases hc2_pq with hp2 | hq2
          · exact ⟨p, hpTb, q, hqTb, h0p, h0q, hpq, hc1_notp, hc1_notq, hp2, fun h => hnot_both_c2 ⟨hp2, h⟩⟩
          · exact ⟨q, hqTb, p, hpTb, h0q, h0p, hpq.symm, hc1_notq, hc1_notp, hq2, fun h => hnot_both_c2 ⟨h, hq2⟩⟩
        obtain ⟨b2, hb2, b1, hb1, h02, h01, h21, hc1nb2, hc1nb1, hc2b2, hc2nb1⟩ := hex_b21
        -- Now b1 misses BOTH c1 and c2, so (H.hit b1).erase c0 = Sb \ {c1, c2} = {c3, c4}!
        -- And b2 hits c2 and one of {c3, c4} (say c3), missing c4!
        obtain ⟨c3, c4, hc34, hc3ne0, hc4ne0, hhb1⟩ := hhit_pair b1 (mem_filter.mp hb1).1
        have hc34_ne12 : c3 ≠ c1 ∧ c3 ≠ c2 ∧ c4 ≠ c1 ∧ c4 ≠ c2 :=
          ⟨fun h => hc1nb1 (h ▸ by rw [hhb1]; simp), fun h => hc2nb1 (h ▸ by rw [hhb1]; simp),
           fun h => hc1nb1 (h ▸ by rw [hhb1]; simp), fun h => hc2nb1 (h ▸ by rw [hhb1]; simp)⟩
        -- Since b2 hits c2 and misses c1, its other color is in Sb \ {c1, c2} = {c3, c4}; WLOG c4 ∉ H.hit b2!
        have hc34_miss : c4 ∉ H.hit b2 ∨ c3 ∉ H.hit b2 := by
          by_contra hboth; push Not at hboth
          have hb2T := (mem_filter.mp hb2).1
          have hb2' : b2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb2T
          have hsub : ({c0, c2, c3, c4} : Finset (Fin 6)) ⊆ H.hit b2 :=
            insert_subset (hC2 b2 hb2T) (insert_subset hc2b2 (insert_subset hboth.2 (singleton_subset_iff.mpr hboth.1)))
          have h4 : ({c0, c2, c3, c4} : Finset (Fin 6)).card = 4 := by
            rw [card_insert_of_notMem (by simp [hc2ne0.symm, hc3ne0.symm, hc4ne0.symm]),
              card_insert_of_notMem (by simp [hc34_ne12.2.1.symm, hc34_ne12.2.2.2.symm]), card_pair hc34]
          have := card_le_card hsub; rw [H.hit_card_eq_three hlin hb3 b2 hb2'] at this; omega
        -- Pick c_end ∈ {c3, c4} missed by b2 (so c_end ≠ c1, c_end ≠ c2, c_end ∈ H.avail b2, c_end ∈ H.hit b1)!
        have hex_end : ∃ ce cm : Fin 6, ce ≠ c0 ∧ cm ≠ c0 ∧ ce ≠ cm ∧ ce ≠ c1 ∧ ce ≠ c2 ∧
            H.hit b1 = {c0, ce, cm} ∧ ce ∈ H.avail b2 ∧ cm ∈ H.avail b0 := by
          rcases hc34_miss with hc4nb2 | hc3nb2
          · refine ⟨c4, c3, hc4ne0, hc3ne0, hc34.symm, hc34_ne12.2.2.1, hc34_ne12.2.2.2,
              by rw [hhb1]; ext z; simp only [mem_insert, mem_singleton]; tauto, mem_sdiff.mpr ⟨mem_univ c4, hc4nb2⟩,
              mem_sdiff.mpr ⟨mem_univ c3, fun h => by
                rw [hhb0, mem_insert, mem_insert, mem_singleton] at h
                rcases h with h1 | h2 | h3
                · exact hc3ne0 h1
                · exact hc34_ne12.1 h2
                · exact hc34_ne12.2.1 h3⟩⟩
          · refine ⟨c3, c4, hc3ne0, hc4ne0, hc34, hc34_ne12.1, hc34_ne12.2.1,
              hhb1, mem_sdiff.mpr ⟨mem_univ c3, hc3nb2⟩,
              mem_sdiff.mpr ⟨mem_univ c4, fun h => by
                rw [hhb0, mem_insert, mem_insert, mem_singleton] at h
                rcases h with h1 | h2 | h3
                · exact hc4ne0 h1
                · exact hc34_ne12.2.2.1 h2
                · exact hc34_ne12.2.2.2 h3⟩⟩
        obtain ⟨ce, cm, hcene0, hcmne0, hcecm, hcene1, hcene2, hhb1', hceb2, hcmb0⟩ := hex_end
        -- NOW THE KILLER 5-LINE CONTRADICTION:
        -- 1. From (b0, b2, b1, c1, c2): b2 MUST block A_{c1} (size 2)!
        -- 2. From (b1, b2, b0, ce, cm): b2 MUST block A_{ce} (size 2)!
        -- Since b2 intersects AT MOST 2 triples of Ta, A_{c1} = A_{ce}!
        -- Therefore Ta \ A_{c1} (size 2) is a 2-clone with hit = {c0, c1, ce}!!
        -- Wait: {c0, c1, ce} ⊆ insert c0 (H.avail b2)!! (since c1 ∉ H.hit b2 and ce ∉ H.hit b2!)
        --Wait: H.hit b2 = {c0, c2, cm}, so H.avail b2 = univ \ {c0, c2, cm} CONTAINS c1 and ce!
        -- THAT CONTRADICTS `hex_cl` (no 2-clone of Ta inside insert c0 (H.avail b2))!!
        have hblk_c1 := (hblock_all b0 hb0 b2 hb2 b1 hb1 h02 h01 h21 c1 c2 hc1ne0 hc2ne0 hc2ne1.symm hhb0
          (mem_sdiff.mpr ⟨mem_univ c1, hc1nb2⟩) (mem_sdiff.mpr ⟨mem_univ c2, hc2nb1⟩)).1
        have hblk_ce := (hblock_all b1 hb1 b2 hb2 b0 hb0 h21.symm h01.symm h02.symm ce cm hcene0 hcmne0 hcecm hhb1'
          hceb2 hcmb0).1
        have hA1_2 : (Ta.filter fun t => c1 ∈ H.avail t).card = 2 := by
          have hsp : (Ta \ (Ta.filter fun t => c1 ∈ H.hit t)).card =
              Ta.card - (Ta.filter fun t => c1 ∈ H.hit t).card := card_sdiff_of_subset (filter_subset _ _)
          have heq : Ta \ (Ta.filter fun t => c1 ∈ H.hit t) = Ta.filter fun t => c1 ∈ H.avail t := by
            ext t; simp only [mem_sdiff, mem_filter, not_and, H1Star.avail, mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
          have hd2 := hdeg_hit_Tb_eq2 b0 hb0 c1 (mem_erase.mpr ⟨hc1ne0, by rw [hhb0]; simp⟩)
          rw [heq, hTa4, hd2] at hsp; exact hsp
        have hAe_2 : (Ta.filter fun t => ce ∈ H.avail t).card = 2 := by
          have hsp : (Ta \ (Ta.filter fun t => ce ∈ H.hit t)).card =
              Ta.card - (Ta.filter fun t => ce ∈ H.hit t).card := card_sdiff_of_subset (filter_subset _ _)
          have heq : Ta \ (Ta.filter fun t => ce ∈ H.hit t) = Ta.filter fun t => ce ∈ H.avail t := by
            ext t; simp only [mem_sdiff, mem_filter, not_and, H1Star.avail, mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
          have hd2 := hdeg_hit_Tb_eq2 b1 hb1 ce (mem_erase.mpr ⟨hcene0, by rw [hhb1']; simp⟩)
          rw [heq, hTa4, hd2] at hsp; exact hsp
        have hb2T := (mem_filter.mp hb2).1; have hbb2 := (mem_filter.mp hb2).2
        have hinter2 := c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a b2 hb2T hbb2 (hnotboth_b b2 hb2T hbb2)
        change (Ta.filter fun ta => (ta ∩ b2).Nonempty).card ≤ 2 at hinter2
        have hA1_eq : (Ta.filter fun t => c1 ∈ H.avail t) = Ta.filter fun t => (t ∩ b2).Nonempty :=
          eq_of_subset_of_card_le (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, hblk_c1 t (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩)
            (by rw [hA1_2]; exact hinter2)
        have hAe_eq : (Ta.filter fun t => ce ∈ H.avail t) = Ta.filter fun t => (t ∩ b2).Nonempty :=
          eq_of_subset_of_card_le (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, hblk_ce t (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩)
            (by rw [hAe_2]; exact hinter2)
        -- Hence Ta.filter (c1 ∈ H.hit ·) = Ta.filter (ce ∈ H.hit ·) has card 2, both with hit = {c0, c1, ce}!
        have hC_card : (Ta.filter fun t => c1 ∈ H.hit t).card = 2 :=
          hdeg_hit_Tb_eq2 b0 hb0 c1 (mem_erase.mpr ⟨hc1ne0, by rw [hhb0]; simp⟩)
        obtain ⟨u1, u2, hne12, hC_eq⟩ := card_eq_two.mp hC_card
        have hu1 := hC_eq ▸ mem_insert_self u1 {u2}
        have hu2 := hC_eq ▸ mem_insert_of_mem (mem_singleton_self u2)
        have hhit_u : ∀ u ∈ Ta.filter fun t => c1 ∈ H.hit t, H.hit u = {c0, c1, ce} := fun u hu => by
          have huTa := (mem_filter.mp hu).1; have hc1u := (mem_filter.mp hu).2
          have hceu : ce ∈ H.hit u := by
            by_contra hnot
            have hm : u ∈ Ta.filter fun t => ce ∈ H.avail t := mem_filter.mpr ⟨huTa, mem_sdiff.mpr ⟨mem_univ ce, hnot⟩⟩
            rw [hAe_eq, ← hA1_eq] at hm
            exact (mem_sdiff.mp (mem_filter.mp hm).2).2 hc1u
          have huT := (mem_filter.mp huTa).1
          have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
          have hsub : {c0, c1, ce} ⊆ H.hit u := insert_subset (hC2 u huT) (insert_subset hc1u (singleton_subset_iff.mpr hceu))
          have h3 : ({c0, c1, ce} : Finset (Fin 6)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hc1ne0.symm, hcene0.symm]), card_pair hcene1.symm]
          exact (eq_of_subset_of_card_le hsub (by rw [H.hit_card_eq_three hlin hb3 u hu', h3])).symm
        obtain ⟨x2, y2, hx2y2, hx2ne, hy2ne, hhb2⟩ := hhit_pair b2 hb2T
        have hsub_R3 : H.hit u1 ⊆ insert c0 (((Finset.univ.erase c0).erase x2).erase y2) := by
          rw [hhit_u u1 hu1]
          intro c hc
          rcases mem_insert.mp hc with rfl | h2
          · exact mem_insert_self _ _
          · refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_univ c⟩⟩⟩)
            · intro h; rcases mem_insert.mp h2 with rfl | h3
              · exact hc1nb2 (by rw [hhb2, h]; simp)
              · rw [mem_singleton.mp h3] at h; exact (mem_sdiff.mp hceb2).2 (by rw [hhb2, h]; simp)
            · intro h; rcases mem_insert.mp h2 with rfl | h3
              · exact hc1nb2 (by rw [hhb2, h]; simp)
              · rw [mem_singleton.mp h3] at h; exact (mem_sdiff.mp hceb2).2 (by rw [hhb2, h]; simp)
            · rcases mem_insert.mp h2 with rfl | h3
              · exact hc1ne0
              · rw [mem_singleton.mp h3]; exact hcene0
        exact hex_cl ⟨b2, hb2, x2, y2, hx2ne, hy2ne, hx2y2, hhb2,
          u1, (mem_filter.mp hu1).1, u2, (mem_filter.mp hu2).1, hne12,
          (hhit_u u1 hu1).trans (hhit_u u2 hu2).symm, hsub_R3⟩

/-- For `C2 ∧ ¬ C3, |T| = 7`, find 2 disjoint pairs `(a1, b1)` at `c1` and `(a2, b2)` at `c2` (`c1 ≠ c2 ≠ c0`),
and a bijection `f : T \ {a1, b1, a2, b2} ≃ Fin 6 \ {c0, c1, c2}` with `f t ∈ H.avail t`! -/
lemma exists_surj5_coloring_C2_seven {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 3) :
    ∃ (p1a p1b p2a p2b : (Finset (Fin 13))) (c1 c2 : Fin 6)
      (f : ↑((((T.erase p1a).erase p1b).erase p2a).erase p2b) ≃
        ↑((((Finset.univ : Finset (Fin 6)).erase c0).erase c1).erase c2)),
      p1a ∈ T ∧ p1b ∈ T ∧ p2a ∈ T ∧ p2b ∈ T ∧
      ({p1a, p1b, p2a, p2b} : Finset (Finset (Fin 13))).card = 4 ∧
      Disjoint p1a p1b ∧ Disjoint p2a p2b ∧
      c1 ≠ c0 ∧ c2 ≠ c0 ∧ c1 ≠ c2 ∧
      c1 ∈ H.avail p1a ∧ c1 ∈ H.avail p1b ∧
      c2 ∈ H.avail p2a ∧ c2 ∈ H.avail p2b ∧
      ∀ t, (f t).1 ∈ H.avail t.1 := by
  obtain ⟨a0, b0, hab0, _, _, hst_eq0⟩ := c2_star_pair H hb3 c0
  -- Orient (a, b) so that |Ta| >= |Tb| (hence (|Ta|, |Tb|) ∈ {(5, 2), (4, 3)})!
  have horient : ∃ a b : Fin 13, a ≠ b ∧ (H.starTri c0).erase H.v0 = {a, b} ∧
      ((T.filter fun t => a ∈ t).card = 5 ∧ (T.filter fun t => b ∈ t).card = 2 ∨
       (T.filter fun t => a ∈ t).card = 4 ∧ (T.filter fun t => b ∈ t).card = 3) := by
    let Ta0 := T.filter fun t => a0 ∈ t
    let Tb0 := T.filter fun t => b0 ∈ t
    have hpart0 : ∀ t ∈ T, (a0 ∈ t ∧ b0 ∉ t) ∨ (b0 ∈ t ∧ a0 ∉ t) := fun t ht => by
      have htL : t ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht; exact ht.1.1
      have hv0 : H.v0 ∉ t := by rw [hT_def, mem_filter] at ht; exact ht.2
      exact c2_hit_mem_pair H hlin c0 a0 b0 hab0 hst_eq0 t htL hv0 (hC2 t ht)
    have hdisj0 : Disjoint Ta0 Tb0 := disjoint_left.mpr fun t h1 h2 =>
      (hpart0 t (mem_filter.mp h1).1).elim (fun h => h.2 (mem_filter.mp h2).2) (fun h => h.2 (mem_filter.mp h1).2)
    have hun0 : Ta0 ∪ Tb0 = T := by
      ext t; simp only [Ta0, Tb0, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun ht => (hpart0 t ht).elim (fun h => Or.inl ⟨ht, h.1⟩) (fun h => Or.inr ⟨ht, h.1⟩)⟩
    have hsum0 : Ta0.card + Tb0.card = 7 := by rw [← card_union_of_disjoint hdisj0, hun0, hT7]
    have ha5 : Ta0.card ≤ 5 := c2_side_card_le5 hL3 hlin hb3 H T hT_def.subset c0 a0 (hst_eq0 ▸ mem_insert_self _ _)
    have hb5 : Tb0.card ≤ 5 := c2_side_card_le5 hL3 hlin hb3 H T hT_def.subset c0 b0 (hst_eq0 ▸ mem_insert_of_mem (mem_singleton_self _))
    by_cases hge : Tb0.card ≤ Ta0.card
    · refine ⟨a0, b0, hab0, hst_eq0, ?_⟩
      change Ta0.card = 5 ∧ Tb0.card = 2 ∨ Ta0.card = 4 ∧ Tb0.card = 3
      omega
    · refine ⟨b0, a0, hab0.symm, by rw [hst_eq0, pair_comm], ?_⟩
      change Tb0.card = 5 ∧ Ta0.card = 2 ∨ Tb0.card = 4 ∧ Ta0.card = 3
      omega
  obtain ⟨a, b, hab, hst_eq, hsplit⟩ := horient
  let Ta := T.filter fun t => a ∈ t
  let Tb := T.filter fun t => b ∈ t
  have ha_mem : a ∈ (H.starTri c0).erase H.v0 := hst_eq ▸ mem_insert_self a {b}
  have hb_mem : b ∈ (H.starTri c0).erase H.v0 := hst_eq ▸ mem_insert_of_mem (mem_singleton_self b)
  have hpart : ∀ t ∈ T, (a ∈ t ∧ b ∉ t) ∨ (b ∈ t ∧ a ∉ t) := fun t ht => by
    have htL : t ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht; exact ht.1.1
    have hv0 : H.v0 ∉ t := by rw [hT_def, mem_filter] at ht; exact ht.2
    exact c2_hit_mem_pair H hlin c0 a b hab hst_eq t htL hv0 (hC2 t ht)
  have hdisj_ab : Disjoint Ta Tb := disjoint_left.mpr fun t h1 h2 =>
    (hpart t (mem_filter.mp h1).1).elim (fun h => h.2 (mem_filter.mp h2).2) (fun h => h.2 (mem_filter.mp h1).2)
  have hun_ab : Ta ∪ Tb = T := by
    ext t; simp only [Ta, Tb, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun ht => (hpart t ht).elim (fun h => Or.inl ⟨ht, h.1⟩) (fun h => Or.inr ⟨ht, h.1⟩)⟩
  have hnotboth_a : ∀ t ∈ T, a ∈ t → b ∉ t := fun t ht ha => (hpart t ht).elim And.right (fun h => absurd ha h.2)
  have hnotboth_b : ∀ t ∈ T, b ∈ t → a ∉ t := fun t ht hb => (hpart t ht).elim (fun h => absurd hb h.2) And.right
  rcases hsplit with ⟨hTa5, hTb2⟩ | ⟨hTa4, hTb3⟩
  · -- Case (5, 2): Tb = {b1, b2}
    change Tb.card = 2 at hTb2
    obtain ⟨b1, b2, hb12, hTb_eq⟩ := card_eq_two.mp hTb2
    have hb1 : b1 ∈ Tb := hTb_eq ▸ mem_insert_self b1 {b2}
    have hb2 : b2 ∈ Tb := hTb_eq ▸ mem_insert_of_mem (mem_singleton_self b2)
    have hb1T := (mem_filter.mp hb1).1; have hbb1 := (mem_filter.mp hb1).2
    have hb2T := (mem_filter.mp hb2).1; have hbb2 := (mem_filter.mp hb2).2
    by_cases hhit_eq : H.hit b1 = H.hit b2
    · -- Subcase H.hit b1 = H.hit b2: ANY Hall-5 bijection f_a : Ta ≃ R5 works!
      obtain ⟨fa, hfa⟩ := c2_side_hall_five hL3 hlin hb3 H T hT_def c0 a ha_mem hTa5
      let R5 : Finset (Fin 6) := Finset.univ.erase c0
      let B1 : Finset ↑R5 := R5.attach.filter fun c => c.1 ∈ H.avail b1 ∧ Disjoint (fa.symm c).1 b1
      let B2 : Finset ↑R5 := R5.attach.filter fun c => c.1 ∈ H.avail b2 ∧ Disjoint (fa.symm c).1 b2
      have hB_pos : ∀ (bx : (Finset (Fin 13))) (hbx : bx ∈ Tb),
          1 ≤ (R5.attach.filter fun c => c.1 ∈ H.avail bx ∧ Disjoint (fa.symm c).1 bx).card := by
        intro bx hbx
        have hbxT := (mem_filter.mp hbx).1; have hbbx := (mem_filter.mp hbx).2
        have hbx' : bx ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hbxT
        let Av := R5.attach.filter fun c => c.1 ∈ H.avail bx
        have hAv3 : Av.card = 3 := by
          have heq : Av.image Subtype.val = H.avail bx := by
            ext c; simp only [Av, mem_image, mem_filter, mem_attach, true_and]
            exact ⟨fun ⟨c', hc', heq⟩ => heq ▸ hc', fun hc => ⟨⟨c, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hc).2 (h ▸ hC2 bx hbxT), mem_univ c⟩⟩, hc, rfl⟩⟩
          rw [← card_image_of_injective Av Subtype.val_injective, heq, H.avail_card_eq_three hlin hb3 bx hbx']
        have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a bx hbxT hbbx (hnotboth_b bx hbxT hbbx)
        change (Ta.filter fun ta => (ta ∩ bx).Nonempty).card ≤ 2 at hinter
        have hbad_le2 : (Av.filter fun c => ((fa.symm c).1 ∩ bx).Nonempty).card ≤ 2 := by
          have hsub : (Av.filter fun c => ((fa.symm c).1 ∩ bx).Nonempty).image (fun c => (fa.symm c).1) ⊆
              Ta.filter fun ta => (ta ∩ bx).Nonempty := fun ta hta => by
            obtain ⟨c, hc, rfl⟩ := mem_image.mp hta
            exact mem_filter.mpr ⟨(fa.symm c).2, (mem_filter.mp hc).2⟩
          have hle := (card_le_card hsub).trans hinter
          rw [card_image_of_injective _ (fun x y h => fa.symm.injective (Subtype.ext h))] at hle; exact hle
        have hsp : (Av \ (Av.filter fun c => ((fa.symm c).1 ∩ bx).Nonempty)).card =
            Av.card - (Av.filter fun c => ((fa.symm c).1 ∩ bx).Nonempty).card := card_sdiff_of_subset (filter_subset _ _)
        have heq : Av \ (Av.filter fun c => ((fa.symm c).1 ∩ bx).Nonempty) =
            R5.attach.filter fun c => c.1 ∈ H.avail bx ∧ Disjoint (fa.symm c).1 bx := by
          ext c; simp only [Av, mem_sdiff, mem_filter, mem_attach, true_and, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
        rw [heq, hAv3] at hsp
        omega
      have hB1_pos := hB_pos b1 hb1
      have hB2_pos := hB_pos b2 hb2
      -- Can B1 ∪ B2 have card 1 (i.e. B1 = B2 = {c*})? NO: then the 2 colors of H.avail b1 \ {c*} give 2 triples of Ta
      -- BOTH intersecting BOTH b1 and b2 => 4-clone (C3)!
      have hpair_c : ∃ c1 ∈ B1, ∃ c2 ∈ B2, c1 ≠ c2 := by
        by_contra hno; push Not at hno
        obtain ⟨c1, hc1⟩ := card_pos.mp hB1_pos
        obtain ⟨c2, hc2⟩ := card_pos.mp hB2_pos
        have hce : c1 = c2 := hno c1 hc1 c2 hc2
        subst hce
        have hB1_eq : B1 = {c1} := eq_of_subset_of_card_le (fun c hc => mem_singleton.mpr (hno c hc c1 hc2))
          (by rw [card_singleton]; exact hB1_pos)
        have hB2_eq : B2 = {c1} := eq_of_subset_of_card_le (fun c hc => mem_singleton.mpr (hno c1 hc1 c hc).symm)
          (by rw [card_singleton]; exact hB2_pos)
        let Av := R5.attach.filter fun c => c.1 ∈ H.avail b1
        have hAv3 : Av.card = 3 := by
          have hb1' : b1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb1T
          have heq : Av.image Subtype.val = H.avail b1 := by
            ext c; simp only [Av, mem_image, mem_filter, mem_attach, true_and]
            exact ⟨fun ⟨c', hc', heq⟩ => heq ▸ hc', fun hc => ⟨⟨c, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hc).2 (h ▸ hC2 b1 hb1T), mem_univ c⟩⟩, hc, rfl⟩⟩
          rw [← card_image_of_injective Av Subtype.val_injective, heq, H.avail_card_eq_three hlin hb3 b1 hb1']
        have hc1Av : c1 ∈ Av := mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hc1).2.1⟩
        have h2 : (Av.erase c1).card = 2 := by rw [card_erase_of_mem hc1Av, hAv3]
        obtain ⟨d1, d2, hd12, hdeq⟩ := card_eq_two.mp h2
        have hd1 : d1 ∈ Av.erase c1 := hdeq ▸ mem_insert_self d1 {d2}
        have hd2 : d2 ∈ Av.erase c1 := hdeq ▸ mem_insert_of_mem (mem_singleton_self d2)
        have hhit_eq_b1 : ∀ d ∈ Av.erase c1, H.hit (fa.symm d).1 = H.hit b1 := fun d hd => by
          have hdAv := (mem_erase.mp hd).2; have hdne := (mem_erase.mp hd).1
          have hnd1 : ¬ Disjoint (fa.symm d).1 b1 := fun h => hdne (mem_singleton.mp (hB1_eq ▸ mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hdAv).2, h⟩))
          have hnd2 : ¬ Disjoint (fa.symm d).1 b2 := fun h => hdne (mem_singleton.mp (hB2_eq ▸ mem_filter.mpr ⟨mem_attach _ _,
            by rw [H1Star.avail, ← hhit_eq]; exact (mem_filter.mp hdAv).2, h⟩))
          obtain ⟨z1, hz1⟩ := not_disjoint_iff.mp hnd1
          obtain ⟨z2, hz2⟩ := not_disjoint_iff.mp hnd2
          have huT := (mem_filter.mp (fa.symm d).2).1; have hau := (mem_filter.mp (fa.symm d).2).2
          have hz1u := hz1.1; have hz1b1 := hz1.2
          have hz2u := hz2.1; have hz2b2 := hz2.2
          have hz1_nea : z1 ≠ a := fun h => hnotboth_b b1 hb1T hbb1 (h ▸ hz1b1)
          have hz2_nea : z2 ≠ a := fun h => hnotboth_b b2 hb2T hbb2 (h ▸ hz2b2)
          have hz1_neb : z1 ≠ b := fun h => hnotboth_a _ huT hau (h ▸ hz1u)
          have hz2_neb : z2 ≠ b := fun h => hnotboth_a _ huT hau (h ▸ hz2u)
          have hb1L : b1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hb1T; exact hb1T.1.1
          have hb2L : b2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hb2T; exact hb2T.1.1
          have hdisj_b12 := c2_side_disj_erase hlin b b1 b2 hb1L hb2L hb12 hbb1 hbb2
          have hz12 : z1 ≠ z2 := fun h => disjoint_left.mp hdisj_b12
            (mem_erase.mpr ⟨hz1_neb, hz1b1⟩) (h ▸ mem_erase.mpr ⟨hz2_neb, hz2b2⟩)
          have hu3 : (fa.symm d).1.card = 3 := by
            have h' : (fa.symm d).1 ∈ L3.filter fun b => H.v0 ∉ b := hT_def ▸ huT
            rw [hL3, mem_filter, mem_filter] at h'; have := hb3 _ h'.1.1; omega
          have hu_eq : (fa.symm d).1 = {a, z1, z2} := (eq_of_subset_of_card_le
            (insert_subset hau (insert_subset hz1u (singleton_subset_iff.mpr hz2u)))
            (by rw [card_insert_of_notMem (by simp [hz1_nea.symm, hz2_nea.symm]), card_pair hz12, hu3])).symm
          have hsub : H.hit (fa.symm d).1 ⊆ H.hit b1 := fun c hc => by
            obtain ⟨z, hzu, rfl⟩ := mem_image.mp hc
            rw [hu_eq, mem_insert, mem_insert, mem_singleton] at hzu
            rcases hzu with hza | hzz1 | hzz2
            · rw [hza]
              have hca := H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2
              have hcb := H.hcol_unique b (mem_erase.mp hb_mem).1 c0 (mem_erase.mp hb_mem).2
              rw [hca, ← hcb]; exact mem_image_of_mem H.colOf hbb1
            · rw [hzz1]; exact mem_image_of_mem H.colOf hz1b1
            · rw [hzz2, hhit_eq]; exact mem_image_of_mem H.colOf hz2b2
          have hu' : (fa.symm d).1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
          have hb1' : b1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb1T
          exact eq_of_subset_of_card_le hsub (by rw [H.hit_card_eq_three hlin hb3 _ hu', H.hit_card_eq_three hlin hb3 b1 hb1'])
        let u1 := (fa.symm d1).1; let u2 := (fa.symm d2).1
        have hu1Ta : u1 ∈ Ta := (fa.symm d1).2
        have hu2Ta : u2 ∈ Ta := (fa.symm d2).2
        have hne12 : u1 ≠ u2 := fun h => hd12 (fa.symm.injective (Subtype.ext h))
        have hsub4 : ({b1, b2, u1, u2} : Finset (Finset (Fin 13))) ⊆ T.filter fun t => H.hit t = H.hit b1 :=
          insert_subset (mem_filter.mpr ⟨hb1T, rfl⟩)
            (insert_subset (mem_filter.mpr ⟨hb2T, hhit_eq.symm⟩)
              (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hu1Ta).1, hhit_eq_b1 d1 hd1⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hu2Ta).1, hhit_eq_b1 d2 hd2⟩))))
        have hb1u1 : b1 ≠ u1 := fun h => disjoint_left.mp hdisj_ab hu1Ta (h ▸ hb1)
        have hb1u2 : b1 ≠ u2 := fun h => disjoint_left.mp hdisj_ab hu2Ta (h ▸ hb1)
        have hb2u1 : b2 ≠ u1 := fun h => disjoint_left.mp hdisj_ab hu1Ta (h ▸ hb2)
        have hb2u2 : b2 ≠ u2 := fun h => disjoint_left.mp hdisj_ab hu2Ta (h ▸ hb2)
        have h4 : ({b1, b2, u1, u2} : Finset (Finset (Fin 13))).card = 4 := by
          rw [card_insert_of_notMem (by simp [hb12, hb1u1, hb1u2]),
            card_insert_of_notMem (by simp [hb2u1, hb2u2]), card_pair hne12]
        have := (card_le_card hsub4).trans (hnoC3 (H.hit b1)); omega
      obtain ⟨c1, hc1, c2, hc2, hc12⟩ := hpair_c
      let p1a := (fa.symm c1).1; let p2a := (fa.symm c2).1
      have hp1aTa : p1a ∈ Ta := (fa.symm c1).2; have hp2aTa : p2a ∈ Ta := (fa.symm c2).2
      have hp12a : p1a ≠ p2a := fun h => hc12 (fa.symm.injective (Subtype.ext h))
      have hcard4 : ({p1a, b1, p2a, b2} : Finset (Finset (Fin 13))).card = 4 := by
        have h1 : p1a ≠ b1 := fun h => disjoint_left.mp hdisj_ab hp1aTa (h ▸ hb1)
        have h2 : p1a ≠ b2 := fun h => disjoint_left.mp hdisj_ab hp1aTa (h ▸ hb2)
        have h3 : p2a ≠ b1 := fun h => disjoint_left.mp hdisj_ab hp2aTa (h ▸ hb1)
        have h4 : p2a ≠ b2 := fun h => disjoint_left.mp hdisj_ab hp2aTa (h ▸ hb2)
        rw [card_insert_of_notMem (by simp [h1, hp12a, h2]), card_insert_of_notMem (by simp [h3.symm, hb12]), card_pair h4]
      let Rem := (((T.erase p1a).erase b1).erase p2a).erase b2
      have hRem_sub : ∀ t ∈ Rem, t ∈ Ta := fun t ht => by
        have htT := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2).2
        rw [← hun_ab, mem_union] at htT
        refine htT.resolve_right fun htTb => ?_
        rw [hTb_eq, mem_insert, mem_singleton] at htTb
        rcases htTb with rfl | rfl
        · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).1 rfl
        · exact (mem_erase.mp ht).1 rfl
      have hRem3 : Rem.card = 3 := by
        have h1 : b2 ≠ p2a := fun h => disjoint_left.mp hdisj_ab hp2aTa (h ▸ hb2)
        have h2 : b2 ≠ p1a := fun h => disjoint_left.mp hdisj_ab hp1aTa (h ▸ hb2)
        have h3 : p2a ≠ b1 := fun h => disjoint_left.mp hdisj_ab hp2aTa (h ▸ hb1)
        have h4 : b1 ≠ p1a := fun h => disjoint_left.mp hdisj_ab hp1aTa (h ▸ hb1)
        rw [card_erase_of_mem (mem_erase.mpr ⟨h1, mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨h2, hb2T⟩⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨h3, mem_erase.mpr ⟨hp12a.symm, (mem_filter.mp hp2aTa).1⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨h4, hb1T⟩), card_erase_of_mem (mem_filter.mp hp1aTa).1, hT7]
      let ffun : ↑Rem → ↑(((Finset.univ.erase c0).erase c1.1).erase c2.1) := fun t =>
        ⟨(fa ⟨t.1, hRem_sub t.1 t.2⟩).1,
         mem_erase.mpr ⟨fun h => (mem_erase.mp (mem_erase.mp t.2).2).1
             (by have := congrArg (fun x => (fa.symm x).1) (Subtype.ext h : fa ⟨t.1, hRem_sub t.1 t.2⟩ = c2); simpa using this),
           mem_erase.mpr ⟨fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp t.2).2).2).2).1
             (by have := congrArg (fun x => (fa.symm x).1) (Subtype.ext h : fa ⟨t.1, hRem_sub t.1 t.2⟩ = c1); simpa using this),
             (fa ⟨t.1, hRem_sub t.1 t.2⟩).2⟩⟩⟩
      have hfinj : Function.Injective ffun := fun t1 t2 heq => by
        have hval := congrArg Subtype.val heq
        have hteq : (⟨t1.1, hRem_sub t1.1 t1.2⟩ : ↑Ta) = ⟨t2.1, hRem_sub t2.1 t2.2⟩ := fa.injective (Subtype.ext hval)
        have hval_t := congrArg Subtype.val hteq
        exact Subtype.ext hval_t
      have hc1ne0 : c1.1 ≠ c0 := (mem_erase.mp c1.2).1
      have hc2ne0 : c2.1 ≠ c0 := (mem_erase.mp c2.2).1
      have hc12' : c1.1 ≠ c2.1 := fun h => hc12 (Subtype.ext h)
      have hR3 : (((Finset.univ : Finset (Fin 6)).erase c0).erase c1.1 |>.erase c2.1).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hc12'.symm, mem_erase.mpr ⟨hc2ne0, mem_univ _⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hc1ne0, mem_univ _⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
      have hfbij : Function.Bijective ffun := (Fintype.bijective_iff_injective_and_card ffun).mpr
        ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hRem3, hR3]⟩
      exact ⟨p1a, b1, p2a, b2, c1.1, c2.1, Equiv.ofBijective ffun hfbij,
        (mem_filter.mp hp1aTa).1, hb1T, (mem_filter.mp hp2aTa).1, hb2T, hcard4,
        (mem_filter.mp hc1).2.2, (mem_filter.mp hc2).2.2, hc1ne0, hc2ne0, hc12',
        by simpa [p1a] using hfa (fa.symm c1), (mem_filter.mp hc1).2.1,
        by simpa [p2a] using hfa (fa.symm c2), (mem_filter.mp hc2).2.1,
        fun t => hfa ⟨t.1, hRem_sub t.1 t.2⟩⟩
    · -- Subcase H.hit b1 ≠ H.hit b2: pick c1 ∈ H.hit b2 \ H.hit b1, pair (a1, b1) at c1, Hall-4 on Ta.erase a1, drop b2!
      have hb1' : b1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb1T
      have hb2' : b2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hb2T
      have hdiff_ne : (H.hit b2 \ H.hit b1).Nonempty := by
        by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
        exact hhit_eq (eq_of_subset_of_card_le hem
          (by rw [H.hit_card_eq_three hlin hb3 b1 hb1', H.hit_card_eq_three hlin hb3 b2 hb2'])).symm
      obtain ⟨c1, hc1⟩ := hdiff_ne
      have hc1_b2 : c1 ∈ H.hit b2 := (mem_sdiff.mp hc1).1
      have hc1_av_b1 : c1 ∈ H.avail b1 := mem_sdiff.mpr ⟨mem_univ c1, (mem_sdiff.mp hc1).2⟩
      have hc1ne0 : c1 ≠ c0 := fun h => (mem_sdiff.mp hc1).2 (h ▸ hC2 b1 hb1T)
      -- 3 triples of Ta have c1 ∈ avail (since deg_a(c1) = 2), and b1 intersects <= 2 => pick a1 ∈ Ta disjoint from b1!
      have hAc1_3 : (Ta.filter fun t => c1 ∈ H.avail t).card = 3 := by
        have hsp : (Ta \ (Ta.filter fun t => c1 ∈ H.hit t)).card =
            Ta.card - (Ta.filter fun t => c1 ∈ H.hit t).card := card_sdiff_of_subset (filter_subset _ _)
        have heq : Ta \ (Ta.filter fun t => c1 ∈ H.hit t) = Ta.filter fun t => c1 ∈ H.avail t := by
          ext t; simp only [mem_sdiff, mem_filter, not_and, H1Star.avail, mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
        have hd2 := c2_side_exact_deg2_of_five hL3 hlin hb3 H T hT_def.subset c0 a ha_mem hTa5 c1 hc1ne0
        change (Ta.filter fun t => c1 ∈ H.hit t).card = 2 at hd2
        rw [heq, hTa5, hd2] at hsp; exact hsp
      have hinter1 := c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a b1 hb1T hbb1 (hnotboth_b b1 hb1T hbb1)
      change (Ta.filter fun ta => (ta ∩ b1).Nonempty).card ≤ 2 at hinter1
      have hpos1 : 0 < ((Ta.filter fun t => c1 ∈ H.avail t).filter fun t => Disjoint t b1).card := by
        have hsp : ((Ta.filter fun t => c1 ∈ H.avail t) \ ((Ta.filter fun t => c1 ∈ H.avail t).filter fun t => (t ∩ b1).Nonempty)).card =
            (Ta.filter fun t => c1 ∈ H.avail t).card - ((Ta.filter fun t => c1 ∈ H.avail t).filter fun t => (t ∩ b1).Nonempty).card :=
          card_sdiff_of_subset (filter_subset _ _)
        have heq : (Ta.filter fun t => c1 ∈ H.avail t) \ ((Ta.filter fun t => c1 ∈ H.avail t).filter fun t => (t ∩ b1).Nonempty) =
            (Ta.filter fun t => c1 ∈ H.avail t).filter fun t => Disjoint t b1 := by
          ext t; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
        rw [heq, hAc1_3] at hsp
        have hle2 : ((Ta.filter fun t => c1 ∈ H.avail t).filter fun t => (t ∩ b1).Nonempty).card ≤ 2 :=
          (card_le_card fun t ht => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1, (mem_filter.mp ht).2⟩).trans hinter1
        omega
      obtain ⟨p1a, hp1a⟩ := card_pos.mp hpos1
      have hp1aTa := (mem_filter.mp (mem_filter.mp hp1a).1).1
      have hc1_p1a := (mem_filter.mp (mem_filter.mp hp1a).1).2
      have hdisj1 := (mem_filter.mp hp1a).2
      -- Hall-4 on Ta.erase p1a into R4 = (univ.erase c0).erase c1!
      obtain ⟨f4, hf4⟩ := c2_side_hall_four hL3 hlin hb3 H T hT_def c0 c1 hc1ne0 a ha_mem hTa5 p1a hp1aTa
      -- H.avail b2 ⊆ R4 (size 3!), and b2 intersects <= 2 triples of Ta => pick c2 ∈ H.avail b2 with Disjoint (f4.symm c2) b2!
      let R4 : Finset (Fin 6) := ((Finset.univ : Finset (Fin 6)).erase c0).erase c1
      let Av2 := R4.attach.filter fun c => c.1 ∈ H.avail b2
      have hAv2_3 : Av2.card = 3 := by
        have heq : Av2.image Subtype.val = H.avail b2 := by
          ext c; simp only [Av2, mem_image, mem_filter, mem_attach, true_and]
          refine ⟨fun ⟨c', hc', heq⟩ => heq ▸ hc', fun hc => ⟨⟨c, mem_erase.mpr ⟨fun h => (mem_sdiff.mp hc).2 (h ▸ hc1_b2),
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp hc).2 (h ▸ hC2 b2 hb2T), mem_univ c⟩⟩⟩, hc, rfl⟩⟩
        rw [← card_image_of_injective Av2 Subtype.val_injective, heq, H.avail_card_eq_three hlin hb3 b2 hb2']
      have hinter2 := c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a b2 hb2T hbb2 (hnotboth_b b2 hb2T hbb2)
      change (Ta.filter fun ta => (ta ∩ b2).Nonempty).card ≤ 2 at hinter2
      have hpos2 : 0 < (Av2.filter fun c => Disjoint (f4.symm c).1 b2).card := by
        have hsp : (Av2 \ (Av2.filter fun c => ((f4.symm c).1 ∩ b2).Nonempty)).card =
            Av2.card - (Av2.filter fun c => ((f4.symm c).1 ∩ b2).Nonempty).card := card_sdiff_of_subset (filter_subset _ _)
        have heq : Av2 \ (Av2.filter fun c => ((f4.symm c).1 ∩ b2).Nonempty) = Av2.filter fun c => Disjoint (f4.symm c).1 b2 := by
          ext c; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
        rw [heq, hAv2_3] at hsp
        have hle2 : (Av2.filter fun c => ((f4.symm c).1 ∩ b2).Nonempty).card ≤ 2 := by
          have hsub : (Av2.filter fun c => ((f4.symm c).1 ∩ b2).Nonempty).image (fun c => (f4.symm c).1) ⊆
              Ta.filter fun ta => (ta ∩ b2).Nonempty := fun ta hta => by
            obtain ⟨c, hc, rfl⟩ := mem_image.mp hta
            exact mem_filter.mpr ⟨(mem_erase.mp (f4.symm c).2).2, (mem_filter.mp hc).2⟩
          have hle := (card_le_card hsub).trans hinter2
          rw [card_image_of_injective _ (fun x y h => f4.symm.injective (Subtype.ext h))] at hle; exact hle
        omega
      obtain ⟨c2, hc2⟩ := card_pos.mp hpos2
      let p2a := (f4.symm c2).1
      have hp2a_er := (f4.symm c2).2
      have hp2aTa : p2a ∈ Ta := (mem_erase.mp hp2a_er).2
      have hp12a : p1a ≠ p2a := (mem_erase.mp hp2a_er).1.symm
      have hc2ne1 : c2.1 ≠ c1 := (mem_erase.mp c2.2).1
      have hc2ne0 : c2.1 ≠ c0 := (mem_erase.mp (mem_erase.mp c2.2).2).1
      have hcard4 : ({p1a, b1, p2a, b2} : Finset (Finset (Fin 13))).card = 4 := by
        have h1 : p1a ≠ b1 := fun h => disjoint_left.mp hdisj_ab hp1aTa (h ▸ hb1)
        have h2 : p1a ≠ b2 := fun h => disjoint_left.mp hdisj_ab hp1aTa (h ▸ hb2)
        have h3 : p2a ≠ b1 := fun h => disjoint_left.mp hdisj_ab hp2aTa (h ▸ hb1)
        have h4 : p2a ≠ b2 := fun h => disjoint_left.mp hdisj_ab hp2aTa (h ▸ hb2)
        rw [card_insert_of_notMem (by simp [h1, hp12a, h2]), card_insert_of_notMem (by simp [h3.symm, hb12]), card_pair h4]
      let Rem := (((T.erase p1a).erase b1).erase p2a).erase b2
      have hRem_sub : ∀ t ∈ Rem, t ∈ Ta.erase p1a := fun t ht => by
        have htT := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2).2
        have hnep1a := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2).1
        rw [← hun_ab, mem_union] at htT
        refine mem_erase.mpr ⟨hnep1a, htT.resolve_right fun htTb => ?_⟩
        rw [hTb_eq, mem_insert, mem_singleton] at htTb
        rcases htTb with rfl | rfl
        · exact (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).1 rfl
        · exact (mem_erase.mp ht).1 rfl
      have hRem3 : Rem.card = 3 := by
        have h1 : b2 ≠ p2a := fun h => disjoint_left.mp hdisj_ab hp2aTa (h ▸ hb2)
        have h2 : b2 ≠ p1a := fun h => disjoint_left.mp hdisj_ab hp1aTa (h ▸ hb2)
        have h3 : p2a ≠ b1 := fun h => disjoint_left.mp hdisj_ab hp2aTa (h ▸ hb1)
        have h4 : b1 ≠ p1a := fun h => disjoint_left.mp hdisj_ab hp1aTa (h ▸ hb1)
        rw [card_erase_of_mem (mem_erase.mpr ⟨h1, mem_erase.mpr ⟨hb12.symm, mem_erase.mpr ⟨h2, hb2T⟩⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨h3, mem_erase.mpr ⟨hp12a.symm, (mem_filter.mp hp2aTa).1⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨h4, hb1T⟩), card_erase_of_mem (mem_filter.mp hp1aTa).1, hT7]
      let ffun : ↑Rem → ↑(((Finset.univ.erase c0).erase c1).erase c2.1) := fun t =>
        ⟨(f4 ⟨t.1, hRem_sub t.1 t.2⟩).1,
         mem_erase.mpr ⟨fun h => (mem_erase.mp (mem_erase.mp t.2).2).1
           (by have := congrArg (fun x => (f4.symm x).1) (Subtype.ext h : f4 ⟨t.1, hRem_sub t.1 t.2⟩ = c2); simpa using this),
           (f4 ⟨t.1, hRem_sub t.1 t.2⟩).2⟩⟩
      have hfinj : Function.Injective ffun := fun t1 t2 heq => by
        have hval := congrArg Subtype.val heq
        have hteq : (⟨t1.1, hRem_sub t1.1 t1.2⟩ : ↑(Ta.erase p1a)) = ⟨t2.1, hRem_sub t2.1 t2.2⟩ := f4.injective (Subtype.ext hval)
        have hval_t := congrArg Subtype.val hteq
        exact Subtype.ext hval_t
      have hR3 : (((Finset.univ : Finset (Fin 6)).erase c0).erase c1 |>.erase c2.1).card = 3 := by
        rw [card_erase_of_mem c2.2, card_erase_of_mem (mem_erase.mpr ⟨hc1ne0, mem_univ c1⟩),
          card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
      have hfbij : Function.Bijective ffun := (Fintype.bijective_iff_injective_and_card ffun).mpr
        ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hRem3, hR3]⟩
      exact ⟨p1a, b1, p2a, b2, c1, c2.1, Equiv.ofBijective ffun hfbij,
        (mem_filter.mp hp1aTa).1, hb1T, (mem_filter.mp hp2aTa).1, hb2T, hcard4,
        hdisj1, (mem_filter.mp hc2).2, hc1ne0, hc2ne0, hc2ne1.symm,
        hc1_p1a, hc1_av_b1, by simpa [p2a] using hf4 (f4.symm c2), (mem_filter.mp (mem_filter.mp hc2).1).2,
        fun t => hf4 ⟨t.1, hRem_sub t.1 t.2⟩⟩
  · -- Case (4, 3): use c2_seven_pigeon43_witness + c2_side_hall_three + pigeonhole on b0!
    obtain ⟨b0, b1, b2, x, y, a1, hb0, hb1, hb2, h01, h02, h12, hh0, hxne, hyne, hxy,
      hxb1, hyb2, ha1, hdisj1, hxa1, hnoc⟩ :=
      c2_seven_pigeon43_witness hL3 hlin hb3 H T hT_def c0 hC2 hnoC3 a b hab hst_eq hTa4 hTb3
    obtain ⟨f3, hf3⟩ := c2_side_hall_three hL3 hlin hb3 H T hT_def c0 x y hxne hyne hxy a ha_mem hTa4 a1 ha1 hnoc
    -- All 3 colors of R3 = ((univ.erase c0).erase x).erase y = H.avail b0 are held by singles of Ta.erase a1!
    -- Since b0 intersects <= 2 triples of Ta, pick c2 ∈ R3 with Disjoint (f3.symm c2) b0!
    let R3 : Finset (Fin 6) := (((Finset.univ : Finset (Fin 6)).erase c0).erase x).erase y
    have hR3_eq : R3 = H.avail b0 := by
      ext c; simp only [R3, H1Star.avail, hh0, mem_erase, mem_sdiff, mem_univ, mem_insert, mem_singleton, and_true, true_and]
      tauto
    have hR3_card : R3.card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_erase.mpr ⟨hyne, mem_univ y⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hxne, mem_univ x⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
    have hb0T := (mem_filter.mp hb0).1; have hbb0 := (mem_filter.mp hb0).2
    have hb1T := (mem_filter.mp hb1).1; have hb2T := (mem_filter.mp hb2).1
    have hinter0 := c2_cross_inter_le2 hL3 hlin hb3 H T hT_def.subset a b hnotboth_a b0 hb0T hbb0 (hnotboth_b b0 hb0T hbb0)
    change (Ta.filter fun ta => (ta ∩ b0).Nonempty).card ≤ 2 at hinter0
    have hpos0 : 0 < (R3.attach.filter fun c => Disjoint (f3.symm c).1 b0).card := by
      have hsp : (R3.attach \ (R3.attach.filter fun c => ((f3.symm c).1 ∩ b0).Nonempty)).card =
          R3.attach.card - (R3.attach.filter fun c => ((f3.symm c).1 ∩ b0).Nonempty).card := card_sdiff_of_subset (filter_subset _ _)
      have heq : R3.attach \ (R3.attach.filter fun c => ((f3.symm c).1 ∩ b0).Nonempty) =
          R3.attach.filter fun c => Disjoint (f3.symm c).1 b0 := by
        ext c; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
      rw [heq, card_attach, hR3_card] at hsp
      have hle2 : (R3.attach.filter fun c => ((f3.symm c).1 ∩ b0).Nonempty).card ≤ 2 := by
        have hsub : (R3.attach.filter fun c => ((f3.symm c).1 ∩ b0).Nonempty).image (fun c => (f3.symm c).1) ⊆
            Ta.filter fun ta => (ta ∩ b0).Nonempty := fun ta hta => by
          obtain ⟨c, hc, rfl⟩ := mem_image.mp hta
          exact mem_filter.mpr ⟨(mem_erase.mp (f3.symm c).2).2, (mem_filter.mp hc).2⟩
        have hle := (card_le_card hsub).trans hinter0
        rw [card_image_of_injective _ (fun x y h => f3.symm.injective (Subtype.ext h))] at hle; exact hle
      omega
    obtain ⟨c2, hc2⟩ := card_pos.mp hpos0
    let a2 := (f3.symm c2).1
    have ha2_er := (f3.symm c2).2
    have ha2Ta : a2 ∈ Ta := (mem_erase.mp ha2_er).2
    have ha12 : a1 ≠ a2 := (mem_erase.mp ha2_er).1.symm
    have hc2_ney : c2.1 ≠ y := (mem_erase.mp c2.2).1
    have hc2_nex : c2.1 ≠ x := (mem_erase.mp (mem_erase.mp c2.2).2).1
    have hc2_ne0 : c2.1 ≠ c0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp c2.2).2).2).1
    have hc2_av_b0 : c2.1 ∈ H.avail b0 := hR3_eq ▸ c2.2
    have hdisj2 : Disjoint a2 b0 := (mem_filter.mp hc2).2
    have hcard4 : ({a1, b1, a2, b0} : Finset (Finset (Fin 13))).card = 4 := by
      have h1 : a1 ≠ b1 := fun h => disjoint_left.mp hdisj_ab ha1 (h ▸ hb1)
      have h2 : a1 ≠ b0 := fun h => disjoint_left.mp hdisj_ab ha1 (h ▸ hb0)
      have h3 : a2 ≠ b1 := fun h => disjoint_left.mp hdisj_ab ha2Ta (h ▸ hb1)
      have h4 : a2 ≠ b0 := fun h => disjoint_left.mp hdisj_ab ha2Ta (h ▸ hb0)
      rw [card_insert_of_notMem (by simp [h1, ha12, h2]), card_insert_of_notMem (by simp [h3.symm, h01.symm]), card_pair h4]
    let Rem := (((T.erase a1).erase b1).erase a2).erase b0
    have hTb_eq : Tb = {b0, b1, b2} := (eq_of_subset_of_card_le
      (insert_subset hb0 (insert_subset hb1 (singleton_subset_iff.mpr hb2)))
      (by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12, hTb3])).symm
    have hRem_class : ∀ t ∈ Rem, t = b2 ∨ t ∈ Ta.erase a1 := fun t ht => by
      have htT := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2).2
      have hnea1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2).1
      rw [← hun_ab, mem_union] at htT
      rcases htT with hta | htb
      · exact Or.inr (mem_erase.mpr ⟨hnea1, hta⟩)
      · rw [hTb_eq, mem_insert, mem_insert, mem_singleton] at htb
        rcases htb with rfl | rfl | rfl
        · exact absurd rfl (mem_erase.mp ht).1
        · exact absurd rfl (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).1
        · exact Or.inl rfl
    have hRem3 : Rem.card = 3 := by
      have h1 : b0 ≠ a2 := fun h => disjoint_left.mp hdisj_ab ha2Ta (h ▸ hb0)
      have h2 : b0 ≠ a1 := fun h => disjoint_left.mp hdisj_ab ha1 (h ▸ hb0)
      have h3 : a2 ≠ b1 := fun h => disjoint_left.mp hdisj_ab ha2Ta (h ▸ hb1)
      have h4 : b1 ≠ a1 := fun h => disjoint_left.mp hdisj_ab ha1 (h ▸ hb1)
      rw [card_erase_of_mem (mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h01, mem_erase.mpr ⟨h2, hb0T⟩⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨h3, mem_erase.mpr ⟨ha12.symm, (mem_filter.mp ha2Ta).1⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨h4, hb1T⟩), card_erase_of_mem (mem_filter.mp ha1).1, hT7]
    let R3' : Finset (Fin 6) := (((Finset.univ : Finset (Fin 6)).erase c0).erase x).erase c2.1
    have hR3'_card : R3'.card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hc2_nex, mem_erase.mpr ⟨hc2_ne0, mem_univ _⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hxne, mem_univ _⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
    let ffun : ↑Rem → ↑R3' := fun t =>
      if hb : t.1 = b2 then
        ⟨y, mem_erase.mpr ⟨hc2_ney.symm, mem_erase.mpr ⟨hxy.symm, mem_erase.mpr ⟨hyne, mem_univ y⟩⟩⟩⟩
      else
        let hta : t.1 ∈ Ta.erase a1 := (hRem_class t.1 t.2).resolve_left hb
        ⟨(f3 ⟨t.1, hta⟩).1,
         mem_erase.mpr ⟨fun h => (mem_erase.mp (mem_erase.mp t.2).2).1
           (by have := congrArg (fun z => (f3.symm z).1) (Subtype.ext h : f3 ⟨t.1, hta⟩ = c2); simpa using this),
           (mem_erase.mp (f3 ⟨t.1, hta⟩).2).2⟩⟩
    have hfinj : Function.Injective ffun := by
      intro t1 t2 heq
      by_cases h1 : t1.1 = b2 <;> by_cases h2 : t2.1 = b2
      · exact Subtype.ext (h1.trans h2.symm)
      · simp only [ffun, dif_pos h1, dif_neg h2] at heq
        have hta2 : t2.1 ∈ Ta.erase a1 := (hRem_class t2.1 t2.2).resolve_left h2
        exact absurd (congrArg Subtype.val heq).symm (mem_erase.mp (f3 ⟨t2.1, hta2⟩).2).1
      · simp only [ffun, dif_neg h1, dif_pos h2] at heq
        have hta1 : t1.1 ∈ Ta.erase a1 := (hRem_class t1.1 t1.2).resolve_left h1
        exact absurd (congrArg Subtype.val heq) (mem_erase.mp (f3 ⟨t1.1, hta1⟩).2).1
      · simp only [ffun, dif_neg h1, dif_neg h2] at heq
        have hta1 : t1.1 ∈ Ta.erase a1 := (hRem_class t1.1 t1.2).resolve_left h1
        have hta2 : t2.1 ∈ Ta.erase a1 := (hRem_class t2.1 t2.2).resolve_left h2
        have hval := congrArg Subtype.val heq
        have hteq : (⟨t1.1, hta1⟩ : ↑(Ta.erase a1)) = ⟨t2.1, hta2⟩ := f3.injective (Subtype.ext hval)
        have hval_t := congrArg Subtype.val hteq
        exact Subtype.ext hval_t
    have hfbij : Function.Bijective ffun := (Fintype.bijective_iff_injective_and_card ffun).mpr
      ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hRem3, hR3'_card]⟩
    exact ⟨a1, b1, a2, b0, x, c2.1, Equiv.ofBijective ffun hfbij,
      (mem_filter.mp ha1).1, hb1T, (mem_filter.mp ha2Ta).1, hb0T, hcard4,
      hdisj1, hdisj2, hxne, hc2_ne0, hc2_nex.symm,
      hxa1, hxb1, by simpa [a2] using hf3 (f3.symm c2), hc2_av_b0,
      fun t => by
        change (ffun t).1 ∈ H.avail t.1
        dsimp only [ffun]
        by_cases hb : t.1 = b2
        · rw [dif_pos hb, hb]; exact hyb2
        · rw [dif_neg hb]; exact hf3 ⟨t.1, (hRem_class t.1 t.2).resolve_left hb⟩⟩


end E19H1C2Seven


/-
# H1 Case C2 Closer (`h1_c2_close.lean`)

Degree algebra and top-level `close_of_H1_C2` (`|T| ∈ {6, 7}, C2 ∧ ¬ C3 → False`).
-/

namespace E19H1C2Color

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H1C2Six E19H1C2Seven
open scoped Classical


/- ### Part 3: Top-level `close_of_H1_C2` (`|T| ∈ {6, 7}, C2 ∧ ¬ C3 → False`) -/

/-- Exact degree algebra for `C2` (`c0 ∈ H.hit t` for all `t ∈ T`):
every `v ∉ H.starTri c0` has `d3 v ≤ 3`, and `2 * N1_out + N2_out = 20 - 2 * T.card`,
and `N1.card ≤ 10 - 2 * max(|Ta|, |Tb|)`. -/
private lemma c2_deg_algebra {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (hT67 : T.card = 6 ∨ T.card = 7)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card) :
    let Sc0 := H.starTri c0
    let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
    let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
    (∀ v : Fin 13, v ∉ Sc0 → d3 v ≤ 3) ∧
    (∀ v : Fin 13, v ∈ Sc0 → d3 v ≠ 1) ∧
    2 * N1.card + (N2 \ Sc0).card = 20 - 2 * T.card ∧
    (N2 ∩ Sc0).card ≤ (if T.card = 6 then 1 else 0) ∧
    ((N2 ∩ Sc0).card = 1 → N1.card = 0) ∧
    N1.card ≤ (if T.card = 6 then 4 else 2) := by
  intro Sc0 N1 N2
  obtain ⟨a, b, hab, hav0, hbv0, hst_eq⟩ := c2_star_pair H hb3 c0
  have ha_mem : a ∈ Sc0.erase H.v0 := hst_eq ▸ mem_insert_self a {b}
  have hb_mem : b ∈ Sc0.erase H.v0 := hst_eq ▸ mem_insert_of_mem (mem_singleton_self b)
  let Ta := T.filter fun t => a ∈ t
  let Tb := T.filter fun t => b ∈ t
  have hpart : ∀ t ∈ T, (a ∈ t ∧ b ∉ t) ∨ (b ∈ t ∧ a ∉ t) := fun t ht => by
    have htL : t ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht; exact ht.1.1
    have hv0 : H.v0 ∉ t := by rw [hT_def, mem_filter] at ht; exact ht.2
    exact c2_hit_mem_pair H hlin c0 a b hab hst_eq t htL hv0 (hC2 t ht)
  have hdisj_ab : Disjoint Ta Tb := disjoint_left.mpr fun t h1 h2 =>
    (hpart t (mem_filter.mp h1).1).elim (fun h => h.2 (mem_filter.mp h2).2) (fun h => h.2 (mem_filter.mp h1).2)
  have hun_ab : Ta ∪ Tb = T := by
    ext t; simp only [Ta, Tb, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun ht => (hpart t ht).elim (fun h => Or.inl ⟨ht, h.1⟩) (fun h => Or.inr ⟨ht, h.1⟩)⟩
  have hsum_ab : Ta.card + Tb.card = T.card := by rw [← card_union_of_disjoint hdisj_ab, hun_ab]
  have hTa5 : Ta.card ≤ 5 := c2_side_card_le5 hL3 hlin hb3 H T hT_def.subset c0 a ha_mem
  have hTb5 : Tb.card ≤ 5 := c2_side_card_le5 hL3 hlin hb3 H T hT_def.subset c0 b hb_mem
  have hd3_eq_T : ∀ v : Fin 13, v ≠ H.v0 → d3 v = 1 + (T.filter fun t => v ∈ t).card := fun v hvne => by
    rw [hd3_def v]
    have hst_L3 : H.starTri (H.colOf v) ∈ L3 := hL3 ▸ H.hstar_mem (H.colOf v)
    have hnotT : H.starTri (H.colOf v) ∉ T := fun h => by
      rw [hT_def, mem_filter] at h; exact h.2 (H.hstar_v0 _)
    have heq : (L3.filter fun b => v ∈ b) = insert (H.starTri (H.colOf v)) (T.filter fun t => v ∈ t) := by
      ext t; simp only [mem_filter, mem_insert]
      constructor
      · intro ⟨htL3, hvt⟩
        by_cases hv0 : H.v0 ∈ t
        · left; obtain ⟨c, rfl⟩ := H.hstar_all t (hL3 ▸ htL3) hv0
          exact congrArg H.starTri (H.hcol_unique v hvne c hvt).symm
        · right; exact ⟨by rw [hT_def]; exact mem_filter.mpr ⟨htL3, hv0⟩, hvt⟩
      · rintro (rfl | ⟨htT, hvt⟩)
        · exact ⟨hst_L3, H.hcol_mem v hvne⟩
        · exact ⟨by rw [hT_def, mem_filter] at htT; exact htT.1, hvt⟩
    rw [heq, card_insert_of_notMem (fun h => hnotT (mem_filter.mp h).1)]; omega
  have hSc0_eq : Sc0 = {H.v0, a, b} := by change H.starTri c0 = {H.v0, a, b}; rw [← insert_erase (H.hstar_v0 c0), hst_eq]
  have hSc0_3 : Sc0.card = 3 := by
    rw [hSc0_eq, card_insert_of_notMem (by simp [hav0.symm, hbv0.symm]), card_pair hab]
  have hd3_out_le3 : ∀ v : Fin 13, v ∉ Sc0 → d3 v ≤ 3 := fun v hv => by
    have hvne : v ≠ H.v0 := fun h => hv (h ▸ H.hstar_v0 c0)
    have h1a : (Ta.filter fun t => v ∈ t).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
      by_contra hne
      have ht1L : t1 ∈ L := by
        have h := (mem_filter.mp (mem_filter.mp h1).1).1; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
      have ht2L : t2 ∈ L := by
        have h := (mem_filter.mp (mem_filter.mp h2).1).1; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
      have hdisj := c2_side_disj_erase hlin a t1 t2 ht1L ht2L hne
        (mem_filter.mp (mem_filter.mp h1).1).2 (mem_filter.mp (mem_filter.mp h2).1).2
      have hvnea : v ≠ a := fun h => hv (h ▸ (mem_erase.mp ha_mem).2)
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hvnea, (mem_filter.mp h1).2⟩) (mem_erase.mpr ⟨hvnea, (mem_filter.mp h2).2⟩)
    have h1b : (Tb.filter fun t => v ∈ t).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
      by_contra hne
      have ht1L : t1 ∈ L := by
        have h := (mem_filter.mp (mem_filter.mp h1).1).1; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
      have ht2L : t2 ∈ L := by
        have h := (mem_filter.mp (mem_filter.mp h2).1).1; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
      have hdisj := c2_side_disj_erase hlin b t1 t2 ht1L ht2L hne
        (mem_filter.mp (mem_filter.mp h1).1).2 (mem_filter.mp (mem_filter.mp h2).1).2
      have hvneb : v ≠ b := fun h => hv (h ▸ (mem_erase.mp hb_mem).2)
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hvneb, (mem_filter.mp h1).2⟩) (mem_erase.mpr ⟨hvneb, (mem_filter.mp h2).2⟩)
    have hsub : (T.filter fun t => v ∈ t) ⊆ (Ta.filter fun t => v ∈ t) ∪ (Tb.filter fun t => v ∈ t) := fun t ht => by
      have htT := (mem_filter.mp ht).1
      rw [← hun_ab, mem_union] at htT
      exact htT.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨h, (mem_filter.mp ht).2⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨h, (mem_filter.mp ht).2⟩))
    have hle2 : (T.filter fun t => v ∈ t).card ≤ 2 := (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    rw [hd3_eq_T v hvne]; omega
  have hd3_a : d3 a = 1 + Ta.card := hd3_eq_T a hav0
  have hd3_b : d3 b = 1 + Tb.card := hd3_eq_T b hbv0
  have hd3_v0 : d3 H.v0 = 6 := by rw [hd3_def H.v0, hL3]; exact H.d3_v0_eq_six
  have hSc0_ne1 : ∀ v : Fin 13, v ∈ Sc0 → d3 v ≠ 1 := fun v hv => by
    rw [hSc0_eq, mem_insert, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  -- Exact double counting on Out = univ \ Sc0 (card 10):
  let Out : Finset (Fin 13) := Finset.univ \ Sc0
  have hOut10 : Out.card = 10 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSc0_3]
  have hN1_sub : N1 ⊆ Out := fun v hv => mem_sdiff.mpr ⟨mem_univ v, fun hS => hSc0_ne1 v hS (mem_filter.mp hv).2⟩
  let N3_out := Out.filter fun v => d3 v = 3
  have hsum_out : ∑ v ∈ Out, (d3 v - 1) = 2 * T.card := by
    have h1 : ∑ v ∈ Out, (d3 v - 1) = ∑ v ∈ Out, (T.filter fun t => v ∈ t).card := sum_congr rfl fun v hv => by
      have hvne : v ≠ H.v0 := fun h => (mem_sdiff.mp hv).2 (h ▸ H.hstar_v0 c0)
      rw [hd3_eq_T v hvne]; omega
    rw [h1]
    calc ∑ v ∈ Out, (T.filter fun t => v ∈ t).card
        = ∑ v ∈ Out, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_congr rfl fun _ _ => card_filter _ _
      _ = ∑ t ∈ T, ∑ v ∈ Out, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ T, (t \ Sc0).card := sum_congr rfl fun t _ => by
            rw [← card_filter]; congr 1; ext v; simp [Out, and_comm]
      _ = ∑ _t ∈ T, 2 := sum_congr rfl fun t ht => by
            have ht3 : t.card = 3 := by
              have h := ht; rw [hT_def, hL3, mem_filter, mem_filter] at h; have := hb3 t h.1.1; omega
            have hv0 : H.v0 ∉ t := by rw [hT_def, mem_filter] at ht; exact ht.2
            rcases hpart t ht with ⟨hat, hnb⟩ | ⟨hbt, hna⟩
            · have heq : t \ Sc0 = t.erase a := by
                ext v; simp only [mem_sdiff, hSc0_eq, mem_insert, mem_singleton, mem_erase, not_or]
                exact ⟨fun ⟨hvt, _, hva, _⟩ => ⟨hva, hvt⟩, fun ⟨hva, hvt⟩ =>
                  ⟨hvt, fun h => hv0 (h ▸ hvt), hva, fun h => hnb (h ▸ hvt)⟩⟩
              rw [heq, card_erase_of_mem hat, ht3]
            · have heq : t \ Sc0 = t.erase b := by
                ext v; simp only [mem_sdiff, hSc0_eq, mem_insert, mem_singleton, mem_erase, not_or]
                exact ⟨fun ⟨hvt, _, _, hvb⟩ => ⟨hvb, hvt⟩, fun ⟨hvb, hvt⟩ =>
                  ⟨hvt, fun h => hv0 (h ▸ hvt), fun h => hna (h ▸ hvt), hvb⟩⟩
              rw [heq, card_erase_of_mem hbt, ht3]
      _ = 2 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hOut_part : N1.card + (N2 \ Sc0).card + N3_out.card = 10 := by
    have hd1 : Disjoint N1 (N2 \ Sc0) := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp (mem_sdiff.mp h2).1).2; omega
    have hd2 : Disjoint (N1 ∪ (N2 \ Sc0)) N3_out := disjoint_left.mpr fun v h1 h2 => by
      have h3 := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with ha1 | ha2
      · have := (mem_filter.mp ha1).2; omega
      · have := (mem_filter.mp (mem_sdiff.mp ha2).1).2; omega
    have hun : (N1 ∪ (N2 \ Sc0)) ∪ N3_out = Out := by
      ext v; simp only [mem_union, N1, N2, N3_out, mem_sdiff, mem_filter, mem_univ, true_and]
      constructor
      · rintro ((h1 | ⟨_, hv⟩) | ⟨hv, _⟩)
        · exact mem_sdiff.mpr ⟨mem_univ v, fun hS => hSc0_ne1 v hS h1⟩
        · exact mem_sdiff.mpr ⟨mem_univ v, hv⟩
        · exact hv
      · intro hv
        have hle3 := hd3_out_le3 v (mem_sdiff.mp hv).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        by_cases h1 : d3 v = 1
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : d3 v = 2
          · exact Or.inl (Or.inr ⟨h2, (mem_sdiff.mp hv).2⟩)
          · exact Or.inr ⟨hv, by omega⟩
    have := card_union_of_disjoint hd2
    rw [card_union_of_disjoint hd1, hun, hOut10] at this; exact this.symm
  have hsum_part : (N2 \ Sc0).card + 2 * N3_out.card = 2 * T.card := by
    have hval : ∑ v ∈ Out, (d3 v - 1) = (N2 \ Sc0).card + 2 * N3_out.card := by
      have hd1 : Disjoint N1 (N2 \ Sc0) := disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp (mem_sdiff.mp h2).1).2; omega
      have hd2 : Disjoint (N1 ∪ (N2 \ Sc0)) N3_out := disjoint_left.mpr fun v h1 h2 => by
        have h3 := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with ha1 | ha2
        · have := (mem_filter.mp ha1).2; omega
        · have := (mem_filter.mp (mem_sdiff.mp ha2).1).2; omega
      have hun : (N1 ∪ (N2 \ Sc0)) ∪ N3_out = Out := by
        ext v; simp only [mem_union, N1, N2, N3_out, mem_sdiff, mem_filter, mem_univ, true_and]
        constructor
        · rintro ((h1 | ⟨_, hv⟩) | ⟨hv, _⟩)
          · exact mem_sdiff.mpr ⟨mem_univ v, fun hS => hSc0_ne1 v hS h1⟩
          · exact mem_sdiff.mpr ⟨mem_univ v, hv⟩
          · exact hv
        · intro hv
          have hle3 := hd3_out_le3 v (mem_sdiff.mp hv).2
          have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
          by_cases h1 : d3 v = 1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : d3 v = 2
            · exact Or.inl (Or.inr ⟨h2, (mem_sdiff.mp hv).2⟩)
            · exact Or.inr ⟨hv, by omega⟩
      rw [← hun, sum_union hd2, sum_union hd1]
      have s1 : ∑ v ∈ N1, (d3 v - 1) = 0 := sum_eq_zero fun v hv => by have := (mem_filter.mp hv).2; omega
      have s2 : ∑ v ∈ N2 \ Sc0, (d3 v - 1) = (N2 \ Sc0).card := by
        calc _ = ∑ _v ∈ N2 \ Sc0, 1 := sum_congr rfl fun v hv => by have := (mem_filter.mp (mem_sdiff.mp hv).1).2; omega
          _ = (N2 \ Sc0).card := by rw [sum_const, smul_eq_mul, mul_one]
      have s3 : ∑ v ∈ N3_out, (d3 v - 1) = 2 * N3_out.card := by
        calc _ = ∑ _v ∈ N3_out, 2 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
          _ = 2 * N3_out.card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [s1, s2, s3]; omega
    omega
  -- Coverage bound: Ta covers 2 * Ta.card vertices of Out (disjoint from N1!), and Tb covers 2 * Tb.card!
  have hcov_side : ∀ (x : Fin 13) (Tx : Finset (Finset (Fin 13))), x ∈ Sc0 → x ≠ H.v0 →
      Tx = (T.filter fun t => x ∈ t) → N1.card + 2 * Tx.card ≤ 10 := by
    intro x Tx hxS hxne hTx
    have hpw : (Tx : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase x) := fun t1 h1 t2 h2 hne => by
      have ht1L : t1 ∈ L := by rw [hTx] at h1; have h := (mem_filter.mp h1).1; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
      have ht2L : t2 ∈ L := by rw [hTx] at h2; have h := (mem_filter.mp h2).1; rw [hT_def, hL3, mem_filter, mem_filter] at h; exact h.1.1
      exact c2_side_disj_erase hlin x t1 t2 ht1L ht2L hne (by rw [hTx] at h1; exact (mem_filter.mp h1).2) (by rw [hTx] at h2; exact (mem_filter.mp h2).2)
    have hbi_sub : Tx.biUnion (fun t => t.erase x) ⊆ Out \ N1 := fun v hv => by
      obtain ⟨t, htTx, hvte⟩ := mem_biUnion.mp hv
      rw [hTx] at htTx
      have htT := (mem_filter.mp htTx).1; have hxt := (mem_filter.mp htTx).2
      have hvt := (mem_erase.mp hvte).2; have hvne_x := (mem_erase.mp hvte).1
      have hv0 : H.v0 ∉ t := by rw [hT_def, mem_filter] at htT; exact htT.2
      have hvne_v0 : v ≠ H.v0 := fun h => hv0 (h ▸ hvt)
      have hv_notS : v ∉ Sc0 := fun hS => by
        rw [hSc0_eq, mem_insert, mem_insert, mem_singleton] at hS
        rw [hSc0_eq, mem_insert, mem_insert, mem_singleton] at hxS
        rcases hxS with h0 | rfl | rfl
        · exact hxne h0
        · rcases hS with rfl | rfl | rfl
          · exact hvne_v0 rfl
          · exact hvne_x rfl
          · exact (hpart t htT).elim (fun h => h.2 hvt) (fun h => h.2 hxt)
        · rcases hS with rfl | rfl | rfl
          · exact hvne_v0 rfl
          · exact (hpart t htT).elim (fun h => h.2 hxt) (fun h => h.2 hvt)
          · exact hvne_x rfl
      have hpos : 0 < (T.filter fun s => v ∈ s).card := card_pos.mpr ⟨t, mem_filter.mpr ⟨htT, hvt⟩⟩
      have hd_ge2 : 2 ≤ d3 v := by rw [hd3_eq_T v hvne_v0]; omega
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hv_notS⟩, fun h1 => by have := (mem_filter.mp h1).2; omega⟩
    have hbi_card : (Tx.biUnion (fun t => t.erase x)).card = 2 * Tx.card := by
      rw [card_biUnion hpw]
      calc ∑ t ∈ Tx, (t.erase x).card = ∑ _t ∈ Tx, 2 := sum_congr rfl fun t ht => by
              rw [hTx] at ht
              have htT := (mem_filter.mp ht).1
              have ht3 : t.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at htT; have := hb3 t htT.1.1; omega
              rw [card_erase_of_mem (mem_filter.mp ht).2, ht3]
        _ = 2 * Tx.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hle := card_le_card hbi_sub
    rw [hbi_card, card_sdiff_of_subset hN1_sub, hOut10] at hle; omega
  have hcov_a := hcov_side a Ta (mem_erase.mp ha_mem).2 hav0 rfl
  have hcov_b := hcov_side b Tb (mem_erase.mp hb_mem).2 hbv0 rfl
  have hN2_Sc0_sub : N2 ∩ Sc0 ⊆ {a, b} := fun v hv => by
    have hvS := (mem_inter.mp hv).2; have hd2 := (mem_filter.mp (mem_inter.mp hv).1).2
    rw [hSc0_eq, mem_insert, mem_insert, mem_singleton] at hvS
    rcases hvS with rfl | rfl | rfl
    · omega
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  have hN2_Sc0_bound : (N2 ∩ Sc0).card ≤ (if T.card = 6 then 1 else 0) ∧
      ((N2 ∩ Sc0).card = 1 → N1.card = 0) := by
    rcases hT67 with h6 | h7
    · rw [if_pos h6]
      have hnotboth : ¬ (a ∈ N2 ∩ Sc0 ∧ b ∈ N2 ∩ Sc0) := fun ⟨h1, h2⟩ => by
        have := (mem_filter.mp (mem_inter.mp h1).1).2
        have := (mem_filter.mp (mem_inter.mp h2).1).2; omega
      have hle1 : (N2 ∩ Sc0).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        have hx' := hN2_Sc0_sub hx; have hy' := hN2_Sc0_sub hy
        rcases mem_insert.mp hx' with rfl | hx2 <;> rcases mem_insert.mp hy' with rfl | hy2
        · rfl
        · rw [mem_singleton.mp hy2] at hy; exact absurd ⟨hx, hy⟩ hnotboth
        · rw [mem_singleton.mp hx2] at hx; exact absurd ⟨hy, hx⟩ hnotboth
        · rw [mem_singleton.mp hx2, mem_singleton.mp hy2]
      refine ⟨hle1, fun h1 => ?_⟩
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (N2 ∩ Sc0).card)
      have hv' := hN2_Sc0_sub hv
      have hd2 := (mem_filter.mp (mem_inter.mp hv).1).2
      rcases mem_insert.mp hv' with rfl | hvb
      · omega
      · rw [mem_singleton.mp hvb] at hd2; omega
    · rw [if_neg (by omega)]
      have hem : N2 ∩ Sc0 = ∅ := by
        ext v; simp only [notMem_empty, iff_false]
        intro hv
        have hd2 := (mem_filter.mp (mem_inter.mp hv).1).2
        rcases mem_insert.mp (hN2_Sc0_sub hv) with rfl | hvb
        · omega
        · rw [mem_singleton.mp hvb] at hd2; omega
      rw [hem, card_empty]; exact ⟨le_refl 0, by omega⟩
  refine ⟨hd3_out_le3, hSc0_ne1, by omega, hN2_Sc0_bound.1, hN2_Sc0_bound.2, ?_⟩
  rcases hT67 with h6 | h7
  · rw [if_pos h6]; omega
  · rw [if_neg (by omega)]; omega

set_option maxHeartbeats 1200000 in
/-- Top-level Case `C2 ∧ ¬ C3` closer for `H1` (`|T| ∈ {6, 7}`) via `close_of_c2_k6`! -/
lemma close_of_H1_C2 (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (hT67 : T.card = 6 ∨ T.card = 7)
    (hC2 : ∃ c0 : Fin 6, ∀ t ∈ T, c0 ∈ H.hit t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 3) :
    False := by
  obtain ⟨c0, hc0_C2⟩ := hC2
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hd3_eq : ∀ v : Fin 13, d3 v = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := fun v => by
    dsimp only [d3]; rw [hL3]
  let Sc0 := H.starTri c0
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  have hd3_ge1 : ∀ v : Fin 13, 1 ≤ d3 v := fun v => by rw [hd3_eq v]; exact H.d3_ge_one v
  have hP_un : P = N1 ∪ N2 := by ext v; simp only [P, N1, N2, mem_union, mem_filter, mem_univ, true_and]; have := hd3_ge1 v; omega
  have hP_disj : Disjoint N1 N2 := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  obtain ⟨hd3_out_le3, hSc0_ne1, h2N1_N2, hN2Sc0_le, hN2Sc0_N1, hN1_le⟩ :=
    c2_deg_algebra hL3 hlin hb3 H T hT_def hT67 c0 hc0_C2 d3 (fun _ => rfl)
  change ∀ v : Fin 13, v ∉ Sc0 → d3 v ≤ 3 at hd3_out_le3
  change ∀ v : Fin 13, v ∈ Sc0 → d3 v ≠ 1 at hSc0_ne1
  change 2 * N1.card + (N2 \ Sc0).card = 20 - 2 * T.card at h2N1_N2
  change (N2 ∩ Sc0).card ≤ (if T.card = 6 then 1 else 0) at hN2Sc0_le
  change (N2 ∩ Sc0).card = 1 → N1.card = 0 at hN2Sc0_N1
  change N1.card ≤ (if T.card = 6 then 4 else 2) at hN1_le
  have hN1_disj_Sc0 : Disjoint N1 Sc0 := disjoint_left.mpr fun v h1 hS => hSc0_ne1 v hS (mem_filter.mp h1).2
  have hN2_part : (N2 ∩ Sc0).card + (N2 \ Sc0).card = N2.card := card_inter_add_card_sdiff N2 Sc0
  -- Helper: given a valid 6-coloring (c3, S) with S c = starTri c ∪ (assigned triples) and r single-triple colors `rem`,
  -- we check hforbid_le, hrem_v0, hrem_card, hrem_inter uniformly!
  have hS_inter_le3 : ∀ (c1 c2 : Fin 6) (t1 t2 : (Finset (Fin 13))), c1 ≠ c2 → t1 ∈ T → t2 ∈ T → t1 ≠ t2 →
      (((H.starTri c1 ∪ t1) ∩ (H.starTri c2 ∪ t2)).erase H.v0).card ≤ 3 := by
    intro c1 c2 t1 t2 hcne ht1 ht2 htne
    have hsub : ((H.starTri c1 ∪ t1) ∩ (H.starTri c2 ∪ t2)).erase H.v0 ⊆
        (H.starTri c1 ∩ t2) ∪ (t1 ∩ H.starTri c2) ∪ (t1 ∩ t2) := fun v hv => by
      have hvne := (mem_erase.mp hv).1
      have h1 := (mem_inter.mp (mem_erase.mp hv).2).1
      have h2 := (mem_inter.mp (mem_erase.mp hv).2).2
      rcases mem_union.mp h1 with hs1 | ht1v <;> rcases mem_union.mp h2 with hs2 | ht2v
      · exfalso; exact hcne ((H.hcol_unique v hvne c1 hs1).symm.trans (H.hcol_unique v hvne c2 hs2))
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hs1, ht2v⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨ht1v, hs2⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨ht1v, ht2v⟩)
    have ht1L : t1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht1; exact ht1.1.1
    have ht2L : t2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht2; exact ht2.1.1
    have hv01 : H.v0 ∉ t1 := by rw [hT_def, mem_filter] at ht1; exact ht1.2
    have hv02 : H.v0 ∉ t2 := by rw [hT_def, mem_filter] at ht2; exact ht2.2
    have h1 := hlin _ (mem_filter.mp (H.hstar_mem c1)).1 _ ht2L (fun h => hv02 (h ▸ H.hstar_v0 c1))
    have h2 := hlin _ ht1L _ (mem_filter.mp (H.hstar_mem c2)).1 (fun h => hv01 (h.symm ▸ H.hstar_v0 c2))
    have h3 := hlin _ ht1L _ ht2L htne
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by have := card_union_le (H.starTri c1 ∩ t2) (t1 ∩ H.starTri c2); omega))
  -- Build (tight2, A0) uniformly and close both |T| = 6 (r = 4) and |T| = 7 (r = 3)!
  rcases hT67 with hT6 | hT7
  · -- |T| = 6, r = 4!
    obtain ⟨p1, p2, cp, f, hp1T, hp2T, hp12, hdisj12, hcpne, hcp1, hcp2, hf⟩ :=
      exists_surj5_coloring_C2_six hL3 hlin hb3 H T hT_def.subset hT6 c0 hc0_C2 hnoC3
    let RemT := (T.erase p1).erase p2
    let RemC := ((Finset.univ : Finset (Fin 6)).erase c0).erase cp
    have hRemC4 : RemC.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hcpne, mem_univ cp⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
    let eqv4 : Fin 4 ≃ ↑RemC := (Fintype.equivFinOfCardEq ((Fintype.card_coe RemC).trans hRemC4)).symm
    let rem : Fin 4 → Fin 6 := fun i => (eqv4 i).1
    have hrem_inj : Function.Injective rem := fun i j h => eqv4.injective (Subtype.ext h)
    have hrem_ne : ∀ i : Fin 4, rem i ≠ c0 := fun i => (mem_erase.mp (mem_erase.mp (eqv4 i).2).2).1
    have hrem_ne_cp : ∀ i : Fin 4, rem i ≠ cp := fun i => (mem_erase.mp (eqv4 i).2).1
    -- Define proper 6-coloring c3' : ↑(L.filter (3 <= card)) -> Fin 6 and S : Fin 6 -> Finset (Fin 13)!
    let c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6 := fun A =>
      if hv0 : H.v0 ∈ A.1 then (H.hstar_all A.1 A.2 hv0).choose
      else if h1 : A.1 = p1 then cp
      else if h2 : A.1 = p2 then cp
      else (f ⟨A.1, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, by rw [hT_def, hL3]; exact mem_filter.mpr ⟨A.2, hv0⟩⟩⟩⟩).1
    let S : Fin 6 → Finset (Fin 13) := fun c =>
      if c = c0 then H.starTri c0
      else if c = cp then H.starTri cp ∪ p1 ∪ p2
      else if h : c ∈ RemC then H.starTri c ∪ (f.symm ⟨c, h⟩).1
      else H.starTri c
    have hc3_star : ∀ c : Fin 6, c3' ⟨H.starTri c, H.hstar_mem c⟩ = c := fun c => by
      dsimp only [c3']; rw [dif_pos (H.hstar_v0 c)]
      exact H.hstar_inj (H.hstar_all (H.starTri c) (H.hstar_mem c) (H.hstar_v0 c)).choose_spec
    have hS_cov : ∀ A, A.1 ⊆ S (c3' A) := fun A => by
      dsimp only [c3']
      by_cases hv0 : H.v0 ∈ A.1
      · rw [dif_pos hv0]
        set c := (H.hstar_all A.1 A.2 hv0).choose
        have hspec : H.starTri c = A.1 := (H.hstar_all A.1 A.2 hv0).choose_spec
        rw [← hspec]; dsimp only [S]
        by_cases h0 : c = c0
        · rw [if_pos h0, h0]
        · rw [if_neg h0]
          by_cases hcp : c = cp
          · rw [if_pos hcp, hcp]; exact subset_union_left.trans subset_union_left
          · rw [if_neg hcp]
            by_cases hr : c ∈ RemC
            · rw [dif_pos hr]; exact subset_union_left
            · rw [dif_neg hr]
      · rw [dif_neg hv0]
        by_cases h1 : A.1 = p1
        · rw [dif_pos h1, h1]; dsimp only [S]; rw [if_neg hcpne, if_pos rfl]
          exact subset_union_right.trans subset_union_left
        · rw [dif_neg h1]
          by_cases h2 : A.1 = p2
          · rw [dif_pos h2, h2]; dsimp only [S]; rw [if_neg hcpne, if_pos rfl]
            exact subset_union_right
          · rw [dif_neg h2]
            set t : ↑RemT := ⟨A.1, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, by rw [hT_def, hL3]; exact mem_filter.mpr ⟨A.2, hv0⟩⟩⟩⟩
            have hfc : (f t).1 ∈ RemC := (f t).2
            have hne0 : (f t).1 ≠ c0 := (mem_erase.mp (mem_erase.mp hfc).2).1
            have hnecp : (f t).1 ≠ cp := (mem_erase.mp hfc).1
            dsimp only [S]; rw [if_neg hne0, if_neg hnecp, dif_pos hfc]
            have hback : (f.symm ⟨(f t).1, hfc⟩).1 = A.1 := by
              have := congrArg Subtype.val (f.symm_apply_apply t); exact this
            rw [hback]; exact subset_union_right
    have hc3_spec : ∀ A,
        (H.v0 ∈ A.1 ∧ A.1 = H.starTri (c3' A)) ∨
        (H.v0 ∉ A.1 ∧ A.1 = p1 ∧ c3' A = cp) ∨
        (H.v0 ∉ A.1 ∧ A.1 = p2 ∧ c3' A = cp) ∨
        (∃ h : A.1 ∈ RemT, H.v0 ∉ A.1 ∧ c3' A = (f ⟨A.1, h⟩).1) := fun A => by
      by_cases hv0 : H.v0 ∈ A.1
      · left; refine ⟨hv0, ?_⟩
        have h : c3' A = (H.hstar_all A.1 A.2 hv0).choose := by dsimp only [c3']; rw [dif_pos hv0]
        rw [h]; exact (H.hstar_all A.1 A.2 hv0).choose_spec.symm
      · by_cases h1 : A.1 = p1
        · right; left; exact ⟨hv0, h1, by dsimp only [c3']; rw [dif_neg hv0, dif_pos h1]⟩
        · by_cases h2 : A.1 = p2
          · right; right; left; exact ⟨hv0, h2, by dsimp only [c3']; rw [dif_neg hv0, dif_neg h1, dif_pos h2]⟩
          · right; right; right
            have hArem : A.1 ∈ RemT := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, by rw [hT_def, hL3]; exact mem_filter.mpr ⟨A.2, hv0⟩⟩⟩
            exact ⟨hArem, hv0, by dsimp only [c3']; rw [dif_neg hv0, dif_neg h1, dif_neg h2]⟩
    have hc3_proper : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
      intro A B hAB hne heq
      have hdisj_t_star : ∀ (t : (Finset (Fin 13))), t ∈ T → ∀ c : Fin 6, c ∈ H.avail t → Disjoint t (H.starTri c) := fun t ht c hc =>
        (H.disjoint_starTri_iff t (by rw [hT_def, mem_filter] at ht; exact ht.2) c).mpr hc
      have hne_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
      have hdisj_AB : Disjoint A.1 B.1 := by
        rcases hc3_spec A with ⟨_, hAs⟩ | ⟨_, hAp1, hAc⟩ | ⟨_, hAp2, hAc⟩ | ⟨hAr, _, hAc⟩ <;>
        rcases hc3_spec B with ⟨_, hBs⟩ | ⟨_, hBp1, hBc⟩ | ⟨_, hBp2, hBc⟩ | ⟨hBr, _, hBc⟩
        · exact absurd (hAs.trans ((congrArg H.starTri heq).trans hBs.symm)) hne_val
        · rw [hAs, heq, hBc, hBp1]; exact (hdisj_t_star p1 hp1T cp hcp1).symm
        · rw [hAs, heq, hBc, hBp2]; exact (hdisj_t_star p2 hp2T cp hcp2).symm
        · rw [hAs, heq, hBc]; exact (hdisj_t_star B.1 (mem_erase.mp (mem_erase.mp hBr).2).2 _ (hf ⟨B.1, hBr⟩)).symm
        · rw [hBs, ← heq, hAc, hAp1]; exact hdisj_t_star p1 hp1T cp hcp1
        · exact absurd (hAp1.trans hBp1.symm) hne_val
        · rw [hAp1, hBp2]; exact hdisj12
        · exact absurd (hAc.symm.trans (heq.trans hBc)).symm (mem_erase.mp (f ⟨B.1, hBr⟩).2).1
        · rw [hBs, ← heq, hAc, hAp2]; exact hdisj_t_star p2 hp2T cp hcp2
        · rw [hAp2, hBp1]; exact hdisj12.symm
        · exact absurd (hAp2.trans hBp2.symm) hne_val
        · exact absurd (hAc.symm.trans (heq.trans hBc)).symm (mem_erase.mp (f ⟨B.1, hBr⟩).2).1
        · rw [hBs, ← heq, hAc]; exact hdisj_t_star A.1 (mem_erase.mp (mem_erase.mp hAr).2).2 _ (hf ⟨A.1, hAr⟩)
        · exact absurd (hAc.symm.trans (heq.trans hBc)) (mem_erase.mp (f ⟨A.1, hAr⟩).2).1
        · exact absurd (hAc.symm.trans (heq.trans hBc)) (mem_erase.mp (f ⟨A.1, hAr⟩).2).1
        · exact absurd (congrArg Subtype.val (f.injective (Subtype.ext (hAc.symm.trans (heq.trans hBc))))) hne_val
      exact not_disjoint_iff_nonempty_inter.mpr hne hdisj_AB
    have hforbid_le : ∀ v : Fin 13, (Finset.univ.filter fun c : Fin 6 => v ∈ S c).card ≤
        ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
      intro v
      have hpick : ∀ c : Fin 6, v ∈ S c → ∃ A, c3' A = c ∧ v ∈ A.1 := by
        intro c hvS
        dsimp only [S] at hvS
        split_ifs at hvS with hc0 hcp hrem
        · subst hc0; exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, hvS⟩
        · subst hcp
          rcases mem_union.mp hvS with h1 | h2
          · rcases mem_union.mp h1 with h1a | h1b
            · exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, h1a⟩
            · have hp1L3 : p1 ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3]; rw [hT_def, mem_filter] at hp1T; exact hp1T.1
              have hv0p1 : H.v0 ∉ p1 := by rw [hT_def, mem_filter] at hp1T; exact hp1T.2
              exact ⟨⟨p1, hp1L3⟩, by dsimp only [c3']; rw [dif_neg hv0p1, dif_pos rfl], h1b⟩
          · have hp2L3 : p2 ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3]; rw [hT_def, mem_filter] at hp2T; exact hp2T.1
            have hv0p2 : H.v0 ∉ p2 := by rw [hT_def, mem_filter] at hp2T; exact hp2T.2
            exact ⟨⟨p2, hp2L3⟩, by dsimp only [c3']; rw [dif_neg hv0p2, dif_neg hp12.symm, dif_pos rfl], h2⟩
        · rcases mem_union.mp hvS with h1 | h2
          · exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, h1⟩
          · let t := f.symm ⟨c, hrem⟩
            have htT := (mem_erase.mp (mem_erase.mp t.2).2).2
            have htM : t.1 ∈ L3.filter fun b => H.v0 ∉ b := hT_def ▸ htT
            have htL3 : t.1 ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3]; exact (mem_filter.mp htM).1
            have hv0t : H.v0 ∉ t.1 := (mem_filter.mp htM).2
            have hne1 : t.1 ≠ p1 := (mem_erase.mp (mem_erase.mp t.2).2).1
            have hne2 : t.1 ≠ p2 := (mem_erase.mp t.2).1
            refine ⟨⟨t.1, htL3⟩, ?_, h2⟩
            dsimp only [c3']; rw [dif_neg hv0t, dif_neg hne1, dif_neg hne2]
            exact congrArg Subtype.val (f.apply_symm_apply ⟨c, hrem⟩)
        · exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, hvS⟩
      refine card_le_card_of_injOn (fun c => if h : v ∈ S c then (hpick c h).choose.1 else ∅)
        (fun c hc => by
          have hvS : v ∈ S c := (mem_filter.mp (mem_coe.mp hc)).2
          dsimp only; rw [dif_pos hvS]; exact mem_coe.mpr (mem_filter.mpr ⟨(hpick c hvS).choose.2, (hpick c hvS).choose_spec.2⟩))
        (fun c1 h1 c2 h2 heq => by
          have hv1 : v ∈ S c1 := (mem_filter.mp (mem_coe.mp h1)).2
          have hv2 : v ∈ S c2 := (mem_filter.mp (mem_coe.mp h2)).2
          dsimp only at heq; rw [dif_pos hv1, dif_pos hv2] at heq
          rw [← (hpick c1 hv1).choose_spec.1, ← (hpick c2 hv2).choose_spec.1]
          exact congrArg c3' (Subtype.ext heq))
    have hS_rem_eq : ∀ i : Fin 4, S (rem i) = H.starTri (rem i) ∪ (f.symm (eqv4 i)).1 := fun i => by
      dsimp only [S, rem]; rw [if_neg (hrem_ne i), if_neg (hrem_ne_cp i), dif_pos (eqv4 i).2]
    have hrem_v0 : ∀ i : Fin 4, H.v0 ∈ S (rem i) := fun i => by rw [hS_rem_eq i]; exact mem_union_left _ (H.hstar_v0 _)
    have hrem_card : ∀ i : Fin 4, (S (rem i)).card ≤ 6 := fun i => by
      rw [hS_rem_eq i]
      have hst3 : (H.starTri (rem i)).card = 3 := by
        have h := H.hstar_mem (rem i); have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1; omega
      have htT := (mem_erase.mp (mem_erase.mp (f.symm (eqv4 i)).2).2).2
      have ht3 : (f.symm (eqv4 i)).1.card = 3 := by
        have htM : (f.symm (eqv4 i)).1 ∈ L3.filter fun b => H.v0 ∉ b := hT_def ▸ htT
        rw [hL3, mem_filter, mem_filter] at htM; have := hb3 _ htM.1.1; omega
      exact (card_union_le _ _).trans (by omega)
    have hrem_inter : ∀ i j : Fin 4, i ≠ j → ((S (rem i) ∩ S (rem j)).erase H.v0).card ≤ 3 := fun i j hij => by
      rw [hS_rem_eq i, hS_rem_eq j]
      exact hS_inter_le3 (rem i) (rem j) _ _ (fun h => hij (hrem_inj h))
        (mem_erase.mp (mem_erase.mp (f.symm (eqv4 i)).2).2).2
        (mem_erase.mp (mem_erase.mp (f.symm (eqv4 j)).2).2).2
        (fun h => hij (eqv4.injective (f.symm.injective (Subtype.ext h))))
    -- Construct tight2 (size 2: prefer N2 ∩ Sc0, then N1, then N2 \ Sc0) and A0 (size min 6 |P \ Sc0|):
    -- Note 2 * N1 + (N2 \ Sc0) = 8, so |P \ Sc0| = N1 + (N2 \ Sc0) ∈ {4, 5, 6, 7, 8}!
    have hPout_card : (P \ Sc0).card = N1.card + (N2 \ Sc0).card := by
      rw [hP_un, union_sdiff_distrib, sdiff_eq_self_of_disjoint hN1_disj_Sc0,
        card_union_of_disjoint (hP_disj.mono Subset.rfl sdiff_subset)]
    have h2N1_8 : 2 * N1.card + (N2 \ Sc0).card = 8 := by omega
    have hN1_le4 : N1.card ≤ 4 := by rw [if_pos hT6] at hN1_le; exact hN1_le
    have hN2S_le1 : (N2 ∩ Sc0).card ≤ 1 := by rw [if_pos hT6] at hN2Sc0_le; exact hN2Sc0_le
    -- Pick tight2 of card 2:
    have hex_t2 : ∃ tight2 : Finset (Fin 13), tight2 ⊆ P ∧ tight2.card = 2 ∧
        (N2 ∩ Sc0 ⊆ tight2) ∧ (tight2 ∩ N1).card = min 2 N1.card ∧ (tight2 \ Sc0).Nonempty := by
      by_cases hS1 : (N2 ∩ Sc0).card = 1
      · have hN1_0 := hN2Sc0_N1 hS1
        have hN2out8 : (N2 \ Sc0).card = 8 := by omega
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (N2 \ Sc0).card)
        refine ⟨insert u (N2 ∩ Sc0), insert_subset (hP_un ▸ mem_union_right _ (mem_sdiff.mp hu).1)
            (inter_subset_left.trans (hP_un ▸ subset_union_right)),
          by rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hu).2 (mem_inter.mp h).2), hS1],
          subset_insert _ _, by
            have hem : N1 = ∅ := card_eq_zero.mp hN1_0
            rw [hem, inter_empty, card_empty]; simp,
          ⟨u, mem_sdiff.mpr ⟨mem_insert_self _ _, (mem_sdiff.mp hu).2⟩⟩⟩
      · have hS0 : N2 ∩ Sc0 = ∅ := card_eq_zero.mp (by omega)
        obtain ⟨t1, ht1_sub, ht1_c⟩ := exists_subset_card_eq (min_le_right 2 N1.card)
        have hneed2 : 2 - min 2 N1.card ≤ (N2 \ Sc0).card := by omega
        obtain ⟨t2, ht2_sub, ht2_c⟩ := exists_subset_card_eq hneed2
        have hd12 : Disjoint t1 t2 := hP_disj.mono ht1_sub (ht2_sub.trans sdiff_subset)
        refine ⟨t1 ∪ t2, union_subset (ht1_sub.trans (hP_un ▸ subset_union_left))
            (ht2_sub.trans (sdiff_subset.trans (hP_un ▸ subset_union_right))),
          by rw [card_union_of_disjoint hd12, ht1_c, ht2_c]; omega,
          by rw [hS0]; exact empty_subset _,
          by
            have heq : (t1 ∪ t2) ∩ N1 = t1 := by
              ext v; simp only [mem_inter, mem_union]
              exact ⟨fun ⟨h, h1⟩ => h.elim id (fun h2 => absurd h1 (disjoint_right.mp hP_disj (mem_sdiff.mp (ht2_sub h2)).1)),
                fun h => ⟨Or.inl h, ht1_sub h⟩⟩
            rw [heq, ht1_c],
          by
            have hsub_out : t1 ∪ t2 ⊆ P \ Sc0 := union_subset
              (fun v hv => mem_sdiff.mpr ⟨hP_un ▸ mem_union_left _ (ht1_sub hv), disjoint_left.mp hN1_disj_Sc0 (ht1_sub hv)⟩)
              (fun v hv => mem_sdiff.mpr ⟨hP_un ▸ mem_union_right _ (mem_sdiff.mp (ht2_sub hv)).1, (mem_sdiff.mp (ht2_sub hv)).2⟩)
            have heq : (t1 ∪ t2) \ Sc0 = t1 ∪ t2 := sdiff_eq_self_of_disjoint
              (disjoint_left.mpr fun v hv hS => (mem_sdiff.mp (hsub_out hv)).2 hS)
            rw [heq]; exact card_pos.mp (by rw [card_union_of_disjoint hd12, ht1_c, ht2_c]; omega)⟩
    obtain ⟨tight2, ht2_sub, ht2_c, ht2_Sc0, ht2_N1, ht2_out⟩ := hex_t2
    -- Build A0 ⊆ P \ Sc0 of card min 6 (P \ Sc0).card containing ALL of N1 AND at least one element of tight2 \ Sc0!
    have hex_A0 : ∃ A0 : Finset (Fin 13), A0 ⊆ P \ Sc0 ∧ A0.card = min 6 (P \ Sc0).card ∧
        N1 ⊆ A0 ∧ (A0 ∩ tight2).Nonempty := by
      by_cases hle6 : (P \ Sc0).card ≤ 6
      · obtain ⟨u, hu⟩ := ht2_out
        have huP : u ∈ P \ Sc0 := mem_sdiff.mpr ⟨ht2_sub (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
        refine ⟨P \ Sc0, Subset.rfl, (min_eq_right hle6).symm,
          fun v hv => mem_sdiff.mpr ⟨hP_un ▸ mem_union_left _ hv, disjoint_left.mp hN1_disj_Sc0 hv⟩,
          ⟨u, mem_inter.mpr ⟨huP, (mem_sdiff.mp hu).1⟩⟩⟩
      · -- (P \ Sc0).card ∈ {7, 8} => N1.card <= 1, pick N1 ∪ {u} (u ∈ tight2 \ Sc0) + fill from (N2 \ Sc0) \ {u} to 6!
        obtain ⟨u, hu⟩ := ht2_out
        have huP : u ∈ P \ Sc0 := mem_sdiff.mpr ⟨ht2_sub (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩
        let base := insert u (N1)
        have hbase_sub : base ⊆ P \ Sc0 := insert_subset huP
          (fun v hv => mem_sdiff.mpr ⟨hP_un ▸ mem_union_left _ hv, disjoint_left.mp hN1_disj_Sc0 hv⟩)
        have hbase_le2 : base.card ≤ 2 := (card_insert_le _ _).trans (by omega)
        have hrem_ge : 6 - base.card ≤ ((P \ Sc0) \ base).card := by
          rw [card_sdiff_of_subset hbase_sub]; omega
        obtain ⟨ext_s, hext_sub, hext_c⟩ := exists_subset_card_eq hrem_ge
        have hdisj_be : Disjoint base ext_s := disjoint_sdiff_self_right.mono_right hext_sub
        refine ⟨base ∪ ext_s, union_subset hbase_sub (hext_sub.trans sdiff_subset),
          by rw [card_union_of_disjoint hdisj_be, hext_c, min_eq_left (by omega)]; omega,
          (subset_insert u N1).trans subset_union_left,
          ⟨u, mem_inter.mpr ⟨mem_union_left _ (mem_insert_self _ _), (mem_sdiff.mp hu).1⟩⟩⟩
    obtain ⟨A0, hA0_sub, hA0_c, hN1_A0, hA0_t2⟩ := hex_A0
    let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0
    let need_rem : Fin 13 → ℕ := fun v => need v - (if v ∈ A0 then 1 else 0)
    have hneed_rem_N2_Sc0 : ∀ v ∈ N2 ∩ Sc0, need_rem v = 1 := fun v hv => by
      have hd2 := (mem_filter.mp (mem_inter.mp hv).1).2
      have hvt : v ∈ tight2 := ht2_Sc0 hv
      have hvnotA : v ∉ A0 := fun h => (mem_sdiff.mp (hA0_sub h)).2 (mem_inter.mp hv).2
      dsimp only [need_rem, need]; rw [if_pos (by omega), hd2, if_pos hvt, if_neg hvnotA]
    have hsum_need : ∑ v : Fin 13, need v = 4 * N1.card + 2 * N2.card - 2 := by
      have h1 : ∑ v : Fin 13, need v = ∑ v ∈ P, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) := by
        rw [← sum_subset (subset_univ P)]
        · exact sum_congr rfl fun v hv => by dsimp only [need]; rw [if_pos (mem_filter.mp hv).2]
        · intro v _ hvnotP; dsimp only [need]
          rw [if_neg (fun h => hvnotP (mem_filter.mpr ⟨mem_univ v, h⟩))]
      rw [h1]
      have h2 : ∑ v ∈ P, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) + tight2.card =
          ∑ v ∈ P, (6 - 2 * d3 v) := by
        have ht_sum : tight2.card = ∑ v ∈ P, if v ∈ tight2 then 1 else 0 := by
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr ht2_sub]
        rw [ht_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v hv => ?_
        have hle2 := (mem_filter.mp hv).2; have hge1 := hd3_ge1 v; split_ifs <;> omega
      have h3 : ∑ v ∈ P, (6 - 2 * d3 v) = 4 * N1.card + 2 * N2.card := by
        rw [hP_un, sum_union hP_disj]
        have s1 : ∑ v ∈ N1, (6 - 2 * d3 v) = 4 * N1.card := by
          calc _ = ∑ _v ∈ N1, 4 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
            _ = 4 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have s2 : ∑ v ∈ N2, (6 - 2 * d3 v) = 2 * N2.card := by
          calc _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
            _ = 2 * N2.card := by rw [sum_const, smul_eq_mul, mul_comm]
        rw [s1, s2]
      omega
    have hrem_need_ge1 : ∀ v ∈ A0, 1 ≤ need v := fun v hv => by
      have hvP := (mem_sdiff.mp (hA0_sub hv)).1
      have hle2 := (mem_filter.mp hvP).2; have hge1 := hd3_ge1 v
      dsimp only [need]; rw [if_pos hle2]; split_ifs <;> omega
    have hsum_need_rem : ∑ v : Fin 13, need_rem v = (∑ v : Fin 13, need v) - A0.card := by
      have hadd : (∑ v : Fin 13, need_rem v) + A0.card = ∑ v : Fin 13, need v := by
        have hA_sum : A0.card = ∑ v : Fin 13, if v ∈ A0 then 1 else 0 := by rw [← card_filter, filter_mem_eq_inter, univ_inter]
        rw [hA_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ A0
        · rw [if_pos hv]; dsimp only [need_rem]; rw [if_pos hv]; have := hrem_need_ge1 v hv; omega
        · rw [if_neg hv]; dsimp only [need_rem]; rw [if_neg hv]; omega
      omega
    have hsum_le10 : ∑ v : Fin 13, need_rem v ≤ 10 := by
      have hA0_lb : (min 6 (P \ Sc0).card) = A0.card := hA0_c.symm
      by_cases hS1 : (N2 ∩ Sc0).card = 1
      · have := hN2Sc0_N1 hS1; omega
      · omega
    refine close_of_c2_k6 L hsize hlin hcov hb3 hMcore H c3' hc3_proper S hS_cov hforbid_le
      c0 (by dsimp only [S]; rw [if_pos rfl]) rem hrem_inj hrem_ne hrem_v0 hrem_card hrem_inter
      tight2 (by omega) A0 d3 need need_rem hd3_eq (fun _ => rfl) (fun _ => rfl)
      (by
        have hSc0_eq_S : S c0 = Sc0 := by dsimp only [S]; rw [if_pos rfl]
        rw [hSc0_eq_S]; exact hA0_sub)
      (by omega) (fun _ => hA0_t2)
      (fun v => by
        have hfb_le : (Finset.univ.filter fun t : Fin 4 => v ∈ S (rem t)).card ≤ d3 v := by
          have hsub : (Finset.univ.filter fun t : Fin 4 => v ∈ S (rem t)).image rem ⊆
              Finset.univ.filter fun c : Fin 6 => v ∈ S c := fun c hc => by
            obtain ⟨t, ht, rfl⟩ := mem_image.mp hc; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
          have := (card_le_card hsub).trans (hforbid_le v)
          rw [card_image_of_injective _ hrem_inj, ← hd3_eq v] at this; exact this
        by_cases hv1 : v ∈ N1
        · have hvA : v ∈ A0 := hN1_A0 hv1
          have hd1 := (mem_filter.mp hv1).2
          dsimp only [need_rem, need]; rw [if_pos (by omega), hd1, if_pos hvA]; split_ifs <;> omega
        · by_cases hv2 : v ∈ N2
          · have hd2 := (mem_filter.mp hv2).2
            dsimp only [need_rem, need]; rw [if_pos (by omega), hd2]; split_ifs <;> omega
          · have hgt2 : ¬ d3 v ≤ 2 := fun h => by
              have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, h⟩
              rw [hP_un, mem_union] at hvP; exact hvP.elim hv1 hv2
            dsimp only [need_rem, need]; rw [if_neg hgt2]; simp only [Nat.zero_sub, zero_add]
            exact (card_le_univ _).trans (by rw [Fintype.card_fin]))
      hrem_need_ge1
      (by
        -- {v : d3 v = 2 ∧ need_rem v = 2} ⊆ (N2 \ Sc0) \ A0, which has card <= 2!
        have hsub : (Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ need_rem v = 2) ⊆ (P \ Sc0) \ A0 := fun v hv => by
          have hd2 := (mem_filter.mp hv).2.1; have hnr2 := (mem_filter.mp hv).2.2
          have hvN2 : v ∈ N2 := mem_filter.mpr ⟨mem_univ v, hd2⟩
          have hvnotS : v ∉ Sc0 := fun hS => by have := hneed_rem_N2_Sc0 v (mem_inter.mpr ⟨hvN2, hS⟩); omega
          have hvnotA : v ∉ A0 := fun hA => by dsimp only [need_rem, need] at hnr2; rw [if_pos (by omega), hd2, if_pos hA] at hnr2; omega
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hP_un ▸ mem_union_right _ hvN2, hvnotS⟩, hvnotA⟩
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset hA0_sub, hA0_c] at hle; omega)
      (fun v hd2 => by dsimp only [need_rem, need]; rw [if_pos (by omega), hd2]; split_ifs <;> omega)
      (fun v hd1 => by
        have hvA : v ∈ A0 := hN1_A0 (mem_filter.mpr ⟨mem_univ v, hd1⟩)
        dsimp only [need_rem, need]; rw [if_pos (by omega), hd1, if_pos hvA]; split_ifs <;> omega)
      (Or.inr ⟨rfl, hsum_le10, ?_⟩)
    -- Split on N1.card ∈ {0, 1, 2} (Branch 1), N1.card = 3 (Branch 2), N1.card = 4 (Branch 3)!
    by_cases hN1_le2 : N1.card ≤ 2
    · left
      have hN1_sub_t2 : N1 ⊆ tight2 := by
        have heq : tight2 ∩ N1 = N1 := eq_of_subset_of_card_le inter_subset_right (by rw [ht2_N1, min_eq_right hN1_le2])
        exact heq ▸ inter_subset_left
      refine ⟨fun v => ?_, ?_⟩
      · by_cases hv1 : v ∈ N1
        · have hd1 := (mem_filter.mp hv1).2
          dsimp only [need_rem, need]; rw [if_pos (by omega), hd1, if_pos (hN1_sub_t2 hv1), if_pos (hN1_A0 hv1)]
        · by_cases hv2 : v ∈ N2
          · have hd2 := (mem_filter.mp hv2).2
            dsimp only [need_rem, need]; rw [if_pos (by omega), hd2]; split_ifs <;> omega
          · have hgt2 : ¬ d3 v ≤ 2 := fun h => by
              have hp : v ∈ P := mem_filter.mpr ⟨mem_univ v, h⟩
              rw [hP_un, mem_union] at hp; exact hp.elim hv1 hv2
            dsimp only [need_rem, need]; rw [if_neg hgt2]; omega
      · -- {v : 2 <= need_rem v} ⊆ N1 ∪ ((P \ Sc0) \ A0), which has card <= 2!
        have hsub : (Finset.univ.filter fun v : Fin 13 => 2 ≤ need_rem v) ⊆ N1 ∪ ((P \ Sc0) \ A0) := fun v hv => by
          have hge2 := (mem_filter.mp hv).2
          by_cases hv1 : v ∈ N1
          · exact mem_union_left _ hv1
          · apply mem_union_right
            have hv2 : v ∈ N2 := by
              by_contra hnot2
              have hgt2 : ¬ d3 v ≤ 2 := fun h => (hP_un ▸ mem_filter.mpr ⟨mem_univ v, h⟩ : v ∈ N1 ∪ N2) |> mem_union.mp |>.elim hv1 hnot2
              dsimp only [need_rem, need] at hge2; rw [if_neg hgt2] at hge2; omega
            have hd2 := (mem_filter.mp hv2).2
            have hvnotS : v ∉ Sc0 := fun hS => by have := hneed_rem_N2_Sc0 v (mem_inter.mpr ⟨hv2, hS⟩); omega
            have hvnotA : v ∉ A0 := fun hA => by dsimp only [need_rem, need] at hge2; rw [if_pos (by omega), hd2, if_pos hA] at hge2; split_ifs at hge2 <;> omega
            exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hP_un ▸ mem_union_right _ hv2, hvnotS⟩, hvnotA⟩
        have hle := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_sdiff_of_subset hA0_sub, hA0_c] at hle; omega
    · by_cases hN1_3 : N1.card = 3
      · right; left
        have hS0 : (N2 ∩ Sc0).card = 0 := by by_contra h; have := hN2Sc0_N1 (by omega); omega
        have hN2_2 : N2.card = 2 := by omega
        have hA0_eq : A0 = P \ Sc0 := eq_of_subset_of_card_le hA0_sub (by rw [hA0_c]; omega)
        have hP_Sc0 : P \ Sc0 = P := sdiff_eq_self_of_disjoint (disjoint_left.mpr fun v hv hS => by
          rcases mem_union.mp (hP_un ▸ hv) with h1 | h2
          · exact hSc0_ne1 v hS (mem_filter.mp h1).2
          · have hpos : 0 < (N2 ∩ Sc0).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨h2, hS⟩⟩; omega)
        have hA0_P : A0 = P := hA0_eq.trans hP_Sc0
        refine ⟨hN2_2.le, ?_⟩
        -- ∑ v, (need_rem v - 1) = (∑ v ∈ P, need_rem v) - P.card = (∑ v, need_rem v) - 5 = 9 - 5 = 4!
        have hle4 : ∑ v : Fin 13, (need_rem v - 1) ≤ 4 := by
          have hsub_sum : ∑ v : Fin 13, (need_rem v - 1) = ∑ v ∈ N1, (need_rem v - 1) := by
            rw [← sum_subset (subset_univ N1)]
            intro v _ hvnot1
            by_cases hv2 : v ∈ N2
            · have hd2 := (mem_filter.mp hv2).2
              have hvA : v ∈ A0 := hA0_P ▸ hP_un ▸ mem_union_right _ hv2
              dsimp only [need_rem, need]; rw [if_pos (by omega), hd2, if_pos hvA]; split_ifs <;> omega
            · have hgt2 : ¬ d3 v ≤ 2 := fun h => (hP_un ▸ mem_filter.mpr ⟨mem_univ v, h⟩ : v ∈ N1 ∪ N2) |> mem_union.mp |>.elim hvnot1 hv2
              dsimp only [need_rem, need]; rw [if_neg hgt2]; simp only [Nat.zero_sub]
          rw [hsub_sum]
          have hadd : (∑ v ∈ N1, (need_rem v - 1)) + N1.card = ∑ v ∈ N1, need_rem v := by
            have h1 : N1.card = ∑ _v ∈ N1, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            rw [h1, ← sum_add_distrib]
            refine sum_congr rfl fun v hv => ?_
            have hd1 := (mem_filter.mp hv).2; have hvA := hN1_A0 hv
            dsimp only [need_rem, need]; rw [if_pos (by omega), hd1, if_pos hvA]; split_ifs <;> omega
          have hN1_sum : ∑ v ∈ N1, need_rem v = 7 := by
            have hadd_t : (∑ v ∈ N1, need_rem v) + (tight2 ∩ N1).card = 3 * N1.card := by
              have ht_s : (tight2 ∩ N1).card = ∑ v ∈ N1, if v ∈ tight2 then 1 else 0 := by
                rw [← card_filter, filter_mem_eq_inter, inter_comm]
              rw [ht_s, ← sum_add_distrib]
              calc ∑ v ∈ N1, (need_rem v + if v ∈ tight2 then 1 else 0) = ∑ _v ∈ N1, 3 := sum_congr rfl fun v hv => by
                      have hd1 := (mem_filter.mp hv).2; have hvA := hN1_A0 hv
                      dsimp only [need_rem, need]; rw [if_pos (by omega), hd1, if_pos hvA]; split_ifs <;> omega
                _ = 3 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
            rw [ht2_N1, hN1_3] at hadd_t; omega
          omega
        exact hle4
      · -- N1.card = 4 => N2 = ∅ (Branch 3!)
        right; right
        have hN1_4 : N1.card = 4 := by omega
        have hS0 : (N2 ∩ Sc0).card = 0 := by by_contra h; have := hN2Sc0_N1 (by omega); omega
        have hN2_0 : N2.card = 0 := by omega
        intro v hd2
        exfalso
        have hpos : 0 < N2.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hd2⟩⟩
        omega
  · -- |T| = 7, r = 3!
    obtain ⟨p1a, p1b, p2a, p2b, c1, c2, f, hp1aT, hp1bT, hp2aT, hp2bT, hcard4,
      hdisj1, hdisj2, hc1ne0, hc2ne0, hc12, hc1_1a, hc1_1b, hc2_2a, hc2_2b, hf⟩ :=
      exists_surj5_coloring_C2_seven hL3 hlin hb3 H T hT_def hT7 c0 hc0_C2 hnoC3
    have h4ne : p1a ≠ p1b ∧ p1a ≠ p2a ∧ p1a ≠ p2b ∧ p1b ≠ p2a ∧ p1b ≠ p2b ∧ p2a ≠ p2b := by
      have h1 : p1a ∉ ({p1b, p2a, p2b} : Finset (Finset (Fin 13))) := by
        by_contra hm; rw [insert_eq_of_mem hm] at hcard4
        have := (card_insert_le p1b {p2a, p2b}).trans (Nat.add_le_add_right (card_insert_le p2a {p2b}) 1); rw [card_singleton] at this; omega
      have h2 : p1b ∉ ({p2a, p2b} : Finset (Finset (Fin 13))) := by
        by_contra hm; rw [card_insert_of_notMem h1, insert_eq_of_mem hm] at hcard4
        have := card_insert_le p2a {p2b}; rw [card_singleton] at this; omega
      have h3 : p2a ≠ p2b := by
        by_contra hm; rw [card_insert_of_notMem h1, card_insert_of_notMem h2, hm, insert_eq_of_mem (mem_singleton_self _), card_singleton] at hcard4; omega
      simp only [mem_insert, mem_singleton, not_or] at h1 h2
      exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩
    let RemT := (((T.erase p1a).erase p1b).erase p2a).erase p2b
    let RemC := (((Finset.univ : Finset (Fin 6)).erase c0).erase c1).erase c2
    have hRemC3 : RemC.card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, mem_erase.mpr ⟨hc2ne0, mem_univ c2⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hc1ne0, mem_univ c1⟩), card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
    let eqv3 : Fin 3 ≃ ↑RemC := (Fintype.equivFinOfCardEq ((Fintype.card_coe RemC).trans hRemC3)).symm
    let rem : Fin 3 → Fin 6 := fun i => (eqv3 i).1
    have hrem_inj : Function.Injective rem := fun i j h => eqv3.injective (Subtype.ext h)
    have hrem_ne0 : ∀ i : Fin 3, rem i ≠ c0 := fun i => (mem_erase.mp (mem_erase.mp (mem_erase.mp (eqv3 i).2).2).2).1
    have hrem_ne1 : ∀ i : Fin 3, rem i ≠ c1 := fun i => (mem_erase.mp (mem_erase.mp (eqv3 i).2).2).1
    have hrem_ne2 : ∀ i : Fin 3, rem i ≠ c2 := fun i => (mem_erase.mp (eqv3 i).2).1
    let c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6 := fun A =>
      if hv0 : H.v0 ∈ A.1 then (H.hstar_all A.1 A.2 hv0).choose
      else if h1a : A.1 = p1a then c1
      else if h1b : A.1 = p1b then c1
      else if h2a : A.1 = p2a then c2
      else if h2b : A.1 = p2b then c2
      else (f ⟨A.1, mem_erase.mpr ⟨h2b, mem_erase.mpr ⟨h2a, mem_erase.mpr ⟨h1b, mem_erase.mpr ⟨h1a,
        by rw [hT_def, hL3]; exact mem_filter.mpr ⟨A.2, hv0⟩⟩⟩⟩⟩⟩).1
    let S : Fin 6 → Finset (Fin 13) := fun c =>
      if c = c0 then H.starTri c0
      else if c = c1 then H.starTri c1 ∪ p1a ∪ p1b
      else if c = c2 then H.starTri c2 ∪ p2a ∪ p2b
      else if h : c ∈ RemC then H.starTri c ∪ (f.symm ⟨c, h⟩).1
      else H.starTri c
    have hc3_star : ∀ c : Fin 6, c3' ⟨H.starTri c, H.hstar_mem c⟩ = c := fun c => by
      dsimp only [c3']; rw [dif_pos (H.hstar_v0 c)]
      exact H.hstar_inj (H.hstar_all (H.starTri c) (H.hstar_mem c) (H.hstar_v0 c)).choose_spec
    have hS_cov : ∀ A, A.1 ⊆ S (c3' A) := fun A => by
      dsimp only [c3']
      by_cases hv0 : H.v0 ∈ A.1
      · rw [dif_pos hv0]
        set c := (H.hstar_all A.1 A.2 hv0).choose
        have hspec : H.starTri c = A.1 := (H.hstar_all A.1 A.2 hv0).choose_spec
        rw [← hspec]; dsimp only [S]
        by_cases h0 : c = c0
        · rw [if_pos h0, h0]
        · rw [if_neg h0]
          by_cases h1 : c = c1
          · rw [if_pos h1, h1]; exact subset_union_left.trans subset_union_left
          · rw [if_neg h1]
            by_cases h2 : c = c2
            · rw [if_pos h2, h2]; exact subset_union_left.trans subset_union_left
            · rw [if_neg h2]
              by_cases hr : c ∈ RemC
              · rw [dif_pos hr]; exact subset_union_left
              · rw [dif_neg hr]
      · rw [dif_neg hv0]
        by_cases h1a : A.1 = p1a
        · rw [dif_pos h1a, h1a]; dsimp only [S]; rw [if_neg hc1ne0, if_pos rfl]; exact subset_union_right.trans subset_union_left
        · rw [dif_neg h1a]
          by_cases h1b : A.1 = p1b
          · rw [dif_pos h1b, h1b]; dsimp only [S]; rw [if_neg hc1ne0, if_pos rfl]; exact subset_union_right
          · rw [dif_neg h1b]
            by_cases h2a : A.1 = p2a
            · rw [dif_pos h2a, h2a]; dsimp only [S]; rw [if_neg hc2ne0, if_neg hc12.symm, if_pos rfl]; exact subset_union_right.trans subset_union_left
            · rw [dif_neg h2a]
              by_cases h2b : A.1 = p2b
              · rw [dif_pos h2b, h2b]; dsimp only [S]; rw [if_neg hc2ne0, if_neg hc12.symm, if_pos rfl]; exact subset_union_right
              · rw [dif_neg h2b]
                set t : ↑RemT := ⟨A.1, _⟩
                have hfc : (f t).1 ∈ RemC := (f t).2
                have hne0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hfc).2).2).1
                have hne1 := (mem_erase.mp (mem_erase.mp hfc).2).1
                have hne2 := (mem_erase.mp hfc).1
                dsimp only [S]; rw [if_neg hne0, if_neg hne1, if_neg hne2, dif_pos hfc]
                have hback : (f.symm ⟨(f t).1, hfc⟩).1 = A.1 := congrArg Subtype.val (f.symm_apply_apply t)
                rw [hback]; exact subset_union_right
    have hc3_proper : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
      intro A B hAB hne heq
      have hdisj_t_star : ∀ (t : (Finset (Fin 13))), t ∈ T → ∀ c : Fin 6, c ∈ H.avail t → Disjoint t (H.starTri c) := fun t ht c hc =>
        (H.disjoint_starTri_iff t (by rw [hT_def, mem_filter] at ht; exact ht.2) c).mpr hc
      have hne_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
      -- Helper classifying each A into star / p1a / p1b / p2a / p2b / RemT:
      have hA_disj : ∀ X Y, X.1 ≠ Y.1 → c3' X = c3' Y → Disjoint X.1 Y.1 := by
        intro X Y hXY hce
        by_cases hX0 : H.v0 ∈ X.1
        · have hcX : c3' X = (H.hstar_all X.1 X.2 hX0).choose := by dsimp only [c3']; rw [dif_pos hX0]
          have hXeq : X.1 = H.starTri (c3' X) := by rw [hcX]; exact (H.hstar_all X.1 X.2 hX0).choose_spec.symm
          by_cases hY0 : H.v0 ∈ Y.1
          · exfalso
            have hcY : c3' Y = (H.hstar_all Y.1 Y.2 hY0).choose := by dsimp only [c3']; rw [dif_pos hY0]
            have hYeq : Y.1 = H.starTri (c3' Y) := by rw [hcY]; exact (H.hstar_all Y.1 Y.2 hY0).choose_spec.symm
            exact hXY (hXeq.trans ((congrArg H.starTri hce).trans hYeq.symm))
          · have hYT : Y.1 ∈ T := by rw [hT_def, hL3]; exact mem_filter.mpr ⟨Y.2, hY0⟩
            have hYav : c3' Y ∈ H.avail Y.1 := by
              dsimp only [c3']; rw [dif_neg hY0]
              split_ifs with h1 h2 h3 h4
              · rw [h1]; exact hc1_1a
              · rw [h2]; exact hc1_1b
              · rw [h3]; exact hc2_2a
              · rw [h4]; exact hc2_2b
              · exact hf ⟨Y.1, _⟩
            rw [hXeq, hce]; exact (hdisj_t_star Y.1 hYT (c3' Y) hYav).symm
        · by_cases hY0 : H.v0 ∈ Y.1
          · have hcY : c3' Y = (H.hstar_all Y.1 Y.2 hY0).choose := by dsimp only [c3']; rw [dif_pos hY0]
            have hYeq : Y.1 = H.starTri (c3' Y) := by rw [hcY]; exact (H.hstar_all Y.1 Y.2 hY0).choose_spec.symm
            have hXT : X.1 ∈ T := by rw [hT_def, hL3]; exact mem_filter.mpr ⟨X.2, hX0⟩
            have hXav : c3' X ∈ H.avail X.1 := by
              dsimp only [c3']; rw [dif_neg hX0]
              split_ifs with h1 h2 h3 h4
              · rw [h1]; exact hc1_1a
              · rw [h2]; exact hc1_1b
              · rw [h3]; exact hc2_2a
              · rw [h4]; exact hc2_2b
              · exact hf ⟨X.1, _⟩
            rw [hYeq, ← hce]; exact hdisj_t_star X.1 hXT (c3' X) hXav
          · -- Neither X nor Y has v0! Classify via c3' X = c1, c3' X = c2, or c3' X ∈ RemC!
            have hT_c1 : ∀ Z, H.v0 ∉ Z.1 → c3' Z = c1 → Z.1 = p1a ∨ Z.1 = p1b := fun Z hZ0 hZc => by
              dsimp only [c3'] at hZc; rw [dif_neg hZ0] at hZc
              by_cases h1a : Z.1 = p1a
              · exact Or.inl h1a
              · rw [dif_neg h1a] at hZc
                by_cases h1b : Z.1 = p1b
                · exact Or.inr h1b
                · rw [dif_neg h1b] at hZc
                  by_cases h2a : Z.1 = p2a
                  · rw [dif_pos h2a] at hZc; exact absurd hZc.symm hc12
                  · rw [dif_neg h2a] at hZc
                    by_cases h2b : Z.1 = p2b
                    · rw [dif_pos h2b] at hZc; exact absurd hZc.symm hc12
                    · rw [dif_neg h2b] at hZc; exact absurd hZc (mem_erase.mp (mem_erase.mp (f ⟨Z.1, _⟩).2).2).1
            have hT_c2 : ∀ Z, H.v0 ∉ Z.1 → c3' Z = c2 → Z.1 = p2a ∨ Z.1 = p2b := fun Z hZ0 hZc => by
              dsimp only [c3'] at hZc; rw [dif_neg hZ0] at hZc
              by_cases h1a : Z.1 = p1a
              · rw [dif_pos h1a] at hZc; exact absurd hZc hc12
              · rw [dif_neg h1a] at hZc
                by_cases h1b : Z.1 = p1b
                · rw [dif_pos h1b] at hZc; exact absurd hZc hc12
                · rw [dif_neg h1b] at hZc
                  by_cases h2a : Z.1 = p2a
                  · exact Or.inl h2a
                  · rw [dif_neg h2a] at hZc
                    by_cases h2b : Z.1 = p2b
                    · exact Or.inr h2b
                    · rw [dif_neg h2b] at hZc; exact absurd hZc (mem_erase.mp (f ⟨Z.1, _⟩).2).1
            by_cases hc1 : c3' X = c1
            · rcases hT_c1 X hX0 hc1 with hXa | hXb
              · rcases hT_c1 Y hY0 (hce.symm.trans hc1) with hYa | hYb
                · exact absurd (hXa.trans hYa.symm) hXY
                · rw [hXa, hYb]; exact hdisj1
              · rcases hT_c1 Y hY0 (hce.symm.trans hc1) with hYa | hYb
                · rw [hXb, hYa]; exact hdisj1.symm
                · exact absurd (hXb.trans hYb.symm) hXY
            · by_cases hc2 : c3' X = c2
              · rcases hT_c2 X hX0 hc2 with hXa | hXb
                · rcases hT_c2 Y hY0 (hce.symm.trans hc2) with hYa | hYb
                  · exact absurd (hXa.trans hYa.symm) hXY
                  · rw [hXa, hYb]; exact hdisj2
                · rcases hT_c2 Y hY0 (hce.symm.trans hc2) with hYa | hYb
                  · rw [hXb, hYa]; exact hdisj2.symm
                  · exact absurd (hXb.trans hYb.symm) hXY
              · have hXne : X.1 ≠ p1a ∧ X.1 ≠ p1b ∧ X.1 ≠ p2a ∧ X.1 ≠ p2b :=
                  ⟨fun h => hc1 (by dsimp only [c3']; rw [dif_neg hX0, dif_pos h]),
                   fun h => hc1 (by dsimp only [c3']; rw [dif_neg hX0, dif_neg (h ▸ h4ne.1.symm), dif_pos h]),
                   fun h => hc2 (by dsimp only [c3']; rw [dif_neg hX0, dif_neg (h ▸ h4ne.2.1.symm), dif_neg (h ▸ h4ne.2.2.2.1.symm), dif_pos h]),
                   fun h => hc2 (by dsimp only [c3']; rw [dif_neg hX0, dif_neg (h ▸ h4ne.2.2.1.symm), dif_neg (h ▸ h4ne.2.2.2.2.1.symm), dif_neg (h ▸ h4ne.2.2.2.2.2.symm), dif_pos h])⟩
                have hYne : Y.1 ≠ p1a ∧ Y.1 ≠ p1b ∧ Y.1 ≠ p2a ∧ Y.1 ≠ p2b :=
                  ⟨fun h => hc1 (hce.trans (by dsimp only [c3']; rw [dif_neg hY0, dif_pos h])),
                   fun h => hc1 (hce.trans (by dsimp only [c3']; rw [dif_neg hY0, dif_neg (h ▸ h4ne.1.symm), dif_pos h])),
                   fun h => hc2 (hce.trans (by dsimp only [c3']; rw [dif_neg hY0, dif_neg (h ▸ h4ne.2.1.symm), dif_neg (h ▸ h4ne.2.2.2.1.symm), dif_pos h])),
                   fun h => hc2 (hce.trans (by dsimp only [c3']; rw [dif_neg hY0, dif_neg (h ▸ h4ne.2.2.1.symm), dif_neg (h ▸ h4ne.2.2.2.2.1.symm), dif_neg (h ▸ h4ne.2.2.2.2.2.symm), dif_pos h]))⟩
                dsimp only [c3'] at hce
                rw [dif_neg hX0, dif_neg hXne.1, dif_neg hXne.2.1, dif_neg hXne.2.2.1, dif_neg hXne.2.2.2,
                  dif_neg hY0, dif_neg hYne.1, dif_neg hYne.2.1, dif_neg hYne.2.2.1, dif_neg hYne.2.2.2] at hce
                exact absurd (congrArg Subtype.val (f.injective (Subtype.ext hce))) hXY
      exact not_disjoint_iff_nonempty_inter.mpr hne (hA_disj A B hne_val heq)
    have hforbid_le : ∀ v : Fin 13, (Finset.univ.filter fun c : Fin 6 => v ∈ S c).card ≤
        ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
      intro v
      have hpick : ∀ c : Fin 6, v ∈ S c → ∃ A, c3' A = c ∧ v ∈ A.1 := by
        intro c hvS
        dsimp only [S] at hvS
        split_ifs at hvS with hc0 hc1_e hc2_e hrem
        · subst hc0; exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, hvS⟩
        · subst hc1_e
          rcases mem_union.mp hvS with h1 | h2
          · rcases mem_union.mp h1 with h1a | h1b
            · exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, h1a⟩
            · have hpL3 : p1a ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3]; rw [hT_def, mem_filter] at hp1aT; exact hp1aT.1
              have hv0p : H.v0 ∉ p1a := by rw [hT_def, mem_filter] at hp1aT; exact hp1aT.2
              exact ⟨⟨p1a, hpL3⟩, by dsimp only [c3']; rw [dif_neg hv0p, dif_pos rfl], h1b⟩
          · have hpL3 : p1b ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3]; rw [hT_def, mem_filter] at hp1bT; exact hp1bT.1
            have hv0p : H.v0 ∉ p1b := by rw [hT_def, mem_filter] at hp1bT; exact hp1bT.2
            exact ⟨⟨p1b, hpL3⟩, by dsimp only [c3']; rw [dif_neg hv0p, dif_neg h4ne.1.symm, dif_pos rfl], h2⟩
        · subst hc2_e
          rcases mem_union.mp hvS with h1 | h2
          · rcases mem_union.mp h1 with h1a | h1b
            · exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, h1a⟩
            · have hpL3 : p2a ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3]; rw [hT_def, mem_filter] at hp2aT; exact hp2aT.1
              have hv0p : H.v0 ∉ p2a := by rw [hT_def, mem_filter] at hp2aT; exact hp2aT.2
              exact ⟨⟨p2a, hpL3⟩, by dsimp only [c3']; rw [dif_neg hv0p, dif_neg h4ne.2.1.symm, dif_neg h4ne.2.2.2.1.symm, dif_pos rfl], h1b⟩
          · have hpL3 : p2b ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3]; rw [hT_def, mem_filter] at hp2bT; exact hp2bT.1
            have hv0p : H.v0 ∉ p2b := by rw [hT_def, mem_filter] at hp2bT; exact hp2bT.2
            exact ⟨⟨p2b, hpL3⟩, by dsimp only [c3']; rw [dif_neg hv0p, dif_neg h4ne.2.2.1.symm, dif_neg h4ne.2.2.2.2.1.symm, dif_neg h4ne.2.2.2.2.2.symm, dif_pos rfl], h2⟩
        · rcases mem_union.mp hvS with h1 | h2
          · exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, h1⟩
          · let t := f.symm ⟨c, hrem⟩
            have htT := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp t.2).2).2).2).2
            have htM : t.1 ∈ L3.filter fun b => H.v0 ∉ b := hT_def ▸ htT
            have htL3 : t.1 ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3]; exact (mem_filter.mp htM).1
            have hv0t : H.v0 ∉ t.1 := (mem_filter.mp htM).2
            have hne1a := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp t.2).2).2).2).1
            have hne1b := (mem_erase.mp (mem_erase.mp (mem_erase.mp t.2).2).2).1
            have hne2a := (mem_erase.mp (mem_erase.mp t.2).2).1
            have hne2b := (mem_erase.mp t.2).1
            refine ⟨⟨t.1, htL3⟩, ?_, h2⟩
            dsimp only [c3']; rw [dif_neg hv0t, dif_neg hne1a, dif_neg hne1b, dif_neg hne2a, dif_neg hne2b]
            exact congrArg Subtype.val (f.apply_symm_apply ⟨c, hrem⟩)
        · exact ⟨⟨H.starTri c, H.hstar_mem c⟩, hc3_star c, hvS⟩
      refine card_le_card_of_injOn (fun c => if h : v ∈ S c then (hpick c h).choose.1 else ∅)
        (fun c hc => by
          have hvS : v ∈ S c := (mem_filter.mp (mem_coe.mp hc)).2
          dsimp only; rw [dif_pos hvS]; exact mem_coe.mpr (mem_filter.mpr ⟨(hpick c hvS).choose.2, (hpick c hvS).choose_spec.2⟩))
        (fun c1 h1 c2 h2 heq => by
          have hv1 : v ∈ S c1 := (mem_filter.mp (mem_coe.mp h1)).2
          have hv2 : v ∈ S c2 := (mem_filter.mp (mem_coe.mp h2)).2
          dsimp only at heq; rw [dif_pos hv1, dif_pos hv2] at heq
          rw [← (hpick c1 hv1).choose_spec.1, ← (hpick c2 hv2).choose_spec.1]
          exact congrArg c3' (Subtype.ext heq))
    have hS_rem_eq : ∀ i : Fin 3, S (rem i) = H.starTri (rem i) ∪ (f.symm (eqv3 i)).1 := fun i => by
      dsimp only [S, rem]; rw [if_neg (hrem_ne0 i), if_neg (hrem_ne1 i), if_neg (hrem_ne2 i), dif_pos (eqv3 i).2]
    have hrem_v0 : ∀ i : Fin 3, H.v0 ∈ S (rem i) := fun i => by rw [hS_rem_eq i]; exact mem_union_left _ (H.hstar_v0 _)
    have hrem_card : ∀ i : Fin 3, (S (rem i)).card ≤ 6 := fun i => by
      rw [hS_rem_eq i]
      have hst3 : (H.starTri (rem i)).card = 3 := by
        have h := H.hstar_mem (rem i); have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1; omega
      have htT := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (f.symm (eqv3 i)).2).2).2).2).2
      have ht3 : (f.symm (eqv3 i)).1.card = 3 := by
        have htM : (f.symm (eqv3 i)).1 ∈ L3.filter fun b => H.v0 ∉ b := hT_def ▸ htT
        rw [hL3, mem_filter, mem_filter] at htM; have := hb3 _ htM.1.1; omega
      exact (card_union_le _ _).trans (by omega)
    have hrem_inter : ∀ i j : Fin 3, i ≠ j → ((S (rem i) ∩ S (rem j)).erase H.v0).card ≤ 3 := fun i j hij => by
      rw [hS_rem_eq i, hS_rem_eq j]
      exact hS_inter_le3 (rem i) (rem j) _ _ (fun h => hij (hrem_inj h))
        (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (f.symm (eqv3 i)).2).2).2).2).2
        (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp (f.symm (eqv3 j)).2).2).2).2).2
        (fun h => hij (eqv3.injective (f.symm.injective (Subtype.ext h))))
    -- Exact algebra for |T| = 7: P ∩ Sc0 = ∅, 2 * N1 + N2 = 6, N1 <= 2, P.card ∈ {4, 5, 6}!
    -- Take tight2 of card 2 containing ALL of N1, and A0 = P!
    have hN2S_0 : (N2 ∩ Sc0).card = 0 := by rw [if_neg (by omega)] at hN2Sc0_le; omega
    have hN1_le2 : N1.card ≤ 2 := by rw [if_neg (by omega)] at hN1_le; exact hN1_le
    have h2N1_6 : 2 * N1.card + N2.card = 6 := by omega
    have hP_card : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
    have hP_disj_Sc0 : Disjoint P Sc0 := disjoint_left.mpr fun v hv hS => by
      rcases mem_union.mp (hP_un ▸ hv) with h1 | h2
      · exact hSc0_ne1 v hS (mem_filter.mp h1).2
      · have hpos : 0 < (N2 ∩ Sc0).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨h2, hS⟩⟩; omega
    have hneed_t2 : 2 - N1.card ≤ N2.card := by omega
    obtain ⟨t2_N2, ht2_N2_sub, ht2_N2_c⟩ := exists_subset_card_eq hneed_t2
    let tight2 : Finset (Fin 13) := N1 ∪ t2_N2
    have ht2_sub : tight2 ⊆ P := union_subset (hP_un ▸ subset_union_left) (ht2_N2_sub.trans (hP_un ▸ subset_union_right))
    have ht2_c : tight2.card = 2 := by
      rw [card_union_of_disjoint (hP_disj.mono Subset.rfl ht2_N2_sub), ht2_N2_c]; omega
    let A0 : Finset (Fin 13) := P
    have hA0_card : A0.card = P.card := rfl
    let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0
    let need_rem : Fin 13 → ℕ := fun v => need v - (if v ∈ A0 then 1 else 0)
    have hrem_need_ge1 : ∀ v ∈ A0, 1 ≤ need v := fun v hv => by
      have hle2 := (mem_filter.mp hv).2; have hge1 := hd3_ge1 v
      dsimp only [need]; rw [if_pos hle2]; split_ifs <;> omega
    have hsum_need : ∑ v : Fin 13, need v = 4 * N1.card + 2 * N2.card - 2 := by
      have h1 : ∑ v : Fin 13, need v = ∑ v ∈ P, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) := by
        rw [← sum_subset (subset_univ P)]
        · exact sum_congr rfl fun v hv => by dsimp only [need]; rw [if_pos (mem_filter.mp hv).2]
        · intro v _ hvnotP; dsimp only [need]
          rw [if_neg (fun h => hvnotP (mem_filter.mpr ⟨mem_univ v, h⟩))]
      rw [h1]
      have h2 : ∑ v ∈ P, (6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0)) + tight2.card =
          ∑ v ∈ P, (6 - 2 * d3 v) := by
        have ht_sum : tight2.card = ∑ v ∈ P, if v ∈ tight2 then 1 else 0 := by
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr ht2_sub]
        rw [ht_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v hv => ?_
        have hle2 := (mem_filter.mp hv).2; have hge1 := hd3_ge1 v; split_ifs <;> omega
      have h3 : ∑ v ∈ P, (6 - 2 * d3 v) = 4 * N1.card + 2 * N2.card := by
        rw [hP_un, sum_union hP_disj]
        have s1 : ∑ v ∈ N1, (6 - 2 * d3 v) = 4 * N1.card := by
          calc _ = ∑ _v ∈ N1, 4 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
            _ = 4 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have s2 : ∑ v ∈ N2, (6 - 2 * d3 v) = 2 * N2.card := by
          calc _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
            _ = 2 * N2.card := by rw [sum_const, smul_eq_mul, mul_comm]
        rw [s1, s2]
      omega
    have hsum_need_rem : ∑ v : Fin 13, need_rem v = (∑ v : Fin 13, need v) - A0.card := by
      have hadd : (∑ v : Fin 13, need_rem v) + A0.card = ∑ v : Fin 13, need v := by
        have hA_sum : A0.card = ∑ v : Fin 13, if v ∈ A0 then 1 else 0 := by rw [← card_filter, filter_mem_eq_inter, univ_inter]
        rw [hA_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ A0
        · rw [if_pos hv]; dsimp only [need_rem]; rw [if_pos hv]; have := hrem_need_ge1 v hv; omega
        · rw [if_neg hv]; dsimp only [need_rem]; rw [if_neg hv]; omega
      omega
    refine close_of_c2_k6 L hsize hlin hcov hb3 hMcore H c3' hc3_proper S hS_cov hforbid_le
      c0 (by dsimp only [S]; rw [if_pos rfl]) rem hrem_inj hrem_ne0 hrem_v0 hrem_card hrem_inter
      tight2 (by omega) A0 d3 need need_rem hd3_eq (fun _ => rfl) (fun _ => rfl)
      (by
        have hSc0_eq_S : S c0 = Sc0 := by dsimp only [S]; rw [if_pos rfl]
        rw [hSc0_eq_S]; exact fun v hv => mem_sdiff.mpr ⟨hv, disjoint_left.mp hP_disj_Sc0 hv⟩)
      (by omega)
      (fun _ => by
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < tight2.card)
        exact ⟨u, mem_inter.mpr ⟨ht2_sub hu, hu⟩⟩)
      (fun v => by
        have hfb_le : (Finset.univ.filter fun t : Fin 3 => v ∈ S (rem t)).card ≤ d3 v := by
          have hsub : (Finset.univ.filter fun t : Fin 3 => v ∈ S (rem t)).image rem ⊆
              Finset.univ.filter fun c : Fin 6 => v ∈ S c := fun c hc => by
            obtain ⟨t, ht, rfl⟩ := mem_image.mp hc; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
          have := (card_le_card hsub).trans (hforbid_le v)
          rw [card_image_of_injective _ hrem_inj, ← hd3_eq v] at this; exact this
        by_cases hv1 : v ∈ N1
        · have hd1 := (mem_filter.mp hv1).2
          have hvt : v ∈ tight2 := mem_union_left _ hv1
          have hvA : v ∈ A0 := by change v ∈ P; rw [hP_un]; exact mem_union_left _ hv1
          dsimp only [need_rem, need]; rw [if_pos (by omega), hd1, if_pos hvt, if_pos hvA]; omega
        · by_cases hv2 : v ∈ N2
          · have hd2 := (mem_filter.mp hv2).2
            have hvA : v ∈ A0 := by change v ∈ P; rw [hP_un]; exact mem_union_right _ hv2
            dsimp only [need_rem, need]; rw [if_pos (by omega), hd2, if_pos hvA]; split_ifs <;> omega
          · have hgt2 : ¬ d3 v ≤ 2 := fun h => by
              have hp : v ∈ P := mem_filter.mpr ⟨mem_univ v, h⟩
              rw [hP_un, mem_union] at hp; exact hp.elim hv1 hv2
            dsimp only [need_rem, need]; rw [if_neg hgt2]; simp only [Nat.zero_sub, zero_add]
            exact (card_le_univ _).trans (by rw [Fintype.card_fin]))
      hrem_need_ge1
      (by
        have hem : (Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ need_rem v = 2) = ∅ := by
          ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨hd2, hnr2⟩
          have hvA : v ∈ A0 := mem_filter.mpr ⟨mem_univ v, by omega⟩
          dsimp only [need_rem, need] at hnr2; rw [if_pos (by omega), hd2, if_pos hvA] at hnr2; omega
        rw [hem, card_empty]; omega)
      (fun v hd2 => by
        have hvA : v ∈ A0 := mem_filter.mpr ⟨mem_univ v, by omega⟩
        dsimp only [need_rem, need]; rw [if_pos (by omega), hd2, if_pos hvA]; split_ifs <;> omega)
      (fun v hd1 => by
        have hvA : v ∈ A0 := mem_filter.mpr ⟨mem_univ v, by omega⟩
        dsimp only [need_rem, need]; rw [if_pos (by omega), hd1, if_pos hvA]; split_ifs <;> omega)
      (Or.inl ⟨rfl, by omega, fun v hd2 => by
        have hvA : v ∈ A0 := mem_filter.mpr ⟨mem_univ v, by omega⟩
        dsimp only [need_rem, need]; rw [if_pos (by omega), hd2, if_pos hvA]; split_ifs <;> omega⟩)

end E19H1C2Color

open Finset E19H1Infra in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro L L3 hsize hlin hcov hb3 hMcore v0 hv0 Star T hT67 hC2 hnoC3
  have hStar6 : Star.card = 6 := hv0
  let eqv : Fin 6 ≃ ↑Star := (Fintype.equivFinOfCardEq ((Fintype.card_coe Star).trans hStar6)).symm
  let star : Fin 6 → Finset (Fin 13) := fun c => (eqv c).1
  obtain ⟨H, hv0H, _⟩ := build_H1Star_from_star L hlin hb3 v0 hv0 star
    (fun c1 c2 h => eqv.injective (Subtype.ext h))
    (fun c => by
      have hm := (eqv c).2
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1, (mem_filter.mp (mem_filter.mp hm).1).2, (mem_filter.mp hm).2⟩)
  have hT_eq : T = L3.filter fun b => H.v0 ∉ b := by dsimp only [T]; rw [hv0H]
  have hStar_eq : Star = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := by dsimp only [Star, L3]; rw [hv0H]
  have hC2_H : ∃ c0 : Fin 6, ∀ t ∈ T, c0 ∈ H.hit t := by
    obtain ⟨s, hsStar, hall⟩ := hC2
    have hs' : s ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := hStar_eq ▸ hsStar
    obtain ⟨c0, rfl⟩ := H.hstar_all s (mem_filter.mp hs').1 (mem_filter.mp hs').2
    exact ⟨c0, fun t ht => (H.hit_mem_iff_nonempty t (hv0H.symm ▸ (mem_filter.mp ht).2) c0).mpr (hall t ht)⟩
  have hnoC3_H : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 3 := fun S3 => by
    have hsub_star : S3.image H.starTri ⊆ Star := fun s hs => by
      obtain ⟨c, _, rfl⟩ := mem_image.mp hs; exact hStar_eq.symm ▸ mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
    have hsub_t : (T.filter fun t => H.hit t = S3) ⊆
        T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3.image H.starTri := fun t ht => by
      have htT := (mem_filter.mp ht).1; have hhit := (mem_filter.mp ht).2
      refine mem_filter.mpr ⟨htT, ?_⟩
      rw [hStar_eq, H.star_hit_eq_image t (hv0H.symm ▸ (mem_filter.mp htT).2), hhit]
    exact (card_le_card hsub_t).trans (hnoC3 (S3.image H.starTri) hsub_star)
  exact E19H1C2Color.close_of_H1_C2 L L3 rfl hsize hlin hcov hb3 hMcore H T hT_eq hT67 hC2_H hnoC3_H
