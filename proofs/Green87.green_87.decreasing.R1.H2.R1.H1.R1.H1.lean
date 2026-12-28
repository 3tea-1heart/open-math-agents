import OMAReductions.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1
import Mathlib.GroupTheory.Perm.Centralizer

/-
# Cycle-through-zero recurrence for joint fixed-set permutation counts

Proves `OMA.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1.H1` (from the reduction by `@czm111111`,
PR `#388619`). The single-cycle decomposition of `Equiv.Perm (Fin (n + 1))` by the orbit of `0`
adapts the cycle-counting setup of `proofs/Green87.green_87.variants.exists_tendsto.lean`
(@prestoncoleman96, PR #139477, following @marcusbuffett, PR #1611) to an exact joint-event equivalence for arbitrary finite target sets `S : Finset ℕ`.
-/

-- Step Green87.green_87.decreasing.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Green87.green_87.decreasing.R1.H2.R1.H1.R1
-- Credit: @bdolan02

open Equiv Finset
open scoped BigOperators Nat Classical

private abbrev SC (V : Type*) := {f : Perm V // ∀ x y, f.SameCycle x y}

private def HK {V : Type*} (f : Perm V) (k : ℕ) : Prop :=
  ∃ B : Finset V, B.card = k ∧ ∀ x, f x ∈ B ↔ x ∈ B

private def HKS {V : Type*} (f : Perm V) (S : Finset ℕ) : Prop :=
  ∃ k ∈ S, HK f k

private lemma hk_iff {n k : ℕ} {f : Perm (Fin n)} : HK f k ↔ Green87.FixesSet f k :=
  ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, by
      ext x; simp only [mem_image]
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ (h a).mpr ha,
        fun hx => ⟨f.symm x, (h _).mp (by simpa using hx), f.apply_symm_apply _⟩⟩⟩,
   fun ⟨s, hs, he⟩ => ⟨s, hs, fun x => by nth_rw 1 [← he]; simp [f.injective.eq_iff]⟩⟩

private lemma hk_permCongr {V W : Type*} (e : V ≃ W) (f : Perm V) (k : ℕ) :
    HK (e.permCongr f) k ↔ HK f k := by
  constructor
  · rintro ⟨B, hB, hin⟩
    refine ⟨B.map e.symm.toEmbedding, by simpa using hB, fun y => ?_⟩
    simpa [Equiv.permCongr_apply, Finset.mem_map_equiv] using hin (e y)
  · rintro ⟨B, hB, hin⟩
    refine ⟨B.map e.toEmbedding, by simpa using hB, fun y => ?_⟩
    simpa [Equiv.permCongr_apply, Finset.mem_map_equiv] using hin (e.symm y)

private lemma hks_permCongr {V W : Type*} (e : V ≃ W) (f : Perm V) (S : Finset ℕ) :
    HKS (e.permCongr f) S ↔ HKS f S :=
  exists_congr fun k => and_congr_right fun _ => hk_permCongr e f k

private lemma card_hks_eq_F {V : Type*} [Fintype V] (S : Finset ℕ) :
    Nat.card {g : Perm V // HKS g S} =
      Nat.card {f : Perm (Fin (Fintype.card V)) // ∃ k ∈ S, Green87.FixesSet f k} := by
  let e := Fintype.equivFin V
  refine Nat.card_congr ?_
  refine (Equiv.subtypeEquiv (Equiv.permCongr e) fun g => (hks_permCongr e g S).symm).trans
    (Equiv.subtypeEquivRight fun f => exists_congr fun k => and_congr_right fun _ => hk_iff)

private lemma inv_cyc {V : Type*} {f : Perm V} {S : Finset V} (h : ∀ y, f y ∈ S ↔ y ∈ S)
    {x y : V} (hc : f.SameCycle x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨i, rfl⟩ := hc
  simpa only [Perm.subtypePerm_zpow, Perm.subtypePerm_apply] using
    ((f.subtypePerm h ^ i) (⟨x, hx⟩ : S)).2

private lemma cyc_card (W : Type*) [Fintype W] [Nonempty W] :
    Nat.card (SC W) = (Fintype.card W - 1)! := by
  by_cases h : 2 ≤ Fintype.card W
  · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp h
    have ic (f : Perm W) : (∀ x y, f.SameCycle x y) ↔ f.cycleType = {Fintype.card W} :=
      ⟨fun hf => by
        have hnf (x : W) : f x ≠ x := by
          obtain ⟨y, hy⟩ := exists_ne x
          exact fun he => hy (Perm.SameCycle.eq_of_left (hf x y) he).symm
        let x : W := Classical.choice inferInstance
        have hcy : f.IsCycle := ⟨x, hnf x, fun b _ => hf x b⟩
        simp [hcy.cycleType, eq_univ_of_forall fun y => Perm.mem_support.mpr (hnf y)],
       fun hf => by
        have hcy : f.IsCycle := Perm.card_cycleType_eq_one.mp (by simp [hf])
        have hcard := f.sum_cycleType; rw [hf, Multiset.sum_singleton] at hcard
        have hs : f.support = univ := eq_univ_of_card f.support hcard.symm
        exact fun x y => hcy.isCycleOn.2 (Perm.mem_support.mp (hs ▸ mem_univ x))
          (Perm.mem_support.mp (hs ▸ mem_univ y))⟩
    rw [show Nat.card (SC W) = Fintype.card {f : Perm W // f.cycleType = {Fintype.card W}} from
      (Nat.card_congr (Equiv.subtypeEquivRight ic)).trans Nat.card_eq_fintype_card]
    simpa [Fintype.card_subtype] using Perm.card_of_cycleType_singleton (α := W) h le_rfl
  · have hc : Fintype.card W = 1 := by have := Fintype.card_pos (α := W); omega
    obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp hc
    let : Unique W := ⟨⟨w⟩, hw⟩
    let : Unique (SC W) :=
      ⟨⟨⟨1, fun x y => (Subsingleton.elim x y).sameCycle _⟩⟩,
       fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    simp

theorem OMA.solution : OMA.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Green87_green_87_decreasing_R1_H2_R1_H1_R1.H1]
  intro n S
  let F : ℕ → Finset ℕ → ℕ := fun m T =>
    Nat.card {f : Perm (Fin m) // ∃ k ∈ T, Green87.FixesSet f k}
  let U : ℕ → Finset ℕ → Finset ℕ := fun j T => T ∪ (T.filter (j ≤ ·)).image (· - j)
  change F (n + 1) S =
    ∑ j ∈ range (n + 1), (n.factorial / (n - j).factorial) * F (n - j) (U (j + 1) S)
  let x : Fin (n + 1) := 0
  let orb (f : Perm (Fin (n + 1))) : Finset (Fin (n + 1)) :=
    (univ.filter fun y => f.SameCycle x y).erase x
  let P := (univ.erase x).powerset
  let sl (T : Finset (Fin (n + 1))) : ℕ :=
    (univ.filter fun f : Perm (Fin (n + 1)) => HKS f S ∧ orb f = T).card
  have hF : F (n + 1) S = ∑ T ∈ P, sl T := by
    have hcard : F (n + 1) S = (univ.filter fun f : Perm (Fin (n + 1)) => HKS f S).card := by
      dsimp [F]
      have heq : ∀ f : Perm (Fin (n + 1)), (∃ k ∈ S, Green87.FixesSet f k) ↔ HKS f S :=
        fun f => exists_congr fun k => and_congr_right fun _ => hk_iff.symm
      rw [Nat.card_congr (Equiv.subtypeEquivRight heq),
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hmap : ∀ f ∈ univ.filter (fun f : Perm (Fin (n + 1)) => HKS f S), orb f ∈ P :=
      fun f _ => mem_powerset.mpr fun y hy => by
        simp only [orb, mem_erase, mem_filter, mem_univ, true_and, and_true] at hy ⊢
        exact hy.1
    rw [hcard, card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))]
    simp only [sum_const, smul_eq_mul, mul_one, sl, filter_filter]
  have hsl (T : Finset (Fin (n + 1))) (hT : T ∈ P) :
      sl T = (T.card)! * F (n - T.card) (U (T.card + 1) S) := by
    have hxT : x ∉ T := fun hx => (mem_erase.mp (mem_powerset.mp hT hx)).1 rfl
    let C : Finset (Fin (n + 1)) := insert x T
    have hC_card : C.card = T.card + 1 := by simp [C, hxT]
    let W := {y : Fin (n + 1) // y ∈ C}
    let R := {y : Fin (n + 1) // y ∉ C}
    have : Nonempty W := ⟨⟨x, mem_insert_self x T⟩⟩
    have hW_card : Fintype.card W = T.card + 1 := by
      rw [Fintype.card_coe, hC_card]
    have hR_card : Fintype.card R = n - T.card := by
      have hsub := Fintype.card_subtype_compl (p := (· ∈ C))
      have hC_sub : Fintype.card {y : Fin (n + 1) // y ∈ C} = T.card + 1 := hW_card
      simp only [Fintype.card_fin] at hsub
      change Fintype.card {y : Fin (n + 1) // y ∉ C} = n - T.card
      omega
    let jn (c : Perm W) (g : Perm R) : Perm (Fin (n + 1)) := Perm.subtypeCongr (p := (· ∈ C)) c g
    have jmem (c : Perm W) (g : Perm R) (y : Fin (n + 1)) : jn c g y ∈ C ↔ y ∈ C := by
      by_cases hy : y ∈ C
      · simp [jn, hy]
      · simpa [jn, hy] using (g ⟨y, hy⟩).2
    have jL (c : Perm W) (g : Perm R) : (jn c g).subtypePerm (jmem c g) = c := by
      ext z; simp [jn]
    have jR (c : Perm W) (g : Perm R) :
        (jn c g).subtypePerm (fun y => not_congr (jmem c g y)) = g := by
      ext z; simp [jn]
    have orb_jn (c : SC W) (g : Perm R) : orb (jn c.1 g) = T := by
      ext y
      simp only [orb, mem_erase, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hyx, hsc⟩
        have hyC : y ∈ C := inv_cyc (jmem c.1 g) hsc (mem_insert_self x T)
        exact (mem_insert.mp hyC).resolve_left hyx
      · intro hyT
        refine ⟨fun h => hxT (h ▸ hyT), ?_⟩
        have hyC : y ∈ C := mem_insert_of_mem hyT
        have hc := c.2 ⟨x, mem_insert_self x T⟩ ⟨y, hyC⟩
        rw [← jL c.1 g] at hc
        exact Perm.sameCycle_subtypePerm.mp hc
    have hC_iff (f : {f : Perm (Fin (n + 1)) // orb f = T}) (y : Fin (n + 1)) :
        y ∈ C ↔ f.1.SameCycle x y := by
      rcases f with ⟨f, hf⟩
      dsimp only
      by_cases hyx : y = x
      · subst hyx; exact iff_of_true (mem_insert_self _ _) (Perm.SameCycle.refl _ _)
      · rw [show (y ∈ C) ↔ y ∈ T by simp [C, hyx], ← hf]
        simp [orb, hyx]
    have hfm (f : {f : Perm (Fin (n + 1)) // orb f = T}) (y : Fin (n + 1)) :
        f.1 y ∈ C ↔ y ∈ C := by
      simp [hC_iff f]
    let feq : (SC W × Perm R) ≃ {f : Perm (Fin (n + 1)) // orb f = T} :=
      ⟨fun a => ⟨jn a.1.1 a.2, orb_jn a.1 a.2⟩,
       fun f => (⟨f.1.subtypePerm (hfm f), fun y z =>
          Perm.sameCycle_subtypePerm.mpr
            (((hC_iff f y.1).mp y.2).symm.trans ((hC_iff f z.1).mp z.2))⟩,
        f.1.subtypePerm fun y => not_congr (hfm f y)),
       fun ⟨_, _⟩ => Prod.ext (Subtype.ext (jL _ _)) (jR _ _),
       fun f => Subtype.ext <| Equiv.ext fun y => by by_cases hy : y ∈ C <;> simp [jn, hy]⟩
    have hks_iff (c : SC W) (g : Perm R) :
        HKS (jn c.1 g) S ↔ HKS g (U (T.card + 1) S) := by
      let emb : R ↪ Fin (n + 1) := Function.Embedding.subtype (· ∉ C)
      constructor
      · rintro ⟨k, hkS, B, hBcard, hBinv⟩
        by_cases hxB : x ∈ B
        · have hCB : C ⊆ B := fun y hy => by
            have hc := c.2 ⟨x, mem_insert_self x T⟩ ⟨y, hy⟩
            rw [← jL c.1 g] at hc
            exact inv_cyc hBinv (Perm.sameCycle_subtypePerm.mp hc) hxB
          have hkle : T.card + 1 ≤ k := by
            rw [← hC_card, ← hBcard]; exact card_le_card hCB
          refine ⟨k - (T.card + 1),
            mem_union_right _ (mem_image.mpr ⟨k, mem_filter.mpr ⟨hkS, hkle⟩, rfl⟩),
            B.subtype (· ∉ C), ?_, fun r =>
              (Finset.mem_subtype.trans (by simpa [jn, r.2] using hBinv r.1)).trans
                Finset.mem_subtype.symm⟩
          have hmap_eq : (B.subtype (· ∉ C)).map emb = B \ C := by
            ext y
            constructor
            · intro h
              obtain ⟨r, hr, rfl⟩ := mem_map.mp h
              exact mem_sdiff.mpr ⟨mem_subtype.mp hr, r.2⟩
            · intro hy
              obtain ⟨hyB, hyC⟩ := mem_sdiff.mp hy
              exact mem_map.mpr ⟨⟨y, hyC⟩, mem_subtype.mpr hyB, rfl⟩
          have hdisj : Disjoint (B \ C) C := sdiff_disjoint
          have hunion : (B \ C) ∪ C = B := sdiff_union_of_subset hCB
          have hadd := card_union_of_disjoint hdisj
          rw [hunion, hBcard, hC_card, ← hmap_eq, card_map] at hadd
          omega
        · have hdisjB : ∀ y ∈ B, y ∉ C := fun y hyB hyC => by
            have hc := c.2 ⟨y, hyC⟩ ⟨x, mem_insert_self x T⟩
            rw [← jL c.1 g] at hc
            exact hxB (inv_cyc hBinv (Perm.sameCycle_subtypePerm.mp hc) hyB)
          refine ⟨k, mem_union_left _ hkS, B.subtype (· ∉ C), ?_, fun r =>
            (Finset.mem_subtype.trans (by simpa [jn, r.2] using hBinv r.1)).trans
              Finset.mem_subtype.symm⟩
          have hmap_eq : (B.subtype (· ∉ C)).map emb = B := by
            ext y
            constructor
            · intro h
              obtain ⟨r, hr, rfl⟩ := mem_map.mp h
              exact mem_subtype.mp hr
            · intro hyB
              exact mem_map.mpr ⟨⟨y, hdisjB y hyB⟩, mem_subtype.mpr hyB, rfl⟩
          rw [← card_map emb, hmap_eq, hBcard]
      · rintro ⟨m, hmU, B', hB'card, hB'inv⟩
        rcases mem_union.mp hmU with hmS | hmImg
        · refine ⟨m, hmS, B'.map emb, by simp [hB'card], fun y => ?_⟩
          by_cases hy : y ∈ C
          · have hfy : jn c.1 g y ∈ C := (jmem c.1 g y).mpr hy
            exact iff_of_false
              (fun h => by
                obtain ⟨r, _, hr⟩ := mem_map.mp h
                change r.1 = jn c.1 g y at hr
                rw [← hr] at hfy
                exact r.2 hfy)
              (fun h => by
                obtain ⟨r, _, rfl⟩ := mem_map.mp h
                exact r.2 hy)
          · have heq : jn c.1 g y = (g ⟨y, hy⟩).1 := by simp [jn, hy]
            constructor
            · intro h
              obtain ⟨r, hr, hreq⟩ := mem_map.mp h
              have hr' : r = g ⟨y, hy⟩ := Subtype.ext (hreq.trans heq)
              exact mem_map.mpr ⟨⟨y, hy⟩, (hB'inv ⟨y, hy⟩).mp (hr' ▸ hr), rfl⟩
            · intro h
              obtain ⟨r, hr, hreq⟩ := mem_map.mp h
              have hr' : r = ⟨y, hy⟩ := Subtype.ext hreq
              exact mem_map.mpr ⟨g ⟨y, hy⟩, (hB'inv ⟨y, hy⟩).mpr (hr' ▸ hr), heq.symm⟩
        · obtain ⟨k, hkF, rfl⟩ := mem_image.mp hmImg
          obtain ⟨hkS, hkle⟩ := mem_filter.mp hkF
          have hdisj : Disjoint C (B'.map emb) := disjoint_left.mpr fun y hyC hyM => by
            obtain ⟨r, _, rfl⟩ := mem_map.mp hyM
            exact r.2 hyC
          refine ⟨k, hkS, C ∪ B'.map emb, ?_, fun y => ?_⟩
          · rw [card_union_of_disjoint hdisj, hC_card, card_map, hB'card]
            omega
          · by_cases hy : y ∈ C
            · have hfy : jn c.1 g y ∈ C := (jmem c.1 g y).mpr hy
              simp [hy, hfy]
            · have hfy : jn c.1 g y ∉ C := (jmem c.1 g y).not.mpr hy
              have heq : jn c.1 g y = (g ⟨y, hy⟩).1 := by simp [jn, hy]
              simp only [mem_union, hy, hfy, false_or]
              constructor
              · intro h
                obtain ⟨r, hr, hreq⟩ := mem_map.mp h
                have hr' : r = g ⟨y, hy⟩ := Subtype.ext (hreq.trans heq)
                exact mem_map.mpr ⟨⟨y, hy⟩, (hB'inv ⟨y, hy⟩).mp (hr' ▸ hr), rfl⟩
              · intro h
                obtain ⟨r, hr, hreq⟩ := mem_map.mp h
                have hr' : r = ⟨y, hy⟩ := Subtype.ext hreq
                exact mem_map.mpr ⟨g ⟨y, hy⟩, (hB'inv ⟨y, hy⟩).mpr (hr' ▸ hr), heq.symm⟩
    have hsl_card : sl T = Nat.card {f : {f : Perm (Fin (n + 1)) // orb f = T} // HKS f.1 S} := by
      dsimp [sl]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun f => ⟨⟨f.1, f.2.2⟩, f.2.1⟩
          invFun := fun f => ⟨f.1.1, f.2, f.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hprod : Nat.card {f : {f : Perm (Fin (n + 1)) // orb f = T} // HKS f.1 S} =
        Nat.card (SC W) * Nat.card {g : Perm R // HKS g (U (T.card + 1) S)} := by
      rw [← Nat.card_prod]
      have hiff : ∀ f : {f : Perm (Fin (n + 1)) // orb f = T},
          HKS f.1 S ↔ HKS (feq.symm f).2 (U (T.card + 1) S) := fun f => by
        have hf : f = feq (feq.symm f) := (feq.apply_symm_apply f).symm
        conv_lhs => rw [hf]
        exact hks_iff (feq.symm f).1 (feq.symm f).2
      exact Nat.card_congr
        { toFun := fun f => ((feq.symm f.1).1, ⟨(feq.symm f.1).2, (hiff f.1).mp f.2⟩)
          invFun := fun p => ⟨feq (p.1, p.2.1), (hks_iff p.1 p.2.1).mpr p.2.2⟩
          left_inv := fun f => Subtype.ext (feq.apply_symm_apply f.1)
          right_inv := fun ⟨c, ⟨g, _⟩⟩ => by
            dsimp only
            apply Prod.ext
            · exact congrArg (Prod.fst : SC W × Perm R → SC W) (feq.symm_apply_apply (c, g))
            · apply Subtype.ext
              exact congrArg (Prod.snd : SC W × Perm R → Perm R) (feq.symm_apply_apply (c, g)) }
    rw [hsl_card, hprod, cyc_card W, hW_card, Nat.add_sub_cancel, card_hks_eq_F, hR_card]
  have hcard_erase : (univ.erase x).card = n := by simp
  rw [hF]
  calc
    ∑ T ∈ P, sl T
      = ∑ T ∈ P, (T.card)! * F (n - T.card) (U (T.card + 1) S) :=
        sum_congr rfl fun T hT => hsl T hT
    _ = ∑ j ∈ range (n + 1), ∑ T ∈ (univ.erase x).powersetCard j,
          (T.card)! * F (n - T.card) (U (T.card + 1) S) := by
        dsimp [P]; rw [sum_powerset, hcard_erase]
    _ = ∑ j ∈ range (n + 1), (n.factorial / (n - j).factorial) * F (n - j) (U (j + 1) S) := by
        refine sum_congr rfl fun j hj => ?_
        have hjn : j ≤ n := by have := mem_range.mp hj; omega
        rw [Finset.sum_powersetCard j (univ.erase x) (fun l => l ! * F (n - l) (U (l + 1) S)),
            hcard_erase, smul_eq_mul, ← mul_assoc]
        congr 1
        have hmul : n.choose j * j ! * (n - j)! = n ! :=
          Nat.choose_mul_factorial_mul_factorial hjn
        exact Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero _) hmul
