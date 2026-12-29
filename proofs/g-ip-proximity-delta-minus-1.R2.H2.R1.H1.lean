import OMAReductions.R_g_ip_proximity_delta_minus_1_R2_H2_R1

-- Step g-ip-proximity-delta-minus-1.R2.H2.R1.H1: hypothesis H1 of reduction g-ip-proximity-delta-minus-1.R2.H2.R1
-- Credit: @djinyus
-- One equation: an atom a of the kernel monoid is an average of two-column circuits.
-- Take column j with multiplicity a j, as tokens of weight B 0 j. The positive tokens have total
-- weight T and the negative ones total weight -T. The residues modulo T of the sums of a prefix
-- of the positive tokens and a prefix of the negative ones are pairwise distinct,
-- so (number of positive tokens) * (number of negative tokens) ≤ T.

section
open OMA.S_g_ip_proximity_delta_minus_1

theorem gip_card {ι : Type} [LinearOrder ι] [Fintype ι] (w : ι → ℤ) (P N : Finset ι) (T : ℤ)
    (prim : ∀ U : Finset ι, ∑ t ∈ U, w t = 0 → U = ∅ ∨ U = Finset.univ)
    (hp : ∀ t ∈ P, 0 < w t) (hn : ∀ t ∈ N, w t < 0)
    (hTp : ∑ t ∈ P, w t = T) (hTn : ∑ t ∈ N, w t = -T) :
    (P.card : ℤ) * N.card ≤ T := by
  have h0 : 0 ≤ T := hTp ▸ Finset.sum_nonneg fun t ht => (hp t ht).le
  have core : ∀ x ∈ P, ∀ x' ∈ P, ∀ y ∈ N, ∀ y' ∈ N, x' ≤ x →
      (∑ t ∈ P with t < x, w t + ∑ t ∈ N with t < y, w t) % T =
        (∑ t ∈ P with t < x', w t + ∑ t ∈ N with t < y', w t) % T → x = x' ∧ y = y' := by
    intro x hx x' hx' y hy y' hy' hle he
    have mono : ∀ (Q : Finset ι) (u v : ι), u ≤ v → Q.filter (· < u) ⊆ Q.filter (· < v) :=
      fun Q u v h => Finset.monotone_filter_right Q fun t _ ht => lt_of_lt_of_le ht h
    obtain ⟨V, hV, hyV, hV0, hd⟩ : ∃ V ⊆ N, y ∉ V ∧ (V = ∅ → y = y') ∧
        T ∣ ∑ t ∈ V, w t - (∑ t ∈ N with t < y, w t - ∑ t ∈ N with t < y', w t) := by
      rcases le_or_gt y' y with h | h
      · refine ⟨{t ∈ N | t < y} \ {t ∈ N | t < y'},
          Finset.sdiff_subset.trans (Finset.filter_subset _ _), by simp, fun e => ?_,
          by simp [Finset.sum_sdiff_eq_sub (mono N _ _ h)]⟩
        by_contra ne
        have : y' ∈ {t ∈ N | t < y} \ {t ∈ N | t < y'} := by
          simp [hy', lt_of_le_of_ne h (Ne.symm ne)]
        simp [e] at this
      · refine ⟨N \ ({t ∈ N | t < y'} \ {t ∈ N | t < y}), Finset.sdiff_subset, by simp [hy, h],
          fun e => ?_, -1, ?_⟩
        · have : y' ∈ N \ ({t ∈ N | t < y'} \ {t ∈ N | t < y}) := by simp [hy']
          simp [e] at this
        · rw [Finset.sum_sdiff_eq_sub (Finset.sdiff_subset.trans (Finset.filter_subset _ _)),
            Finset.sum_sdiff_eq_sub (mono N _ _ h.le), hTn]
          ring
    let U := {t ∈ P | t < x} \ {t ∈ P | t < x'}
    have hU : U ⊆ P := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hxU : x ∉ U := by simp [U]
    have h1 : 0 ≤ ∑ t ∈ U, w t := Finset.sum_nonneg fun t ht => (hp t (hU ht)).le
    have h2 : ∑ t ∈ U, w t < T :=
      hTp ▸ Finset.sum_lt_sum_of_subset hU hx hxU (hp x hx) fun t ht _ => (hp t ht).le
    have h3 : ∑ t ∈ V, w t ≤ 0 := Finset.sum_nonpos fun t ht => (hn t (hV ht)).le
    have h4 := Finset.sum_lt_sum_of_subset (f := fun t => -w t) hV hy hyV (neg_pos.2 (hn y hy))
      fun t ht _ => (neg_pos.2 (hn t ht)).le
    simp only [Finset.sum_neg_distrib, hTn] at h4
    have h5 : ∑ t ∈ U, w t + ∑ t ∈ V, w t = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := T) ?_ (abs_lt.2 ⟨by omega, by omega⟩)
      convert Int.dvd_add (Int.ModEq.dvd he.symm) hd using 1
      rw [Finset.sum_sdiff_eq_sub (mono P _ _ hle)]
      ring
    rcases prim (U ∪ V) (by
      rw [Finset.sum_union (Finset.disjoint_left.2 fun t a b => (hp t (hU a)).not_gt (hn t (hV b))),
        h5]) with h | h
    · rw [Finset.union_eq_empty] at h
      refine ⟨?_, hV0 h.2⟩
      by_contra ne
      have : x' ∈ U := by simp [U, hx', lt_of_le_of_ne hle (Ne.symm ne)]
      simp [h.1] at this
    · rcases Finset.mem_union.1 (h ▸ Finset.mem_univ x) with hm | hm
      · exact (hxU hm).elim
      · exact ((hp x hx).not_gt (hn x (hV hm))).elim
  have hc := Finset.card_le_card_of_injOn
    (fun z : ι × ι => (∑ t ∈ P with t < z.1, w t + ∑ t ∈ N with t < z.2, w t) % T)
    (s := P ×ˢ N) (t := Finset.Ico 0 T) (fun z hz => by
      have : 0 < T := hTp ▸ Finset.sum_pos hp ⟨_, (Finset.mem_product.1 hz).1⟩
      exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩) (by
      rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
      rw [Finset.mem_coe, Finset.mem_product] at h h'
      rcases le_total x' x with l | l
      · obtain ⟨rfl, rfl⟩ := core x h.1 x' h'.1 y h.2 y' h'.2 l e
        rfl
      · obtain ⟨rfl, rfl⟩ := core x' h'.1 x h.1 y' h'.2 y h.2 l e.symm
        rfl)
  rw [Finset.card_product, Int.card_Ico, sub_zero] at hc
  exact_mod_cast (Int.le_toNat h0).1 hc

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1.H1 := by
  intro r s B c hr hex A a hA hpos
  obtain ⟨hker, hnn, hne, hat⟩ := hA
  have hunit : ∀ j, 0 < a j → (∀ i, B i j = 0) → c ⬝ᵥ a = c j := by
    intro j hj hB
    rcases hat (Pi.single j 1) ⟨fun i => by simp [Pi.single_apply, hB i], fun k => by
      have := hnn k
      rw [Pi.single_apply]
      split_ifs with h
      · subst h; omega
      · omega⟩ with h | h
    · exact absurd (congrFun h j) (by simp)
    · simp [← h]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · obtain ⟨j, hj⟩ : ∃ j, 0 < a j := by
      by_contra! h
      exact hne (funext fun j => le_antisymm (h j) (hnn j))
    refine ⟨fun _ => j, ?_⟩
    simp [minor, hunit j hj (fun i => i.elim0), le_abs_self]
  · obtain ⟨e, he⟩ := hex
    have hk0 : B 0 (e 0) ≠ 0 := by simpa [minor] using he
    by_cases hz : ∃ j, 0 < a j ∧ B 0 j = 0
    · obtain ⟨j, hj, hbj⟩ := hz
      refine ⟨![j, e 0], ?_⟩
      simp [minor, Matrix.det_fin_two, hbj, hunit j hj (fun i => by rwa [Fin.eq_zero i]), abs_mul]
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hk0))
    · push Not at hz
      obtain ⟨i, j, h⟩ : ∃ i j, c ⬝ᵥ a ≤ -(c i * B 0 j - c j * B 0 i) := by
        by_contra! h
        let ι := Σ j : Fin s, Fin (a j).toNat
        let := LinearOrder.lift' _ (Fintype.equivFin ι).injective
        have key : ∀ f : Fin s → ℤ, ∑ t : ι, f t.1 = f ⬝ᵥ a := fun f => by
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun j _ => by simp [Int.toNat_of_nonneg (hnn j), mul_comm]
        let P := Finset.univ.filter fun t : ι => 0 < B 0 t.1
        let N := Finset.univ.filter fun t : ι => ¬0 < B 0 t.1
        have split : ∀ f : Fin s → ℤ, ∑ t ∈ P, f t.1 + ∑ t ∈ N, f t.1 = f ⬝ᵥ a := fun f =>
          (Finset.sum_filter_add_sum_filter_not _ _ _).trans (key f)
        have hp : ∀ t ∈ P, 0 < B 0 t.1 := fun t ht => (Finset.mem_filter.1 ht).2
        have hn : ∀ t ∈ N, B 0 t.1 < 0 := fun t ht =>
          (not_lt.1 (Finset.mem_filter.1 ht).2).lt_of_ne (hz _ (by have := t.2.isLt; omega))
        have hN : ∑ t ∈ N, B 0 t.1 = -∑ t ∈ P, B 0 t.1 := by
          have : B 0 ⬝ᵥ a = 0 := hker 0
          have := split (B 0)
          omega
        have hcard := gip_card (fun t : ι => B 0 t.1) P N _ (fun U hU => by
          let y : Fin s → ℤ := fun j =>
            (Finset.univ.filter fun k : Fin (a j).toNat => (⟨j, k⟩ : ι) ∈ U).card
          have hy : ∑ j, B 0 j * y j = 0 := by
            rw [← hU, ← Fintype.sum_ite_mem U, Fintype.sum_sigma]
            exact Finset.sum_congr rfl fun j _ => by simp [y, Finset.card_filter, Finset.mul_sum]
          rcases hat y ⟨fun i => by rwa [Fin.eq_zero i], fun j => ⟨Int.natCast_nonneg _, by
            have := card_finset_fin_le
              (Finset.univ.filter fun k : Fin (a j).toNat => (⟨j, k⟩ : ι) ∈ U)
            have := hnn j
            dsimp [y]
            omega⟩⟩ with h | h
          · left
            refine Finset.eq_empty_of_forall_notMem fun ⟨j, k⟩ ht => ?_
            have := congrFun h j
            simp [y, Finset.filter_eq_empty_iff] at this
            exact this ht
          · right
            refine Finset.eq_univ_of_forall fun ⟨j, k⟩ => ?_
            have := congrFun h j
            simp only [y] at this
            exact Finset.filter_card_eq (s := Finset.univ)
              (p := fun k : Fin (a j).toNat => (⟨j, k⟩ : ι) ∈ U) (by simp; omega) k
              (Finset.mem_univ k)) hp hn rfl hN
        have hT : 0 < ∑ t ∈ P, B 0 t.1 := by
          obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
          replace hj : 0 < a j := (hnn j).lt_of_ne' hj
          by_cases hb : 0 < B 0 j
          · exact Finset.sum_pos hp ⟨⟨j, 0, by omega⟩, by simpa [P]⟩
          · have := Finset.sum_neg hn ⟨⟨j, 0, by omega⟩, by simpa [N] using hb⟩
            omega
        have hle := Finset.sum_le_card_nsmul P _ _ fun i _ =>
          Finset.sum_le_card_nsmul N (fun j => c i.1 * -B 0 j.1 + c j.1 * B 0 i.1) (c ⬝ᵥ a - 1)
            fun j _ => by linarith [h i.1 j.1]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib,
          hN, neg_neg, ← add_mul, split c, nsmul_eq_mul] at hle
        linarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ c ⬝ᵥ a - 1 by omega)]
      refine ⟨![i, j], h.trans ((neg_le_abs _).trans_eq ?_)⟩
      simp [minor, Matrix.det_fin_two]

end
