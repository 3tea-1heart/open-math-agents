import OMAReductions.R_arxiv_2011_07244_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

namespace OMA.P_arxiv_2011_07244_R1_H1_R1_H1
open OMA.R_arxiv_2011_07244_R1_H1_R1

private theorem three_contact_cover {S : Set Plane} (hn : S.Nonempty)
    {x : Plane} (hx : x ∈ convexHull ℝ S) :
    ∃ u : Fin 3 → Plane, (∀ i, u i ∈ S) ∧ x ∈ convexHull ℝ (range u) := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hi, hx⟩ := hx
  have hcard : t.card ≤ 3 := by
    have hc := hi.card_le_finrank_succ
    have hd : Module.finrank ℝ (vectorSpan ℝ (range ((↑) : t → Plane))) ≤ 2 := by
      simpa [Plane] using Submodule.finrank_le (vectorSpan ℝ (range ((↑) : t → Plane)))
    simp only [Fintype.card_coe] at hc
    omega
  have hcov : ∃ u : Fin 3 → Plane, (∀ i, u i ∈ S) ∧ ↑t ⊆ range u := by
    have hcases : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · obtain rfl := Finset.card_eq_zero.mp h0
      obtain ⟨a, ha⟩ := hn
      exact ⟨fun _ => a, fun _ => ha, by simp⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨fun _ => a, fun _ => ht (by simp), ?_⟩
      simp
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
      refine ⟨![a, b, b], ?_, ?_⟩
      · intro i
        fin_cases i <;> exact ht (by simp)
      · intro z hz
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
      refine ⟨![a, b, c], ?_, ?_⟩
      · intro i
        fin_cases i <;> exact ht (by simp)
      · intro z hz
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
  obtain ⟨u, hu, hsub⟩ := hcov
  exact ⟨u, hu, convexHull_mono hsub hx⟩

private theorem finite_hull_weights {u : Fin 3 → Plane} {x : Plane}
    (hx : x ∈ convexHull ℝ (range u)) :
    ∃ w ∈ stdSimplex ℝ (Fin 3), ∑ i, w i • u i = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨t, w, hw, hw1, hcomb⟩ := hx
  let v := (↑t : Set (Fin 3)).indicator w
  have hv1 : ∑ i, v i = 1 := by
    simpa [v, Finset.sum_indicator_subset _ t.subset_univ] using hw1
  refine ⟨v, ⟨fun i => ?_, hv1⟩, ?_⟩
  · by_cases hi : i ∈ (↑t : Set (Fin 3))
    · simpa [v, hi] using hw i hi
    · simp [v, hi]
  · rw [← Finset.centerMass_eq_of_sum_1 _ _ hv1]
    rw [← affineCombination_eq_centerMass hv1,
        show v = (↑t : Set (Fin 3)).indicator w from rfl,
        ← Finset.affineCombination_indicator_subset _ _ t.subset_univ]
    exact hcomb

private theorem compact_hull {S : Set Plane} (hs : IsCompact S) (hn : S.Nonempty) :
    IsCompact (convexHull ℝ S) := by
  let P := (univ : Set (Fin 3)).pi (fun _ => S) ×ˢ stdSimplex ℝ (Fin 3)
  let F (q : (Fin 3 → Plane) × (Fin 3 → ℝ)) : Plane := ∑ i, q.2 i • q.1 i
  have hc : IsCompact P := (isCompact_univ_pi fun (_ : Fin 3) => hs).prod
    (isCompact_stdSimplex ℝ (Fin 3))
  have hF : Continuous F := by unfold F; fun_prop
  have he : convexHull ℝ S = F '' P := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hxu⟩ := three_contact_cover hn hx
      obtain ⟨w, hw, heq⟩ := finite_hull_weights hxu
      exact ⟨(u, w), ⟨by simpa using hu, hw⟩, heq⟩
    · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w u hw.1 hw.2 (by simpa using hu) rfl
  rw [he]
  exact hc.image hF

private theorem enclosing_center {K : Set Plane} (hK : IsUnitWidthBody K) :
    ∃ c : Plane, (∀ x ∈ K, dist c x ≤ 1 - inradius K) ∧
      ∀ z : Plane, ∀ R : ℝ, (∀ x ∈ K, dist z x ≤ R) → 1 - inradius K ≤ R := by
  have hn : K.Nonempty := hK.2.2.1.mono interior_subset
  let D (z : Plane) := sSup ((dist z) '' K)
  have hcompact (z : Plane) : IsCompact ((dist z) '' K) :=
    hK.1.image (continuous_const.dist continuous_id)
  have hd (z : Plane) (x : Plane) (hx : x ∈ K) : dist z x ≤ D z :=
    le_csSup (hcompact z).bddAbove ⟨x, hx, rfl⟩
  have upper (z : Plane) (r : ℝ) (h : ∀ x ∈ K, dist z x ≤ r) : D z ≤ r :=
    csSup_le (hn.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  have hLip : LipschitzWith 1 D := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    constructor
    · linarith [upper b (dist b a + D a)
        (fun x hx => (dist_triangle b a x).trans (add_le_add_right (hd a x hx) _)),
        dist_comm a b]
    · linarith [upper a (dist a b + D b)
        (fun x hx => (dist_triangle a b x).trans (add_le_add_right (hd b x hx) _))]
  obtain ⟨c, hc, hmin⟩ := hK.1.exists_isMinOn hn hLip.continuous.continuousOn
  have hc1 : D c ≤ 1 := upper c 1 (fun x hx => dist_le_one hK hc hx)
  have hglobal (z : Plane) : D c ≤ D z := by
    by_cases hz : z ∈ K
    · exact hmin hz
    · by_contra! hh
      apply hz (mem_of_dist_le_one hK (fun x hx => (hd z x hx).trans (hh.le.trans hc1)))
  have hr : inradius K = 1 - D c := by
    apply le_antisymm
    · apply csSup_le
      · obtain ⟨x, hx⟩ := hn
        exact ⟨0, le_rfl, x, by simpa using hx⟩
      · rintro r ⟨hr, z, hz⟩
        have hrhalf := admissible_radius_le_half hK hr hz
        have hDz : D z ≤ 1 - r := by
          apply upper
          intro x hx
          have hsub : closedBall z r ⊆ closedBall x 1 :=
            fun y hy => dist_le_one hK (hz hy) hx
          by_cases he : z = x
          · simpa [he] using (show 0 ≤ 1 - r by linarith)
          · linarith [radius_add_dist_le_of_subset hr (dist_pos.mpr he) hsub]
        linarith [hglobal z]
    · exact le_csSup ⟨1/2, fun r ⟨hr, z, hz⟩ => admissible_radius_le_half hK hr hz⟩
        ⟨sub_nonneg.mpr hc1, c, ball_complement hK (hd c)⟩
  have he : D c = 1 - inradius K := by linarith
  exact ⟨c, fun x hx => (hd c x hx).trans_eq he,
    fun z R h => he ▸ (hglobal z).trans (upper z R h)⟩

private theorem contact_balance {A : Set Plane} (hA : IsCompact A) (hAn : A.Nonempty)
    {R : ℝ} (hR : 0 < R) (hbound : ∀ x ∈ A, ‖x‖ ≤ R)
    (hmin : ∀ z : Plane, ∀ s : ℝ, (∀ x ∈ A, dist z x ≤ s) → R ≤ s) :
    0 ∈ convexHull ℝ {x ∈ A | ‖x‖ = R} := by
  let T := {x ∈ A | ‖x‖ = R}
  have hT : IsCompact T := hA.inter_right (isClosed_eq continuous_norm continuous_const)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isMaxOn hAn continuous_norm.continuousOn
  have haR : R ≤ ‖a‖ := hmin 0 ‖a‖ (fun x hx => by simpa using hamax hx)
  have hTn : T.Nonempty := ⟨a, ha, le_antisymm (hbound a ha) haR⟩
  by_contra hzero
  have hcompact := compact_hull hT hTn
  obtain ⟨v, hv, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hTn.mono (subset_convexHull ℝ T)) hcompact.isComplete (convex_convexHull ℝ T) 0
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr (fun e => hzero (e ▸ hv))
  have hvinner (x : Plane) (hx : x ∈ T) : ‖v‖^2 ≤ inner ℝ v x := by
    have hh := ((norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ T) hv).mp hvmin)
      x (subset_convexHull ℝ T hx)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hh
    linarith
  let B := {x ∈ A | inner ℝ v x ≤ ‖v‖^2 / 2}
  have hB : IsCompact B :=
    hA.inter_right (isClosed_le (show Continuous (fun x : Plane => inner ℝ v x) from continuous_const.inner continuous_id) continuous_const)
  have hmargin : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ B, ‖x‖ ≤ R - ε := by
    by_cases hBn : B.Nonempty
    · obtain ⟨b, hb, hbmax⟩ := hB.exists_isMaxOn hBn continuous_norm.continuousOn
      have hblt : ‖b‖ < R := by
        refine lt_of_le_of_ne (hbound b hb.1) fun he => ?_
        nlinarith [hvinner b ⟨hb.1, he⟩, hb.2, sq_pos_of_pos hvpos]
      exact ⟨R - ‖b‖, sub_pos.mpr hblt, fun x hx => by linarith [show ‖x‖ ≤ ‖b‖ from hbmax hx]⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hBn ⟨x, hx⟩).elim⟩
  obtain ⟨ε, hε, hsmall⟩ := hmargin
  let t := min (ε / (2 * ‖v‖)) (1 / 2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht2 : t ≤ 1 / 2 := min_le_right _ _
  have htv : t * ‖v‖ ≤ ε / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * ‖v‖)).mp
      (min_le_left (ε / (2 * ‖v‖)) (1 / 2))
    linarith
  have hstrict (x : Plane) (hx : x ∈ A) : dist (t • v) x < R := by
    by_cases hb : x ∈ B
    · calc
        dist (t • v) x ≤ dist (t • v) 0 + dist 0 x := dist_triangle _ _ _
        _ = t * ‖v‖ + ‖x‖ := by simp [norm_smul, abs_of_pos ht]
        _ < R := by linarith [hsmall x hb]
    · have hh : ‖v‖^2 / 2 < inner ℝ v x :=
        lt_of_not_ge (fun h => hb ⟨hx, h⟩)
      have hsq : dist (t • v) x ^ 2 < R ^ 2 := by
        rw [dist_eq_norm, norm_sub_square, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
          real_inner_smul_left]
        have h1 := mul_lt_mul_of_pos_left hh (show 0 < 2 * t by positivity)
        have h2 := mul_nonpos_of_nonpos_of_nonneg (show t - 1 ≤ 0 by linarith)
          (show 0 ≤ t * ‖v‖ ^ 2 by positivity)
        have h3 := pow_le_pow_left₀ (norm_nonneg x) (hbound x hx) 2
        nlinarith only [h1, h2, h3]
      nlinarith [dist_nonneg (x := t • v) (y := x)]
  obtain ⟨b, hb, hbmax⟩ := hA.exists_isMaxOn hAn (continuous_const.dist continuous_id).continuousOn
  exact (not_lt_of_ge (hmin (t • v) (dist (t • v) b) (fun x hx => hbmax hx)))
    (hstrict b hb)

private theorem three_caps : OMA.R_arxiv_2011_07244_R1_H1_R1.H1 := by
  intro K hK
  obtain ⟨c, hc, hmin⟩ := enclosing_center hK
  let r := inradius K
  let R := 1 - r
  have hR : 0 < R := by dsimp [R, r]; linarith [inradius_le_half hK]
  let A := (Homeomorph.addRight c) ⁻¹' K
  have hA : IsCompact A := (Homeomorph.addRight c).isCompact_preimage.mpr hK.1
  obtain ⟨a, ha⟩ := hK.2.2.1.mono interior_subset
  have hAn : A.Nonempty := ⟨a - c, by simpa [A] using ha⟩
  have hAd (x : Plane) (hx : x ∈ A) : ‖x‖ ≤ R := by
    have hh := hc (x + c) hx
    rw [dist_comm, dist_eq_norm, add_sub_cancel_right] at hh
    exact hh
  have hAm (z : Plane) (s : ℝ) (hz : ∀ x ∈ A, dist z x ≤ s) : R ≤ s := by
    apply hmin (z + c) s
    intro x hx
    have hmem : x - c ∈ A := by simpa [A] using hx
    simpa [← dist_add_right z (x - c) c] using hz (x - c) hmem
  let T := {x ∈ A | ‖x‖ = R}
  have hz : 0 ∈ convexHull ℝ T := contact_balance hA hAn hR hAd hAm
  have hTn : T.Nonempty := convexHull_nonempty_iff.mp ⟨0, hz⟩
  obtain ⟨v, hv, hv0⟩ := three_contact_cover hTn hz
  let u (i : Fin 3) := R⁻¹ • v i
  have huv (i : Fin 3) : R • u i = v i := by simp [u, smul_smul, hR.ne']
  have hu (i : Fin 3) : ‖u i‖ = 1 := by
    rw [show u i = R⁻¹ • v i from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), (hv i).2, inv_mul_cancel₀ hR.ne']
  have hu0 : 0 ∈ convexHull ℝ (range u) := by
    let L : Plane →ₗ[ℝ] Plane := R⁻¹ • LinearMap.id
    have hL : L '' range v = range u := by
      rw [← range_comp]
      rfl
    rw [← hL, ← LinearMap.image_convexHull]
    exact ⟨0, hv0, map_zero L⟩
  have hdist (i j : Fin 3) : R * dist (u i) (u j) ≤ 1 := by
    have hd := dist_le_one hK (show v i + c ∈ K from (hv i).1)
      (show v j + c ∈ K from (hv j).1)
    rw [dist_add_right, ← huv i, ← huv j, dist_smul₀, Real.norm_eq_abs, abs_of_pos hR] at hd
    exact hd
  refine ⟨c, u, ⟨hu, hu0, hdist⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  apply mem_of_dist_le_one hK
  intro y hy
  have hcball : closedBall c r ⊆ K := by
    convert ball_complement hK hc using 1
    dsimp [R, r]
    congr 1
    ring
  have hs : closedBall 0 r ⊆ closedBall (y - c) 1 := by
    intro z hz
    have hz' : z + c ∈ closedBall c r := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    have hh := dist_le_one hK (hcball hz') hy
    rw [mem_closedBall, ← dist_add_right z (y - c) c]
    simpa using hh
  have hapex : R • u i ∈ closedBall (y - c) 1 := by
    have hh := dist_le_one hK (show v i + c ∈ K from (hv i).1) hy
    rw [huv, mem_closedBall, ← dist_add_right (v i) (y - c) c]
    simpa using hh
  have hxy : x ∈ closedBall (y - c) 1 := hi (y - c) hs hapex
  have hh := mem_closedBall.mp hxy
  rw [← dist_add_right x (y - c) c, sub_add_cancel] at hh
  exact hh

end OMA.P_arxiv_2011_07244_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2011_07244_R1_H1_R1.H1 :=
  OMA.P_arxiv_2011_07244_R1_H1_R1_H1.three_caps
