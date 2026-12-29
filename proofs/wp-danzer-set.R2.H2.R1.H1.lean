import OMAReductions.R_wp_danzer_set_R2_H2_R1
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace OMA.P_wp_danzer_set_R2_H2_R1_H1

open MeasureTheory MeasureTheory.Measure Metric Set Filter Topology
open scoped ENNReal NNReal

lemma ball_subset_convexHull_crossPolytope {d : ℕ} (hd : 0 < d)
    (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i 1
    let verts : Finset (EuclideanSpace ℝ (Fin d)) :=
      Finset.univ.image (fun i : Fin d => y + R • e i) ∪
      Finset.univ.image (fun i : Fin d => y - R • e i)
    ball y (R / (d : ℝ)) ⊆ convexHull ℝ (verts : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  intro e verts z hz
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let v : EuclideanSpace ℝ (Fin d) := z - y
  have hv_lt : ‖v‖ < R / (d : ℝ) := by simpa [v, mem_ball, dist_eq_norm] using hz
  have hv_coord : ∀ i : Fin d, |v.ofLp i| < R / (d : ℝ) := fun i =>
    lt_of_le_of_lt (PiLp.norm_apply_le v i) hv_lt
  let wpos : Fin d → ℝ := fun i => if 0 ≤ v.ofLp i then v.ofLp i / R else 0
  let wneg : Fin d → ℝ := fun i => if 0 ≤ v.ofLp i then 0 else -v.ofLp i / R
  have hwpos_nn : ∀ i, 0 ≤ wpos i := fun i => by
    dsimp only [wpos]; split_ifs with h
    · exact div_nonneg h hR.le
    · exact le_refl 0
  have hwneg_nn : ∀ i, 0 ≤ wneg i := fun i => by
    dsimp only [wneg]; split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (by linarith) hR.le
  have hw_sum_i : ∀ i, wpos i + wneg i = |v.ofLp i| / R := fun i => by
    dsimp only [wpos, wneg]; split_ifs with h
    · rw [add_zero, abs_of_nonneg h]
    · rw [zero_add, abs_of_neg (not_le.mp h)]
  have hw_sub_i : ∀ i, (wpos i - wneg i) * R = v.ofLp i := fun i => by
    dsimp only [wpos, wneg]; split_ifs with h
    · rw [sub_zero, div_mul_cancel₀ _ hR.ne']
    · rw [zero_sub, neg_div, neg_neg, div_mul_cancel₀ _ hR.ne']
  let S_w : ℝ := ∑ i : Fin d, (wpos i + wneg i)
  have hSw_lt : S_w < 1 := by
    dsimp only [S_w]
    simp_rw [hw_sum_i]
    have hlt_each : ∀ i : Fin d, |v.ofLp i| / R < 1 / (d : ℝ) := fun i => by
      rw [div_lt_div_iff₀ hR hd_pos, one_mul]
      have h1 := hv_coord i
      rw [lt_div_iff₀ hd_pos] at h1
      linarith
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin d, |v.ofLp i| / R
        < ∑ _i : Fin d, (1 / (d : ℝ)) := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hlt_each i)
      _ = (d : ℝ) * (1 / (d : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hd_pos.ne'
  let rem : ℝ := (1 - S_w) / 2
  have hrem_nn : 0 ≤ rem := by dsimp [rem]; linarith
  let i₀ : Fin d := ⟨0, hd⟩
  let p : Fin d ⊕ Fin d → EuclideanSpace ℝ (Fin d) :=
    Sum.elim (fun i => y + R • e i) (fun i => y - R • e i)
  let w : Fin d ⊕ Fin d → ℝ :=
    Sum.elim (fun i => wpos i + if i = i₀ then rem else 0)
             (fun i => wneg i + if i = i₀ then rem else 0)
  have hw_nn : ∀ a : Fin d ⊕ Fin d, 0 ≤ w a := by
    rintro (i | i) <;> dsimp [w]
    · split_ifs <;> linarith [hwpos_nn i]
    · split_ifs <;> linarith [hwneg_nn i]
  have hw_sum : ∑ a : Fin d ⊕ Fin d, w a = 1 := by
    rw [Fintype.sum_sum_type]
    dsimp only [w, Sum.elim_inl, Sum.elim_inr]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : (∑ i : Fin d, wpos i) + (∑ i : Fin d, wneg i) = S_w := by
      dsimp only [S_w]; rw [← Finset.sum_add_distrib]
    dsimp only [rem]
    linarith
  have hp_mem : ∀ a : Fin d ⊕ Fin d, p a ∈ (verts : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro (i | i) <;> dsimp [p, verts]
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hcomb : ∑ a : Fin d ⊕ Fin d, w a • p a = z := by
    rw [Fintype.sum_sum_type]
    dsimp only [w, p, Sum.elim_inl, Sum.elim_inr]
    have hsplit :
        (∑ i : Fin d, (wpos i + if i = i₀ then rem else 0) • (y + R • e i)) +
        (∑ i : Fin d, (wneg i + if i = i₀ then rem else 0) • (y - R • e i)) =
        (∑ i : Fin d, (wpos i + wneg i + (if i = i₀ then 2 * rem else 0)) • y) +
        (∑ i : Fin d, ((wpos i - wneg i) * R) • e i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> module
    rw [hsplit]
    have hsum_y : ∑ i : Fin d, (wpos i + wneg i + (if i = i₀ then 2 * rem else 0)) = 1 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h1 : (∑ i : Fin d, wpos i) + (∑ i : Fin d, wneg i) = S_w := by
        dsimp only [S_w]; rw [← Finset.sum_add_distrib]
      dsimp only [rem]; linarith
    rw [← Finset.sum_smul, hsum_y, one_smul]
    simp_rw [hw_sub_i]
    have hv_decomp : ∑ i : Fin d, v.ofLp i • e i = v := by
      ext j
      dsimp only [e]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      simp
    rw [hv_decomp]
    dsimp [v]; abel
  rw [← hcomb]
  exact (convex_convexHull ℝ (verts : Set (EuclideanSpace ℝ (Fin d)))).sum_mem
    (fun a _ => hw_nn a) hw_sum (fun a _ => subset_convexHull ℝ _ (hp_mem a))

end OMA.P_wp_danzer_set_R2_H2_R1_H1

theorem OMA.solution : OMA.R_wp_danzer_set_R2_H2_R1.H1 := by
  classical
  open MeasureTheory MeasureTheory.Measure Metric Set OMA.P_wp_danzer_set_R2_H2_R1_H1 in
  open scoped ENNReal in
  intro d _ hd K hK_conv hK_comp hK_vol
  have hd_pos_nat : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos_nat
  -- Step 1: Since volume K = 1 ≠ 0, K is not contained in any proper affine subspace, so interior K is nonempty.
  have hspan : affineSpan ℝ K = ⊤ := by
    by_contra hne
    have hzero : volume K = 0 :=
      measure_mono_null (subset_affineSpan ℝ K) (addHaar_affineSubspace volume (affineSpan ℝ K) hne)
    rw [hK_vol] at hzero
    exact one_ne_zero hzero
  obtain ⟨x₀, hx₀⟩ : (interior K).Nonempty := hK_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hball_K : ball x₀ ε ⊆ K := hball_sub.trans interior_subset
  -- Step 2: Homothety K' = homothety x₀ t '' K with t = (3/4)^(1/d) has volume 3/4 and ball y ((1-t)*ε) ⊆ K.
  let t : ℝ := ((3 : ℝ) / 4) ^ ((1 : ℝ) / (d : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht_lt1 : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have ht_pow : t ^ d = 3 / 4 := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h1 : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
    rw [h1, Real.rpow_one]
  let φ := AffineMap.homothety x₀ t
  let K' : Set (EuclideanSpace ℝ (Fin d)) := φ '' K
  have hK'_comp : IsCompact K' := hK_comp.image (by dsimp [φ]; fun_prop)
  have hK'_vol : volume K' = ENNReal.ofReal (3 / 4) := by
    dsimp only [K', φ]
    rw [addHaar_image_homothety volume x₀ t K, hK_vol, mul_one, finrank_euclideanSpace_fin,
      ht_pow, abs_of_pos (by norm_num)]
  have hball_y_K : ∀ y ∈ K', ball y ((1 - t) * ε) ⊆ K := by
    rintro y ⟨x, hxK, rfl⟩ z hz
    have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
    let u : EuclideanSpace ℝ (Fin d) := x₀ + (1 - t)⁻¹ • (z - φ x)
    have hu_mem : u ∈ ball x₀ ε := by
      rw [mem_ball, dist_eq_norm]
      have hsub : u - x₀ = (1 - t)⁻¹ • (z - φ x) := by dsimp [u]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t)]
      have hz' : ‖z - φ x‖ < (1 - t) * ε := by simpa [mem_ball, dist_eq_norm] using hz
      calc (1 - t)⁻¹ * ‖z - φ x‖ < (1 - t)⁻¹ * ((1 - t) * ε) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr h1t)
        _ = ε := by field_simp [h1t.ne']
    have hz_comb : z = t • x + (1 - t) • u := by
      have hφ : φ x = t • x + (1 - t) • x₀ := by
        dsimp [φ, AffineMap.homothety_apply]
        module
      dsimp only [u]
      rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
      rw [hφ]
      abel
    rw [hz_comb]
    exact hK_conv hxK (hball_K hu_mem) ht_pos.le h1t.le (by ring)
  -- Step 3: Cover compact K' by finitely many balls of radius R / d, where R = (1 - t) * ε / 2.
  let R : ℝ := (1 - t) * ε / 2
  have hR_pos : 0 < R := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
    dsimp [R]; positivity
  have hcover : K' ⊆ ⋃ y ∈ K', ball y (R / (d : ℝ)) := fun y hy =>
    mem_biUnion hy (mem_ball_self (div_pos hR_pos hd_pos))
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hK'_comp.elim_finite_subcover_image
    (fun y _ => isOpen_ball (x := y) (ε := R / (d : ℝ))) hcover
  -- Step 4: Take the finite union of cross-polytope vertices around every y ∈ S.
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i 1
  let verts : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) := fun y =>
    Finset.univ.image (fun i : Fin d => y + R • e i) ∪
    Finset.univ.image (fun i : Fin d => y - R • e i)
  let Sfin : Finset (EuclideanSpace ℝ (Fin d)) := hS_fin.toFinset
  let F : Finset (EuclideanSpace ℝ (Fin d)) := Sfin.biUnion verts
  refine ⟨F, ?_, ?_⟩
  · refine convexHull_min ?_ hK_conv
    intro p hp
    rw [Finset.mem_coe, Finset.mem_biUnion] at hp
    obtain ⟨y, hyS, hpv⟩ := hp
    have hyK' : y ∈ K' := hS_sub (hS_fin.mem_toFinset.mp hyS)
    refine hball_y_K y hyK' ?_
    rw [mem_ball, dist_eq_norm]
    have he_norm : ∀ i : Fin d, ‖e i‖ = 1 := fun i => by
      dsimp [e]; simp
    rw [Finset.mem_union] at hpv
    rcases hpv with hpv | hpv
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpv
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, he_norm i, mul_one]
      dsimp [R]; linarith [mul_pos (sub_pos.mpr ht_lt1) hε_pos]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpv
      have hsub : y - R • e i - y = -(R • e i) := by abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, he_norm i, mul_one]
      dsimp [R]; linarith [mul_pos (sub_pos.mpr ht_lt1) hε_pos]
  · have hK'_sub : K' ⊆ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := by
      intro z hz
      have hzm := hS_cov hz
      rw [mem_iUnion₂] at hzm
      obtain ⟨y, hyS, hzy⟩ := hzm
      have h1 := ball_subset_convexHull_crossPolytope hd_pos_nat y hR_pos hzy
      have hsub_v : (verts y : Set (EuclideanSpace ℝ (Fin d))) ⊆ (F : Set (EuclideanSpace ℝ (Fin d))) := by
        intro p hp
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hS_fin.mem_toFinset.mpr hyS, Finset.mem_coe.mp hp⟩)
      exact convexHull_mono hsub_v h1
    have hhalf_le : ((1 : ℝ≥0∞) / 2) ≤ ENNReal.ofReal (3 / 4) := by
      have h1 : ((1 : ℝ≥0∞) / 2) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc ((1 : ℝ≥0∞) / 2) ≤ ENNReal.ofReal (3 / 4) := hhalf_le
      _ = volume K' := hK'_vol.symm
      _ ≤ volume (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) := measure_mono hK'_sub
