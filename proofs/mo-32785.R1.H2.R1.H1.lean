import OMAReductions.R_mo_32785_R1_H2_R1

-- Proof of mo-32785.R1.H2.R1.H1
-- Since E is complete and inclusionInDoubleDual is a linear isometry, its range is closed.
-- Pick b0 outside the range at positive distance d > 0, and rescale b = (2 / d) • b0.
-- For any finite T in E, let M = {f in E* | forall y in T, f y = 0}.
-- By Hahn-Banach, extend b0|_M to b1 in E** with ||b1|| = ||b0|_M||;
-- then b0 - b1 vanishes on M, so it belongs to span {J y | y in T} <= range J.
-- Hence ||b0|_M|| = ||b0 - (b0 - b1)|| >= d, so ||b|_M|| >= 2 > 1, giving f in M
-- with ||f|| <= 1 and b f = 1.

open scoped BigOperators

private lemma ext_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : Submodule ℝ F) (b0 : StrongDual ℝ F) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ f : M, |b0 f.val| ≤ c * ‖f.val‖) :
    ∃ b1 : StrongDual ℝ F, (∀ f : M, b1 f.val = b0 f.val) ∧ ‖b1‖ ≤ c := by
  let g : M →L[ℝ] ℝ := b0.comp M.subtypeL
  obtain ⟨b1, hb1_ext, hb1_norm⟩ := exists_extension_norm_eq M g
  refine ⟨b1, fun f => hb1_ext f, ?_⟩
  rw [hb1_norm]
  exact g.opNorm_le_bound hc fun f => by
    simpa [g, Real.norm_eq_abs] using h f

theorem OMA.solution : OMA.R_mo_32785_R1_H2_R1.H1 := by
  intro E _ _ _ hnsurj
  classical
  let J : E →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) := NormedSpace.inclusionInDoubleDualLi ℝ
  have hnot_all : ∃ b0 : StrongDual ℝ (StrongDual ℝ E), b0 ∉ Set.range J := by
    by_contra h
    push Not at h
    exact hnsurj h
  obtain ⟨b0, hb0⟩ := hnot_all
  have hclosed : IsClosed (Set.range J) := by
    rw [← isOpen_compl_iff]
    rw [show IsOpen (Set.range J)ᶜ ↔ ∀ z ∈ (Set.range J)ᶜ, ∃ ε > 0, Metric.ball z ε ⊆ (Set.range J)ᶜ from
      by convert Metric.isOpen_iff (s := (Set.range J)ᶜ)]
    intro z hz
    by_contra! hbad
    have hex_n : ∀ n : ℕ, ∃ y : E, dist (J y) z < 1 / ((n : ℝ) + 1) := by
      intro n
      have hnsub := hbad (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨w, hw_ball, hw_mem⟩ := Set.not_subset.mp hnsub
      have hw_r : w ∈ Set.range J := by simpa using hw_mem
      obtain ⟨y, rfl⟩ := hw_r
      exact ⟨y, by simpa [Metric.mem_ball] using hw_ball⟩
    choose y hy using hex_n
    have hcau_y : CauchySeq y := by
      rw [Metric.cauchySeq_iff]
      intro eps heps
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / eps)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [← J.isometry.dist_eq]
      have hm_lt : 1 / ((m : ℝ) + 1) < eps / 2 := by
        have h1 : 2 / eps < (m : ℝ) + 1 := by
          have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have h2 : 2 < ((m : ℝ) + 1) * eps := (div_lt_iff₀ heps).mp h1
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hn_lt : 1 / ((n : ℝ) + 1) < eps / 2 := by
        have h1 : 2 / eps < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h2 : 2 < ((n : ℝ) + 1) * eps := (div_lt_iff₀ heps).mp h1
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have htr := dist_triangle (J (y m)) z (J (y n))
      rw [dist_comm z (J (y n))] at htr
      linarith [hy m, hy n]
    obtain ⟨y0, hy0⟩ := cauchySeq_tendsto_of_complete hcau_y
    have hdist0 : dist (J y0) z = 0 := by
      refine le_antisymm ?_ dist_nonneg
      refine le_of_forall_pos_le_add fun eps heps => ?_
      rw [zero_add]
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hy0 (eps / 2) (by linarith)
      obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / eps)
      let n := max N1 N2
      have h1 : dist (J y0) (J (y n)) < eps / 2 := by
        rw [J.isometry.dist_eq, dist_comm]
        exact hN1 n (le_max_left _ _)
      have h2 : dist (J (y n)) z < eps / 2 := by
        have hlt : 2 / eps < (n : ℝ) + 1 := by
          have : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N1 N2
          linarith
        have hm : 2 < ((n : ℝ) + 1) * eps := (div_lt_iff₀ heps).mp hlt
        have hn_lt : 1 / ((n : ℝ) + 1) < eps / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
        exact (hy n).trans hn_lt
      exact (dist_triangle (J y0) (J (y n)) z).trans (by linarith)
    exact hz ⟨y0, dist_eq_zero.mp hdist0⟩
  have hne : (Set.range J).Nonempty := ⟨J 0, 0, rfl⟩
  let d : ℝ := Metric.infDist b0 (Set.range J)
  have hd_pos : 0 < d := (hclosed.notMem_iff_infDist_pos hne).mp hb0
  let b : StrongDual ℝ (StrongDual ℝ E) := (2 / d) • b0
  refine ⟨b, fun T => ?_⟩
  let P : StrongDual ℝ E →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun f y => f y.val
      map_add' := fun f g => by ext y; rfl
      map_smul' := fun r f => by ext y; rfl }
  let M : Submodule ℝ (StrongDual ℝ E) := LinearMap.ker P
  have hex_f : ∃ f : M, d / 2 < |b0 f.val| ∧ ‖f.val‖ ≤ 1 := by
    by_contra h
    push Not at h
    have hbd_all : ∀ f : M, |b0 f.val| ≤ d / 2 * ‖f.val‖ := by
      intro f
      by_cases hfz : ‖f.val‖ = 0
      · have hf0 : f.val = 0 := norm_eq_zero.mp hfz
        simp [hf0]
      · have hf_pos : 0 < ‖f.val‖ := lt_of_le_of_ne (norm_nonneg f.val) (Ne.symm hfz)
        let g : M := (‖f.val‖)⁻¹ • f
        have hg_norm : ‖g.val‖ ≤ 1 := by
          change ‖(‖f.val‖)⁻¹ • f.val‖ ≤ 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf_pos),
            inv_mul_cancel₀ hf_pos.ne']
        have h1 : |b0 g.val| ≤ d / 2 := by
          by_contra hgt
          push Not at hgt
          exact (not_lt_of_ge hg_norm) (h g hgt)
        have h2 : |b0 g.val| = (‖f.val‖)⁻¹ * |b0 f.val| := by
          change |b0 ((‖f.val‖)⁻¹ • f.val)| = _
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hf_pos)]
        rw [h2] at h1
        have := mul_le_mul_of_nonneg_left h1 hf_pos.le
        field_simp [hf_pos.ne'] at this
        linarith
    obtain ⟨b1, hb1_ext, hb1_le⟩ := ext_bound M b0 (d / 2) (by linarith) hbd_all
    have hdiff_ker : ∀ f : StrongDual ℝ E, P f = 0 → (b0 - b1) f = 0 := by
      intro f hf
      have h1 := hb1_ext ⟨f, hf⟩
      change b1 f = b0 f at h1
      change b0 f - b1 f = 0
      linarith
    have hker_le : LinearMap.ker P ≤ LinearMap.ker (b0 - b1).toLinearMap := hdiff_ker
    let phi_q : (StrongDual ℝ E ⧸ LinearMap.ker P) →ₗ[ℝ] ℝ :=
      Submodule.liftQ (LinearMap.ker P) (b0 - b1).toLinearMap hker_le
    let e_iso : (StrongDual ℝ E ⧸ LinearMap.ker P) ≃ₗ[ℝ] LinearMap.range P := P.quotKerEquivRange
    let phi0 : LinearMap.range P →ₗ[ℝ] ℝ := phi_q.comp e_iso.symm.toLinearMap
    obtain ⟨phi, hphi_ext⟩ := phi0.exists_extend
    let c : T → ℝ := fun y => phi (Pi.single y 1)
    let y0 : E := ∑ y : T, c y • y.val
    have hdiff_eq : b0 - b1 = J y0 := by
      ext f
      have hPf : P f = ∑ y : T, (f y.val) • Pi.single y (1 : ℝ) := by
        ext z
        simp [P, Finset.sum_apply, Pi.single_apply]
      have h1 : (b0 - b1) f = phi (P f) := by
        have he : e_iso (Submodule.Quotient.mk f) = ⟨P f, ⟨f, rfl⟩⟩ := rfl
        have hsym : e_iso.symm ⟨P f, ⟨f, rfl⟩⟩ = Submodule.Quotient.mk f := by
          rw [← he]; exact e_iso.symm_apply_apply _
        have := congrArg (fun (q : (LinearMap.range P) →ₗ[ℝ] ℝ) => q ⟨P f, ⟨f, rfl⟩⟩) hphi_ext
        change phi (P f) = phi0 ⟨P f, ⟨f, rfl⟩⟩ at this
        rw [this]
        simp [phi0, hsym, phi_q]
      rw [h1, hPf, map_sum]
      change (∑ y : T, phi ((f y.val) • Pi.single y 1)) = f y0
      simp [y0, c, map_sum, map_smul, smul_eq_mul, mul_comm]
    have hb0M_ge : d ≤ ‖b1‖ := by
      have heq : b1 = b0 - J y0 := by
        ext f
        have := congrFun (congrArg DFunLike.coe hdiff_eq) f
        change b0 f - b1 f = J y0 f at this
        change b1 f = b0 f - J y0 f
        linarith
      rw [heq, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem ⟨y0, rfl⟩
    linarith
  obtain ⟨fm, hfm_gt, hfm_norm⟩ := hex_f
  let s : ℝ := if 0 ≤ b0 fm.val then 1 else -1
  let f1 : M := s • fm
  have hf1_norm : ‖f1.val‖ ≤ 1 := by
    have hs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    change ‖s • fm.val‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    exact hfm_norm
  have hbf1_gt : 1 < b f1.val := by
    have hval : b0 f1.val = |b0 fm.val| := by
      change b0 (s • fm.val) = _
      rw [map_smul, smul_eq_mul]
      dsimp only [s]
      split_ifs with h0
      · simp [abs_of_nonneg h0]
      · simp [abs_of_neg (lt_of_not_ge h0)]
    change 1 < (2 / d) * b0 f1.val
    rw [hval]
    have hmul := mul_lt_mul_of_pos_left hfm_gt (div_pos (by norm_num : (0 : ℝ) < 2) hd_pos)
    have hsimp : 2 / d * (d / 2) = 1 := by field_simp [hd_pos.ne']
    linarith
  let t : ℝ := b f1.val
  have ht_pos : 0 < t := by linarith
  refine ⟨t⁻¹ • f1.val, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
    have h1 : ‖f1.val‖ ≤ 1 := hf1_norm
    have h2 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith [norm_nonneg f1.val]
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht_pos.ne']
  · intro y hy
    have h0 : P f1.val = 0 := f1.property
    have hzy : f1.val y = 0 := congrFun h0 ⟨y, hy⟩
    simp [hzy]
