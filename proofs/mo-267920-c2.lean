import OMAStatements.S_mo_267920_c2

open OMA.S_mo_267920_c2
open Set Function

namespace OMA.P_mo_267920_c2

abbrev H := lp (fun _ : ℕ => ℝ) 2
noncomputable def dual : H →L[ℝ] (H →L[ℝ] ℝ) :=
  (InnerProductSpace.toDualMap ℝ H).toContinuousLinearMap
noncomputable def basisVec (i : ℕ) : ℝ →L[ℝ] H :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 i
noncomputable def coord (i : ℕ) : H →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i
noncomputable def weight (j : ℕ) : ℝ := (1 / 2) ^ j
noncomputable def term (a : ℕ → ℝ) (j : ℕ) : H := basisVec (j + 2) (weight j * a j)
noncomputable def cube (a : ℕ → ℝ) : H := ∑' j, term a j

@[simp] theorem coord_basis (i j : ℕ) (x : ℝ) :
    coord i (basisVec j x) = if i = j then x else 0 := by
  change lp.single (E := fun _ : ℕ => ℝ) 2 j x i = _
  by_cases h : i = j
  · subst i
    simp only [lp.single_apply, Pi.single_eq_same, if_true]
  · rw [if_neg h]
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j x h

theorem term_bound {a : ℕ → ℝ} (ha : ∀ j, |a j| ≤ 1) (j : ℕ) :
    ‖term a j‖ ≤ weight j := by
  change ‖lp.single (E := fun _ : ℕ => ℝ) 2 (j + 2) (weight j * a j)‖ ≤ _
  have hp : (0 : ENNReal) < 2 := by norm_num
  have hw : 0 ≤ weight j := by unfold weight; positivity
  rw [lp.norm_single hp, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right (by unfold weight; positivity) (ha j)

theorem cube_bound {a : ℕ → ℝ} (ha : ∀ j, |a j| ≤ 1) : ‖cube a‖ ≤ 2 := by
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (term a j))
    (term_bound ha) summable_geometric_two
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (term_bound ha) summable_geometric_two).trans_eq tsum_geometric_two)

theorem coord_cube {a : ℕ → ℝ} (ha : ∀ j, |a j| ≤ 1) (i : ℕ) :
    coord i (cube a) = if 2 ≤ i then weight (i - 2) * a (i - 2) else 0 := by
  rw [cube, (coord i).map_tsum (summable_geometric_two.of_norm_bounded (term_bound ha))]
  rw [tsum_eq_single (i - 2)]
  · simp only [term, coord_basis]
    by_cases hi : 2 ≤ i
    · rw [if_pos hi, if_pos (show i = i - 2 + 2 by omega)]
    · rw [if_neg hi, if_neg (show i ≠ i - 2 + 2 by omega)]
  · intro j hj
    simp [term, show i ≠ j + 2 by omega]

theorem exists_curve : ∃ g : ℝ → H, Continuous g ∧ (∀ x, ‖g x‖ ≤ 2) ∧
    (∀ a : ℕ → ℝ, (∀ j, |a j| ≤ 1) → ∃ s ∈ Icc (0 : ℝ) 1, g s = cube a) ∧
    (∀ x, coord 0 (g x) = 0 ∧ coord 1 (g x) = 0) := by
  let c := cantorToHilbert ∘ cantorSetHomeomorphNatToBool
  have hc : Continuous c := cantorToHilbert_continuous.comp cantorSetHomeomorphNatToBool.continuous
  let f : C(cantorSet, ℕ → ℝ) := ⟨fun x j => 2 * (c x j : ℝ) - 1,
    continuous_pi fun j => (continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply j).comp hc))).sub continuous_const⟩
  obtain ⟨e, he⟩ := f.exists_restrict_eq isClosed_cantorSet
  let a (s : ℝ) (j : ℕ) := max (-1) (min 1 (e s j))
  have ha : ∀ s j, |a s j| ≤ 1 := fun s j => abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  refine ⟨fun s => cube (a s), ?_, fun s => cube_bound (ha s), ?_, fun s => ?_⟩
  · exact continuous_tsum (fun j => (basisVec (j + 2)).continuous.comp
      (continuous_const.mul (continuous_const.max (continuous_const.min
        ((continuous_apply j).comp e.continuous))))) summable_geometric_two
      (fun j s => term_bound (ha s) j)
  · intro b hb
    let u : ℕ → unitInterval := fun j => ⟨(b j + 1) / 2, by
      have := abs_le.mp (hb j)
      constructor <;> linarith⟩
    obtain ⟨x, hx⟩ := (cantorToHilbert_surjective.comp cantorSetHomeomorphNatToBool.surjective) u
    refine ⟨x, cantorSet_subset_unitInterval x.property, congrArg cube (funext fun j => ?_)⟩
    have h := congrArg (fun k : C(cantorSet, ℕ → ℝ) => k x j) he
    change e x j = 2 * (c x j : ℝ) - 1 at h
    change c x = u at hx
    rw [hx] at h
    have hb' := abs_le.mp (hb j)
    have hj : e x j = b j := by dsimp [u] at h; linarith
    simp [a, hj, min_eq_right hb'.2, max_eq_right hb'.1]
  · simp [coord_cube (ha s)]

theorem cube_kernel {n : ℕ} (L : H →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ a : ℕ → ℝ, (∀ j, |a j| ≤ 1) ∧ cube a ≠ 0 ∧ L (cube a) = 0 := by
  classical
  let A : (Fin (n + 1) → ℝ) →ₗ[ℝ] H :=
    ∑ j : Fin (n + 1), (basisVec (j.val + 2)).toLinearMap.comp
      (weight j.val • LinearMap.proj j)
  have hA (v : Fin (n + 1) → ℝ) (i : ℕ) :
      coord (i + 2) (A v) = if hi : i < n + 1 then weight i * v ⟨i, hi⟩ else 0 := by
    simp only [A, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.coe_coe, map_sum, coord_basis,
      Nat.add_right_cancel_iff]
    split_ifs with hi
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (n + 1))]
      · simp
      · intro j _ hj
        exact if_neg (fun h => hj (Fin.ext h.symm))
      · simp
    · exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hi (by have := j.isLt; omega))
  have hsmall : ¬ Injective (L.comp A) := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Module.finrank_pi] at h
  obtain ⟨v, w, hvw, hne⟩ := not_injective_iff.mp hsmall
  let b := v - w
  let z := (‖b‖ + 1)⁻¹ • b
  have hz : z ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) (sub_ne_zero.mpr hne)
  have hzero : L (A z) = 0 := by
    change (L.comp A) ((‖b‖ + 1)⁻¹ • (v - w)) = 0
    rw [map_smul, map_sub, hvw, sub_self, smul_zero]
  let a (i : ℕ) : ℝ := if hi : i < n + 1 then z ⟨i, hi⟩ else 0
  have ha (i : ℕ) : |a i| ≤ 1 := by
    unfold a
    split_ifs with hi
    · change |(‖b‖ + 1)⁻¹ * b ⟨i, hi⟩| ≤ 1
      rw [abs_mul, abs_of_nonneg (by positivity), ← div_eq_inv_mul, div_le_one (by positivity)]
      exact (norm_le_pi_norm b _).trans (by linarith)
    · norm_num
  have hAz : cube a = A z := by
    ext i
    change coord i (cube a) = coord i (A z)
    by_cases hi : 2 ≤ i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      rw [coord_cube ha, if_pos (by omega : 2 ≤ j + 2), Nat.add_sub_cancel]
      rw [hA]
      by_cases hj : j < n + 1
      · simp only [a, dif_pos hj]
      · simp only [a, dif_neg hj, mul_zero]
    · rw [coord_cube ha, if_neg hi]
      simp [A, coord_basis, show ∀ j : Fin (n + 1), i ≠ j.val + 2 by omega]
  refine ⟨a, ha, ?_, by rw [hAz, hzero]⟩
  rw [hAz]
  intro h
  apply hz
  ext j
  have hj := hA z j
  rw [h, map_zero, dif_pos j.isLt] at hj
  exact ((mul_eq_zero.mp hj.symm).resolve_left (by unfold weight; positivity))

end OMA.P_mo_267920_c2

open OMA.P_mo_267920_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267920_c2.main) := by
  intro main
  classical
  obtain ⟨g, hg, hgB, hgR, hgC⟩ := exists_curve
  let q (x : ℝ) := g (Real.sin |x|⁻¹)
  let s (x : ℝ) := max 0 (|x| - ‖q x‖)
  let c (x : ℝ) := basisVec 0 |x| + (basisVec 1 (x * s x) + x • q x)
  have hq (x : ℝ) : coord 0 (q x) = 0 ∧ coord 1 (q x) = 0 := hgC _
  have h0 (x : ℝ) : coord 0 (c x) = |x| := by simp [c, (hq x).1]
  have h1 (x : ℝ) : coord 1 (c x) = x * s x := by simp [c, (hq x).2]
  have hqc (x : ℝ) (hx : x ≠ 0) : ContinuousAt q x :=
    hg.continuousAt.comp (Real.continuous_sin.continuousAt.comp
      (continuous_abs.continuousAt.inv₀ (abs_ne_zero.mpr hx)))
  have hc : Continuous c := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hsle (y : ℝ) : ‖y * s y‖ ≤ |y| ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ s y from le_max_left ..), pow_two]
      exact mul_le_mul_of_nonneg_left
        (max_le (abs_nonneg _) (sub_le_self _ (norm_nonneg _))) (abs_nonneg _)
    by_cases hx : x = 0
    · subst x
      apply ((basisVec 0).continuous.comp continuous_abs).continuousAt.add
      apply ContinuousAt.add
      · apply (basisVec 1).continuous.continuousAt.comp
        change Filter.Tendsto (fun y : ℝ => y * s y) (nhds 0) (nhds (0 * s 0))
        rw [zero_mul, tendsto_zero_iff_norm_tendsto_zero]
        have hh : Continuous (fun y : ℝ => |y| ^ 2) := continuous_abs.pow 2
        exact squeeze_zero (fun _ => norm_nonneg _) hsle (by
          simpa only [abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh.tendsto 0)
      · change Filter.Tendsto (fun y : ℝ => y • q y) (nhds 0) (nhds (0 • q 0))
        rw [zero_smul, tendsto_zero_iff_norm_tendsto_zero]
        have hh : Continuous (fun y : ℝ => |y| * 2) := continuous_abs.mul continuous_const
        refine squeeze_zero (g := fun y : ℝ => |y| * 2) (fun _ => norm_nonneg _) ?_ ?_
        · intro y
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hgB _) (abs_nonneg _)
        · simpa only [abs_zero, zero_mul] using hh.tendsto 0
    · have := hqc x hx
      have hsc : ContinuousAt s x := continuousAt_const.max (continuous_abs.continuousAt.sub this.norm)
      dsimp [c]
      fun_prop
  have hinj : Injective c := by
    intro x y h
    have hxy : |x| = |y| := by rw [← h0, ← h0, h]
    rcases abs_eq_abs.mp hxy with h' | h'
    · exact h'
    have hy : y = -x := by linarith
    subst y
    by_contra hx
    have hqn : q (-x) = q x := by simp [q]
    have hsn : s (-x) = s x := by simp [s, hqn]
    have hxx : x ≠ 0 := fun hz => hx (by simp [hz])
    have hh := congrArg (coord 1) h
    rw [h1, h1, hsn] at hh
    have hs : s x = 0 := by
      exact (mul_eq_zero.mp (show x * s x = 0 by linarith)).resolve_left hxx
    have hqne : q x ≠ 0 := by
      intro hz
      have hh : |x| - ‖q x‖ ≤ s x := le_max_right ..
      rw [hs, hz, norm_zero, sub_zero] at hh
      exact hxx (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
    apply hqne
    apply (smul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hxx)
    have hv : x • q x = (-x) • q x := by
      simpa [c, abs_neg, hsn, hs, hqn] using h
    rw [mul_smul, two_smul]
    nth_rw 1 [hv]
    rw [neg_smul, neg_add_cancel]
  have hp : IsProperMap c := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun K hK => ?_⟩
    obtain ⟨B, hB⟩ := (hK.image (coord 0).continuous).bddAbove
    refine (isCompact_Icc : IsCompact (Icc (-B) B)).of_isClosed_subset
      (hK.isClosed.preimage hc) fun x hx => abs_le.mp ?_
    rw [← h0 x]
    exact hB (mem_image_of_mem _ hx)
  have he : Topology.IsEmbedding c :=
    (Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨hc, hinj, hp.isClosedMap⟩).isEmbedding
  have hd : Topology.IsEmbedding dual := (InnerProductSpace.toDualMap ℝ H).isometry.isEmbedding
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ℝ :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1)) (F := ℝ)
      (by simp [finrank_euclideanSpace_fin])).toHomeomorph.chartedSpace
  obtain ⟨U, hU, hU0, n, f, hf⟩ := main ℝ 1 ℝ H (dual ∘ c) (hd.comp he) 0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 hU0
  let L : H →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (f j)).comp dual).toLinearMap
  obtain ⟨a, ha, hne, hL⟩ := cube_kernel L
  obtain ⟨r, hr, hgr⟩ := hgR a ha
  let δ := min ε ‖cube a‖
  have hδ : 0 < δ := lt_min hε (norm_pos_iff.mpr hne)
  obtain ⟨k, hk⟩ := exists_nat_gt ((δ⁻¹ - Real.arcsin r) / (2 * Real.pi))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk' := (div_lt_iff₀ hpi).mp hk
  let b := Real.arcsin r + k * (2 * Real.pi)
  have hb : δ⁻¹ < b := by dsimp [b]; linarith
  have hb0 : 0 < b := (by positivity : 0 < δ⁻¹).trans hb
  let t := b⁻¹
  have ht : 0 < t := by positivity
  have htδ : t < δ := by
    change b⁻¹ < δ
    simpa only [inv_inv] using (inv_lt_inv₀ hb0 (inv_pos.mpr hδ)).mpr hb
  have haeq : q t = cube a := by
    change g (Real.sin |t|⁻¹) = cube a
    rw [abs_of_pos ht, show t⁻¹ = Real.arcsin r + k * (2 * Real.pi) by exact inv_inv b,
      Real.sin_add_nat_mul_two_pi,
      Real.sin_arcsin (by linarith [hr.1]) hr.2, hgr]
  have hct : c t = basisVec 0 t + t • cube a := by
    simp [c, s, haeq, abs_of_pos ht, max_eq_left (sub_nonpos.mpr (htδ.le.trans (min_le_right ..)))]
  have hcnt : c (-t) = basisVec 0 t + (-t) • cube a := by
    have hqnt : q (-t) = q t := by simp [q]
    simp [c, s, hqnt, haeq, abs_of_pos ht, max_eq_left (sub_nonpos.mpr (htδ.le.trans (min_le_right ..)))]
  have htU : t ∈ U := hεU (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htδ.trans_le (min_le_left ε ‖cube a‖))
  have hntU : -t ∈ U := hεU (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htδ.trans_le (min_le_left ε ‖cube a‖))
  have hpair := hf.injective (a₁ := ⟨t, htU⟩) (a₂ := ⟨-t, hntU⟩) (by
    funext j
    have hj : dual (cube a) (f j) = 0 := congrFun hL j
    change dual (c t) (f j) = dual (c (-t)) (f j)
    simp [hct, hcnt, hj])
  have heq : t = -t := congrArg Subtype.val hpair
  linarith
