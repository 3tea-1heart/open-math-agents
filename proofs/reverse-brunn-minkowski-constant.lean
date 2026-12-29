import OMAStatements.S_reverse_brunn_minkowski_constant

/-!
# Milman 反 Brunn–Minkowski 常数的存在性和下界

* 可达性：固定凸体对。限制和集体积后，矩阵元有统一界，取极限即可得到最优位置。
* 下界：对立方体依次加坐标线段，对椭球作正交三角分解，再估计投影体积和。
  立方体与球的尺度选择参考 rpinho 的 C70 计算（teorth/optimizationproblems, PR 259）。
* 上界：沿用 Giannopoulos、Paouris、Vritsiou（arXiv:1112.3073）的对偶覆盖思路。
  直接用指数加权体积作装填估计，省去构造辅助凸体的步骤。
-/

namespace OMA.RBM.Closed

open OMA.S_reverse_brunn_minkowski_constant
open MeasureTheory Pointwise Set Filter
open scoped Topology Matrix ENNReal Matrix.Norms.Elementwise

def Good (C : ℝ) : Prop := 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ B₁ B₂ : Set (Fin n → ℝ),
    IsSymmetricConvexBody B₁ → IsSymmetricConvexBody B₂ →
    ∃ u : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      |LinearMap.det (u : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = 1 ∧
      (volume (u '' B₁ + B₂)).toReal ^ ((1 : ℝ) / n) ≤
        C * ((volume B₁).toReal ^ ((1 : ℝ) / n) +
          (volume B₂).toReal ^ ((1 : ℝ) / n))

theorem zero_mem_interior {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsSymmetricConvexBody B) : (0 : Fin n → ℝ) ∈ interior B := by
  obtain ⟨x, hx⟩ := hB.2.2.1
  have hnx : -x ∈ B := by
    rw [← hB.2.2.2]
    exact neg_mem_neg.mpr (interior_subset hx)
  have h := hB.1.combo_interior_self_mem_interior hx hnx
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem exists_small_ball {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsSymmetricConvexBody B) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : Fin n → ℝ) r ⊆ B := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (zero_mem_interior hB))
  refine ⟨r / 2, half_pos hr, ?_⟩
  exact (Metric.closedBall_subset_ball (by linarith)).trans hsub

theorem det_updateCol_one {n : ℕ} (j : Fin n) (v : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).updateCol j v).det = v j := by
  simpa [Matrix.one_apply, mul_ite] using
    Matrix.det_updateCol_sum (1 : Matrix (Fin n) (Fin n) ℝ) j v

theorem updateCol_one_mulVec {n : ℕ} (j : Fin n) (v x : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).updateCol j v) *ᵥ x =
      x j • v + Function.update x j 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)]
  simp only [Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ k ∈ Finset.univ \ {j},
      (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) j v) i k * x k) =
      Function.update x j 0 i := by
    by_cases hij : i = j
    · subst i
      rw [Function.update_self]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := (Finset.mem_sdiff.mp hk).2 ∘ Finset.mem_singleton.mpr
      simp [Matrix.updateCol_ne hkj, Ne.symm hkj]
    · rw [Function.update_of_ne hij]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.updateCol_ne hij]
      · intro k hk hki
        have hkj : k ≠ j := (Finset.mem_sdiff.mp hk).2 ∘ Finset.mem_singleton.mpr
        simp [Matrix.updateCol_ne hkj, Ne.symm hki]
      · simp [hij]
  rw [hsum, mul_comm]

theorem cube_image_subset_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {B₁ B₂ : Set (Fin n → ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : Metric.closedBall (0 : Fin n → ℝ) r ⊆ B₁)
    (h₂ : Metric.closedBall (0 : Fin n → ℝ) r ⊆ B₂) (i j : Fin n) :
    (Matrix.toLin' (r • ((1 : Matrix (Fin n) (Fin n) ℝ).updateCol j (fun k => M k i)))) ''
      Icc (0 : Fin n → ℝ) 1 ⊆ (Matrix.toLin' M) '' B₁ + B₂ := by
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : ∀ k, 0 ≤ x k := hx.1
  have hx1 : ∀ k, x k ≤ 1 := hx.2
  have hfirst : (r * x j) • Pi.single i (1 : ℝ) ∈ B₁ := by
    apply h₁
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro k
    by_cases hki : k = i
    · subst k
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hr (hx0 j))]
      exact mul_le_of_le_one_right hr (hx1 j)
    · simp [Pi.single_eq_of_ne hki, hr]
  have hsecond : r • Function.update x j 0 ∈ B₂ := by
    apply h₂
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro k
    by_cases hkj : k = j
    · subst k
      simpa using hr
    · simp only [Pi.smul_apply, Function.update_of_ne hkj, smul_eq_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hr (hx0 k))]
      exact mul_le_of_le_one_right hr (hx1 k)
  refine ⟨_, ⟨_, hfirst, rfl⟩, _, hsecond, ?_⟩
  simp only [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_single_one, updateCol_one_mulVec, smul_add, smul_smul, Matrix.col_apply']

-- 用单位矩阵中一列替换后的平行六面体估计矩阵元，行列式等于所取的矩阵元。
theorem matrix_entry_volume_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {B₁ B₂ : Set (Fin n → ℝ)} (hB₁ : IsCompact B₁) (hB₂ : IsCompact B₂)
    {r : ℝ} (hr : 0 ≤ r)
    (h₁ : Metric.closedBall (0 : Fin n → ℝ) r ⊆ B₁)
    (h₂ : Metric.closedBall (0 : Fin n → ℝ) r ⊆ B₂) (i j : Fin n) :
    r ^ n * |M j i| ≤ (volume ((Matrix.toLin' M) '' B₁ + B₂)).toReal := by
  have hcompact : IsCompact ((Matrix.toLin' M) '' B₁ + B₂) :=
    (hB₁.image (Matrix.toLin' M).continuous_of_finiteDimensional).add hB₂
  have hvol := measure_mono (μ := volume) (cube_image_subset_sum M hr h₁ h₂ i j)
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_smul,
    det_updateCol_one, Fintype.card_fin, abs_mul, abs_of_nonneg (pow_nonneg hr n)] at hvol
  have hc : volume (Icc (0 : Fin n → ℝ) 1) = 1 := by
    simp [Real.volume_Icc_pi]
  rw [hc, mul_one] at hvol
  have := ENNReal.toReal_mono hcompact.measure_ne_top hvol
  simpa [ENNReal.toReal_ofReal, mul_nonneg (pow_nonneg hr n) (abs_nonneg (M j i))] using this

theorem finish_of_isClosed (hU : ∃ C, Good C)
    (hL : ∀ C, Good C → 1.20194336 ≤ C) (hclosed : IsClosed {C : ℝ | Good C}) :
    type_of% @OMA.S_reverse_brunn_minkowski_constant.main := by
  have hbelow : BddBelow {C : ℝ | Good C} := ⟨1.20194336, hL⟩
  have hleast := hclosed.isLeast_csInf hU hbelow
  exact ⟨sInf {C : ℝ | Good C}, hleast, hL _ hleast.1⟩

-- 利用最终属于每个集合的点构造递增下包络，传递测度上界。

theorem measure_le_of_eventually_mem {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} {T : ℕ → Set α} {b : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hmem : ∀ x ∈ S, ∀ᶠ k in atTop, x ∈ T k)
    (hbound : ∀ k, μ (T k) ≤ b k) (hb : Tendsto b atTop (𝓝 c)) : μ S ≤ c := by
  let A : ℕ → Set α := fun k => ⋂ m ≥ k, T m
  have hmono : Monotone A := by
    intro k l hkl x hx
    exact mem_iInter.mpr fun m => mem_iInter.mpr fun hlm =>
      mem_iInter.mp (mem_iInter.mp hx m) (hkl.trans hlm)
  have hsub : S ⊆ ⋃ k, A k := by
    intro x hx
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hmem x hx)
    exact mem_iUnion.mpr ⟨k, mem_iInter.mpr fun m => mem_iInter.mpr (hk m)⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun k => ge_of_tendsto hb ?_
  filter_upwards [eventually_ge_atTop k] with m hkm
  exact (measure_mono (fun x hx => mem_iInter.mp (mem_iInter.mp hx m) hkm)).trans
    (hbound m)

-- 和集中第二项属于内点的点，在矩阵充分接近极限后仍属于和集。闭包只增添零测集。
theorem volume_sum_le_of_tendsto {n : ℕ}
    {B₁ B₂ : Set (Fin n → ℝ)} (hB₁ : IsSymmetricConvexBody B₁)
    (hB₂ : IsSymmetricConvexBody B₂)
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {M₀ : Matrix (Fin n) (Fin n) ℝ}
    (hM : Tendsto M atTop (𝓝 M₀)) {b : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hbound : ∀ k, volume ((Matrix.toLin' (M k)) '' B₁ + B₂) ≤ b k)
    (hb : Tendsto b atTop (𝓝 c)) :
    volume ((Matrix.toLin' M₀) '' B₁ + B₂) ≤ c := by
  let S := (Matrix.toLin' M₀) '' B₁ + interior B₂
  have hconv : Convex ℝ S := (hB₁.1.linear_image (Matrix.toLin' M₀)).add hB₂.1.interior
  have hclosure : closure (interior B₂) = B₂ :=
    (hB₂.1.closure_interior_eq_closure_of_nonempty_interior hB₂.2.2.1).trans
      hB₂.2.1.isClosed.closure_eq
  have hsub : (Matrix.toLin' M₀) '' B₁ + B₂ ⊆ closure S := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    have hy' : y ∈ closure (interior B₂) := hclosure.symm ▸ hy
    have hc := mem_closure_image
      ((continuous_const.add continuous_id : Continuous
        (fun z : Fin n → ℝ => Matrix.toLin' M₀ x + z)).continuousAt) hy'
    have hs : (fun z : Fin n → ℝ => Matrix.toLin' M₀ x + z) '' interior B₂ ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      exact add_mem_add (mem_image_of_mem _ hx) hz
    exact closure_mono hs hc
  calc
    volume ((Matrix.toLin' M₀) '' B₁ + B₂) ≤ volume (closure S) := measure_mono hsub
    _ = volume S := measure_closure_of_null_frontier (hconv.addHaar_frontier volume)
    _ ≤ c := by
      apply measure_le_of_eventually_mem volume (T := fun k => (Matrix.toLin' (M k)) '' B₁ + B₂)
        (b := b) ?_ hbound hb
      rintro _ ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
      have hmx : Tendsto (fun k => Matrix.toLin' (M k) x) atTop
          (𝓝 (Matrix.toLin' M₀ x)) :=
        ((continuous_id.matrix_mulVec continuous_const).tendsto M₀).comp hM
      have ht : Tendsto
          (fun k => Matrix.toLin' M₀ x + y - Matrix.toLin' (M k) x) atTop (𝓝 y) := by
        simpa using (tendsto_const_nhds (x := Matrix.toLin' M₀ x + y)).sub hmx
      filter_upwards [ht (isOpen_interior.mem_nhds hy)] with k hk
      refine ⟨_, ⟨x, hx, rfl⟩, _, interior_subset hk, ?_⟩
      change Matrix.toLin' (M k) x +
        (Matrix.toLin' M₀ x + y - Matrix.toLin' (M k) x) = Matrix.toLin' M₀ x + y
      exact (add_comm (Matrix.toLin' (M k) x)
        (Matrix.toLin' M₀ x + y - Matrix.toLin' (M k) x)).trans
        (sub_add_cancel (Matrix.toLin' M₀ x + y) (Matrix.toLin' (M k) x))

theorem root_le_iff {n : ℕ} (hn : 1 ≤ n) {v a : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) :
    v ^ ((1 : ℝ) / n) ≤ a ↔ v ≤ a ^ n := by
  simpa only [one_div, Real.rpow_natCast] using
    Real.rpow_inv_le_iff_of_pos hv ha (show (0 : ℝ) < n by exact_mod_cast (Nat.succ_le_iff.mp hn))

-- 固定一对凸体，对一列可行常数所给出的矩阵取收敛子列。
theorem good_isClosed (hL : ∀ C, Good C → 1.20194336 ≤ C) :
    IsClosed {C : ℝ | Good C} := by
  apply IsSeqClosed.isClosed
  intro C C₀ hC hlim
  have hC₀ : (1.20194336 : ℝ) ≤ C₀ :=
    ge_of_tendsto hlim (Eventually.of_forall fun k => hL _ (hC k))
  have hpos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  refine ⟨hpos, ?_⟩
  intro n hn B₁ B₂ hB₁ hB₂
  let A : ℝ := (volume B₁).toReal ^ ((1 : ℝ) / n) +
    (volume B₂).toReal ^ ((1 : ℝ) / n)
  have hA : 0 ≤ A := add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  choose u hdet hu using fun k => (hC k).2 n hn B₁ B₂ hB₁ hB₂
  let M : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => LinearMap.toMatrix' (u k).toLinearMap
  have hMeq : ∀ k, Matrix.toLin' (M k) = (u k).toLinearMap := fun k =>
    Matrix.toLin'_toMatrix' _
  have hvol : ∀ k, volume ((Matrix.toLin' (M k)) '' B₁ + B₂) ≤
      ENNReal.ofReal ((C k * A) ^ n) := by
    intro k
    have hcpt : IsCompact ((u k) '' B₁ + B₂) :=
      (hB₁.2.1.image (u k).toLinearMap.continuous_of_finiteDimensional).add hB₂.2.1
    rw [hMeq]
    apply (ENNReal.le_ofReal_iff_toReal_le hcpt.measure_ne_top
      (pow_nonneg (mul_nonneg (hC k).1.le hA) n)).mpr
    exact (root_le_iff hn ENNReal.toReal_nonneg (mul_nonneg (hC k).1.le hA)).mp (hu k)
  obtain ⟨D, hD, hDb⟩ := (Metric.isBounded_range_of_tendsto C hlim).exists_pos_norm_le
  have hCD : ∀ k, C k ≤ D := fun k =>
    (le_abs_self _).trans (hDb _ (mem_range_self k))
  have hpow : ∀ k, (C k * A) ^ n ≤ (D * A) ^ n := fun k =>
    pow_le_pow_left₀ (mul_nonneg (hC k).1.le hA)
      (mul_le_mul_of_nonneg_right (hCD k) hA) n
  obtain ⟨r₁, hr₁, hball₁⟩ := exists_small_ball hB₁
  obtain ⟨r₂, hr₂, hball₂⟩ := exists_small_ball hB₂
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hb₁ : Metric.closedBall (0 : Fin n → ℝ) r ⊆ B₁ :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball₁
  have hb₂ : Metric.closedBall (0 : Fin n → ℝ) r ⊆ B₂ :=
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hball₂
  let R := (D * A) ^ n / r ^ n
  have hR : 0 ≤ R := div_nonneg (pow_nonneg (mul_nonneg hD.le hA) n) (pow_nonneg hr.le n)
  have hentry : ∀ k i j, |M k i j| ≤ R := by
    intro k i j
    apply (le_div_iff₀ (pow_pos hr n)).mpr
    rw [mul_comm]
    refine (matrix_entry_volume_bound (M k) hB₁.2.1 hB₂.2.1 hr.le hb₁ hb₂ j i).trans ?_
    have hcompact : IsCompact ((Matrix.toLin' (M k)) '' B₁ + B₂) :=
      (hB₁.2.1.image (Matrix.toLin' (M k)).continuous_of_finiteDimensional).add hB₂.2.1
    have hv := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (hvol k)
    rw [ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (hC k).1.le hA) n)] at hv
    exact hv.trans (hpow k)
  have hbounded : Bornology.IsBounded (range M) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    apply (Matrix.norm_le_iff hR).mpr
    intro i j
    exact hentry k i j
  obtain ⟨M₀, _, φ, hφ, hM₀⟩ := tendsto_subseq_of_bounded hbounded (fun k => mem_range_self k)
  have hdet₀ : |M₀.det| = 1 := by
    have hd : Tendsto (fun k => |(M (φ k)).det|) atTop (𝓝 |M₀.det|) :=
      (continuous_id.matrix_det.abs.tendsto M₀).comp hM₀
    have hd' : ∀ k, |(M (φ k)).det| = 1 := by
      intro k
      simpa [M] using hdet (φ k)
    exact tendsto_nhds_unique hd (by simp only [hd']; exact tendsto_const_nhds)
  have hnonzero : (Matrix.toLin' M₀).det ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro hz
    simp [hz] at hdet₀
  let u₀ := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hnonzero)
  have hueq : u₀.toLinearMap = Matrix.toLin' M₀ := LinearMap.coe_equivOfIsUnitDet _
  have hfun : (u₀ : (Fin n → ℝ) → (Fin n → ℝ)) =
      (Matrix.toLin' M₀ : (Fin n → ℝ) → (Fin n → ℝ)) := by
    funext x
    exact congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) => f x) hueq
  refine ⟨u₀, ?_, ?_⟩
  · simpa [hueq] using hdet₀
  · have hbnd : volume ((Matrix.toLin' M₀) '' B₁ + B₂) ≤ ENNReal.ofReal ((C₀ * A) ^ n) := by
      apply volume_sum_le_of_tendsto hB₁ hB₂ hM₀ (fun k => hvol (φ k))
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hlim.comp hφ.tendsto_atTop).mul_const A).pow n)
    apply (root_le_iff hn ENNReal.toReal_nonneg (mul_nonneg hpos.le hA)).mpr
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbnd
    rw [ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hpos.le hA) n)] at hh
    rw [hfun]
    exact hh

theorem finish (hU : ∃ C, Good C) (hL : ∀ C, Good C → 1.20194336 ≤ C) :
    type_of% @OMA.S_reverse_brunn_minkowski_constant.main := by
  exact finish_of_isClosed hU hL (good_isClosed hL)

end OMA.RBM.Closed

namespace OMA.RBM.Cube

open OMA.S_reverse_brunn_minkowski_constant
open MeasureTheory Set
open scoped Pointwise ENNReal

private lemma length_add_interval {S : Set ℝ} (hc : IsCompact S) (hv : Convex ℝ S)
    (hne : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    volume (S + Icc (-(t / 2)) (t / 2)) = volume S + ENNReal.ofReal t := by
  have hab := csInf_le_csSup hne hc.bddBelow hc.bddAbove
  rw [eq_Icc_of_connected_compact (hv.isConnected hne) hc,
    Icc_add_Icc hab (by linarith : -(t / 2) ≤ t / 2), Real.volume_Icc, Real.volume_Icc,
    show sSup S + t / 2 - (sInf S + -(t / 2)) = (sSup S - sInf S) + t by ring,
    ENNReal.ofReal_add (sub_nonneg.mpr hab) ht]

private lemma fiber_add {E : Type*} [AddGroup E] (K : Set (E × ℝ))
    (I : Set ℝ) (x : E) :
    Prod.mk x ⁻¹' (K + ({0} ×ˢ I)) = (Prod.mk x ⁻¹' K) + I := by
  ext y
  constructor
  · rintro ⟨⟨a, b⟩, h, ⟨c, d⟩, ⟨hc, hd⟩, he⟩
    change c = 0 at hc
    subst c
    have ha : a = x := by simpa using congrArg Prod.fst he
    subst a
    exact ⟨b, h, d, hd, congrArg Prod.snd he⟩
  · rintro ⟨b, hb, d, hd, rfl⟩
    exact ⟨(x, b), hb, (0, d), ⟨rfl, hd⟩, by simp⟩

private lemma fiber_convex {ι : Type*} {K : Set ((ι → ℝ) × ℝ)}
    (hv : Convex ℝ K) (x : ι → ℝ) : Convex ℝ (Prod.mk x ⁻¹' K) := by
  intro y hy z hz a b ha hb hab
  have h := hv (show (x, y) ∈ K from hy) (show (x, z) ∈ K from hz) ha hb hab
  change (a • x + b • x, a * y + b * z) ∈ K at h
  rw [← add_smul, hab, one_smul] at h
  exact h

/-- 任意有限维底空间上的 Fubini 截面增量公式。 -/
theorem vertical_volume {ι : Type*} [Fintype ι] {K : Set ((ι → ℝ) × ℝ)}
    (hc : IsCompact K) (hv : Convex ℝ K) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (K + ({0} ×ˢ Icc (-(t / 2)) (t / 2))) =
      volume.real K + t * volume.real (Prod.fst '' K) := by
  have hp := hc.image continuous_fst
  have hk : IsCompact (K + ({0} ×ˢ Icc (-(t / 2)) (t / 2))) :=
    hc.add (isCompact_singleton.prod isCompact_Icc)
  have hvol : volume (K + ({0} ×ˢ Icc (-(t / 2)) (t / 2))) =
      volume K + ENNReal.ofReal t * volume (Prod.fst '' K) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hk.measurableSet,
      Measure.prod_apply hc.measurableSet, ← lintegral_indicator_const hp.measurableSet,
      ← lintegral_add_right _ (measurable_const.indicator hp.measurableSet)]
    apply lintegral_congr
    intro x
    rw [fiber_add]
    by_cases hx : x ∈ Prod.fst '' K
    · rw [indicator_of_mem hx]
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
      have hcompact : IsCompact (Prod.mk a ⁻¹' K) :=
        (hc.image continuous_snd).of_isClosed_subset
          (hc.isClosed.preimage (by fun_prop)) (fun y hy => ⟨(a, y), hy, rfl⟩)
      exact length_add_interval hcompact (fiber_convex hv a) ⟨b, hab⟩ ht
    · have he : Prod.mk x ⁻¹' K = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun y hy => hx ⟨(x, y), hy, rfl⟩
      rw [indicator_of_notMem hx, he]
      simp
  simp only [measureReal_def, hvol, ENNReal.toReal_add hc.measure_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.measure_lt_top.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]

private lemma volume_image_equiv {E F : Type*} [MeasureSpace E] [MeasureSpace F] (e : E ≃ᵐ F)
    (h : MeasurePreserving e volume volume) (S : Set E) :
    volume.real (e '' S) = volume.real S := by
  have he := h.measure_preimage_equiv (e '' S)
  rw [e.injective.preimage_image] at he
  exact congrArg ENNReal.toReal he.symm

private def split {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (ι → ℝ) ≃ᵐ ({j : ι // j ≠ i} → ℝ) × ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = i)).trans
    (((MeasurableEquiv.piUnique (fun _ : {j : ι // j = i} => ℝ)).prodCongr
      (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodComm)

private lemma split_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    split i x = (fun j => x j.val, x i) := rfl

private lemma split_preserving {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    MeasurePreserving (split i) volume volume := by
  letI : Fintype {j : ι // j = i} := Subtype.fintype (fun j : ι => j = i)
  have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = i)
  rw [Measure.volume_eq_prod] at hp
  have hh : MeasurePreserving (split i) volume (volume.prod volume) := by
    convert Measure.measurePreserving_swap.comp
      (((volume_preserving_piUnique (fun _ : {j : ι // j = i} => ℝ)).prod
        (MeasurePreserving.id volume)).comp hp) using 1 <;> rfl
  simpa only [Measure.volume_eq_prod] using hh

private def splitLinear {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (ι → ℝ) →ₗ[ℝ] ({j : ι // j ≠ i} → ℝ) × ℝ where
  toFun := split i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def axisMap {ι : Type*} [DecidableEq ι] (i : ι) : ℝ →ₗ[ℝ] (ι → ℝ) where
  toFun a j := if j = i then a else 0
  map_add' a b := by ext j; by_cases h : j = i <;> simp [h]
  map_smul' a b := by ext j; by_cases h : j = i <;> simp [h]

private def axis {ι : Type*} [DecidableEq ι] (i : ι) (t : ℝ) : Set (ι → ℝ) :=
  axisMap i '' Icc (-(t / 2)) (t / 2)

private lemma split_axis {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (t : ℝ) :
    split i '' axis i t = ({0} : Set ({j : ι // j ≠ i} → ℝ)) ×ˢ Icc (-(t / 2)) (t / 2) := by
  ext p
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    constructor
    · ext j
      simp [split_apply, axisMap, j.property]
    · simpa [split_apply, axisMap] using ha
  · rintro ⟨hp, ht⟩
    have hp' : p.1 = 0 := hp
    refine ⟨axisMap i p.2, ⟨p.2, ht, rfl⟩, ?_⟩
    apply Prod.ext
    · ext j
      simp [split_apply, axisMap, j.property, hp']
    · simp [split_apply, axisMap]

private lemma axis_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)} (hc : IsCompact K) (hv : Convex ℝ K) (i : ι)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real (K + axis i t) = volume.real K +
      t * volume.real ((fun x : ι → ℝ => fun j : {j : ι // j ≠ i} => x j.val) '' K) := by
  have him : split i '' (K + axis i t) = split i '' K + ({0} ×ˢ Icc (-(t / 2)) (t / 2)) := by
    rw [show split i '' (K + axis i t) = split i '' K + split i '' axis i t from
      Set.image_add (splitLinear i), split_axis]
  have hc' : IsCompact (split i '' K) :=
    hc.image (splitLinear i).continuous_of_finiteDimensional
  have hv' : Convex ℝ (split i '' K) := hv.linear_image (splitLinear i)
  rw [← volume_image_equiv (split i) (split_preserving i) (K + axis i t), him,
    vertical_volume hc' hv' ht,
    volume_image_equiv (split i) (split_preserving i), image_image]
  rfl

private def proj {ι : Type*} (s : Finset ι) : (ι → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun x j := x j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 按坐标子集投影后的体积。 -/
noncomputable def projectionVolume {ι : Type*} (K : Set (ι → ℝ)) (s : Finset ι) : ℝ :=
  volume.real (proj s '' K)

private def eraseEquiv {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s) :
    {j : s // j ≠ ⟨i, hi⟩} ≃ (s.erase i) where
  toFun j := ⟨j.val.val, Finset.mem_erase.mpr ⟨fun h => j.property (Subtype.ext h), j.val.property⟩⟩
  invFun j := ⟨⟨j.val, (Finset.mem_erase.mp j.property).2⟩,
    fun h => (Finset.mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma projection_axis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    (s : Finset ι) (i : ι) (hi : i ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    projectionVolume (K + axis i t) s = projectionVolume K s +
      t * projectionVolume K (s.erase i) := by
  have ha : proj s '' axis i t = axis (⟨i, hi⟩ : s) t := by
    rw [axis, image_image, axis]
    congr 1
    funext a j
    simp only [Function.comp_apply, proj, LinearMap.coe_mk, AddHom.coe_mk, axisMap]
    congr 1
    exact propext ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hr : volume.real ((fun x : s → ℝ => fun j : {j : s // j ≠ ⟨i, hi⟩} => x j.val) ''
      (proj s '' K)) = projectionVolume K (s.erase i) := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : s.erase i => ℝ) (eraseEquiv s i hi)
    rw [← volume_image_equiv e
      (volume_measurePreserving_piCongrLeft (fun _ : s.erase i => ℝ) (eraseEquiv s i hi))]
    unfold projectionVolume
    congr 1
    rw [image_image, image_image]
    rfl
  unfold projectionVolume
  rw [Set.image_add (proj s), ha,
    axis_volume (hc.image (proj s).continuous_of_finiteDimensional)
      (hv.linear_image (proj s)) ⟨i, hi⟩ ht, hr]
  rfl

private def box {ι : Type*} [DecidableEq ι] (a : Finset ι) (t : ℝ) : Set (ι → ℝ) :=
  ∑ i ∈ a, axis i t

private lemma box_insert {ι : Type*} [DecidableEq ι] (a : Finset ι)
    (i : ι) (hi : i ∉ a) (t : ℝ) : box (insert i a) t = box a t + axis i t := by
  simp only [box, Finset.sum_insert hi, add_comm]

private lemma box_compact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι) (t : ℝ) : IsCompact (box a t) := by
  induction a using Finset.induction_on with
  | empty => simpa [box] using (isCompact_singleton : IsCompact ({0} : Set (ι → ℝ)))
  | @insert i a hi ih =>
    rw [box_insert a i hi]
    exact ih.add (isCompact_Icc.image (axisMap i).continuous_of_finiteDimensional)

private lemma box_convex {ι : Type*} [DecidableEq ι]
    (a : Finset ι) (t : ℝ) : Convex ℝ (box a t) := by
  induction a using Finset.induction_on with
  | empty =>
    change Convex ℝ ({0} : Set (ι → ℝ))
    exact convex_singleton _
  | @insert i a hi ih =>
    rw [box_insert a i hi]
    exact ih.add ((convex_Icc _ _).linear_image (axisMap i))

private lemma box_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) :
    box (Finset.univ : Finset ι) t = Icc (fun _ => -(t / 2)) (fun _ => t / 2) := by
  ext x
  constructor
  · intro hx
    obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hx
    have hcoord (j : ι) : (∑ i, g i) j = g j j := by
      rw [Finset.sum_apply]
      apply Finset.sum_eq_single j
      · intro i _ hij
        obtain ⟨a, ha, hea⟩ := hg (Finset.mem_univ i)
        rw [← hea]
        simp [axisMap, Ne.symm hij]
      · simp
    constructor <;> intro j <;> rw [hcoord j]
    · obtain ⟨a, ha, hea⟩ := hg (Finset.mem_univ j)
      simpa [← hea, axisMap] using ha.1
    · obtain ⟨a, ha, hea⟩ := hg (Finset.mem_univ j)
      simpa [← hea, axisMap] using ha.2
  · intro hx
    apply (Set.mem_finsetSum _ _ _).mpr
    refine ⟨fun i => axisMap i (x i), fun {i} _ => ⟨x i, ⟨hx.1 i, hx.2 i⟩, rfl⟩, ?_⟩
    ext j
    simp [Finset.sum_apply, axisMap]

/-- 逐坐标添加线段后，所有余维投影项的精确展开。 -/
theorem projection_box {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    (a s : Finset ι) (has : a ⊆ s) {t : ℝ} (ht : 0 ≤ t) :
    projectionVolume (K + box a t) s =
      ∑ u ∈ a.powerset, projectionVolume K (s \ u) * t ^ u.card := by
  induction a using Finset.induction_on generalizing s with
  | empty => simp [box]
  | @insert i a hi ih =>
    have his : i ∈ s := has (Finset.mem_insert_self i a)
    have has' : a ⊆ s := fun j hj => has (Finset.mem_insert_of_mem hj)
    have hae : a ⊆ s.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), has' hj⟩
    rw [box_insert a i hi, ← add_assoc,
      projection_axis (hc.add (box_compact a t)) (hv.add (box_convex a t)) s i his ht,
      ih s has', ih (s.erase i) hae, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    have hiu : i ∉ u := fun h => hi ((Finset.mem_powerset.mp hu) h)
    rw [Finset.card_insert_of_notMem hiu, pow_succ, Finset.sdiff_insert,
      Finset.erase_sdiff_comm]
    ring

private lemma projection_univ {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) : projectionVolume K Finset.univ = volume.real K := by
  let e : (Finset.univ : Finset ι) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  unfold projectionVolume
  rw [← volume_image_equiv e' (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e),
    image_image]
  have he : (fun x => e' (proj Finset.univ x)) = id := rfl
  rw [he, image_id]

/-- 凸体与轴平行正方体之和的全部投影展开式。 -/
theorem cube_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real (K + Icc (fun _ => -(t / 2)) (fun _ => t / 2)) =
      ∑ s ∈ (Finset.univ : Finset ι).powerset,
        projectionVolume K s * t ^ (Fintype.card ι - s.card) := by
  have h := projection_box hc hv Finset.univ Finset.univ (Finset.Subset.refl _) ht
  rw [projection_univ, box_univ] at h
  rw [h]
  apply Finset.sum_bij (fun s _ => Finset.univ \ s)
  · intro s hs
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro s hs u hu he
    have hs' := Finset.mem_powerset.mp hs
    have hu' := Finset.mem_powerset.mp hu
    have : Finset.univ \ (Finset.univ \ s) = Finset.univ \ (Finset.univ \ u) :=
      congrArg (fun a : Finset ι => Finset.univ \ a) he
    simpa using this
  · intro s hs
    refine ⟨Finset.univ \ s, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    simp
  · intro s hs
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
      Nat.sub_sub_self (Finset.card_le_univ s)]

/-- 固定维数的坐标投影之和给出加正方体后的体积下界。 -/
theorem cube {n k : ℕ} (hk : k ≤ n) {K : Set (Fin n → ℝ)}
    (hc : IsCompact K) (hv : Convex ℝ K) (hne : K.Nonempty)
    {t : ℝ} (ht : 0 < t) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      volume.real ((fun (x : Fin n → ℝ) (i : ↥s) => x i.val) '' K)) * t ^ (n - k) ≤
      volume.real (K + Set.Icc (fun _ => -(t/2)) (fun _ => t/2)) := by
  classical
  rw [cube_expansion hc hv ht.le, Finset.sum_mul]
  have he : (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      volume.real ((fun (x : Fin n → ℝ) (i : ↥s) => x i.val) '' K) * t ^ (n - k)) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        projectionVolume K s * t ^ (Fintype.card (Fin n) - s.card) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [(Finset.mem_powersetCard.mp hs).2, Fintype.card_fin]
    rfl
  rw [he]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
  · intro s hs hsk
    exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg ht.le _)

end OMA.RBM.Cube

namespace OMA.RBM.Ell

open OMA.S_reverse_brunn_minkowski_constant
open MeasureTheory Finset Matrix Module
open scoped BigOperators

noncomputable section

/-- 坐标表示的欧氏单位闭球。 -/
def ball (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | ∑ i, x i ^ 2 ≤ 1}

lemma ball_eq_preimage (ι : Type*) [Fintype ι] :
    ball ι = (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  ext x
  simp only [ball, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
    dist_zero_right]
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)]
  constructor <;> intro h
  · nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  · nlinarith [norm_nonneg (WithLp.toLp 2 x)]

lemma ball_compact (ι : Type*) [Fintype ι] : IsCompact (ball ι) := by
  rw [ball_eq_preimage]
  have he : (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 =
      WithLp.ofLp '' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.toLp 2 x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [he]
  exact (isCompact_closedBall _ _).image (PiLp.continuous_ofLp _ _)

lemma volume_ball_even (ι : Type*) [Fintype ι] {l : ℕ}
    (hl : 0 < l) (hi : Fintype.card ι = 2*l) :
    volume.real (ball ι) = Real.pi ^ l / (l.factorial : ℝ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [Measure.real, ball_eq_preimage,
    (PiLp.volume_preserving_toLp ι).measure_preimage
      measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even (by simpa using hi)]
  simp [ENNReal.toReal_ofReal, div_nonneg (pow_nonneg Real.pi_pos.le _) (Nat.cast_nonneg _)]

lemma prod_subsets {n k : ℕ} (hk : 0 < k) (d : Fin n → ℝ) :
    (∏ s ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, d i) =
      (∏ i, d i) ^ ((n-1).choose (k-1)) := by
  classical
  calc
    _ = ∏ s ∈ (univ : Finset (Fin n)).powersetCard k,
        ∏ i : Fin n, if i ∈ s then d i else 1 := by
      apply prod_congr rfl
      intro s hs
      simp
    _ = ∏ i : Fin n, ∏ s ∈ (univ : Finset (Fin n)).powersetCard k,
        if i ∈ s then d i else 1 := by rw [prod_comm]
    _ = ∏ i : Fin n, d i ^ ((n-1).choose (k-1)) := by
      apply prod_congr rfl
      intro i hi
      rw [← prod_filter]
      have hc : (((univ : Finset (Fin n)).powersetCard k).filter (fun s => i ∈ s)).card =
          (n-1).choose (k-1) := by
        simpa using card_filter_powersetCard_subset ({i} : Finset (Fin n)) univ k
          (subset_univ _) (by simp only [card_singleton]; omega)
      simp [hc]
    _ = _ := prod_pow _ _ _

lemma choose_le_sum_prod {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hp : ∏ i, d i = 1) :
    (n.choose k : ℝ) ≤ ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, d i := by
  classical
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have ham := Real.geom_mean_le_arith_mean ((univ : Finset (Fin n)).powersetCard k)
    (fun _ => (1 : ℝ)) (fun s => ∏ i ∈ s, d i)
    (by intro; intros; norm_num) (by simpa using hc)
    (by intro s hs; exact prod_nonneg (fun i hi => hd i))
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one,
    card_powersetCard, card_univ, Fintype.card_fin, prod_subsets hk d, hp, one_pow,
    Real.one_rpow] at ham
  simpa only [one_mul] using (le_div_iff₀ hc).mp ham

lemma matrix_ball_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : ℕ} (hl : 0 < l) (hi : Fintype.card ι = 2*l) (A : Matrix ι ι ℝ) :
    volume.real (A.mulVec '' ball ι) = |A.det| * (Real.pi ^ l / (l.factorial : ℝ)) := by
  change (volume ((Matrix.toLin' A) '' ball ι)).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, LinearMap.det_toLin',
    ENNReal.toReal_ofReal (abs_nonneg _)]
  exact congrArg (|A.det| * ·) (volume_ball_even ι hl hi)

/-- Gram–Schmidt 产生的下三角矩阵。 -/
lemma triangularize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L Q : Matrix (Fin n) (Fin n) ℝ,
      L.IsLowerTriangular ∧ |Q.det| = 1 ∧ L = A * Q ∧
      ∀ x : Fin n → ℝ, ∑ i, (Q.mulVec x i)^2 = ∑ i, x i ^ 2 := by
  classical
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n)) f
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => b j i
  have hQ : Q = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b := by
    ext i j
    rfl
  refine ⟨A * Q, Q, ?_, ?_, rfl, ?_⟩
  · intro i j hij
    have ht := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n)) f hij
    change inner ℝ (b j) (f i) = 0 at ht
    change ∑ k, A i k * b j k = 0
    simpa [f, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using ht
  · rw [hQ]
    simpa only [Basis.det_apply, Real.norm_eq_abs] using
      (EuclideanSpace.basisFun (Fin n) ℝ).det_to_matrix_orthonormalBasis b
  · intro x
    have hx : WithLp.toLp 2 (Q.mulVec x) = b.repr.symm (WithLp.toLp 2 x) := by
      rw [← b.sum_repr_symm]
      ext i
      simp [Matrix.mulVec, dotProduct, Q, mul_comm]
    rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (Q.mulVec x)), hx,
      b.repr.symm.norm_map, EuclideanSpace.real_norm_sq_eq]

/-- 在未选坐标补零。 -/
def extend {n : ℕ} (s : Finset (Fin n)) (x : ↥s → ℝ) (i : Fin n) : ℝ :=
  if h : i ∈ s then x ⟨i,h⟩ else 0

lemma extend_sq {n : ℕ} (s : Finset (Fin n)) (x : ↥s → ℝ) :
    ∑ i, extend s x i ^ 2 = ∑ i, x i ^ 2 := by
  classical
  rw [univ_eq_attach, sum_attach_eq_sum_dite]
  apply sum_congr rfl
  intro i hi
  by_cases h : i ∈ s <;> simp [extend, h]

lemma submatrix_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (x : ↥s → ℝ) (i : ↥s) :
    A.mulVec (extend s x) i.val = (A.submatrix Subtype.val Subtype.val).mulVec x i := by
  classical
  change (∑ j, A i.val j * extend s x j) = ∑ j : ↥s, A i.val j.val * x j
  rw [univ_eq_attach, sum_attach_eq_sum_dite]
  apply sum_congr rfl
  intro j hj
  by_cases h : j ∈ s <;> simp [extend, h]

lemma principal_image_subset {n : ℕ} (A L Q : Matrix (Fin n) (Fin n) ℝ)
    (hL : L = A * Q)
    (hQ : ∀ x : Fin n → ℝ, ∑ i, (Q.mulVec x i)^2 = ∑ i, x i ^ 2)
    (s : Finset (Fin n)) :
    (L.submatrix Subtype.val Subtype.val).mulVec '' ball ↥s ⊆
      (fun (x : Fin n → ℝ) (i : ↥s) => x i.val) '' (A.mulVec '' ball (Fin n)) := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨A.mulVec (Q.mulVec (extend s x)), ?_, ?_⟩
  · refine ⟨Q.mulVec (extend s x), ?_, rfl⟩
    change ∑ i, (Q.mulVec (extend s x) i)^2 ≤ 1
    rw [hQ, extend_sq]
    exact hx
  · ext i
    change A.mulVec (Q.mulVec (extend s x)) i.val = _
    rw [Matrix.mulVec_mulVec, ← hL]
    exact submatrix_mulVec L s x i

lemma projection_compact {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) :
    IsCompact ((fun (x : Fin n → ℝ) (i : ↥s) => x i.val) '' (A.mulVec '' ball (Fin n))) := by
  apply IsCompact.image
  · exact (ball_compact (Fin n)).image (Matrix.toLin' A).continuous_of_finiteDimensional
  · exact continuous_pi (fun i => continuous_apply i.val)

lemma principal_volume_bound {n l : ℕ} (hlp : 0 < l)
    (A L Q : Matrix (Fin n) (Fin n) ℝ) (ht : L.IsLowerTriangular)
    (hL : L = A * Q)
    (hQ : ∀ x : Fin n → ℝ, ∑ i, (Q.mulVec x i)^2 = ∑ i, x i ^ 2)
    (s : Finset (Fin n)) (hs : s.card = 2*l) :
    (∏ i ∈ s, |L i i|) * (Real.pi ^ l / (l.factorial : ℝ)) ≤
      volume.real ((fun (x : Fin n → ℝ) (i : ↥s) => x i.val) ''
        (A.mulVec '' ball (Fin n))) := by
  classical
  have hm := measureReal_mono (μ := volume) (principal_image_subset A L Q hL hQ s)
    (projection_compact A s).measure_lt_top.ne
  rw [matrix_ball_volume hlp (by simpa using hs)] at hm
  have htri : (L.submatrix (Subtype.val : ↥s → Fin n) Subtype.val).IsLowerTriangular := by
    intro i j hij
    exact ht hij
  rw [Matrix.det_of_isLowerTriangular _ htri] at hm
  rw [Finset.abs_prod] at hm
  change (∏ i : ↥s, |L i.val i.val|) * _ ≤ _ at hm
  have hh : (∏ i : ↥s, |L i.val i.val|) = ∏ i ∈ s, |L i i| :=
    Finset.prod_coe_sort s (fun i => |L i i|)
  rw [hh] at hm
  exact hm

theorem ell {n l : ℕ} (hl : 2*l ≤ n) (hlp : 0 < l)
    (u : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (hu : |LinearMap.det u.toLinearMap| = 1) :
    ((n.choose (2*l) : ℝ) * (Real.pi ^ l / (l.factorial : ℝ))) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (2*l),
        volume.real ((fun (x : Fin n → ℝ) (i : ↥s) => x i.val) ''
          (u '' {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ 1})) := by
  classical
  let A := LinearMap.toMatrix' u.toLinearMap
  have hA : A.mulVec = u := by
    funext x
    exact LinearMap.toMatrix'_mulVec u.toLinearMap x
  have hdet : |A.det| = 1 := by
    simpa [A, LinearMap.det_toMatrix'] using hu
  obtain ⟨L,Q,ht,hQdet,hL,hQ⟩ := triangularize A
  have hp : ∏ i, |L i i| = 1 := by
    rw [← Finset.abs_prod, ← Matrix.det_of_isLowerTriangular L ht, hL,
      Matrix.det_mul, abs_mul, hdet, hQdet, mul_one]
  have havg := choose_le_sum_prod (by omega : 0 < 2*l) hl (fun i => |L i i|)
    (fun i => abs_nonneg _) hp
  have hconst : 0 ≤ Real.pi ^ l / (l.factorial : ℝ) := by positivity
  calc
    _ ≤ (∑ s ∈ (univ : Finset (Fin n)).powersetCard (2*l), ∏ i ∈ s, |L i i|) *
        (Real.pi ^ l / (l.factorial : ℝ)) := mul_le_mul_of_nonneg_right havg hconst
    _ = ∑ s ∈ (univ : Finset (Fin n)).powersetCard (2*l),
        (∏ i ∈ s, |L i i|) * (Real.pi ^ l / (l.factorial : ℝ)) := sum_mul _ _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro s hs
      simpa only [hA, ball] using principal_volume_bound hlp A L Q ht hL hQ s
        (mem_powersetCard.mp hs).2

end
end OMA.RBM.Ell

namespace OMA.RBM.Asym

open OMA.S_reverse_brunn_minkowski_constant
open Real

set_option maxHeartbeats 850000 in
lemma factorial_log_bounds (n : ℕ) (hn : 0 < n) (hN : n ≤ 2^64) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) ∧
    log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n + 100 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h2 : log 2 ≤ (1 : ℝ) := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2p : (0 : ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have hlo := Stirling.log_stirlingSeq_bounded_by_constant k
  have hhi := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  change log (Stirling.stirlingSeq (k+1)) ≤ log (Stirling.stirlingSeq 1) at hhi
  rw [Stirling.stirlingSeq_one, log_div (by positivity) (by positivity), log_exp,
    log_sqrt (by norm_num)] at hhi
  have hf := Stirling.log_stirlingSeq_formula (k+1)
  rw [log_div hp.ne' (exp_pos 1).ne', log_exp] at hf
  have hn1 : (1 : ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
  have hlop : 0 ≤ log (2 * (k+1 : ℕ)) := log_nonneg (by linarith)
  have hn64 : ((k+1 : ℕ) : ℝ) ≤ (2:ℝ)^64 := by exact_mod_cast hN
  have hup : log (2 * (k+1 : ℕ)) ≤ 65 := by
    have hh : 2 * ((k+1 : ℕ) : ℝ) ≤ (2:ℝ)^65 := by
      norm_num at hn64 ⊢
      linarith
    have hh' := log_le_log (by positivity : (0:ℝ) < 2 * (k+1 : ℕ)) hh
    rw [log_pow] at hh'
    norm_num only [Nat.cast_ofNat] at hh'
    linarith
  constructor <;> nlinarith

set_option maxHeartbeats 850000 in
lemma log_ratio_lower : (99994411 : ℝ) / 100000000 ≤ log (10000 / 3679 : ℝ) := by
  apply (le_log_iff_exp_le (by norm_num)).2
  have h := Real.exp_bound' (x := (99994411:ℝ)/100000000)
    (by norm_num) (by norm_num) (n := 16) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

set_option maxHeartbeats 850000 in
lemma exp_numeric_lower : (1.20194336 : ℝ) ≤ exp (183939715 / 1000000000 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0:ℝ) ≤ 183939715 / 1000000000) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

set_option maxHeartbeats 850000 in
lemma log_choose (m l : ℕ) (hlm : l ≤ m) :
    log ((m.choose l : ℕ) : ℝ) = log (m.factorial : ℝ) -
      log (l.factorial : ℝ) - log ((m-l).factorial : ℝ) := by
  rw [Nat.cast_choose ℝ hlm, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

-- 令正方体边长等于球的体积半径乘以 (m-l)/l，取对数后 π 的幂恰好抵消。
set_option maxHeartbeats 850000 in
lemma log_inequality (C : ℝ) (hC : 0 < C) (m l : ℕ)
    (hm : 0 < m) (hl : 0 < l) (hlm : l < m)
    (h : ∀ t : ℝ, 0 < t →
      ((2*m).choose (2*l) : ℝ) * (Real.pi ^ l / (l.factorial : ℝ)) *
        t ^ (2*m - 2*l) ≤
      (C * ((Real.pi ^ m / (m.factorial : ℝ)) ^
        ((1:ℝ) / (↑(2*m : ℕ) : ℝ)) + t)) ^ (2*m)) :
    log ((2*m).factorial : ℝ) - log ((2*l).factorial : ℝ) -
      log ((2*m-2*l).factorial : ℝ) - log (l.factorial : ℝ) +
      (l:ℝ) / m * log (m.factorial : ℝ) +
      (2*(m:ℝ)-2*l) * log (((m:ℝ)-l)/l) -
      2*(m:ℝ)*log ((m:ℝ)/l) ≤ 2*(m:ℝ)*log C := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hd : (0:ℝ) < (m:ℝ)-l := by
    have : (l:ℝ) < m := by exact_mod_cast hlm
    linarith
  have hml : 2*l ≤ 2*m := by omega
  let a : ℝ := (Real.pi ^ m / (m.factorial : ℝ)) ^
        ((1:ℝ) / (↑(2*m : ℕ) : ℝ))
  let r : ℝ := ((m:ℝ)-l)/l
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := div_pos hd hl'
  have hsum : a + r*a = a * ((m:ℝ)/l) := by dsimp [r]; field_simp; ring
  have hc : (0:ℝ) < ((2*m).choose (2*l) : ℝ) := by
    exact_mod_cast Nat.choose_pos hml
  have hh := log_le_log (by positivity : (0:ℝ) <
    ((2*m).choose (2*l) : ℝ) * (Real.pi ^ l / (l.factorial : ℝ)) *
        (r*a) ^ (2*m - 2*l)) (h (r*a) (mul_pos hr ha))
  change log (((2*m).choose (2*l) : ℝ) * (Real.pi ^ l / (l.factorial : ℝ)) *
        (r*a) ^ (2*m - 2*l)) ≤ log ((C * (a+r*a)) ^ (2*m)) at hh
  rw [log_mul (by positivity) (by positivity),
    log_mul hc.ne' (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_mul hr.ne' ha.ne', hsum, log_pow,
    log_mul hC.ne' (by positivity), log_mul ha.ne' (by positivity),
    log_choose _ _ hml] at hh
  have hla : log a = (1 / (2*(m:ℝ))) *
      ((m:ℝ)*log Real.pi - log (m.factorial : ℝ)) := by
    dsimp [a]
    rw [log_rpow (by positivity), log_div (by positivity) (by positivity), log_pow]
    push_cast
    rfl
  rw [hla] at hh
  dsimp only [r] at hh
  push_cast [Nat.cast_sub hml] at hh
  apply sub_nonpos.mp
  convert sub_nonpos.mpr hh using 1
  field_simp
  ring

-- 先在符号变量下消去阶乘，只在最后一步代入大整数维数。
set_option maxHeartbeats 850000 in
lemma log_certificate (C : ℝ) (hC : 0 < C) (m l : ℕ)
    (hl : 0 < l) (hlm : l < m) (hm : 2*m ≤ 2^64)
    (h : ∀ t : ℝ, 0 < t →
      ((2*m).choose (2*l) : ℝ) * (Real.pi ^ l / (l.factorial : ℝ)) *
        t ^ (2*m - 2*l) ≤
      (C * ((Real.pi ^ m / (m.factorial : ℝ)) ^
        ((1:ℝ) / (↑(2*m : ℕ) : ℝ)) + t)) ^ (2*m)) :
    (l:ℝ) * log ((m:ℝ)/l) - 300 ≤ 2*(m:ℝ)*log C := by
  have h1 := (factorial_log_bounds (2*m) (by omega) hm).1
  have h2 := (factorial_log_bounds (2*l) (by omega) (by omega)).2
  have h3 := (factorial_log_bounds (2*(m-l)) (by omega) (by omega)).2
  have h4 := (factorial_log_bounds l hl (by omega)).2
  have h5 := (factorial_log_bounds m (by omega) (by omega)).1
  have hi := log_inequality C hC m l (by omega) hl hlm h
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq : (0:ℝ) < l := by positivity
  have hd : (0:ℝ) < (m:ℝ)-l := sub_pos.mpr (by exact_mod_cast hlm)
  have he : (l:ℝ)*log m - l ≤ (l:ℝ) / m * log (m.factorial : ℝ) := by
    have heq : (l:ℝ)*log m - l = (l:ℝ) / m * ((m:ℝ)*log m - m) := by
      rw [mul_sub ((l:ℝ) / m), ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left h5 (div_pos hq hp).le
  rw [← Nat.mul_sub_left_distrib] at hi
  push_cast [Nat.cast_sub hlm.le] at h1 h2 h3
  rw [log_mul (by norm_num) hp.ne'] at h1
  rw [log_mul (by norm_num) hq.ne'] at h2
  rw [log_mul (by norm_num) hd.ne'] at h3
  rw [log_div hd.ne' hq.ne', log_div hp.ne' hq.ne'] at hi
  rw [log_div hp.ne' hq.ne']
  linarith only [h1, h2, h3, h4, he, hi]

set_option maxHeartbeats 850000 in
theorem lower (C : ℝ) (hC : 0 < C)
    (h : ∀ m l : ℕ, 0 < m → 0 < l → l ≤ m → ∀ t : ℝ, 0 < t →
      ((2*m).choose (2*l) : ℝ) * (Real.pi ^ l / (l.factorial : ℝ)) *
        t ^ (2*m - 2*l) ≤
      (C * ((Real.pi ^ m / (m.factorial : ℝ)) ^
        ((1:ℝ) / (↑(2*m : ℕ) : ℝ)) + t)) ^ (2*m)) : 1.20194336 ≤ C := by
  have hi := log_certificate C hC 100000000000000 36790000000000
    (by norm_num) (by norm_num) (by norm_num)
    (h 100000000000000 36790000000000 (by norm_num) (by norm_num) (by norm_num))
  simp only [Nat.cast_ofNat] at hi
  rw [show (100000000000000:ℝ)/36790000000000 = 10000/3679 by norm_num] at hi
  have hc : (183939715:ℝ) / 1000000000 ≤ log C := by
    linarith only [hi, log_ratio_lower]
  exact exp_numeric_lower.trans ((exp_le_exp.mpr hc).trans_eq (exp_log hC))

end OMA.RBM.Asym

namespace OMA.RBM.Lap

open OMA.S_reverse_brunn_minkowski_constant
open MeasureTheory Set Filter Matrix
open scoped Topology BigOperators

noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ

def dotL {n : ℕ} (x : V n) : V n →L[ℝ] ℝ :=
  ∑ i, x i • ContinuousLinearMap.proj i

@[simp] theorem dotL_apply {n : ℕ} (x y : V n) : dotL x y = x ⬝ᵥ y := by
  simp [dotL, dotProduct]

set_option maxHeartbeats 800000 in
theorem continuous_dotL {n : ℕ} : Continuous (dotL (n := n)) := by
  unfold dotL
  fun_prop

def matL {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : V n →L[ℝ] V n :=
  (Matrix.toLin' M).toContinuousLinearMap

@[simp] theorem matL_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : V n) :
    matL M x = M.mulVec x := rfl

@[simp] theorem matL_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (matL M).det = M.det := by
  exact LinearMap.det_toLin' M

set_option maxHeartbeats 800000 in
theorem compact_integral_hasFDerivAt {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set (V n)} (hK : IsCompact K)
    (F : V n → V n → E) (D : V n → V n → V n →L[ℝ] E)
    (hF : Continuous (fun p : V n × V n => F p.1 p.2))
    (hD : Continuous (fun p : V n × V n => D p.1 p.2))
    (hd : ∀ y x, HasFDerivAt (fun z => F z x) (D y x) y) (y : V n) :
    HasFDerivAt (fun z => ∫ x in K, F z x) (∫ x in K, D y x) y := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall y 1).prod hK).bddAbove_image
    hD.norm.continuousOn
  have hFx (z : V n) : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)
  have hDx (z : V n) : Continuous (D z) := hD.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.closedBall y 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds y (by norm_num))
  · exact Eventually.of_forall fun z => (hFx z).aestronglyMeasurable
  · exact (hFx y).continuousOn.integrableOn_compact hK
  · exact (hDx y).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro z hz
    exact hC ⟨(z, x), ⟨hz, hx⟩, rfl⟩
  · exact continuousOn_const.integrableOn_compact hK
  · exact Eventually.of_forall fun x z _ => hd z x

-- 把均值映射的 Jacobian 在极体上积分。其像包含于原凸体，故至少有一处行列式不超过两者体积之比。
set_option maxHeartbeats 800000 in
theorem jacobian_small {n : ℕ} {K P : Set (V n)}
    (hK : IsCompact K) (hp : IsCompact P) (hpv : 0 < volume.real P)
    (f : V n → V n) (M : V n → Matrix (Fin n) (Fin n) ℝ)
    (hM : Continuous M) (hd : ∀ y, HasFDerivAt f (matL (M y)) y)
    (hi : Function.Injective f) (hfK : ∀ y, f y ∈ K)
    (hpos : ∀ y, 0 ≤ (M y).det) :
    ∃ y ∈ P, (M y).det * volume.real P ≤ volume.real K := by
  have hpne : P.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hpv
    simpa using hpv
  obtain ⟨y, hy, hmin⟩ := hp.exists_isMinOn hpne hM.matrix_det.continuousOn
  refine ⟨y, hy, ?_⟩
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
    hp.measurableSet (fun z _ => (hd z).hasFDerivWithinAt) hi.injOn (fun _ => (1 : ℝ))
  simp only [matL_det, abs_of_nonneg (hpos _), smul_eq_mul, mul_one,
    integral_const, smul_eq_mul] at hchange
  have hbound : (M y).det * volume.real P ≤ ∫ z in P, (M z).det := by
    have hm := integral_mono_ae
      (continuousOn_const.integrableOn_compact hp : IntegrableOn (fun _ : V n => (M y).det) P)
      (hM.matrix_det.continuousOn.integrableOn_compact hp)
      ((ae_restrict_mem hp.measurableSet).mono fun z hz => hmin hz)
    simpa [mul_comm] using hm
  calc
    (M y).det * volume.real P ≤ ∫ z in P, (M z).det := hbound
    _ = volume.real (f '' P) := by simpa using hchange.symm
    _ ≤ volume.real K := measureReal_mono (by rintro _ ⟨z, _, rfl⟩; exact hfK z)
      hK.measure_ne_top

def moment {n : ℕ} (K : Set (V n)) (g : V n → ℝ) (y : V n) : ℝ :=
  ∫ x in K, Real.exp (x ⬝ᵥ y) * g x

def mass {n : ℕ} (K : Set (V n)) (y : V n) : ℝ := moment K (fun _ => 1) y

def mean {n : ℕ} (K : Set (V n)) (y : V n) : V n :=
  fun i => moment K (fun x => x i) y / mass K y

def covariance {n : ℕ} (K : Set (V n)) (y : V n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => moment K (fun x => x i * x j) y / mass K y - mean K y i * mean K y j

set_option maxHeartbeats 800000 in
theorem moment_integrable {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    {g : V n → ℝ} (hg : Continuous g) (y : V n) :
    IntegrableOn (fun x => Real.exp (x ⬝ᵥ y) * g x) K := by
  refine ContinuousOn.integrableOn_compact hK ?_
  exact ((continuous_id.dotProduct continuous_const).rexp.mul hg).continuousOn

set_option maxHeartbeats 800000 in
theorem continuous_moment {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    {g : V n → ℝ} (hg : Continuous g) : Continuous (moment K g) := by
  apply continuous_parametric_integral_of_continuous (s := K) _ hK
  exact (continuous_snd.dotProduct continuous_fst).rexp.mul (hg.comp continuous_snd)

set_option maxHeartbeats 800000 in
theorem mass_pos {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (y : V n) : 0 < mass K y := by
  have hv : volume K ≠ 0 := ne_of_gt <|
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hKi) (measure_mono interior_subset)
  letI : NeZero (volume.restrict K) := ⟨by simpa using hv⟩
  simpa [mass, moment] using integral_exp_pos
    (by simpa [IntegrableOn] using moment_integrable hK (g := fun _ => 1) continuous_const y)

set_option maxHeartbeats 800000 in
theorem moment_hasFDerivAt {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    {g : V n → ℝ} (hg : Continuous g) (y : V n) :
    HasFDerivAt (moment K g)
      (dotL (fun j => moment K (fun x => g x * x j) y)) y := by
  have hD : Continuous (fun p : V n × V n =>
      (Real.exp (p.2 ⬝ᵥ p.1) * g p.2) • dotL p.2) :=
    ((continuous_snd.dotProduct continuous_fst).rexp.mul (hg.comp continuous_snd)).smul
      (continuous_dotL.comp continuous_snd)
  have hd := compact_integral_hasFDerivAt hK
    (fun z x => Real.exp (x ⬝ᵥ z) * g x)
    (fun z x => (Real.exp (x ⬝ᵥ z) * g x) • dotL x)
    ((continuous_snd.dotProduct continuous_fst).rexp.mul (hg.comp continuous_snd)) hD
    (fun z x => by
      convert! ((dotL x).hasFDerivAt (x := z)).exp.mul_const (g x) using 1 <;>
        simp [mul_smul, mul_comm]) y
  convert! hd using 1
  ext w
  have hdi : Integrable (fun x => (Real.exp (x ⬝ᵥ y) * g x) • dotL x) (volume.restrict K) :=
    (show Continuous (fun x => (Real.exp (x ⬝ᵥ y) * g x) • dotL x) from
      hD.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  rw [ContinuousLinearMap.integral_apply hdi w]
  simp only [_root_.smul_apply, smul_eq_mul, dotL_apply, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    unfold moment
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [dotProduct]; ring
  · intro j _
    exact (moment_integrable hK (hg.mul (continuous_apply j)) y).mul_const (w j) |>.congr
      (Eventually.of_forall fun x => by simp only [dotProduct, Pi.mul_apply]; ring)

set_option maxHeartbeats 800000 in
theorem continuous_mean {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) : Continuous (mean K) := by
  apply continuous_pi
  intro i
  exact (continuous_moment hK (continuous_apply i)).div
    (continuous_moment hK continuous_const) (fun y => (mass_pos hK hKi y).ne')

set_option maxHeartbeats 800000 in
theorem continuous_covariance {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) : Continuous (covariance K) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_moment hK ((continuous_apply i).mul (continuous_apply j))).div
    (continuous_moment hK continuous_const) (fun y => (mass_pos hK hKi y).ne')).sub
    (((continuous_apply i).comp (continuous_mean hK hKi)).mul
      ((continuous_apply j).comp (continuous_mean hK hKi)))

-- 指数加权均值关于倾斜参数的导数是协方差矩阵。
set_option maxHeartbeats 800000 in
theorem mean_hasFDerivAt {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (y : V n) :
    HasFDerivAt (mean K) (matL (covariance K y)) y := by
  apply hasFDerivAt_pi''
  intro i
  have hz := moment_hasFDerivAt hK (g := fun _ => (1 : ℝ)) continuous_const y
  have hi := moment_hasFDerivAt hK (continuous_apply i) y
  have hinv := (hasDerivAt_inv (mass_pos hK hKi y).ne').comp_hasFDerivAt y hz
  have hd := hi.fun_mul hinv
  convert! hd using 1
  · ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matL_apply,
      Matrix.mulVec, dotL_apply, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, dotProduct, covariance, mean, mass, Function.comp_apply,
      one_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hne := (mass_pos hK hKi y).ne'
    dsimp [mass] at hne
    field_simp [hne]
    <;> ring

set_option maxHeartbeats 800000 in
theorem moment_sub {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    {g h : V n → ℝ} (hg : Continuous g) (hh : Continuous h) (y : V n) :
    moment K (fun x => g x - h x) y = moment K g y - moment K h y := by
  simp only [moment, mul_sub]
  exact integral_sub (moment_integrable hK hg y) (moment_integrable hK hh y)

set_option maxHeartbeats 800000 in
theorem moment_add {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    {g h : V n → ℝ} (hg : Continuous g) (hh : Continuous h) (y : V n) :
    moment K (fun x => g x + h x) y = moment K g y + moment K h y := by
  simp only [moment, mul_add]
  exact integral_add (moment_integrable hK hg y) (moment_integrable hK hh y)

set_option maxHeartbeats 800000 in
theorem moment_const_mul {n : ℕ} (K : Set (V n)) (g : V n → ℝ) (y : V n) (c : ℝ) :
    moment K (fun x => c * g x) y = c * moment K g y := by
  simp only [moment, mul_left_comm _ c, integral_const_mul]

set_option maxHeartbeats 800000 in
theorem moment_const {n : ℕ} (K : Set (V n)) (y : V n) (c : ℝ) :
    moment K (fun _ => c) y = c * mass K y := by
  simpa only [mul_one, mass] using moment_const_mul K (fun _ => 1) y c

set_option maxHeartbeats 800000 in
theorem moment_sum {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    {ι : Type*} (s : Finset ι) (g : ι → V n → ℝ) (hg : ∀ i ∈ s, Continuous (g i))
    (y : V n) : moment K (fun x => ∑ i ∈ s, g i x) y = ∑ i ∈ s, moment K (g i) y := by
  simp only [moment, Finset.mul_sum]
  exact integral_finsetSum s (fun i hi => moment_integrable hK (hg i hi) y)

set_option maxHeartbeats 800000 in
theorem centered_moment {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (y : V n) (i j : Fin n) :
    moment K (fun x => (x i - mean K y i) * (x j - mean K y j)) y =
      covariance K y i j * mass K y := by
  have he : (fun x : V n => (x i - mean K y i) * (x j - mean K y j)) =
      (fun x => (x i * x j - mean K y i * x j) - mean K y j * x i +
        mean K y i * mean K y j) := by funext x; ring
  rw [he, moment_add hK (by fun_prop) continuous_const,
    moment_sub hK (by fun_prop) (by fun_prop),
    moment_sub hK (by fun_prop) (by fun_prop),
    moment_const_mul, moment_const_mul, moment_const]
  unfold covariance mean
  have hz := (mass_pos hK hKi y).ne'
  field_simp [hz]
  <;> ring

set_option maxHeartbeats 800000 in
theorem covariance_quadratic {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (y w : V n) :
    (∫ x in K, Real.exp (x ⬝ᵥ y) * (w ⬝ᵥ (x - mean K y)) ^ 2) =
      (w ⬝ᵥ (covariance K y).mulVec w) * mass K y := by
  change moment K (fun x => (w ⬝ᵥ (x - mean K y)) ^ 2) y = _
  have he : (fun x : V n => (w ⬝ᵥ (x - mean K y)) ^ 2) =
      (fun x => ∑ i, ∑ j, (w i * w j) *
        ((x i - mean K y i) * (x j - mean K y j))) := by
    funext x
    simp only [dotProduct, Pi.sub_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, moment_sum hK Finset.univ _ (by intro i _; fun_prop)]
  have hsum (i : Fin n) := moment_sum hK Finset.univ
    (fun j x => (w i * w j) * ((x i - mean K y i) * (x j - mean K y j)))
    (by intro j _; fun_prop) y
  simp_rw [hsum, moment_const_mul, centered_moment hK hKi]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 800000 in
theorem mean_eq_integral {n : ℕ} {K : Set (V n)} (hK : IsCompact K) (y : V n) :
    mean K y = (mass K y)⁻¹ • (∫ x in K, Real.exp (x ⬝ᵥ y) • x) := by
  have hi : IntegrableOn (fun x : V n => Real.exp (x ⬝ᵥ y) • x) K :=
    ((continuous_id.dotProduct continuous_const).rexp.smul continuous_id).continuousOn.integrableOn_compact hK
  ext i
  have he := (ContinuousLinearMap.proj i : V n →L[ℝ] ℝ).integral_comp_comm hi
  simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at he ⊢
  rw [← he]
  simp [mean, moment, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 800000 in
theorem mean_mem {n : ℕ} {K : Set (V n)} (hK : IsSymmetricConvexBody K) (y : V n) :
    mean K y ∈ K := by
  by_contra hnot
  obtain ⟨l, c, hl, hc⟩ := geometric_hahn_banach_closed_point hK.1 hK.2.1.isClosed hnot
  have hi : IntegrableOn (fun x : V n => Real.exp (x ⬝ᵥ y) • x) K :=
    ((continuous_id.dotProduct continuous_const).rexp.smul continuous_id).continuousOn.integrableOn_compact hK.2.1
  have hle : moment K l y ≤ c * mass K y := by
    rw [← moment_const]
    apply integral_mono_ae (moment_integrable hK.2.1 l.continuous y)
      (moment_integrable hK.2.1 continuous_const y)
    filter_upwards [ae_restrict_mem hK.2.1.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_left (hl x hx).le (Real.exp_pos _).le
  have he : l (mean K y) = moment K l y / mass K y := by
    rw [mean_eq_integral hK.2.1, map_smul, ← l.integral_comp_comm hi]
    simp [moment, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have := (div_le_iff₀ (mass_pos hK.2.1 hK.2.2.1 y)).mpr hle
  rw [← he] at this
  exact (not_lt_of_ge this) hc

set_option maxHeartbeats 800000 in
theorem weighted_square_pos {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (y b w : V n) (hw : w ≠ 0) :
    0 < ∫ x in K, Real.exp (x ⬝ᵥ y) * (w ⬝ᵥ (x - b)) ^ 2 := by
  have hn : ∀ x : V n, 0 ≤ Real.exp (x ⬝ᵥ y) * (w ⬝ᵥ (x - b)) ^ 2 :=
    fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hi := moment_integrable hK
    (show Continuous (fun x : V n => (w ⬝ᵥ (x - b)) ^ 2) by fun_prop) y
  by_contra hnot
  have hz : (∫ x in K, Real.exp (x ⬝ᵥ y) * (w ⬝ᵥ (x - b)) ^ 2) = 0 :=
    le_antisymm (not_lt.mp hnot) (integral_nonneg hn)
  have ha := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
  have hl : (fun x : V n => w ⬝ᵥ (x - b)) =ᵐ[volume.restrict K] (fun _ => 0) := by
    filter_upwards [ha] with x hx
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _))
  have he := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hl)
    isOpen_interior (by fun_prop) continuousOn_const
  obtain ⟨a, ha⟩ := hKi
  have hda : HasFDerivAt (fun x : V n => w ⬝ᵥ (x - b)) (dotL w) a := by
    simpa only [dotL_apply, dotProduct_sub] using ((dotL w).hasFDerivAt (x := a)).sub_const (w ⬝ᵥ b)
  have hevent : (fun x : V n => w ⬝ᵥ (x - b)) =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [isOpen_interior.mem_nhds ha] with x hx
    exact he hx
  have hd0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a).congr_of_eventuallyEq hevent
  have hzero := hda.unique hd0
  apply hw
  apply dotProduct_self_eq_zero.mp
  have hh := congrArg (fun L : V n →L[ℝ] ℝ => L w) hzero
  simpa using hh

set_option maxHeartbeats 800000 in
theorem covariance_posDef {n : ℕ} {K : Set (V n)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (y : V n) : (covariance K y).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [covariance, star_trivial]
    congr 1
    · congr 2
      funext x
      ring
    · ring
  · intro w hw
    have hp := weighted_square_pos hK hKi y (mean K y) w hw
    rw [covariance_quadratic hK hKi] at hp
    simpa only [star_trivial] using (pos_of_mul_pos_left hp (mass_pos hK hKi y).le)

set_option maxHeartbeats 800000 in
theorem injective_of_posDef_derivative {n : ℕ}
    (f : V n → V n) (M : V n → Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ y, HasFDerivAt f (matL (M y)) y) (hp : ∀ y, (M y).PosDef) :
    Function.Injective f := by
  intro a b hab
  by_contra hne
  let w := b - a
  have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ => a + t • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add a
  have hg (t : ℝ) : HasDerivAt (fun t : ℝ => w ⬝ᵥ f (a + t • w))
      (w ⬝ᵥ (M (a + t • w)).mulVec w) t := by
    simpa only [Function.comp_def, dotL_apply, matL_apply] using
      (dotL w).hasFDerivAt.comp_hasDerivAt t
        ((hd (a + t • w)).comp_hasDerivAt t (hline t))
  have hs := strictMono_of_hasDerivAt_pos hg (fun t => by
    simpa only [star_trivial] using (hp (a + t • w)).dotProduct_mulVec_pos hw)
  have hh := hs (show (0 : ℝ) < 1 by norm_num)
  have he : a + w = b := by dsimp [w]; abel
  simp only [zero_smul, add_zero, one_smul, he, hab, lt_self_iff_false] at hh

set_option maxHeartbeats 800000 in
theorem tilt {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)} (hK : IsSymmetricConvexBody K)
    {P : Set (Fin n → ℝ)} (hp : IsCompact P) (hpv : 0 < volume.real P) :
    ∃ (y b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      y ∈ P ∧ b ∈ K ∧ M.PosDef ∧ M.det * volume.real P ≤ volume.real K ∧
      ∀ w : Fin n → ℝ,
        (∫ x in K, Real.exp (x ⬝ᵥ y) * (w ⬝ᵥ (x-b))^2) =
        (w ⬝ᵥ (M.mulVec w)) * (∫ x in K, Real.exp (x ⬝ᵥ y)) := by
  have hd := mean_hasFDerivAt hK.2.1 hK.2.2.1
  have hpos := covariance_posDef hK.2.1 hK.2.2.1
  obtain ⟨y, hy, hdet⟩ := jacobian_small hK.2.1 hp hpv (mean K) (covariance K)
    (continuous_covariance hK.2.1 hK.2.2.1) hd
    (injective_of_posDef_derivative (mean K) (covariance K) hd hpos)
    (mean_mem hK) (fun y => (hpos y).det_pos.le)
  refine ⟨y, mean K y, covariance K y, hy, mean_mem hK y, hpos y, hdet, ?_⟩
  intro w
  simpa only [mass, moment, mul_one] using covariance_quadratic hK.2.1 hK.2.2.1 y w

end
end OMA.RBM.Lap

namespace OMA.RBM.Pack

open OMA.S_reverse_brunn_minkowski_constant
open MeasureTheory Set
open scoped BigOperators Pointwise

private def q {n : ℕ} (x : Fin n → ℝ) : ℝ := x ⬝ᵥ x

set_option maxHeartbeats 800000 in
private lemma q_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ q x := by
  unfold q dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

set_option maxHeartbeats 800000 in
private lemma q_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    q (c • x) = c ^ 2 * q x := by
  simp only [q, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
private lemma q_sub_le {n : ℕ} (x z : Fin n → ℝ) :
    q (x-z) ≤ 2 * q x + 2 * q z := by
  simp only [q, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + z i)]

set_option maxHeartbeats 800000 in
private lemma q_sub_symm {n : ℕ} (x z : Fin n → ℝ) : q (x-z) = q (z-x) := by
  simp only [q, sub_dotProduct, dotProduct_sub]
  ring

set_option maxHeartbeats 800000 in
private lemma scalar_bound {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 2 ≤ r) :
    Real.exp (-8 * (n : ℝ) / r) ≤
      (1 - 1/r)^n * Real.exp (-2 * (n : ℝ) / r) * (1 - 1/r^2) := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < 1/r := one_div_pos.mpr hr0
  have ht : 1/r ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num) hr)
  have hc : 0 < 1 - 1/r := by linarith
  have hh := Real.one_sub_inv_le_log_of_pos hc
  have hi : (1-1/r)⁻¹ ≤ 1 + 2/r := by
    apply (inv_le_iff_one_le_mul₀ hc).2
    have : (1/r) * (1/r) ≤ (1/r) * (1/2) := mul_le_mul_of_nonneg_left ht ht0.le
    simp only [div_eq_mul_inv] at this ⊢
    nlinarith
  have hl : -2/r ≤ Real.log (1-1/r) := by
    simp only [div_eq_mul_inv] at hi hh ⊢
    linarith
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he : Real.exp (-2/r) ≤ 1-1/r := by
    simpa only [Real.exp_log hc] using Real.exp_le_exp.mpr hl
  have hpow : Real.exp ((n : ℝ) * (-2/r)) ≤ (1-1/r)^n := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he n
  have hlast : Real.exp (-2/r) ≤ 1-1/r^2 := by
    apply he.trans
    have hi2 : 1/r^2 = (1/r)^2 := by ring
    rw [hi2]
    nlinarith
  calc
    Real.exp (-8 * (n : ℝ) / r) ≤
        Real.exp ((n : ℝ) * (-2/r) + (-2 * (n : ℝ)/r) + (-2/r)) := by
      apply Real.exp_le_exp.mpr
      have hnr : -8*(n : ℝ) ≤ -4*(n : ℝ)-2 := by linarith
      calc
        -8*(n : ℝ)/r ≤ (-4*(n : ℝ)-2)/r := (div_le_div_iff_of_pos_right hr0).2 hnr
        _ = (n : ℝ)*(-2/r) + (-2*(n : ℝ)/r) + (-2/r) := by ring
    _ = Real.exp ((n : ℝ) * (-2/r)) * Real.exp (-2 * (n : ℝ)/r) *
        Real.exp (-2/r) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ (1-1/r)^n * Real.exp (-2 * (n : ℝ)/r) * (1-1/r^2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
        hlast (Real.exp_pos _).le (mul_nonneg (pow_nonneg hc.le _) (Real.exp_pos _).le)

set_option maxHeartbeats 800000 in
private lemma finite_cover {α : Type*} (A : Set α) (d : α → α → ℝ)
    (hd : ∀ x z, d x z = d z x) (hzero : ∀ x, d x x = 0)
    (R C : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ s : Finset α, (↑s : Set α) ⊆ A →
      (↑s : Set α).Pairwise (fun x z => R < d x z) → (s.card : ℝ) ≤ C) :
    ∃ s : Finset α, (↑s : Set α) ⊆ A ∧ (s.card : ℝ) ≤ C ∧
      ∀ x ∈ A, ∃ z ∈ s, d x z ≤ R := by
  classical
  let P : Finset α → Prop := fun s => (↑s : Set α) ⊆ A ∧
    (↑s : Set α).Pairwise (fun x z => R < d x z)
  have hne : (Finset.card '' {s | P s}).Nonempty := ⟨0, ∅, by simp [P], rfl⟩
  have hbd : BddAbove (Finset.card '' {s | P s}) := by
    refine ⟨⌈C⌉₊, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact_mod_cast (hbound s hs.1 hs.2).trans (Nat.le_ceil C)
  obtain ⟨_, ⟨s, hs, rfl⟩, hmax⟩ := hbd.exists_isGreatest_of_nonempty hne
  refine ⟨s, hs.1, hbound s hs.1 hs.2, ?_⟩
  intro x hx
  by_contra H
  push Not at H
  have hxs : x ∉ s := by
    intro h
    have := H x h
    rw [hzero] at this
    linarith
  have hP : P (insert x s) := by
    refine ⟨by simpa using Set.insert_subset hx hs.1, ?_⟩
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨hs.2, ?_⟩
    intro z hz _
    exact ⟨H z hz, by rw [hd]; exact H z hz⟩
  have := hmax ⟨insert x s, hP, rfl⟩
  simp only [Finset.card_insert_of_notMem hxs] at this
  omega

set_option maxHeartbeats 800000 in
private lemma weighted_mass {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsSymmetricConvexBody K) (y : Fin n → ℝ) :
    0 < ∫ x in K, Real.exp (x ⬝ᵥ y) := by
  have hc : Continuous (fun x : Fin n → ℝ => Real.exp (x ⬝ᵥ y)) :=
    Real.continuous_exp.comp (continuous_id.dotProduct continuous_const)
  have hi : IntegrableOn (fun x => Real.exp (x ⬝ᵥ y)) K :=
    hc.continuousOn.integrableOn_compact hK.2.1
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le) hi]
  simpa [Function.support, Real.exp_ne_zero] using
    Measure.measure_pos_of_nonempty_interior volume hK.2.2.1

-- 二阶矩控制半径 r√n 的球外的加权质量。
set_option maxHeartbeats 800000 in
private lemma mass_core {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (y b : Fin n → ℝ) (v : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hm : (∫ x in K, Real.exp (x ⬝ᵥ y) * q (v (x-b))) ≤
      (n : ℝ) * (∫ x in K, Real.exp (x ⬝ᵥ y)))
    (hn : 1 ≤ n) {r : ℝ} (hr : 2 ≤ r) :
    let S := K ∩ {x | q (v (x-b)) ≤ r^2 * (n : ℝ)}
    (1-1/r^2) * (∫ x in K, Real.exp (x ⬝ᵥ y)) ≤
      ∫ x in S, Real.exp (x ⬝ᵥ y) := by
  dsimp only
  let S := K ∩ {x | q (v (x-b)) ≤ r^2 * (n : ℝ)}
  let w : (Fin n → ℝ) → ℝ := fun x => Real.exp (x ⬝ᵥ y)
  have hw : Continuous w := Real.continuous_exp.comp (continuous_id.dotProduct continuous_const)
  have hv : Continuous (fun x => v (x-b)) := v.toContinuousLinearEquiv.continuous.comp (continuous_id.sub continuous_const)
  have hq : Continuous (fun x => q (v (x-b))) := hv.dotProduct hv
  have hwi : IntegrableOn w K := hw.continuousOn.integrableOn_compact hK
  have hqi : IntegrableOn (fun x => w x * q (v (x-b))) K :=
    (hw.mul hq).continuousOn.integrableOn_compact hK
  have hS : MeasurableSet S := hK.measurableSet.inter (isClosed_le hq continuous_const).measurableSet
  have hsub : S ⊆ K := inter_subset_left
  have htail : r^2 * (n : ℝ) * (∫ x in K \ S, w x) ≤
      ∫ x in K \ S, w x * q (v (x-b)) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hwi.mono_set sdiff_subset).const_mul _) (hqi.mono_set sdiff_subset)
      (hK.measurableSet.diff hS)
    intro x hx
    have hxx : r^2 * (n : ℝ) < q (v (x-b)) := by
      by_contra h
      exact hx.2 ⟨hx.1, le_of_not_gt h⟩
    calc
      _ = w x * (r^2 * (n : ℝ)) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hxx.le (Real.exp_pos _).le
  have hm2 : (∫ x in K \ S, w x * q (v (x-b))) ≤ (n : ℝ) * (∫ x in K, w x) := by
    apply le_trans _ hm
    apply setIntegral_mono_set hqi
    · exact Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (q_nonneg _)
    · exact Filter.Eventually.of_forall fun _ hx => hx.1
  rw [setIntegral_sdiff hS hwi hsub] at htail
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r^2 := sq_pos_of_pos hr0
  have hcancel : r^2 * ((∫ x in K, w x) - ∫ x in S, w x) ≤ ∫ x in K, w x := by
    apply (mul_le_mul_iff_left₀ hn0).mp
    nlinarith [htail.trans hm2]
  have htail2 : (∫ x in K, w x) - ∫ x in S, w x ≤ (∫ x in K, w x) / r^2 := by
    apply (le_div_iff₀ hr2).2
    nlinarith [hcancel]
  change (1-1/r^2) * (∫ x in K, w x) ≤ ∫ x in S, w x
  simp only [div_eq_mul_inv] at htail2 ⊢
  linarith

set_option maxHeartbeats 800000 in
private lemma integral_affine {n : ℕ} (S : Set (Fin n → ℝ))
    (w : (Fin n → ℝ) → ℝ) (c : ℝ) (hc : 0 < c) (d : Fin n → ℝ) :
    (∫ x in (fun x => c • x + d) '' S, w x) =
      c^n * (∫ x in S, w (c • x + d)) := by
  have him : (fun x => c • x + d) '' S = (fun x => x+d) '' (c • S) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c • z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [him, (measurePreserving_add_right volume d).setIntegral_image_emb
    (MeasurableEquiv.addRight d).measurableEmbedding]
  have H := Measure.setIntegral_comp_smul_of_pos volume (fun x => w (x+d)) S hc
  have hn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [hn, smul_eq_mul] at H
  rw [H]
  field_simp [hc.ne']

set_option maxHeartbeats 800000 in
private lemma affine_disjoint {n : ℕ} (v : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (b a d : Fin n → ℝ) {r : ℝ} (hr : 2 ≤ r)
    (hsep : (4*r^2)^2 * (n : ℝ) < q (v (a-d)))
    (S : Set (Fin n → ℝ)) (hS : ∀ x ∈ S, q (v (x-b)) ≤ r^2 * (n : ℝ)) :
    Disjoint ((fun x => (1-1/r) • x + (1/r) • a) '' S)
      ((fun x => (1-1/r) • x + (1/r) • d) '' S) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
  have hr0 : r ≠ 0 := by linarith
  have had : a-d = (r-1) • ((z-b)-(x-b)) := by
    ext i
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp at hi
    nlinarith
  have hvad : v (a-d) = (r-1) • (v (z-b)-v (x-b)) := by rw [had, map_smul, map_sub]
  have hq := q_sub_le (v (z-b)) (v (x-b))
  have hxx := hS x hx
  have hzz := hS z hz
  have hbound : q (v (z-b)-v (x-b)) ≤ 4*r^2*(n : ℝ) := by linarith
  have hsquare : (r-1)^2 ≤ 4*r^2 := by nlinarith
  have hprod := mul_le_mul hbound hsquare (sq_nonneg (r-1))
    (show 0 ≤ 4*r^2*(n : ℝ) by positivity)
  rw [hvad, q_smul] at hsep
  nlinarith

set_option maxHeartbeats 800000 in
private lemma affine_mass {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK : IsSymmetricConvexBody K) (y : Fin n → ℝ)
    (hy : ∀ x ∈ K, x ⬝ᵥ y ≤ (n : ℝ))
    (S : Set (Fin n → ℝ)) (hSc : IsCompact S) (hSK : S ⊆ K)
    {r : ℝ} (hr : 2 ≤ r)
    (hcore : (1-1/r^2) * (∫ x in K, Real.exp (x ⬝ᵥ y)) ≤
      ∫ x in S, Real.exp (x ⬝ᵥ y))
    (a : Fin n → ℝ) (ha : a ∈ K) :
    Real.exp (-8*(n : ℝ)/r) * (∫ x in K, Real.exp (x ⬝ᵥ y)) ≤
      ∫ x in (fun x => (1-1/r) • x + (1/r) • a) '' S, Real.exp (x ⬝ᵥ y) := by
  have hr0 : 0 < r := by linarith
  have ht : 1/r ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hr
  have hc : 0 < 1-1/r := by linarith
  have hneg : -a ∈ K := by rw [← hK.2.2.2]; exact Set.neg_mem_neg.mpr ha
  have ha' : -(n : ℝ) ≤ a ⬝ᵥ y := by
    have := hy (-a) hneg
    rw [neg_dotProduct] at this
    linarith
  have hpoint : ∀ x ∈ S, Real.exp (-2*(n : ℝ)/r) * Real.exp (x ⬝ᵥ y) ≤
      Real.exp (((1-1/r) • x + (1/r) • a) ⬝ᵥ y) := by
    intro x hx
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hx' := hy x (hSK hx)
    have := mul_le_mul_of_nonneg_left (show (x ⬝ᵥ y) - (a ⬝ᵥ y) ≤ 2*(n : ℝ) by linarith)
      (show 0 ≤ 1/r by positivity)
    simp only [div_eq_mul_inv] at this ⊢
    nlinarith
  have hw : Continuous (fun x : Fin n → ℝ => Real.exp (x ⬝ᵥ y)) :=
    Real.continuous_exp.comp (continuous_id.dotProduct continuous_const)
  have hT : Continuous (fun x : Fin n → ℝ => (1-1/r) • x + (1/r) • a) := by
    fun_prop
  have hint : Real.exp (-2*(n : ℝ)/r) * (∫ x in S, Real.exp (x ⬝ᵥ y)) ≤
      ∫ x in S, Real.exp (((1-1/r) • x + (1/r) • a) ⬝ᵥ y) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      ((hw.continuousOn.integrableOn_compact hSc).const_mul _)
      ((hw.comp hT).continuousOn.integrableOn_compact hSc) hSc.measurableSet hpoint
  rw [integral_affine S _ _ hc]
  have hm0 : 0 ≤ ∫ x in K, Real.exp (x ⬝ᵥ y) := integral_nonneg fun _ => (Real.exp_pos _).le
  calc
    _ ≤ ((1-1/r)^n * Real.exp (-2*(n : ℝ)/r) * (1-1/r^2)) *
        (∫ x in K, Real.exp (x ⬝ᵥ y)) :=
      mul_le_mul_of_nonneg_right (scalar_bound hn hr) hm0
    _ = (1-1/r)^n * (Real.exp (-2*(n : ℝ)/r) *
        ((1-1/r^2) * (∫ x in K, Real.exp (x ⬝ᵥ y)))) := by ring
    _ ≤ (1-1/r)^n * (Real.exp (-2*(n : ℝ)/r) *
        (∫ x in S, Real.exp (x ⬝ᵥ y))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le) (pow_nonneg hc.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (pow_nonneg hc.le _)

-- 对每个分离点，将核心区域向该点收缩。所得集合两两不交，且各自保留可控比例的质量。
set_option maxHeartbeats 800000 in
private lemma separated_card {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK : IsSymmetricConvexBody K) (y b : Fin n → ℝ)
    (hy : ∀ x ∈ K, x ⬝ᵥ y ≤ (n : ℝ))
    (v : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hm : (∫ x in K, Real.exp (x ⬝ᵥ y) * q (v (x-b))) ≤
      (n : ℝ) * (∫ x in K, Real.exp (x ⬝ᵥ y)))
    {r : ℝ} (hr : 2 ≤ r) (s : Finset (Fin n → ℝ)) (hsK : (↑s : Set _) ⊆ K)
    (hsep : (↑s : Set _).Pairwise (fun a d => (4*r^2)^2*(n : ℝ) < q (v (a-d)))) :
    (s.card : ℝ) ≤ Real.exp (8*(n : ℝ)/r) := by
  classical
  let S := K ∩ {x | q (v (x-b)) ≤ r^2*(n : ℝ)}
  let T := fun a : Fin n → ℝ => (fun x => (1-1/r) • x + (1/r) • a) '' S
  let w : (Fin n → ℝ) → ℝ := fun x => Real.exp (x ⬝ᵥ y)
  let M := ∫ x in K, w x
  have hr0 : 0 < r := by linarith
  have ht0 : 0 ≤ 1/r := by positivity
  have ht : 1/r ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hr
  have hc : 0 ≤ 1-1/r := by linarith
  have hv : Continuous (fun x => v (x-b)) := v.toContinuousLinearEquiv.continuous.comp (continuous_id.sub continuous_const)
  have hSc : IsCompact S := hK.2.1.inter_right (isClosed_le (hv.dotProduct hv) continuous_const)
  have hSK : S ⊆ K := inter_subset_left
  have hTK : ∀ a ∈ K, T a ⊆ K := by
    intro a ha z hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hK.1 (hSK hx) ha hc ht0 (by ring)
  have hTc : ∀ a, IsCompact (T a) := fun a =>
    hSc.image (by fun_prop)
  have hw : Continuous w := Real.continuous_exp.comp (continuous_id.dotProduct continuous_const)
  have hwi : IntegrableOn w K := hw.continuousOn.integrableOn_compact hK.2.1
  have hmass := mass_core hK.2.1 y b v hm hn hr
  have hlow : ∀ a ∈ s, Real.exp (-8*(n : ℝ)/r) * M ≤ ∫ x in T a, w x := by
    intro a ha
    exact affine_mass hn hK y hy S hSc hSK hr hmass a (hsK ha)
  have hdis : (↑s : Set _).Pairwise (fun a d => Disjoint (T a) (T d)) := by
    intro a ha d hd had
    exact affine_disjoint v b a d hr (hsep ha hd had) S (fun x hx => hx.2)
  have hU : (⋃ a ∈ s, T a) ⊆ K := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨a, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨ha, hx⟩
    exact hTK a (hsK ha) hx
  have hsum : (s.card : ℝ) * (Real.exp (-8*(n : ℝ)/r) * M) ≤ M := by
    calc
      _ = ∑ a ∈ s, Real.exp (-8*(n : ℝ)/r) * M := by simp
      _ ≤ ∑ a ∈ s, ∫ x in T a, w x := Finset.sum_le_sum hlow
      _ = ∫ x in ⋃ a ∈ s, T a, w x :=
        (integral_biUnion_finset s (fun a _ => (hTc a).measurableSet) hdis
          (fun a ha => hwi.mono_set (hTK a (hsK ha)))).symm
      _ ≤ M := setIntegral_mono_set hwi
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun x hx => hU hx)
  have hM : 0 < M := weighted_mass hK y
  have hc : (s.card : ℝ) * Real.exp (-8*(n : ℝ)/r) ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hM).mp
    nlinarith [hsum]
  have he : Real.exp (-8*(n : ℝ)/r) * Real.exp (8*(n : ℝ)/r) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right hc (Real.exp_pos (8*(n : ℝ)/r)).le
  simpa only [mul_assoc, he, mul_one, one_mul] using hh

set_option maxHeartbeats 800000 in
theorem pack {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK : IsSymmetricConvexBody K) (y b : Fin n → ℝ)
    (hy : ∀ x ∈ K, x ⬝ᵥ y ≤ (n : ℝ)) (hb : b ∈ K)
    (v : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hm : (∫ x in K, Real.exp (x ⬝ᵥ y) * (v (x-b) ⬝ᵥ v (x-b))) ≤
      (n : ℝ) * (∫ x in K, Real.exp (x ⬝ᵥ y))) :
    let A := v '' K
    ∀ r : ℝ, 2 ≤ r → ∃ s : Finset (Fin n → ℝ),
      (s.card : ℝ) ≤ Real.exp (8 * (n : ℝ) / r) ∧
      ∀ x ∈ A, ∃ z ∈ s, (x-z) ⬝ᵥ (x-z) ≤ (4*r^2)^2*(n : ℝ) := by
  classical
  dsimp only
  intro r hr
  obtain ⟨s, hsK, hcard, hcover⟩ := finite_cover K (fun x z => q (v (x-z)))
    (fun x z => by simpa only [map_sub] using q_sub_symm (v x) (v z))
    (fun x => by simp [q]) ((4*r^2)^2*(n : ℝ)) (Real.exp (8*(n : ℝ)/r))
    (by positivity) (fun s hs hsep => separated_card hn hK y b hy v hm hr s hs hsep)
  refine ⟨s.image v, ?_, ?_⟩
  · have hh : ((s.image v).card : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.card_image_le
    exact hh.trans hcard
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hdist⟩ := hcover x hx
    exact ⟨v z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, by simpa only [map_sub, q] using hdist⟩

end OMA.RBM.Pack

namespace OMA.RBM.Dual

open OMA.S_reverse_brunn_minkowski_constant
open MeasureTheory Set Pointwise

private lemma dot_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma quadratic_min {L q : ℝ} (hL : 0 ≤ L)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ s ^ 2 * L - 2 * s * q) : q ≤ 0 := by
  by_contra hq
  have hq : 0 < q := lt_of_not_ge hq
  let s := q / (L + q + 1)
  have hd : 0 < L + q + 1 := by positivity
  have hs : 0 < s := div_pos hq hd
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  have he : s * (L + q + 1) = q := div_mul_cancel₀ q hd.ne'
  have hsq : s * L < q := by nlinarith [mul_pos hs hq]
  have hbad := h s hs.le hs1
  nlinarith [mul_pos hs (sub_pos.mpr hsq)]

private lemma nearest_support {n : ℕ} {K : Set (Fin n → ℝ)}
    (hc : Convex ℝ K) (hk : IsCompact K) (hne : K.Nonempty) (x : Fin n → ℝ) :
    ∃ a ∈ K, ∀ u ∈ K, (u - a) ⬝ᵥ (x - a) ≤ 0 := by
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hne
    (f := fun a => (x - a) ⬝ᵥ (x - a)) (by
      unfold dotProduct
      fun_prop)
  refine ⟨a, ha, fun u hu => ?_⟩
  apply quadratic_min (dot_nonneg (u - a))
  intro s hs hs1
  have hm : (x - a) ⬝ᵥ (x - a) ≤
      (x - ((1 - s) • a + s • u)) ⬝ᵥ (x - ((1 - s) • a + s • u)) :=
    hmin (hc ha hu (sub_nonneg.mpr hs1) hs (by ring))
  have he : (1 - s) • a + s • u = a + s • (u - a) := by module
  rw [he] at hm
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at hm ⊢
  simp only [dotProduct_comm u a, dotProduct_comm x a, dotProduct_comm x u] at hm ⊢
  nlinarith

/-- 点积形式的投影分解，避免转换欧氏范数模型。 -/
lemma decomposition {n : ℕ} {A : Set (Fin n → ℝ)}
    (hc : Convex ℝ A) (hk : IsCompact A) (hne : A.Nonempty)
    {c : ℝ} (hcpos : 0 < c) {x : Fin n → ℝ} (hx : x ⬝ᵥ x ≤ (n : ℝ)) :
    ∃ a ∈ A, ∀ u ∈ A, u ⬝ᵥ (x - c⁻¹ • a) ≤ c * (n : ℝ) := by
  obtain ⟨b, hb, hproj⟩ := nearest_support (hc.smul c⁻¹)
    (hk.smul c⁻¹) (hne.smul_set (a := c⁻¹)) x
  obtain ⟨a, ha, rfl⟩ := hb
  refine ⟨a, ha, fun u hu => ?_⟩
  have hp := hproj (c⁻¹ • u) (smul_mem_smul_set hu)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn2 := dot_nonneg (x - (2 : ℝ) • (c⁻¹ • a))
  have hh : (c⁻¹ • a) ⬝ᵥ (x - c⁻¹ • a) ≤ (n : ℝ) := by
    simp only [dotProduct_sub, sub_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at hn2 ⊢
    rw [dotProduct_comm x a] at hn2
    nlinarith
  have hbound : (c⁻¹ • u) ⬝ᵥ (x - c⁻¹ • a) ≤ (n : ℝ) := by
    rw [sub_dotProduct] at hp
    linarith
  rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_div] at hbound
  exact (div_le_iff₀ hcpos).1 hbound |>.trans_eq (mul_comm _ _)

private def Cover {n : ℕ} (A : Set (Fin n → ℝ)) (t : ℝ) : Prop :=
  ∃ s : Finset (Fin n → ℝ), (s.card : ℝ) ≤ Real.exp (16 * (n : ℝ) / t) ∧
    ∀ x : Fin n → ℝ, x ⬝ᵥ x ≤ (n : ℝ) →
      ∃ z ∈ s, ∀ a ∈ A, a ⬝ᵥ (x - z) ≤ 128 * t ^ 2 * (n : ℝ)

-- 在尺度 t 上用最近点分解，再用尺度 2t 上的覆盖处理余项。
private lemma cover_step {n : ℕ} {A : Set (Fin n → ℝ)}
    (hc : Convex ℝ A) (hk : IsCompact A) (hne : A.Nonempty)
    {t : ℝ} (ht : 2 ≤ t)
    (hnet : ∃ s : Finset (Fin n → ℝ), (s.card : ℝ) ≤ Real.exp (8 * (n : ℝ) / t) ∧
      ∀ x ∈ A, ∃ z ∈ s, (x - z) ⬝ᵥ (x - z) ≤ (4 * t ^ 2) ^ 2 * (n : ℝ))
    (hnext : Cover A (2 * t)) : Cover A t := by
  classical
  have htpos : 0 < t := by linarith
  have hcpos : 0 < 64 * t ^ 2 := by positivity
  obtain ⟨s, hs, hscov⟩ := hnet
  obtain ⟨q, hq, hqcov⟩ := hnext
  let f : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p => (64 * t ^ 2)⁻¹ • p.1 + (1 / 16 : ℝ) • p.2
  refine ⟨(s ×ˢ q).image f, ?_, ?_⟩
  · calc
      (((s ×ˢ q).image f).card : ℝ) ≤ ((s ×ˢ q).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      _ = (s.card : ℝ) * (q.card : ℝ) := by simp
      _ ≤ Real.exp (8 * (n : ℝ) / t) * Real.exp (16 * (n : ℝ) / (2 * t)) :=
        mul_le_mul hs hq (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (16 * (n : ℝ) / t) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [htpos.ne']
        <;> ring
  · intro x hx
    obtain ⟨a, ha, hdec⟩ := decomposition hc hk hne hcpos hx
    obtain ⟨z, hz, hdist⟩ := hscov a ha
    let v : Fin n → ℝ := (16 : ℝ) • ((64 * t ^ 2)⁻¹ • (a - z))
    have hv : v ⬝ᵥ v ≤ (n : ℝ) := by
      have he : (16 * (64 * t ^ 2)⁻¹) ^ 2 * (4 * t ^ 2) ^ 2 = (1 : ℝ) := by
        field_simp [htpos.ne']
        <;> ring
      calc
        v ⬝ᵥ v = (16 * (64 * t ^ 2)⁻¹) ^ 2 * ((a - z) ⬝ᵥ (a - z)) := by
          simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        _ ≤ (16 * (64 * t ^ 2)⁻¹) ^ 2 * ((4 * t ^ 2) ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist (sq_nonneg _)
        _ = (n : ℝ) := by rw [← mul_assoc, he, one_mul]
    obtain ⟨w, hw, hwcov⟩ := hqcov v hv
    refine ⟨f (z, w), Finset.mem_image.mpr ⟨(z, w), Finset.mem_product.mpr ⟨hz, hw⟩, rfl⟩,
      fun u hu => ?_⟩
    have he : x - f (z, w) =
        (x - (64 * t ^ 2)⁻¹ • a) + (1 / 16 : ℝ) • (v - w) := by
      dsimp [f, v]
      module
    rw [he, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 := hdec u hu
    have h2 := hwcov u hu
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonneg (sq_nonneg t) hn]

/-- 有限层反向递推；有界性给出最外层的单点覆盖。 -/
lemma finite_cover {n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ℝ)}
    (hA : IsSymmetricConvexBody A)
    (h : ∀ r : ℝ, 2 ≤ r → ∃ s : Finset (Fin n → ℝ),
      (s.card : ℝ) ≤ Real.exp (8 * (n : ℝ) / r) ∧
      ∀ x ∈ A, ∃ z ∈ s, (x - z) ⬝ᵥ (x - z) ≤ (4*r^2)^2 * (n : ℝ)) :
    ∃ s : Finset (Fin n → ℝ), (s.card : ℝ) ≤ Real.exp (8 * (n : ℝ)) ∧
      ∀ x : Fin n → ℝ, x ⬝ᵥ x ≤ (n : ℝ) →
        ∃ z ∈ s, ∀ a ∈ A, a ⬝ᵥ (x - z) ≤ 512 * (n : ℝ) := by
  classical
  have hne : A.Nonempty := hA.2.2.1.mono interior_subset
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨b, hb, hmax⟩ := hA.2.1.exists_isMaxOn hne
    (f := fun a => a ⬝ᵥ a) (by unfold dotProduct; fun_prop)
  obtain ⟨K, _, hK⟩ := exists_nat_pow_near
    (show (1 : ℝ) ≤ max 1 (b ⬝ᵥ b + (n : ℝ)) from le_max_left _ _)
    (show (1 : ℝ) < 2 by norm_num)
  let T := K + 1
  have hlarge : b ⬝ᵥ b + (n : ℝ) < (2 : ℝ) ^ T :=
    (le_max_right _ _).trans_lt hK
  have ht : ∀ k : ℕ, (2 : ℝ) ≤ 2 * 2 ^ k := by
    intro k
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)]
  have hbase : Cover A (2 * 2 ^ T) := by
    refine ⟨{0}, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    · intro x hx
      refine ⟨0, Finset.mem_singleton_self _, fun a ha => ?_⟩
      rw [sub_zero]
      have hneg := dot_nonneg (a - x)
      simp only [sub_dotProduct, dotProduct_sub] at hneg
      rw [dotProduct_comm x a] at hneg
      have hbnd : a ⬝ᵥ a ≤ b ⬝ᵥ b := hmax ha
      have hp : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
      have hpn : (2 : ℝ) ^ T ≤ (2 ^ T) ^ 2 * (n : ℝ) := by
        calc
          (2 : ℝ) ^ T ≤ (2 ^ T) ^ 2 := by nlinarith
          _ ≤ (2 ^ T) ^ 2 * (n : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hnreal
      nlinarith
  have hall : ∀ k ≤ T, Cover A (2 * 2 ^ k) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact hbase
    | of_succ k hk ih =>
      apply cover_step hA.1 hA.2.1 hne (ht k) (h _ (ht k))
      convert ih using 1 <;> simp [pow_succ] <;> ring
  obtain ⟨s, hs, hcov⟩ := hall 0 (Nat.zero_le T)
  refine ⟨s, ?_, ?_⟩
  · convert hs using 1
    congr 1
    ring
  · norm_num only [pow_zero, mul_one] at hcov
    exact hcov

theorem dual {n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ℝ)}
    (hA : IsSymmetricConvexBody A)
    (hp : IsCompact {y : Fin n → ℝ | ∀ x ∈ A, x ⬝ᵥ y ≤ (n : ℝ)})
    (h : ∀ r : ℝ, 2 ≤ r → ∃ s : Finset (Fin n → ℝ),
      (s.card : ℝ) ≤ Real.exp (8 * (n : ℝ) / r) ∧
      ∀ x ∈ A, ∃ z ∈ s, (x - z) ⬝ᵥ (x - z) ≤ (4*r^2)^2 * (n : ℝ)) :
    Real.exp (-100 * (n : ℝ)) ≤
      volume.real {y : Fin n → ℝ | ∀ x ∈ A, x ⬝ᵥ y ≤ (n : ℝ)} := by
  classical
  let P : Set (Fin n → ℝ) := {y | ∀ x ∈ A, x ⬝ᵥ y ≤ (n : ℝ)}
  let Q : Set (Fin n → ℝ) := Icc 0 1
  obtain ⟨s, hs, hcov⟩ := finite_cover hn hA h
  let F : (Fin n → ℝ) → Set (Fin n → ℝ) := fun z =>
    (fun y => z + y) '' ((512 : ℝ) • P)
  have hcompact : IsCompact (⋃ z ∈ s, F z) := by
    apply s.isCompact_biUnion
    intro z hz
    exact (hp.smul (512 : ℝ)).image (by fun_prop)
  have hsub : Q ⊆ ⋃ z ∈ s, F z := by
    intro x hx
    have hx' : x ⬝ᵥ x ≤ (n : ℝ) := by
      calc
        x ⬝ᵥ x = ∑ i : Fin n, x i * x i := rfl
        _ ≤ ∑ i : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have h0 : 0 ≤ x i := hx.1 i
          have h1 : x i ≤ 1 := hx.2 i
          nlinarith
        _ = (n : ℝ) := by simp
    obtain ⟨z, hz, hzx⟩ := hcov x hx'
    refine mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, ?_⟩⟩
    refine ⟨x - z, ?_, by abel⟩
    refine ⟨(1 / 512 : ℝ) • (x - z), ?_, ?_⟩
    · intro a ha
      have hh := hzx a ha
      simp only [dotProduct_smul, smul_eq_mul]
      linarith
    · module
  have hvolQ : volume.real Q = 1 := by
    simp [Q, Measure.real, Real.volume_Icc_pi, ENNReal.toReal_prod]
  have hvolF : ∀ z, volume.real (F z) = (512 : ℝ) ^ n * volume.real P := by
    intro z
    change (volume ((fun y => z + y) '' ((512 : ℝ) • P))).toReal = _
    rw [image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume (by norm_num)]
    simp [Module.finrank_pi, ENNReal.toReal_mul, ENNReal.toReal_ofReal, Measure.real]
  have hvol : 1 ≤ (s.card : ℝ) * ((512 : ℝ) ^ n * volume.real P) := by
    calc
      1 = volume.real Q := hvolQ.symm
      _ ≤ volume.real (⋃ z ∈ s, F z) := measureReal_mono hsub hcompact.measure_lt_top.ne
      _ ≤ ∑ z ∈ s, volume.real (F z) := measureReal_biUnion_finset_le s F
      _ = (s.card : ℝ) * ((512 : ℝ) ^ n * volume.real P) := by simp [hvolF]
  have h512 : (512 : ℝ) ≤ Real.exp 9 := by
    have hh : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hh' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hh 9
    norm_num [← Real.exp_nat_mul] at hh'
    exact hh'
  have hpow : (512 : ℝ) ^ n ≤ Real.exp (9 * (n : ℝ)) := by
    simpa [← Real.exp_nat_mul, mul_comm] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 512) h512 n)
  have hmain : 1 ≤ Real.exp (17 * (n : ℝ)) * volume.real P := by
    calc
      1 ≤ (s.card : ℝ) * ((512 : ℝ) ^ n * volume.real P) := hvol
      _ ≤ Real.exp (8 * (n : ℝ)) * (Real.exp (9 * (n : ℝ)) * volume.real P) := by
        gcongr
      _ = Real.exp (17 * (n : ℝ)) * volume.real P := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hexp : Real.exp (-100 * (n : ℝ)) * Real.exp (17 * (n : ℝ)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  calc
    Real.exp (-100 * (n : ℝ)) ≤
        Real.exp (-100 * (n : ℝ)) * (Real.exp (17 * (n : ℝ)) * volume.real P) := by
      exact le_mul_of_one_le_right (Real.exp_pos _).le hmain
    _ = (Real.exp (-100 * (n : ℝ)) * Real.exp (17 * (n : ℝ))) * volume.real P := by ring
    _ ≤ volume.real P := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (measureReal_nonneg : 0 ≤ volume.real P)

end OMA.RBM.Dual

namespace OMA.RBM.Position

open MeasureTheory Set Matrix Real OMA.S_reverse_brunn_minkowski_constant
open scoped Pointwise MatrixOrder Topology

noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ} {K : Set (V n)}

def pol (K : Set (V n)) : Set (V n) := {y | ∀ x ∈ K, x ⬝ᵥ y ≤ (n : ℝ)}

lemma body_image (hK : IsSymmetricConvexBody K) (v : V n ≃ₗ[ℝ] V n) :
    IsSymmetricConvexBody (v '' K) := by
  refine ⟨hK.1.linear_image v.toLinearMap, hK.2.1.image v.toContinuousLinearEquiv.continuous, ?_, ?_⟩
  · let e := v.toContinuousLinearEquiv.toHomeomorph
    change (interior (e '' K)).Nonempty
    rw [← e.image_interior]
    exact hK.2.2.1.image _
  · rw [← Set.image_neg_eq_neg, image_image]
    have he : (fun x => -(v x)) = v ∘ Neg.neg := funext fun x => (map_neg v x).symm
    rw [he]
    change (fun x => v (-x)) '' K = _
    rw [← image_image v (fun x => -x) K, Set.image_neg_eq_neg, hK.2.2.2]

lemma pol_compact (hK : IsSymmetricConvexBody K) : IsCompact (pol K) := by
  have hc : IsClosed (pol K) := by
    have he : pol K = ⋂ x ∈ K, {y | x ⬝ᵥ y ≤ (n : ℝ)} := by ext; simp [pol]
    rw [he]
    exact isClosed_biInter fun x _ => isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  obtain ⟨a, ha⟩ := hK.2.2.1
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  have hpos : 0 < r / 2 := by positivity
  refine (isCompact_closedBall (0 : V n) ((n : ℝ) / (r / 2))).of_isClosed_subset hc ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hb (z : ℝ) (hz : |z| < r) : z * y i ≤ n := by
    have hmem (w : ℝ) (hw : |w| < r) : a + Pi.single i w ∈ K := by
      apply hrK
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs]
      exact hw
    have h₁ := hy _ (hmem z hz)
    have h₂ := hy (-(a + Pi.single i (-z))) (by
      rw [← hK.2.2.2, Set.neg_mem_neg]
      exact hmem _ (by rwa [abs_neg]))
    rw [add_dotProduct, single_dotProduct] at h₁
    rw [neg_dotProduct, add_dotProduct, single_dotProduct] at h₂
    linarith
  rw [Real.norm_eq_abs, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul]
  have hlt : |r / 2| < r := by rw [abs_of_pos hpos]; linarith
  exact abs_le.mpr ⟨by linarith [hb (-(r/2)) (by rwa [abs_neg])], by linarith [hb (r/2) hlt]⟩

lemma pol_pos (hK : IsSymmetricConvexBody K) : 0 < volume.real (pol K) := by
  obtain ⟨R, hR, hRK⟩ := hK.2.1.isBounded.exists_pos_norm_le
  apply ENNReal.toReal_pos _ (pol_compact hK).measure_lt_top.ne
  apply ne_of_gt
  apply Measure.measure_pos_of_mem_nhds volume (x := (0 : V n))
  refine Metric.mem_nhds_iff.mpr ⟨R⁻¹, by positivity, ?_⟩
  intro y hy x hx
  rw [Metric.mem_ball, dist_zero_right] at hy
  calc
    x ⬝ᵥ y ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hx' := (norm_le_pi_norm x i).trans (hRK x hx)
      have hy' := (norm_le_pi_norm y i).trans hy.le
      rw [Real.norm_eq_abs] at hx' hy'
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        simpa [hR.ne'] using mul_le_mul hx' hy' (abs_nonneg _) hR.le)
    _ = n := by simp

lemma vol_image (u : V n →ₗ[ℝ] V n) (S : Set (V n)) :
    volume.real (u '' S) = |u.det| * volume.real S := by
  rw [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

lemma vol_pol (hK : IsSymmetricConvexBody K) (v : V n ≃ₗ[ℝ] V n) :
    |LinearMap.det v.toLinearMap| * volume.real (pol (v '' K)) ≤ volume.real (pol K) := by
  let B := LinearMap.toMatrix' v.toLinearMap
  have hsub : Bᵀ.toLin' '' pol (v '' K) ⊆ pol K := by
    rintro _ ⟨z, hz, rfl⟩ x hx
    rw [Matrix.toLin'_apply, dotProduct_transpose_mulVec, dotProduct_comm]
    simpa [B, LinearMap.toMatrix'_mulVec] using hz (v x) (mem_image_of_mem v hx)
  have h := measureReal_mono (μ := volume) hsub (pol_compact hK).measure_lt_top.ne
  rwa [vol_image, LinearMap.det_toLin', det_transpose, show B.det = _ from
    LinearMap.det_toMatrix' v.toLinearMap] at h

/-- 把协方差矩阵化为单位矩阵。 -/
lemma whiten (hK : IsSymmetricConvexBody K) (y b : V n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hm : ∀ w : V n, (∫ x in K, exp (x ⬝ᵥ y) * (w ⬝ᵥ (x-b))^2) =
      (w ⬝ᵥ (M.mulVec w)) * (∫ x in K, exp (x ⬝ᵥ y))) :
    ∃ v : V n ≃ₗ[ℝ] V n, |LinearMap.det v.toLinearMap| ^ 2 * M.det = 1 ∧
      (∫ x in K, exp (x ⬝ᵥ y) * (v (x-b) ⬝ᵥ v (x-b))) ≤
        (n : ℝ) * (∫ x in K, exp (x ⬝ᵥ y)) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
  have hd : M.det = B.det * B.det := by rw [hB, det_mul, det_transpose]
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr fun h => by
    have := hM.det_pos
    rw [hd, h, zero_mul] at this
    exact lt_irrefl _ this
  let W := B⁻¹
  have hW : W.det * B.det = 1 := det_nonsing_inv_mul_det B hu
  have hV : IsUnit (LinearMap.det (Wᵀ.toLin')) := by
    rw [LinearMap.det_toLin', det_transpose]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hW)
  let v := LinearMap.equivOfIsUnitDet hV
  refine ⟨v, ?_, ?_⟩
  · change |LinearMap.det ((LinearMap.equivOfIsUnitDet hV) : V n →ₗ[ℝ] V n)| ^ 2 * M.det = 1
    rw [LinearMap.coe_equivOfIsUnitDet, LinearMap.det_toLin', det_transpose, sq_abs, hd,
      ← sq, ← mul_pow, hW, one_pow]
  let w (i : Fin n) := W *ᵥ Pi.single i 1
  have hw (i : Fin n) : w i ⬝ᵥ M *ᵥ w i = 1 := by
    have hw' : B *ᵥ w i = Pi.single i 1 := by
      unfold w
      rw [mulVec_mulVec, show B * W = 1 from mul_nonsing_inv B hu,
        one_mulVec]
    rw [hB, ← mulVec_mulVec, dotProduct_transpose_mulVec, hw', single_dotProduct]
    simp
  have hv (i : Fin n) (x : V n) : v x i = w i ⬝ᵥ x := by
    change LinearMap.equivOfIsUnitDet hV x i = _
    rw [LinearMap.equivOfIsUnitDet_apply, Matrix.toLin'_apply]
    simp [w, Matrix.mulVec, dotProduct]
  let f (i : Fin n) (x : V n) := exp (x ⬝ᵥ y) * (w i ⬝ᵥ (x-b))^2
  have hi (i : Fin n) : IntegrableOn (f i) K :=
    (show Continuous (f i) by unfold f dotProduct; fun_prop).continuousOn.integrableOn_compact hK.2.1
  have he : (fun x => exp (x ⬝ᵥ y) * (v (x-b) ⬝ᵥ v (x-b))) = fun x => ∑ i, f i x := by
    funext x
    simp only [dotProduct, Finset.mul_sum, hv, f, sq]
  rw [he, integral_finsetSum _ (fun i _ => hi i)]
  simp only [f, hm, hw, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, le_refl]

end
end OMA.RBM.Position

namespace OMA.RBM.Gauss

open MeasureTheory Set Real OMA.S_reverse_brunn_minkowski_constant
open scoped Pointwise

noncomputable section

abbrev X (n : ℕ) := Fin n → ℝ
variable {n : ℕ} {K L : Set (X n)}

def gauss (x : X n) := exp (-(x ⬝ᵥ x))

lemma integral_gauss : (∫ x : X n, gauss x) = (√π) ^ n := by
  have he : gauss (n := n) = fun x => ∏ i, exp (-(1:ℝ) * x i ^ 2) := by
    ext x
    simp [gauss, dotProduct, ← Real.exp_sum, sq]
  rw [he, integral_fintype_prod_volume_eq_pow (fun x : ℝ => exp (-(1:ℝ) * x ^ 2)),
    integral_gaussian, div_one, Fintype.card_fin]

/-- 在每个覆盖球上取对应高斯函数的下界。 -/
lemma covered {S : Set (X n)} (hc : IsCompact S) {R : ℝ} (hR : 0 < R)
    {ι : Type*} (t : Finset ι) (z : ι → X n)
    (ht : (t.card : ℝ) ≤ exp (8 * (n : ℝ)))
    (h : ∀ x ∈ S, ∃ i ∈ t, (x - z i) ⬝ᵥ (x - z i) ≤ R ^ 2 * n) :
    volume.real S ≤ (exp 9 * √π * R) ^ n := by
  let f (i : ι) (x : X n) := gauss (R⁻¹ • (x - z i))
  have hi (i : ι) : (∫ x, f i x) = R ^ n * (√π) ^ n := by
    unfold f
    rw [integral_sub_right_eq_self (fun x : X n => gauss (R⁻¹ • x)) (z i),
      Measure.integral_comp_inv_smul_of_nonneg volume gauss hR.le, integral_gauss]
    simp [X]
  have hf (i : ι) : Integrable (f i) := by
    by_contra hbad
    have hh := hi i
    rw [integral_undef hbad] at hh
    exact (by positivity : 0 < R ^ n * (√π) ^ n).ne hh
  have hp (i : ι) (x : X n) : 0 ≤ f i x := (Real.exp_pos _).le
  let g (x : X n) := ∑ i ∈ t, f i x
  have hg : Integrable g := integrable_finsetSum _ fun i _ => hf i
  have hg' : 0 ≤ᵐ[volume] g := ae_of_all _ fun x => Finset.sum_nonneg fun i _ => hp i x
  have hmin (x) (hx : x ∈ S) : exp (-(n : ℝ)) ≤ g x := by
    obtain ⟨i, hi', hx'⟩ := h x hx
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => f j x) (fun j _ => hp j x) hi')
    unfold f gauss
    rw [Real.exp_le_exp, neg_le_neg_iff, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact hx'
  have hu := (setIntegral_ge_of_const_le_real hc.measurableSet hc.measure_lt_top.ne hmin
    hg.integrableOn).trans (setIntegral_le_integral hg hg')
  unfold g at hu
  rw [integral_finsetSum _ (fun i _ => hf i)] at hu
  simp only [hi, Finset.sum_const, nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (exp_pos (-(n : ℝ)))
  refine hu.trans ((mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ R ^ n * (√π) ^ n)).trans ?_)
  have hh : exp (8*(n:ℝ)) = exp (-(n:ℝ)) * exp 9 ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hh, mul_pow, mul_pow]
  exact le_of_eq (by ring)

def vr (K : Set (X n)) := volume.real K ^ ((1:ℝ) / n)

def Placed (K : Set (X n)) (v : X n ≃ₗ[ℝ] X n) (a : ℝ) (s : Finset (X n)) : Prop :=
  |LinearMap.det v.toLinearMap| = 1 ∧ 0 < a ∧ a ≤ exp 100 * vr K ∧
  (s.card : ℝ) ≤ exp (4 * n) ∧ ∀ x ∈ K, ∃ z ∈ s,
    (v x - a • z) ⬝ᵥ (v x - a • z) ≤ (16*a)^2 * (n : ℝ)

lemma normalize (hn : 1 ≤ n) (v : X n ≃ₗ[ℝ] X n)
    (hd : exp (-100 * (n : ℝ)) ≤ |LinearMap.det v.toLinearMap| * volume.real K)
    (s : Finset (X n)) (hs : (s.card : ℝ) ≤ exp (8 * (n : ℝ) / 2))
    (hc : ∀ x ∈ v '' K, ∃ z ∈ s, (x-z) ⬝ᵥ (x-z) ≤ (4*(2:ℝ)^2)^2 * n) :
    ∃ u a s, Placed K u a s := by
  let d := |LinearMap.det v.toLinearMap|
  have hd0 : 0 < d := abs_pos.mpr v.isUnit_det'.ne_zero
  let a := d⁻¹ ^ ((n:ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have han : a ^ n = d⁻¹ := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hdet : |LinearMap.det (a • v.toLinearMap)| = 1 := by
    rw [LinearMap.det_smul, abs_mul, abs_of_pos (pow_pos ha _)]
    simp only [X, Module.finrank_pi, Fintype.card_fin]
    exact (congrArg (· * d) han).trans (inv_mul_cancel₀ hd0.ne')
  have hu : IsUnit (LinearMap.det (a • v.toLinearMap)) :=
    isUnit_iff_ne_zero.mpr (abs_pos.mp (hdet.symm ▸ zero_lt_one : 0 < |LinearMap.det (a • v.toLinearMap)|))
  let u := LinearMap.equivOfIsUnitDet hu
  refine ⟨u, a, s, ?_, ha, ?_, ?_, ?_⟩
  · change |LinearMap.det ((LinearMap.equivOfIsUnitDet hu) : X n →ₗ[ℝ] X n)| = 1
    rwa [LinearMap.coe_equivOfIsUnitDet]
  · unfold vr
    apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by positivity)
    rw [han, mul_pow, one_div, Real.rpow_inv_natCast_pow measureReal_nonneg (by omega),
      ← Real.exp_nat_mul, inv_le_iff_one_le_mul₀ hd0]
    calc
      (1:ℝ) = exp ((n:ℝ) * 100) * exp (-100 * (n:ℝ)) := by
        rw [← exp_add, show (n:ℝ) * 100 + -100 * n = 0 by ring, exp_zero]
      _ ≤ exp ((n:ℝ) * 100) * (d * volume.real K) := mul_le_mul_of_nonneg_left hd (exp_pos _).le
      _ = _ := by ring
  · exact hs.trans (by rw [show 8 * (n:ℝ) / 2 = 4 * n by ring])
  · intro x hx
    obtain ⟨z, hz, hz'⟩ := hc _ (mem_image_of_mem v hx)
    refine ⟨z, hz, ?_⟩
    have he : u x = a • v x := LinearMap.equivOfIsUnitDet_apply hu x
    rw [he, ← smul_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, ← sq]
    refine (mul_le_mul_of_nonneg_left hz' (sq_nonneg a)).trans_eq ?_
    ring

lemma add_bound {v w : X n ≃ₗ[ℝ] X n} {a b : ℝ} {s t : Finset (X n)}
    (hK : IsSymmetricConvexBody K) (hL : IsSymmetricConvexBody L)
    (hv : Placed K v a s) (hw : Placed L w b t) :
    ∃ u : X n ≃ₗ[ℝ] X n, |LinearMap.det u.toLinearMap| = 1 ∧
      volume.real (u '' K + L) ≤ ((exp 9 * √π * 32 * exp 100) * (vr K + vr L)) ^ n := by
  rcases hv with ⟨hdv, ha, ha', hs, hc⟩
  rcases hw with ⟨hdw, hb, hb', ht, hd⟩
  let u := v.trans w.symm
  have hu : |LinearMap.det u.toLinearMap| = 1 := by
    change |LinearMap.det (w.symm.toLinearMap.comp v.toLinearMap)| = 1
    rw [LinearMap.det_comp, abs_mul, hdv, LinearEquiv.det_coe_symm, abs_inv, hdw, inv_one, one_mul]
  refine ⟨u, hu, ?_⟩
  have he : w.toLinearMap '' (u '' K + L) = v '' K + w '' L := by
    rw [Set.image_add, image_image, show (fun x => w.toLinearMap (u x)) = v from
      funext fun x => w.apply_symm_apply (v x)]
    rfl
  have hvol : volume.real (u '' K + L) = volume.real (v '' K + w '' L) := by
    rw [← he, measureReal_def, measureReal_def, Measure.addHaar_image_linearMap, hdw,
      ENNReal.ofReal_one, one_mul]
  rw [hvol]
  have hcpt : IsCompact (v '' K + w '' L) :=
    (hK.2.1.image v.toContinuousLinearEquiv.continuous).add
      (hL.2.1.image w.toContinuousLinearEquiv.continuous)
  have hst : ((s ×ˢ t).card : ℝ) ≤ exp (8 * n) := by
    rw [Finset.card_product, Nat.cast_mul]
    refine (mul_le_mul hs ht (by positivity) (by positivity)).trans ?_
    rw [← exp_add, show 4*(n:ℝ) + 4*n = 8*n by ring]
  refine (covered hcpt (show 0 < 32 * (a+b) by positivity) (s ×ˢ t)
    (fun p => a • p.1 + b • p.2) hst ?_).trans ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨i, hi, hi'⟩ := hc x hx
    obtain ⟨j, hj, hj'⟩ := hd y hy
    refine ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, ?_⟩
    let p := v x - a • i
    let q := w y - b • j
    change (v x + w y - (a • i + b • j)) ⬝ᵥ (v x + w y - (a • i + b • j)) ≤ _
    rw [show v x + w y - (a • i + b • j) = p + q by unfold p q; abel]
    have hsub : 0 ≤ (p-q) ⬝ᵥ (p-q) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    change p ⬝ᵥ p ≤ _ at hi'
    change q ⬝ᵥ q ≤ _ at hj'
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    rw [sub_dotProduct p q, dotProduct_sub p p q, dotProduct_sub q p q] at hsub
    linarith only [hsub, hi', hj', show 0 ≤ a^2 * (n:ℝ) by positivity,
      show 0 ≤ b^2 * (n:ℝ) by positivity, show 0 ≤ a*b*(n:ℝ) by positivity]
  · rw [show exp 9 * √π * 32 * exp 100 * (vr K + vr L) =
        exp 9 * √π * (32 * (exp 100 * vr K + exp 100 * vr L)) by ring]
    gcongr

end
end OMA.RBM.Gauss

namespace OMA.RBM

open MeasureTheory Real Set OMA.S_reverse_brunn_minkowski_constant
open scoped Pointwise Topology

lemma ball_body (n : ℕ) : IsSymmetricConvexBody (Ell.ball (Fin n)) := by
  refine ⟨?_, Ell.ball_compact _, ?_, ?_⟩
  · rw [Ell.ball_eq_preimage]
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).linear_preimage
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    let f (x : Fin n → ℝ) := ∑ i, x i ^ 2
    have hf : Continuous f := by unfold f; fun_prop
    exact (hf.continuousAt.eventually (gt_mem_nhds (show f 0 < 1 by simp [f]))).mono
      (fun _ hx => le_of_lt hx)
  · ext x
    change (∑ i, (-x) i ^ 2) ≤ (1:ℝ) ↔ ∑ i, x i ^ 2 ≤ 1
    simp only [Pi.neg_apply, neg_sq]

lemma box_body (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IsSymmetricConvexBody (Icc (fun _ : Fin n => -(t/2)) (fun _ => t/2)) := by
  refine ⟨convex_Icc _ _, isCompact_Icc, ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩, ?_⟩
  · refine Metric.mem_nhds_iff.mpr ⟨t/2, by positivity, ?_⟩
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hi (i : Fin n) : -(t/2) ≤ x i ∧ x i ≤ t/2 :=
      abs_le.mp (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ _).trans hx.le)
    exact ⟨fun i => (hi i).1, fun i => (hi i).2⟩
  · ext x
    change ((∀ i, -(t/2) ≤ -(x i)) ∧ (∀ i, -(x i) ≤ t/2)) ↔
      ((∀ i, -(t/2) ≤ x i) ∧ (∀ i, x i ≤ t/2))
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun i => by linarith [h₂ i], fun i => by linarith [h₁ i]⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun i => by linarith [h₂ i], fun i => by linarith [h₁ i]⟩

lemma box_vol (n : ℕ) {t : ℝ} (ht : 0 < t) :
    volume.real (Icc (fun _ : Fin n => -(t/2)) (fun _ => t/2)) = t ^ n := by
  rw [measureReal_def, Real.volume_Icc_pi_toReal (fun _ => by linarith :
    (fun _ : Fin n => -(t/2)) ≤ (fun _ => t/2))]
  simp [show t/2 - -(t/2) = t by ring]

lemma lower (C : ℝ) (hC : Closed.Good C) : 1.20194336 ≤ C := by
  apply Asym.lower C hC.1
  intro m l hm hl hlm t ht
  have hn : 1 ≤ 2*m := by omega
  have hk : 2*l ≤ 2*m := by omega
  have hB := ball_body (2*m)
  obtain ⟨u, hu, hle⟩ := hC.2 (2*m) hn _ _ hB (box_body (2*m) ht)
  have hU := Position.body_image hB u
  have hv := Cube.cube hk hU.2.1 hU.1 (hU.2.2.1.mono interior_subset) ht
  have he := Ell.ell hk hl u hu
  refine ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ t ^ (2*m - 2*l))).trans hv).trans ?_
  change volume.real (u '' Ell.ball (Fin (2*m)) + Icc (fun _ : Fin (2*m) => -(t/2)) (fun _ => t/2)) ^ ((1:ℝ) / ↑(2*m : ℕ)) ≤
    C * (volume.real (Ell.ball (Fin (2*m))) ^ ((1:ℝ) / ↑(2*m : ℕ)) +
    volume.real (Icc (fun _ : Fin (2*m) => -(t/2)) (fun _ => t/2)) ^
      ((1:ℝ) / ↑(2*m : ℕ))) at hle
  rw [Ell.volume_ball_even _ hm (Fintype.card_fin _), box_vol _ ht, one_div,
    Real.pow_rpow_inv_natCast ht.le (by omega)] at hle
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg measureReal_nonneg _) hle (2*m)
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg (by omega)] at hp
  rw [one_div]
  exact hp

end OMA.RBM

namespace OMA.RBM

open MeasureTheory Real Position Gauss OMA.S_reverse_brunn_minkowski_constant
open scoped Pointwise

/-- 对数 Laplace 变换给出的上界和对偶覆盖给出的下界恰好抵消行列式的两个因子。 -/
lemma place {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)} (hK : IsSymmetricConvexBody K) :
    ∃ u a s, Placed K u a s := by
  obtain ⟨y, b, M, hy, hb, hM, hj, hm⟩ :=
    Lap.tilt hn hK (pol_compact hK) (pol_pos hK)
  obtain ⟨v, he, hv⟩ := whiten hK y b hM hm
  have hc := Pack.pack hn hK y b hy hb v hv
  have hA := body_image hK v
  have hp : exp (-100 * (n:ℝ)) ≤ volume.real (pol (v '' K)) :=
    Dual.dual hn hA (pol_compact hA) hc
  let d := |LinearMap.det v.toLinearMap|
  have hd : 0 ≤ d := abs_nonneg _
  have hvol : exp (-100 * (n:ℝ)) ≤ d * volume.real K := by
    calc
      _ ≤ volume.real (pol (v '' K)) := hp
      _ = d * (M.det * (d * volume.real (pol (v '' K)))) := by
        rw [show d * (M.det * (d * volume.real (pol (v '' K)))) =
          (d^2 * M.det) * volume.real (pol (v '' K)) by ring, he, one_mul]
      _ ≤ d * (M.det * volume.real (pol K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (vol_pol hK v) hM.det_pos.le) hd
      _ ≤ _ := mul_le_mul_of_nonneg_left hj hd
  obtain ⟨s, hs, hs'⟩ := hc 2 le_rfl
  exact normalize hn v hvol s hs hs'

lemma upper : ∃ C, Closed.Good C := by
  refine ⟨exp 9 * √π * 32 * exp 100, by positivity, ?_⟩
  intro n hn K L hK hL
  obtain ⟨v, a, s, hv⟩ := place hn hK
  obtain ⟨w, b, t, hw⟩ := place hn hL
  obtain ⟨u, hu, hle⟩ := add_bound hK hL hv hw
  refine ⟨u, hu, ?_⟩
  have hh := Real.rpow_le_rpow measureReal_nonneg hle (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  have hvr (S : Set (Fin n → ℝ)) : 0 ≤ vr S := Real.rpow_nonneg measureReal_nonneg _
  rw [Real.pow_rpow_inv_natCast (by have := hvr K; have := hvr L; positivity) (by omega)] at hh
  simp only [vr, one_div] at hh
  rw [one_div]
  exact hh

end OMA.RBM

theorem OMA.solution : type_of% @OMA.S_reverse_brunn_minkowski_constant.main :=
  OMA.RBM.Closed.finish OMA.RBM.upper OMA.RBM.lower
