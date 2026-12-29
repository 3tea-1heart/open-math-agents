import OMAStatements.S_mo_418697

open Filter MeasureTheory Metric
open scoped Topology Pointwise

namespace OMA.HeightLimit

-- 沿任意趋于零的非零增量提取 Taylor 系数，只需较低阶的导数消失。
private lemma taylor_limit {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1)
    {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 0)) (hd' : ∀ᶠ n in atTop, d n ≠ 0)
    (k : ℕ) (hz : ∀ j < k, iteratedDeriv j L 1 = 0) :
    Tendsto (fun n ↦ L (1 + d n) / d n ^ k) atTop
      (𝓝 (iteratedDeriv k L 1 / (k.factorial : ℂ))) := by
  have ha : AnalyticAt ℂ (fun z ↦ L (1 + z)) 0 :=
    (show AnalyticAt ℂ L (1 + 0) by simpa using hL).comp
      (show AnalyticAt ℂ (fun z : ℂ ↦ 1 + z) 0 by fun_prop)
  obtain ⟨F, hF, h⟩ := ha.exists_eventuallyEq_sum_add_pow_mul (k + 1)
  simp only [iteratedDeriv_comp_const_add, add_zero, Finset.sum_range_succ, smul_eq_mul] at h
  have hlim := (tendsto_const_nhds (x := iteratedDeriv k L 1 / (k.factorial : ℂ))).add
    (hd.mul (hF.continuousAt.tendsto.comp hd))
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hd', hd.eventually h] with n hn he
  have hs : ∑ j ∈ Finset.range k, (d n ^ j / (j.factorial : ℂ)) *
      iteratedDeriv j L 1 = 0 := by
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hz j (Finset.mem_range.mp hj), mul_zero]
  rw [he, hs, zero_add, Function.comp_apply, eq_div_iff (pow_ne_zero k hn), pow_succ]
  ring

private lemma order_coeff_iff {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1)
    {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 0)) (hd' : ∀ᶠ n in atTop, d n ≠ 0)
    (r : ℕ) {a : ℂ} (ha : a ≠ 0) :
    (analyticOrderAt L 1 = r ∧ iteratedDeriv r L 1 / (r.factorial : ℂ) = a) ↔
      Tendsto (fun n ↦ L (1 + d n) / d n ^ r) atTop (𝓝 a) := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hL]
  constructor
  · rintro ⟨⟨hz, _⟩, hcoeff⟩
    exact hcoeff ▸ taylor_limit hL hd hd' r hz
  intro h
  -- 若 k < r，除以增量的 k 次方后仍有一个趋于零的因子。
  have hz : ∀ k < r, iteratedDeriv k L 1 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have h₁ := taylor_limit hL hd hd' k (fun j hj ↦ ih j hj (hj.trans hk))
      have h₂ : Tendsto (fun n ↦ L (1 + d n) / d n ^ k) atTop (𝓝 0) := by
        have hm := h.mul (hd.pow (r - k))
        rw [zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero] at hm
        refine hm.congr' ?_
        filter_upwards [hd'] with n hn
        rw [show d n ^ r = d n ^ k * d n ^ (r - k) by
          rw [← pow_add, Nat.add_sub_of_le hk.le]]
        field_simp
      have heq := tendsto_nhds_unique h₁ h₂
      exact (div_eq_zero_iff.mp heq).resolve_right (by exact_mod_cast Nat.factorial_ne_zero k)
  have hcoeff := tendsto_nhds_unique (taylor_limit hL hd hd' r hz) h
  refine ⟨⟨hz, ?_⟩, hcoeff⟩
  intro hzero
  exact ha (by rw [← hcoeff, hzero, zero_div])

private abbrev V (r : ℕ) := EuclideanSpace ℝ (Fin r)

section Lattice

variable {r : ℕ} (Λ : Submodule ℤ (V r)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

-- 正交坐标下，Gram 矩阵是基矩阵转置乘以基矩阵。
private lemma regulator_eq (b : Module.Basis (Fin r) ℤ Λ) :
    (Matrix.gram ℝ (fun i ↦ (b i : V r))).det = ZLattice.covolume Λ ^ 2 := by
  let u := EuclideanSpace.basisFun (Fin r) ℝ
  have hu : volume.real (ZSpan.fundamentalDomain u.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped u.toBasis volume),
      measureReal_def, OrthonormalBasis.coe_toBasis, u.volume_parallelepiped, ENNReal.toReal_one]
  have hm : u.toBasis.toMatrix ((↑) ∘ b) =
      Matrix.of (fun i j ↦ u.repr (b j : V r) i) := by
    ext i j
    simp [Module.Basis.toMatrix_apply]
  rw [ZLattice.covolume_eq_det_mul_measureReal Λ volume b u.toBasis, hu, mul_one,
    sq_abs, Module.Basis.det_apply, hm, Matrix.gram_eq_conjTranspose_mul u,
    Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, pow_two]

-- 将半径 n 的格点缩放到单位球内。
omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
private lemma scaled_count (n : ℕ) (hn : 0 < (n : ℝ)) :
    Nat.card {x : Λ // ‖(x : V r)‖ ≤ (n : ℝ)} =
      Nat.card (closedBall (0 : V r) 1 ∩ (n : ℝ)⁻¹ • Λ : Set (V r)) := by
  symm
  refine Nat.card_congr (Equiv.trans ?_
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : V r ↦ x ∈ Λ)
      (fun x ↦ ‖x‖ ≤ (n : ℝ))).symm)
  refine (LinearEquiv.smulOfNeZero ℝ (V r) n hn.ne').toEquiv.subtypeEquiv fun x ↦ ?_
  change x ∈ (closedBall (0 : V r) 1 ∩ (n : ℝ)⁻¹ • Λ : Set (V r)) ↔
    (n : ℝ) • x ∈ Λ ∧ ‖(n : ℝ) • x‖ ≤ (n : ℝ)
  rw [Set.mem_inter_iff, Set.mem_inv_smul_set_iff₀ hn.ne', mem_closedBall_zero_iff,
    norm_smul_of_nonneg hn.le, mul_le_iff_le_one_right hn, and_comm]
  rfl

private lemma height_density {A T : Type} [AddCommGroup A] [AddCommGroup T] [Finite T]
    (e : A ≃+ Λ × T) (ht : A → ℝ) (hht : ∀ P, ht P = ‖((e P).1 : V r)‖ ^ 2) :
    Tendsto (fun n : ℕ ↦ (Nat.card {P : A // ht P ≤ (n : ℝ) ^ 2} : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 (volume.real (closedBall (0 : V r) 1) / ZLattice.covolume Λ * Nat.card T)) := by
  have hfront : volume (frontier (closedBall (0 : V r) 1)) = 0 := by
    rw [frontier_closedBall _ one_ne_zero, Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero]
  have hl := ZLattice.covolume.tendsto_card_div_pow' Λ
    isBounded_closedBall measurableSet_closedBall hfront
  rw [finrank_euclideanSpace_fin] at hl
  refine (hl.mul_const (Nat.card T : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ec : {P : A // ht P ≤ (n : ℝ) ^ 2} ≃ {x : Λ // ‖(x : V r)‖ ≤ (n : ℝ)} × T := by
    refine (e.toEquiv.subtypeEquiv ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd
    intro P
    rw [hht, sq_le_sq₀ (norm_nonneg _) hn'.le]
    rfl
  rw [Nat.card_congr ec, Nat.card_prod, scaled_count Λ n hn', Nat.cast_mul, div_mul_eq_mul_div]

end Lattice

-- 计数的平方提供 n^(2r)，恰好抵消增量 1/n² 的 r 次方。
private lemma count_criterion (r : ℕ) (N : ℕ → ℕ) {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1)
    {c v q t : ℂ} (hc : c ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℂ) / (n : ℂ) ^ r) atTop (𝓝 (v / q * t))) :
    (analyticOrderAt L 1 = r ∧ iteratedDeriv r L 1 / (r.factorial : ℂ) = c * q ^ 2 / t ^ 2) ↔
      Tendsto (fun n : ℕ ↦ L (1 + ((n : ℂ)⁻¹) ^ 2) * (N n : ℂ) ^ 2)
        atTop (𝓝 (c * v ^ 2)) := by
  have hd : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow 2
  have hd' : ∀ᶠ n : ℕ in atTop, ((n : ℂ)⁻¹) ^ 2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
  have ha := div_ne_zero (mul_ne_zero hc (pow_ne_zero 2 hq)) (pow_ne_zero 2 ht)
  have hb := pow_ne_zero 2 (mul_ne_zero (div_ne_zero hv hq) ht)
  rw [order_coeff_iff hL hd hd' r ha, ← tendsto_mul_iff_of_ne_zero (hN.pow 2) hb,
    show (c * q ^ 2 / t ^ 2) * (v / q * t) ^ 2 = c * v ^ 2 by field_simp]
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [inv_pow, inv_pow, div_inv_eq_mul, pow_right_comm (n : ℂ) 2 r, div_pow,
    mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 (pow_ne_zero r hn'))]

end OMA.HeightLimit

open OMA.HeightLimit

theorem OMA.solution : type_of% @OMA.S_mo_418697.main := by
  intro E _ r Λ _ _ b T _ _ e ht hht L hL C hC
  have hv : 0 < volume.real (closedBall (0 : V r) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hq := ZLattice.covolume_ne_zero Λ volume
  have hN := (height_density Λ e ht hht).ofReal
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_mul] at hN
  rw [regulator_eq Λ b, Complex.ofReal_pow]
  exact count_criterion r (fun n ↦ Nat.card {P : E.toAffine.Point // ht P ≤ (n : ℝ) ^ 2})
    hL (Complex.ofReal_ne_zero.mpr hC.ne') (Complex.ofReal_ne_zero.mpr hv.ne')
    (Complex.ofReal_ne_zero.mpr hq) (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hN
