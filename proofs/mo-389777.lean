import OMAStatements.S_mo_389777

open Filter
open scoped Topology

namespace OMA.S_mo_389777

private theorem negLog_pos {ε x : ℝ} (he : ε ≤ Real.exp (-1))
    (hx : 0 < x) (hxe : x ≤ ε) : 0 < Real.negMulLog x := by
  have he1 : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  rw [Real.negMulLog_eq_neg]
  exact neg_pos.mpr (Real.mul_log_neg hx ((hxe.trans he).trans_lt he1))

private theorem weight_pos {ε x : ℝ} (hε : 0 < ε) (he : ε ≤ Real.exp (-1))
    (hx : 0 < x) : 0 < weight ε x :=
  div_pos (negLog_pos he (lt_min hx hε) (min_le_right _ _)) (negLog_pos he hε le_rfl)

private theorem weight_mono {ε x y : ℝ} (hε : 0 < ε) (he : ε ≤ Real.exp (-1))
    (hx : 0 < x) (hxy : x ≤ y) : weight ε x ≤ weight ε y := by
  apply div_le_div_of_nonneg_right _ (negLog_pos he hε le_rfl).le
  rw [Real.negMulLog_eq_neg]
  apply neg_le_neg
  exact Real.mul_log_strictAntiOn.antitoneOn
    ⟨(lt_min hx hε).le, (min_le_right _ _).trans he⟩
    ⟨(lt_min (hx.trans_le hxy) hε).le, (min_le_right _ _).trans he⟩
    (min_le_min_right ε hxy)

private theorem weight_eq_one {ε x : ℝ} (hε : 0 < ε) (he : ε ≤ Real.exp (-1))
    (hx : ε ≤ x) : weight ε x = 1 := by
  rw [weight, min_eq_right hx, div_self (negLog_pos he hε le_rfl).ne']

private theorem weight_le_one {ε x : ℝ} (hε : 0 < ε) (he : ε ≤ Real.exp (-1))
    (hx : 0 < x) : weight ε x ≤ 1 := by
  exact (weight_mono hε he hx (le_max_left x ε)).trans
    (weight_eq_one hε he (le_max_right x ε)).le

-- 提升长度超过截断值时，同一个不等式仍然成立。
private theorem weight_scale {ε x t : ℝ} (hε : 0 < ε) (he : ε ≤ Real.exp (-1))
    (hx : 0 < x) (hxe : x ≤ ε) (ht : 1 ≤ t) :
    weight ε (t * x) ≤ t * weight ε x := by
  let y := min (t * x) ε
  have hxy : x ≤ y := le_min (le_mul_of_one_le_left hx.le ht) hxe
  have hy : y ≤ t * x := min_le_left _ _
  have hxlog : 0 ≤ -Real.log x := by
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact neg_nonneg.mpr (Real.log_nonpos hx.le (hxe.trans (he.trans he1)))
  unfold weight
  rw [min_eq_left hxe, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (negLog_pos he hε le_rfl).le
  change Real.negMulLog y ≤ t * Real.negMulLog x
  calc
    Real.negMulLog y = y * (-Real.log y) := by rw [Real.negMulLog, neg_mul, mul_neg]
    _ ≤ y * (-Real.log x) := mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log hx hxy)) (hx.le.trans hxy)
    _ ≤ t * x * (-Real.log x) := mul_le_mul_of_nonneg_right hy hxlog
    _ = t * Real.negMulLog x := by rw [mul_assoc, Real.negMulLog, neg_mul, mul_neg]

-- 各分支的覆盖度之和是 d，故分支数至多为 d，覆盖度之积至多为 2^(d-1)。
private theorem partition_bounds {d r : ℕ} (k : Fin r → ℕ)
    (hd : 0 < d) (hk : ∀ j, 0 < k j) (hs : ∑ j, k j = d) :
    0 < r ∧ r ≤ d ∧ (∏ j, (k j : ℝ)) ≤ 2 ^ (d - 1) := by
  have hr : 0 < r := by
    by_contra! h
    have h0 : r = 0 := by omega
    subst r
    simp at hs
    omega
  have hsum : (∑ j, (k j - 1)) + r = d := by
    calc
      _ = ∑ j, (k j - 1 + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ j, k j := Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hk j)
      _ = d := hs
  refine ⟨hr, by omega, ?_⟩
  calc
    _ ≤ ∏ j, (2 : ℝ) ^ (k j - 1) := by
      refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) ?_
      intro j _
      have hj : k j ≤ 2 ^ (k j - 1) := by
        have hlt : k j - 1 < 2 ^ (k j - 1) := Nat.lt_two_pow_self
        omega
      exact_mod_cast hj
    _ = (2 : ℝ) ^ (∑ j, (k j - 1)) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem lifts_bound {ε x : ℝ} {d r : ℕ} (k : Fin r → ℕ)
    (hd : 0 < d) (hk : ∀ j, 0 < k j) (hs : ∑ j, k j = d)
    (hε : 0 < ε) (he : ε ≤ Real.exp (-1)) (hx : 0 < x) (hxe : x ≤ ε) :
    let W := weight ε x * weight ε x ^ (r - 1)
    let V := ∏ j, weight ε (k j * x)
    W ≤ V ∧ V ≤ 2 ^ (d - 1) * W := by
  obtain ⟨hr, _, hprod⟩ := partition_bounds k hd hk hs
  have hk1 (j : Fin r) : (1 : ℝ) ≤ k j := by
    exact_mod_cast (show 1 ≤ k j from hk j)
  have hw := weight_pos hε he hx
  have hW : weight ε x * weight ε x ^ (r - 1) = weight ε x ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  dsimp only
  rw [hW]
  constructor
  · calc
      _ = ∏ _j : Fin r, weight ε x := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hw.le) fun j _ =>
        weight_mono hε he hx (le_mul_of_one_le_left hx.le (hk1 j))
  · calc
      _ ≤ ∏ j, (k j : ℝ) * weight ε x := by
        refine Finset.prod_le_prod ?_ (fun j _ => weight_scale hε he hx hxe (hk1 j))
        exact fun j _ => (weight_pos hε he (mul_pos (zero_lt_one.trans_le (hk1 j)) hx)).le
      _ = (∏ j, (k j : ℝ)) * weight ε x ^ r := by rw [Finset.prod_mul_distrib]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod (pow_nonneg hw.le _)

-- 将两层独立的体积估计与短曲线因子的比较组合起来。
private theorem mass_ratio {a b u v A D P T : ℝ} (ha : 0 < a)
    (hA : 0 < A) (hP : 0 < P) (hmin : A * P ≤ D) (hmax : D ≤ T * (A * P))
    (hu : u * A ∈ Set.Icc a b) (hv : v * D ∈ Set.Icc a b) :
    0 < u / v ∧ a / b * P ≤ u / v ∧ u / v ≤ b / a * T * P := by
  have hD := (mul_pos hA hP).trans_le hmin
  have hu' := ha.trans_le hu.1
  have hv' := ha.trans_le hv.1
  have hb := hu'.trans_le hu.2
  have hv0 := pos_of_mul_pos_left hv' hD.le
  have hratio : u / v = (u * A / (v * D)) * (D / A) := by field_simp
  have hlo : a / b ≤ u * A / (v * D) := div_le_div₀ hu'.le hu.1 hv' hv.2
  have hhi : u * A / (v * D) ≤ b / a := div_le_div₀ hb.le hu.2 ha hv.1
  have hp : P ≤ D / A := (le_div_iff₀ hA).mpr (by rwa [mul_comm])
  have hq : D / A ≤ T * P := (div_le_iff₀ hA).mpr (by rwa [mul_assoc, mul_comm P])
  refine ⟨div_pos (pos_of_mul_pos_left hu' hA.le) hv0, ?_, ?_⟩
  · rw [hratio]
    exact mul_le_mul hlo hp hP.le (div_pos hu' hv').le
  · rw [hratio, mul_assoc (b / a)]
    exact mul_le_mul hhi hq (div_pos hD hA).le (div_pos hb ha).le

private theorem weight_limit (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x => K * weight ε x) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun x => K * weight ε x) :=
    continuous_const.mul ((Real.continuous_negMulLog.comp
      (continuous_id.min continuous_const)).div_const _)
  have hz : K * weight ε 0 = 0 := by simp [weight, min_eq_left hε.le]
  simpa only [hz] using h.tendsto 0

end OMA.S_mo_389777

open OMA.S_mo_389777

theorem OMA.solution : type_of% @OMA.S_mo_389777.main := by
  intro M C S Y _ _ μ ν L Lp d N r k ℓ short ε a b
    hd hk hs hε he ha hab hℓ hshort hN hbase hcover
  let R := fun X => ballMass μ (L X) / ballMass ν (Lp X)
  let w := fun X i => weight ε (ℓ X i)
  let F := fun X i => w X i ^ (r i - 1)
  let P := fun X => ∏ i ∈ short X, F X i
  let T := (2 : ℝ) ^ ((d - 1) * N)
  let K := b / a * T
  have hb := ha.trans_le hab
  have hK : 0 < K := by unfold K T; positivity
  have hw (X : M) (i : C) : 0 < w X i := weight_pos hε he (hℓ X i)
  have hw1 (X : M) (i : C) : w X i ≤ 1 := weight_le_one hε he (hℓ X i)
  have hF (X : M) (i : C) : 0 < F X i := pow_pos (hw X i) _
  have hF1 (X : M) (i : C) : F X i ≤ 1 :=
    pow_le_one₀ (hw X i).le (hw1 X i)
  have hP1 (X : M) : P X ≤ 1 :=
    Finset.prod_le_one (fun i _ => (hF X i).le) (fun i _ => hF1 X i)
  have bounds (X : M) :
      0 < R X ∧ a / b * P X ≤ R X ∧ R X ≤ K * P X ∧ R X ≤ K := by
    let V := fun i => ∏ j : Fin (r i), weight ε (k i j * ℓ X i)
    let A := ∏ i ∈ short X, w X i
    let D := ∏ i ∈ short X, V i
    have hA : 0 < A := Finset.prod_pos (fun i _ => hw X i)
    have hP : 0 < P X := Finset.prod_pos (fun i _ => hF X i)
    have hi (i : C) (hi : i ∈ short X) :
        w X i * F X i ≤ V i ∧ V i ≤ 2 ^ (d - 1) * (w X i * F X i) :=
      lifts_bound (k i) hd (hk i) (hs i) hε he (hℓ X i) ((hshort X i).mp hi)
    have hp (i : C) : 0 ≤ w X i * F X i := (mul_pos (hw X i) (hF X i)).le
    have hlo : A * P X ≤ D := by
      unfold A P D
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun i _ => hp i) (fun i h => (hi i h).1)
    have hhi : D ≤ T * (A * P X) := by
      calc
        D ≤ ∏ i ∈ short X, 2 ^ (d - 1) * (w X i * F X i) :=
          Finset.prod_le_prod (fun i h => (hp i).trans (hi i h).1) (fun i h => (hi i h).2)
        _ = (2 : ℝ) ^ ((d - 1) * (short X).card) * (A * P X) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Finset.prod_mul_distrib]
        _ ≤ T * (A * P X) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (hN X))) (mul_pos hA hP).le
    obtain ⟨hpos, hlow, hupp⟩ := mass_ratio ha hA hP hlo hhi (hbase X) (hcover X)
    exact ⟨hpos, hlow, hupp, hupp.trans (mul_le_of_le_one_right hK.le (hP1 X))⟩
  -- 单独保留任意一个原像不连通的因子，其余因子都不超过 1。
  have split_bound (X : M) (i : C) (hr : 2 ≤ r i) : R X ≤ K * weight ε (ℓ X i) := by
    classical
    apply (bounds X).2.2.1.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    by_cases hi : i ∈ short X
    · have hsub : ({i} : Finset C) ⊆ short X := Finset.singleton_subset_iff.mpr hi
      have h := Finset.prod_le_prod_of_subset_of_le_one (f := F X) hsub
        (fun j _ => (hF X j).le) (fun j _ _ => hF1 X j)
      rw [Finset.prod_singleton] at h
      exact h.trans (pow_le_of_le_one (hw X i).le (hw1 X i) (by omega))
    · have hlen : ε ≤ ℓ X i := (lt_of_not_ge (fun h => hi ((hshort X i).mpr h))).le
      rw [weight_eq_one hε he hlen]
      exact hP1 X
  refine ⟨bounds, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc, hmin⟩
    have hnear : {x : ℝ | K * weight ε x < c} ∈ 𝓝 (0 : ℝ) :=
      (weight_limit K hε) (gt_mem_nhds hc)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨δ, hδ, ?_⟩
    intro X i hr
    by_contra! hlt
    have hmem : ℓ X i ∈ Metric.ball (0 : ℝ) δ := by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hℓ X i)]
    exact (not_lt.mpr ((hmin X).trans (split_bound X i hr))) (hball hmem)
  · rintro ⟨δ, hδ, hlower⟩
    let q := weight ε δ
    have hq : 0 < q := weight_pos hε he hδ
    have hq1 : q ≤ 1 := weight_le_one hε he hδ
    refine ⟨a / b * (q ^ d) ^ N, mul_pos (div_pos ha hb) (pow_pos (pow_pos hq _) _), ?_⟩
    intro X
    apply le_trans _ (bounds X).2.1
    apply mul_le_mul_of_nonneg_left _ (div_pos ha hb).le
    calc
      (q ^ d) ^ N ≤ (q ^ d) ^ (short X).card :=
        pow_le_pow_of_le_one (pow_pos hq _).le (pow_le_one₀ hq.le hq1) (hN X)
      _ = ∏ _i ∈ short X, q ^ d := by rw [Finset.prod_const]
      _ ≤ P X := by
        refine Finset.prod_le_prod (fun _ _ => (pow_pos hq _).le) ?_
        intro i _
        by_cases hri : 2 ≤ r i
        · have hrd := (partition_bounds (k i) hd (hk i) (hs i)).2.1
          exact (pow_le_pow_of_le_one hq.le hq1 (show r i - 1 ≤ d by omega)).trans
            (pow_le_pow_left₀ hq.le (weight_mono hε he hδ (hlower X i hri)) _)
        · have hr : r i - 1 = 0 := by omega
          simpa only [F, hr, pow_zero] using (pow_le_one₀ hq.le hq1 (n := d))
  · intro X i hr hlim
    have hzero : Tendsto (fun n => R (X n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((weight_limit K hε).comp hlim) (fun n => (bounds (X n)).1.le)
        (fun n => split_bound (X n) (i n) (hr n))
    refine ⟨hzero, ?_⟩
    rintro ⟨c, hc⟩
    have hconst : Tendsto (fun n => R (X n)) atTop (𝓝 c) := by
      change ∀ Z, R Z = c at hc
      simp only [hc]
      exact tendsto_const_nhds
    have hc0 : c = 0 := tendsto_nhds_unique hconst hzero
    exact (bounds (X 0)).1.ne' ((hc (X 0)).trans hc0)
