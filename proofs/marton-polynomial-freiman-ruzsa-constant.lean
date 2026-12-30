import OMAStatements.S_marton_polynomial_freiman_ruzsa_constant

open Finset Module Real Filter
open scoped Pointwise Topology

namespace MartonBall

abbrev V (n : ℕ) := Fin n → ZMod 2

def ball (n r : ℕ) : Finset (V n) :=
  univ.filter fun x => hammingNorm x ≤ r

lemma mem_ball {n r : ℕ} {x : V n} : x ∈ ball n r ↔ hammingNorm x ≤ r := by
  simp [ball]

lemma ball_add (n r : ℕ) : ball n r + ball n r ⊆ ball n (2 * r) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  rw [mem_ball, two_mul]
  refine le_trans ?_ (Nat.add_le_add (mem_ball.mp hx) (mem_ball.mp hy))
  have h := hammingDist_triangle (-x) 0 y
  rw [hammingDist_eq_hammingNorm, neg_neg, hammingDist_zero_right,
    hammingDist_zero_left] at h
  simpa [hammingNorm] using h

-- 对二元向量，非零坐标集唯一决定向量。
lemma ball_weight (n r : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ((ball n r).card : ℝ) * x ^ r ≤ (x + 1) ^ n := by
  let supp (v : V n) := univ.filter fun i => v i ≠ 0
  have hinj : Function.Injective supp := by
    have hu : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
    intro v w hvw
    funext i
    apply hu
    simpa [supp] using (show i ∈ supp v ↔ i ∈ supp w by rw [hvw])
  calc
    _ = ∑ _v ∈ ball n r, x ^ r := by simp
    _ ≤ ∑ v ∈ ball n r, x ^ (supp v).card :=
      sum_le_sum fun v hv => pow_le_pow_of_le_one hx.le hx' (mem_ball.mp hv)
    _ = ∑ s ∈ (ball n r).image supp, x ^ s.card := by rw [sum_image hinj.injOn]
    _ ≤ ∑ s ∈ (univ : Finset (Fin n)).powerset, x ^ s.card := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun s _ => mem_powerset.mpr (subset_univ s)
      · intros; positivity
    _ = (x + 1) ^ n := by
      simpa using (prod_add_one (f := fun _ : Fin n => x) univ).symm

-- 线性无关族的不同子集给出不同的和。
lemma sums_injective {ι W : Type} [Fintype ι] [AddCommGroup W] [Module (ZMod 2) W]
    {v : ι → W} (hv : LinearIndependent (ZMod 2) v) :
    Function.Injective (fun s : Finset ι => ∑ i ∈ s, v i) := by
  classical
  intro s t he
  let f (u : Finset ι) (i : ι) : ZMod 2 := if i ∈ u then 1 else 0
  have eq (u : Finset ι) : ∑ i, f u i • v i = ∑ i ∈ u, v i := by
    simp [f, ite_smul]
  have h := Fintype.linearIndependent_iffₛ.mp hv (f s) (f t) (by rw [eq, eq]; exact he)
  ext i
  specialize h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [f, hs, ht] at h ⊢

lemma sum_mem {n r : ℕ} {ι : Type} (a : ι → Fin n) (s : Finset ι) (hs : s.card = r) :
    (∑ i ∈ s, Pi.basisFun (ZMod 2) (Fin n) (a i)) ∈ ball n r := by
  classical
  rw [mem_ball, hammingNorm, ← hs]
  refine le_trans (card_le_card ?_) (card_image_le (s := s) (f := a))
  intro j hj
  by_contra h
  apply (mem_filter.mp hj).2
  rw [Finset.sum_apply]
  apply sum_eq_zero
  intro i hi
  have hne : j ≠ a i := fun he => h (mem_image.mpr ⟨i, hi, he.symm⟩)
  simp [Pi.single_eq_of_ne hne]

lemma ball_lower (n r : ℕ) : n.choose r ≤ (ball n r).card := by
  let b := Pi.basisFun (ZMod 2) (Fin n)
  let s := (univ : Finset (Fin n)).powersetCard r
  have h : s.image (fun t => ∑ i ∈ t, b i) ⊆ ball n r := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact sum_mem id t (mem_powersetCard.mp ht).2
  have hc := card_le_card h
  rw [card_image_of_injective _ (sums_injective b.linearIndependent)] at hc
  simpa [s] using hc

-- 从标准基在商空间的像中抽取一组基。每个 r 元基向量子集都需要独立的陪集。
lemma cover_lower {n r : ℕ} (H : Submodule (ZMod 2) (V n)) (T : Finset (V n))
    (hT : ∀ x ∈ ball n r, ∃ t ∈ T, x - t ∈ H) :
    (finrank (ZMod 2) (V n ⧸ H)).choose r ≤ T.card := by
  classical
  let b := Pi.basisFun (ZMod 2) (Fin n)
  let v := H.mkQ ∘ b
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) v
  let : Fintype ι := Fintype.ofInjective a ha
  have htop : Submodule.span (ZMod 2) (Set.range (v ∘ a)) = ⊤ := by
    rw [hspan]
    unfold v
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, H.range_mkQ]
  let B := Basis.mk hli htop.ge
  rw [finrank_eq_card_basis B]
  let s := (univ : Finset ι).powersetCard r
  have h : s.image (fun u => ∑ i ∈ u, (v ∘ a) i) ⊆ T.image H.mkQ := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    obtain ⟨t, ht, he⟩ := hT _ (sum_mem a u (mem_powersetCard.mp hu).2)
    refine mem_image.mpr ⟨t, ht, ?_⟩
    have hz := (Submodule.Quotient.mk_eq_zero H).mpr he
    change H.mkQ ((∑ i ∈ u, b (a i)) - t) = 0 at hz
    rw [map_sub, map_sum, sub_eq_zero] at hz
    exact hz.symm
  have hc := (card_le_card h).trans card_image_le
  rw [card_image_of_injective _ (sums_injective hli)] at hc
  simpa [s] using hc

-- 取 x 使二项式展开中第 R 项最大。
lemma peak (N R : ℕ) {x : ℝ} (hx : 0 < x) (he : x * (N - R : ℕ) = (R : ℝ)) :
    (x + 1) ^ N ≤ ((N : ℝ) + 1) * (x ^ R * N.choose R) := by
  let f (k : ℕ) : ℝ := x ^ k * N.choose k
  have hf (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  have step (k : ℕ) : ((k : ℝ) + 1) * f (k + 1) = x * (N - k : ℕ) * f k := by
    have a : (N.choose (k + 1) : ℝ) * (k + 1 : ℝ) = N.choose k * (N - k : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    unfold f
    rw [pow_succ]
    linear_combination x ^ k * x * a
  have hmax (k : ℕ) : f k ≤ f R := by
    rcases le_total k R with hk | hk
    · refine Nat.decreasingInduction (motive := fun j _ => f j ≤ f R) ?_ le_rfl hk
      intro j hj ih
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) + 1 by positivity)
      rw [step]
      apply mul_le_mul_of_nonneg_right _ (hf j)
      calc
        _ ≤ (R : ℝ) := by exact_mod_cast hj
        _ = _ := he.symm
        _ ≤ x * (N - j : ℕ) := mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.sub_le_sub_left hj.le N) hx.le
    · induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        refine le_trans ?_ ih
        apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) + 1 by positivity)
        rw [step]
        apply mul_le_mul_of_nonneg_right _ (hf j)
        calc
          _ ≤ x * (N - R : ℕ) := mul_le_mul_of_nonneg_left
            (by exact_mod_cast Nat.sub_le_sub_left hj N) hx.le
          _ = _ := he
          _ ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hj
  calc
    _ = ∑ k ∈ range (N + 1), f k := by simp [add_pow, f]
    _ ≤ ∑ _k ∈ range (N + 1), f R := sum_le_sum fun k _ => hmax k
    _ = _ := by simp [f]

noncomputable def rate (n r : ℕ) : ℝ :=
  (n : ℝ) * log n - (r : ℝ) * log r - ((n : ℝ) - r) * log ((n : ℝ) - r)

lemma rate_eq {n r : ℕ} (hr : 0 < r) (hn : r < n) (m : ℕ) :
    let x := (r : ℝ) / ((n : ℝ) - r)
    exp ((m : ℝ) * rate n r) = (x + 1) ^ (n * m) / x ^ (r * m) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hn' : (r : ℝ) < n := by exact_mod_cast hn
  have hd := sub_pos.mpr hn'
  intro x
  have hx : 0 < x := div_pos hr' hd
  have he : x + 1 = (n : ℝ) / ((n : ℝ) - r) := by
    unfold x
    field_simp
    ring
  apply Real.log_injOn_pos (exp_pos _) (div_pos (pow_pos (by positivity) _) (pow_pos hx _))
  rw [log_exp, log_div (by positivity) (by positivity), log_pow, log_pow, he,
    log_div (hr'.trans hn').ne' hd.ne']
  unfold x rate
  rw [log_div hr'.ne' hd.ne']
  push_cast
  ring

lemma ball_upper {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) (m : ℕ) :
    ((ball (n * m) (r * m)).card : ℝ) ≤ exp ((m : ℝ) * rate n r) := by
  have h : 2 * (r : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hd : 0 < (n : ℝ) - r := by linarith
  have hx := div_pos hr' hd
  rw [rate_eq hr (by omega) m, le_div_iff₀ (pow_pos hx _)]
  exact ball_weight _ _ hx ((div_le_one hd).mpr (by linarith))

lemma choose_lower {n r : ℕ} (hr : 0 < r) (hn : r < n) (m : ℕ) :
    exp ((m : ℝ) * rate n r) ≤ ((n : ℝ) * m + 1) * ((n * m).choose (r * m) : ℝ) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hn' : (r : ℝ) < n := by exact_mod_cast hn
  have hd := sub_pos.mpr hn'
  let x := (r : ℝ) / ((n : ℝ) - r)
  have hx : 0 < x := div_pos hr' hd
  have he : x * (n * m - r * m : ℕ) = (↑(r * m) : ℝ) := by
    rw [← Nat.sub_mul, Nat.cast_mul, Nat.cast_sub hn.le, ← mul_assoc,
      div_mul_cancel₀ _ hd.ne', Nat.cast_mul]
  have hp := peak (n * m) (r * m) hx he
  rw [Nat.cast_mul] at hp
  rw [rate_eq hr hn m, div_le_iff₀ (pow_pos hx _)]
  exact hp.trans_eq (by dsimp [x]; ring)

-- 把对数的自变量除以附近的 2^a 3^b 5^c，再用有余项界的五阶展开。
lemma log_est (u : ℝ) (a b c : ℕ) (hu : 0 < u)
    (h : |1 - u / (2 ^ a * 3 ^ b * 5 ^ c)| < 1) :
    let x := 1 - u / (2 ^ a * 3 ^ b * 5 ^ c)
    |(∑ i ∈ range 5, x ^ (i + 1) / (i + 1)) +
      (log u - (a * log 2 + b * log 3 + c * log 5))| ≤ |x| ^ 6 / (1 - |x|) := by
  have z := Real.abs_log_sub_add_sum_range_le h 5
  rw [sub_sub_cancel, log_div hu.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at z
  exact z

lemma rate_ball : 394.40040 < rate 1264 119 ∧ rate 1264 119 < 569 * log 2 := by
  have e₁ := log_est 1264 1 0 4 (by norm_num) (by norm_num)
  have e₂ := log_est 119 3 1 1 (by norm_num) (by norm_num)
  have e₃ := log_est 1145 7 2 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, abs_le] at e₁ e₂ e₃
  norm_num [rate]
  constructor <;> linarith only [e₁, e₂, e₃, log_two_gt_d9, log_two_lt_d9,
    log_three_gt_d9, log_three_lt_d9, log_five_gt_d9, log_five_lt_d9]

lemma rate_sum : rate 1264 238 < 611.44181 := by
  have e₁ := log_est 1264 1 0 4 (by norm_num) (by norm_num)
  have e₂ := log_est 238 4 1 1 (by norm_num) (by norm_num)
  have e₃ := log_est 1026 10 0 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, abs_le] at e₁ e₂ e₃
  norm_num [rate]
  linarith only [e₁, e₂, e₃, log_two_gt_d9, log_two_lt_d9,
    log_three_gt_d9, log_three_lt_d9, log_five_gt_d9, log_five_lt_d9]

lemma rate_quot : 318.18495 < rate 695 119 := by
  have e₁ := log_est 695 0 3 2 (by norm_num) (by norm_num)
  have e₂ := log_est 119 3 1 1 (by norm_num) (by norm_num)
  have e₃ := log_est 576 6 2 0 (by norm_num) (by norm_num)
  norm_num [sum_range_succ, abs_le] at e₁ e₂ e₃
  norm_num [rate]
  linarith only [e₁, e₂, e₃, log_two_gt_d9, log_two_lt_d9,
    log_three_gt_d9, log_three_lt_d9, log_five_gt_d9, log_five_lt_d9]

-- 在指数增长率中留出严格余量，吸收二项式估计中的线性因子。
lemma eventually_choose {n r : ℕ} (hr : 0 < r) (hn : r < n) {a : ℝ}
    (ha : a < rate n r) :
    ∀ᶠ m : ℕ in atTop, exp ((m : ℝ) * a) < ((n * m).choose (r * m) : ℝ) := by
  let b := exp (rate n r - a)
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (sub_pos.mpr ha)
  have ht : Tendsto (fun m : ℕ => ((n : ℝ) * m + 1) / b ^ m) atTop (𝓝 0) := by
    have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).const_mul (n : ℝ)
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hb
    simpa only [add_div, mul_div_assoc, pow_one, pow_zero, mul_zero, add_zero] using h₁.add h₀
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with m hm
  have h : (n : ℝ) * m + 1 < b ^ m := (div_lt_one (pow_pos (zero_lt_one.trans hb) m)).mp hm
  unfold b at h
  rw [← Real.exp_nat_mul, mul_sub, Real.exp_sub, lt_div_iff₀ (exp_pos _)] at h
  exact lt_of_mul_lt_mul_left (h.trans_le (choose_lower hr hn m)) (by positivity)

-- 球的大小不超过 2^(569m)，故每个允许的商空间至少有 695m 维。
lemma quotient_dim (m : ℕ) (H : Submodule (ZMod 2) (V (1264 * m)))
    (hH : Nat.card H ≤ (ball (1264 * m) (119 * m)).card) :
    695 * m ≤ finrank (ZMod 2) (V (1264 * m) ⧸ H) := by
  have hsize : ((ball (1264 * m) (119 * m)).card : ℝ) ≤ 2 ^ (569 * m) := by
    calc
      _ ≤ exp ((m : ℝ) * rate 1264 119) := ball_upper (by norm_num) (by norm_num) m
      _ ≤ exp ((m : ℝ) * (569 * log 2)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left rate_ball.2.le (by positivity))
      _ = exp (↑(569 * m : ℕ) * log 2) := by push_cast; ring_nf
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hcard : Nat.card H ≤ 2 ^ (569 * m) := hH.trans (by exact_mod_cast hsize)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card] at hcard
  have hdim := (pow_le_pow_iff_right₀ (show 1 < (2 : ℕ) by decide)).mp hcard
  have hd := H.finrank_quotient_add_finrank
  rw [show finrank (ZMod 2) (V (1264 * m)) = 1264 * m by
    exact (finrank_eq_card_basis (Pi.basisFun (ZMod 2) (Fin (1264 * m)))).trans
      (Fintype.card_fin _)] at hd
  omega

end MartonBall

open MartonBall

theorem OMA.solution : type_of% @OMA.S_marton_polynomial_freiman_ruzsa_constant.main := by
  intro K₀
  have hA := eventually_choose (n := 1264) (r := 119) (by norm_num) (by norm_num) rate_ball.1
  have hQ := eventually_choose (n := 695) (r := 119) (by norm_num) (by norm_num) rate_quot
  have hK : Tendsto (fun m : ℕ => exp ((m : ℝ) * 217.04143)) atTop atTop := by
    simp_rw [Real.exp_nat_mul]
    exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr (by norm_num))
  obtain ⟨m, hm, hk, ha, hq⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((hK.eventually (eventually_gt_atTop (max 1 K₀))).and (hA.and hQ))).exists
  refine ⟨m, hm, exp ((m : ℝ) * 217.04143), hk, ?_⟩
  let A := ball (1264 * m) (119 * m)
  change A.Nonempty ∧ ((A + A).card : ℝ) ≤ exp ((m : ℝ) * 217.04143) * A.card ∧ _
  refine ⟨⟨0, mem_ball.mpr (by simp)⟩, ?_, ?_⟩
  · have hd : A + A ⊆ ball (1264 * m) (238 * m) := by
      simpa only [← mul_assoc, show 2 * 119 = (238 : ℕ) by decide] using
        MartonBall.ball_add (1264 * m) (119 * m)
    have hl : exp ((m : ℝ) * 394.40040) ≤ A.card :=
      ha.le.trans (by exact_mod_cast ball_lower (1264 * m) (119 * m))
    calc
      _ ≤ ((ball (1264 * m) (238 * m)).card : ℝ) := by exact_mod_cast card_le_card hd
      _ ≤ exp ((m : ℝ) * rate 1264 238) := ball_upper (by norm_num) (by norm_num) m
      _ ≤ exp ((m : ℝ) * 217.04143) * exp ((m : ℝ) * 394.40040) := by
        rw [← Real.exp_add, ← mul_add, exp_le_exp]
        exact mul_le_mul_of_nonneg_left (by linarith only [rate_sum]) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (exp_pos _).le
  · intro H hH T hT
    have hc := (Nat.choose_le_choose (119 * m) (quotient_dim m H hH)).trans (cover_lower H T hT)
    calc
      _ = exp ((m : ℝ) * (217.04143 * 1.46601)) := by rw [← Real.exp_mul, mul_assoc]
      _ ≤ exp ((m : ℝ) * 318.18495) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
      _ < ((695 * m).choose (119 * m) : ℝ) := hq
      _ ≤ _ := by exact_mod_cast hc
