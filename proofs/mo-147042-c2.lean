import OMAStatements.S_mo_147042_c2

open Filter MeasureTheory Topology Asymptotics
namespace OMA.P_mo_147042_c2

/-- binomial probabilities -/
noncomputable def b (q : ℝ) (n k : ℕ) : ℝ := (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)

lemma b_nonneg {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n k : ℕ) : 0 ≤ b q n k := by
  have : 0 < 1 - q := by linarith
  unfold b; positivity

lemma b_zero {q : ℝ} {n k : ℕ} (h : n < k) : b q n k = 0 := by
  simp [b, Nat.choose_eq_zero_of_lt h]

lemma b_sum (q : ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), b q n k = 1 := by
  have := (add_pow q (1 - q) n).symm
  simp only [add_sub_cancel, one_pow] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => by unfold b; ring

lemma b_le_one {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n k : ℕ) : b q n k ≤ 1 := by
  rcases lt_or_ge n k with h | h
  · rw [b_zero h]; exact zero_le_one
  · rw [← b_sum q n]
    exact Finset.single_le_sum (f := fun k => b q n k) (fun k _ => b_nonneg h0 h1 n k)
      (Finset.mem_range.2 (by omega))

lemma b_symm {q : ℝ} {n k : ℕ} (h : k ≤ n) : b (1 - q) n (n - k) = b q n k := by
  unfold b
  rw [Nat.choose_symm h, Nat.sub_sub_self h]; ring

lemma b_succ {q : ℝ} (n k : ℕ) :
    b q (n + 1) (k + 1) * (k + 1) = q * (n + 1) * b q n k := by
  have h : ((n + 1 : ℕ) : ℝ) * (n.choose k) = ((n + 1).choose (k + 1)) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  push_cast at h
  unfold b
  rw [Nat.add_sub_add_right, pow_succ]
  linear_combination (-q ^ k * q * (1 - q) ^ (n - k)) * h

open Stirling in
lemma fact_eq {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) = stirlingSeq n * √(2 * n) * (n / Real.exp 1) ^ n := by
  have : (0 : ℝ) < n := by positivity
  unfold stirlingSeq
  field_simp

open Stirling in
lemma b_eq {q : ℝ} {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) :
    b q (k + m) k = stirlingSeq (k + m) / (stirlingSeq k * stirlingSeq m) *
      (√(2 * (k + m : ℕ)) / (√(2 * k) * √(2 * m))) *
      (((k + m : ℕ) * q / k) ^ k * ((k + m : ℕ) * (1 - q) / m) ^ m) := by
  have k0 : (0 : ℝ) < k := by positivity
  have m0 : (0 : ℝ) < m := by positivity
  have hc : ((k + m).choose k : ℝ) = (k + m).factorial / (k.factorial * m.factorial) := by
    exact Nat.cast_add_choose ℝ
  have s1 : 0 < stirlingSeq k := lt_of_lt_of_le (by positivity) (sqrt_pi_le_stirlingSeq hk)
  have s2 : 0 < stirlingSeq m := lt_of_lt_of_le (by positivity) (sqrt_pi_le_stirlingSeq hm)
  unfold b
  rw [hc, fact_eq hk, fact_eq hm, fact_eq (show k + m ≠ 0 by omega), Nat.add_sub_cancel_left]
  simp only [div_pow, mul_pow]
  rw [pow_add ((k + m : ℕ) : ℝ), pow_add (Real.exp 1)]
  field_simp

lemma ent_le {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) :
    ((k + m : ℕ) * q / k) ^ k * ((k + m : ℕ) * (1 - q) / m) ^ m ≤ 1 := by
  have k0 : (0 : ℝ) < k := by positivity
  have m0 : (0 : ℝ) < m := by positivity
  have q1 : 0 < 1 - q := by linarith
  have a1 : ∀ (y : ℝ) (j : ℕ), 0 < y → y ^ j ≤ Real.exp (j * (y - 1)) := by
    intro y j hy
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hy.le (by linarith [Real.add_one_le_exp (y - 1)]) j
  refine le_trans (mul_le_mul (a1 _ k (by positivity)) (a1 _ m (by positivity)) (by positivity)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  apply le_of_eq
  push_cast
  field_simp
  ring

open Stirling in
lemma b_bd1 {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ∃ D : ℝ, 0 < D ∧ ∀ k m : ℕ,
    (b q (k + m) k) ^ 2 * ((k + 1) * (m + 1)) ≤ D * (k + m + 1) := by
  refine ⟨1 + (stirlingSeq 1 / Real.pi) ^ 2 * 2, by positivity, fun k m => ?_⟩
  have hb := b_nonneg h0 h1 (k + m) k
  have hb1 := b_le_one h0 h1 (k + m) k
  have hb2 : (b q (k + m) k) ^ 2 ≤ 1 := pow_le_one₀ hb hb1
  have hT : 0 ≤ (stirlingSeq 1 / Real.pi) ^ 2 := sq_nonneg _
  have k0 : (0 : ℝ) ≤ k := by positivity
  have m0 : (0 : ℝ) ≤ m := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_add] at *
    nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, add_zero, zero_add] at *
    nlinarith
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have le1 : b q (k + m) k ≤ stirlingSeq 1 / Real.pi * (√(2 * (k + m : ℕ)) / (√(2 * k) * √(2 * m))) := by
    rw [b_eq hk.ne' hm.ne']
    have p1 := sqrt_pi_le_stirlingSeq hk.ne'
    have p2 := sqrt_pi_le_stirlingSeq hm.ne'
    have sp : 0 < √Real.pi := by positivity
    have p3 : stirlingSeq (k + m) ≤ stirlingSeq 1 := by
      have := stirlingSeq'_antitone (Nat.zero_le (k + m - 1))
      simp only [Function.comp, Nat.succ_eq_add_one] at this
      rwa [Nat.sub_add_cancel (by omega), zero_add] at this
    have p4 : 0 ≤ stirlingSeq (k + m) := sp.le.trans (sqrt_pi_le_stirlingSeq (by omega))
    have p5 : Real.pi ≤ stirlingSeq k * stirlingSeq m := by
      calc Real.pi = √Real.pi * √Real.pi := (Real.mul_self_sqrt Real.pi_pos.le).symm
        _ ≤ _ := mul_le_mul p1 p2 sp.le (sp.le.trans p1)
    have p6 : stirlingSeq (k + m) / (stirlingSeq k * stirlingSeq m) ≤ stirlingSeq 1 / Real.pi :=
      div_le_div₀ (p4.trans p3) p3 Real.pi_pos p5
    have p7 : 0 ≤ stirlingSeq (k + m) / (stirlingSeq k * stirlingSeq m) :=
      div_nonneg p4 (Real.pi_pos.le.trans p5)
    calc _ ≤ stirlingSeq (k + m) / (stirlingSeq k * stirlingSeq m) *
      (√(2 * (k + m : ℕ)) / (√(2 * k) * √(2 * m))) * 1 :=
          mul_le_mul_of_nonneg_left (ent_le h0 h1 hk.ne' hm.ne') (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right p6 (by positivity)
  have le2 := pow_le_pow_left₀ hb le1 2
  have e : (√(2 * (k + m : ℕ)) / (√(2 * k) * √(2 * m))) ^ 2 = (k + m) / (2 * (k * m)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    push_cast; field_simp
  rw [mul_pow, e] at le2
  set T := (stirlingSeq 1 / Real.pi) ^ 2
  calc (b q (k + m) k) ^ 2 * ((k + 1) * (m + 1)) ≤ (T * ((k + m) / (2 * (k * m)))) * ((2 * k) * (2 * m)) := by
        apply mul_le_mul le2 _ (by positivity) (by positivity)
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = T * 2 * (k + m) := by field_simp
    _ ≤ _ := by nlinarith

lemma b_bd2 {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ∃ D : ℝ, 0 < D ∧ ∀ k m : ℕ, k ≤ m →
    (b q (k + m) k) ^ 2 * (k + m) ≤ D := by
  obtain ⟨D, hD, h⟩ := b_bd1 h0 h1
  refine ⟨2 * D / q ^ 2, by positivity, fun k m hkm => ?_⟩
  have h2 := h (k + 1) m
  have h3 := b_succ (q := q) (k + m) k
  rw [show k + 1 + m = k + m + 1 by ring] at h2
  push_cast at h2 h3
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have k0 : (0 : ℝ) ≤ k := by positivity
  have m0 : (0 : ℝ) ≤ m := by positivity
  set B := b q (k + m) k
  set B' := b q (k + m + 1) (k + 1)
  rw [le_div_iff₀ (by positivity)]
  -- B' (k+1) = q (k+m+1) B
  have e : (q * (k + m + 1) * B) ^ 2 * (m + 1) ≤ 2 * D * (k + m + 1) * (k + 1) := by
    rw [← h3]
    have : (B' * (k + 1)) ^ 2 * (m + 1) = (B' ^ 2 * (k + 1) * (m + 1)) * (k + 1) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : B' ^ 2 * (k + 1) * (m + 1) ≤ B' ^ 2 * ((k + 1 + 1) * (m + 1)) := by
      rw [mul_assoc]; gcongr; linarith
    refine this.trans (h2.trans ?_)
    nlinarith
  have e2 : (B ^ 2 * (k + m) * q ^ 2) * ((k + m + 1) * (m + 1)) ≤ (2 * D) * ((k + m + 1) * (m + 1)) := by
    calc _ ≤ (q * (k + m + 1) * B) ^ 2 * (m + 1) := by
          have : (q * (k + m + 1) * B) ^ 2 * (m + 1) - (B ^ 2 * (k + m) * q ^ 2) * ((k + m + 1) * (m + 1))
            = B ^ 2 * q ^ 2 * (k + m + 1) * (m + 1) := by ring
          have h5 : 0 ≤ B ^ 2 * q ^ 2 * (k + m + 1) * (m + 1) := by positivity
          linarith
      _ ≤ _ := e
      _ ≤ _ := by
          rw [mul_assoc]; gcongr
  exact le_of_mul_le_mul_right e2 (by positivity)

lemma b_bd {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, √n * b q n k ≤ C := by
  obtain ⟨D, hD, h⟩ := b_bd2 h0 h1
  obtain ⟨D', hD', h'⟩ := b_bd2 (q := 1 - q) (by linarith) (by linarith)
  refine ⟨√(D + D'), by positivity, fun n k => ?_⟩
  rcases lt_or_ge n k with hk | hk
  · rw [b_zero hk, mul_zero]; positivity
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases le_total k m with hm | hm
  · have := h k m hm
    push_cast; linarith
  · have := h' m k hm
    rw [← b_symm hk, Nat.add_sub_cancel_left, Nat.add_comm k m]
    push_cast; linarith


lemma gdct {F G : ℕ → ℝ → ENNReal} {f g : ℝ → ENNReal}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n)) (hg : Measurable g)
    (hle : ∀ n x, F n x ≤ G n x) (hfin : ∫⁻ x, g x ≠ ⊤)
    (hB : ∀ n, ∫⁻ x, G n x ≤ ∫⁻ x, g x)
    (hFl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hGl : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫⁻ x, F n x) atTop (𝓝 (∫⁻ x, f x)) := by
  have hfg : ∀ x, f x ≤ g x := fun x => le_of_tendsto_of_tendsto' (hFl x) (hGl x) fun n => hle n x
  have h1 : Tendsto (fun n => ∫⁻ x, min (F n x) (g x)) atTop (𝓝 (∫⁻ x, f x)) := by
    refine tendsto_lintegral_of_dominated_convergence g (fun n => (hF n).min hg)
      (fun n => Eventually.of_forall fun x => min_le_right _ _) hfin (Eventually.of_forall fun x => ?_)
    have := (hFl x).min (tendsto_const_nhds (x := g x))
    rwa [min_eq_left (hfg x)] at this
  have h2 : Tendsto (fun n => ∫⁻ x, min (G n x) (g x)) atTop (𝓝 (∫⁻ x, g x)) := by
    refine tendsto_lintegral_of_dominated_convergence g (fun n => (hG n).min hg)
      (fun n => Eventually.of_forall fun x => min_le_right _ _) hfin (Eventually.of_forall fun x => ?_)
    have := (hGl x).min (tendsto_const_nhds (x := g x))
    rwa [min_self] at this
  have h3 : ∀ n, ∫⁻ x, (G n x - g x) ≤ (∫⁻ x, g x) - ∫⁻ x, min (G n x) (g x) := by
    intro n
    have hm : ∫⁻ x, min (G n x) (g x) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (lintegral_mono fun x => min_le_right _ _)
    refine ENNReal.le_sub_of_add_le_right hm ?_
    rw [← lintegral_add_right _ ((hG n).min hg)]
    refine le_trans (le_of_eq ?_) (hB n)
    congr 1; ext x
    rcases le_total (G n x) (g x) with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, zero_add]
    · rw [min_eq_right h, tsub_add_cancel_of_le h]
  have h4 : Tendsto (fun n => (∫⁻ x, g x) - ∫⁻ x, min (G n x) (g x)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∫⁻ x, g x) (f := atTop)) h2 (Or.inl hfin)
    rwa [tsub_self] at this
  have h5 := h1.add h4
  rw [add_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h5
    (fun n => lintegral_mono fun x => min_le_left _ _) (fun n => ?_)
  refine le_trans ?_ (add_le_add le_rfl (h3 n))
  rw [← lintegral_add_left ((hF n).min hg)]
  refine lintegral_mono fun x => ?_
  rcases le_total (F n x) (g x) with h | h
  · simp only [min_eq_left h]; exact le_self_add
  · simp only [min_eq_right h]
    calc F n x ≤ G n x := hle n x
      _ ≤ g x + (G n x - g x) := le_add_tsub

lemma lint_floor (Φ : ℤ → ENNReal) : ∫⁻ y : ℝ, Φ ⌊y⌋ = ∑' k : ℤ, Φ k := by
  have h : ∫⁻ y : ℝ, Φ ⌊y⌋ = ∫⁻ y in ⋃ k : ℤ, Set.Ico (k : ℝ) (k + 1), Φ ⌊y⌋ := by
    rw [iUnion_Ico_intCast, Measure.restrict_univ]
  rw [h, lintegral_iUnion (fun _ => measurableSet_Ico) (Set.pairwise_disjoint_Ico_intCast ℝ)]
  congr 1; ext k
  rw [setLIntegral_congr_fun (g := fun _ => Φ k) measurableSet_Ico
    (fun y hy => by simp only []; rw [Int.floor_eq_iff.2 ⟨hy.1, hy.2⟩])]
  simp

lemma lint_floor' (Φ : ℤ → ENNReal) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c * ∫⁻ x : ℝ, Φ ⌊a + c * x⌋ = ∑' k : ℤ, Φ k := by
  have hm : Measurable fun y : ℝ => Φ ⌊a + y⌋ :=
    (measurable_of_countable Φ).comp (Int.measurable_floor.comp (measurable_const_add a))
  have h1 : ∫⁻ y : ℝ, Φ ⌊a + y⌋ = ENNReal.ofReal c * ∫⁻ x : ℝ, Φ ⌊a + c * x⌋ := by
    conv_lhs => rw [← Real.smul_map_volume_mul_left hc.ne']
    rw [lintegral_smul_measure, lintegral_map hm (measurable_const_mul c), abs_of_pos hc]
    rfl
  rw [← h1, ← lint_floor]
  exact lintegral_add_left_eq_self (fun y : ℝ => Φ ⌊y⌋) a

/-- extension by zero of a function on the naturals -/
noncomputable def ext0 (φ : ℕ → ℝ) (j : ℤ) : ENNReal :=
  if 0 ≤ j then ENNReal.ofReal (φ j.toNat) else 0

lemma tsum_ext0 (φ : ℕ → ℝ) : ∑' j : ℤ, ext0 φ j = ∑' k : ℕ, ENNReal.ofReal (φ k) := by
  rw [← Function.Injective.tsum_eq (Nat.cast_injective (R := ℤ))]
  · simp [ext0]
  · intro j hj
    have : 0 ≤ j := by
      by_contra h
      simp [ext0, h] at hj
    exact ⟨j.toNat, by simp [this]⟩

lemma riem {q : ℝ} (hq : 0 < q) {φ γ : ℕ → ℕ → ℝ} {f g : ℝ → ℝ}
    (hφ : ∀ n k, 0 ≤ φ n k) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hle : ∀ n k, φ n k ≤ γ n k) (h0 : ∀ n k, n < k → φ n k = 0)
    (hfi : Integrable f) (hgi : Integrable g) (hgm : Measurable g)
    (hB : ∀ n, ∑' k, ENNReal.ofReal (γ n k) ≤ ENNReal.ofReal (∫ x, g x))
    (hfl : ∀ (x : ℝ) (k : ℕ → ℕ), Tendsto (fun n : ℕ => ((k n : ℝ) - n * q) / √n) atTop (𝓝 x) →
      Tendsto (fun n : ℕ => √n * φ n (k n)) atTop (𝓝 (f x)))
    (hgl : ∀ (x : ℝ) (k : ℕ → ℕ), Tendsto (fun n : ℕ => ((k n : ℝ) - n * q) / √n) atTop (𝓝 x) →
      Tendsto (fun n : ℕ => √n * γ n (k n)) atTop (𝓝 (g x))) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), φ n k) atTop (𝓝 (∫ x, f x)) := by
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have key : ∀ x : ℝ, Tendsto (fun n : ℕ => ((⌊(n : ℝ) * q + √n * x⌋₊ : ℝ) - n * q) / √n) atTop (𝓝 x)
      ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) * q + √n * x := by
    intro x
    have e1 : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) * q + √n * x := by
      filter_upwards [hsq.eventually_ge_atTop (-x / q)] with n hn
      have : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
      rw [div_le_iff₀ hq] at hn
      have h2 := Real.sqrt_nonneg (n : ℝ)
      nlinarith
    refine ⟨?_, e1⟩
    have l1 : Tendsto (fun n : ℕ => x - (√(n : ℝ))⁻¹) atTop (𝓝 x) := by
      have := (tendsto_const_nhds (x := x)).sub (tendsto_inv_atTop_zero.comp hsq)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 tendsto_const_nhds ?_ ?_
    · filter_upwards [e1, hsq.eventually_gt_atTop 0] with n hn hs
      rw [le_div_iff₀ hs, sub_mul, inv_mul_cancel₀ hs.ne']
      linarith [Nat.lt_floor_add_one ((n : ℝ) * q + √n * x)]
    · filter_upwards [e1, hsq.eventually_gt_atTop 0] with n hn hs
      rw [div_le_iff₀ hs]
      linarith [Nat.floor_le hn]
  have pw : ∀ (ψ : ℕ → ℕ → ℝ) (h : ℝ → ℝ),
      (∀ (x : ℝ) (k : ℕ → ℕ), Tendsto (fun n : ℕ => ((k n : ℝ) - n * q) / √n) atTop (𝓝 x) →
      Tendsto (fun n : ℕ => √n * ψ n (k n)) atTop (𝓝 (h x))) → ∀ x,
      Tendsto (fun n : ℕ => ENNReal.ofReal √(n : ℝ) * ext0 (ψ n) ⌊(n : ℝ) * q + √n * x⌋) atTop
        (𝓝 (ENNReal.ofReal (h x))) := by
    intro ψ h hh x
    refine (ENNReal.tendsto_ofReal (hh x _ (key x).1)).congr' ?_
    filter_upwards [(key x).2] with n hn
    rw [ext0, if_pos (Int.floor_nonneg.2 hn), Int.floor_toNat, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have ms : ∀ (ψ : ℕ → ℕ → ℝ) (n : ℕ), Measurable fun x : ℝ =>
      ENNReal.ofReal √(n : ℝ) * ext0 (ψ n) ⌊(n : ℝ) * q + √n * x⌋ := by
    intro ψ n
    exact ((measurable_of_countable (ext0 (ψ n))).comp (Int.measurable_floor.comp
      ((measurable_const_mul _).const_add _))).const_mul _
  have it : ∀ (ψ : ℕ → ℕ → ℝ) (n : ℕ), ∫⁻ x : ℝ,
      ENNReal.ofReal √((n + 1 : ℕ) : ℝ) * ext0 (ψ (n + 1)) ⌊((n + 1 : ℕ) : ℝ) * q + √((n + 1 : ℕ) : ℝ) * x⌋
      = ∑' k, ENNReal.ofReal (ψ (n + 1) k) := by
    intro ψ n
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_floor' _ _ (by positivity), tsum_ext0]
  have main := gdct (F := fun n x => ENNReal.ofReal √((n + 1 : ℕ) : ℝ) *
      ext0 (φ (n + 1)) ⌊((n + 1 : ℕ) : ℝ) * q + √((n + 1 : ℕ) : ℝ) * x⌋)
    (G := fun n x => ENNReal.ofReal √((n + 1 : ℕ) : ℝ) *
      ext0 (γ (n + 1)) ⌊((n + 1 : ℕ) : ℝ) * q + √((n + 1 : ℕ) : ℝ) * x⌋)
    (f := fun x => ENNReal.ofReal (f x)) (g := fun x => ENNReal.ofReal (g x))
    (fun n => ms φ (n + 1)) (fun n => ms γ (n + 1)) hgm.ennreal_ofReal
    (fun n x => by
      refine mul_le_mul_right ?_ _
      unfold ext0
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (hle _ _)
      · exact le_rfl)
    (by rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg)]
        exact ENNReal.ofReal_ne_top)
    (fun n => by
      rw [it, ← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg)]
      exact hB _)
    (fun x => (tendsto_add_atTop_iff_nat 1).2 (pw φ f hfl x))
    (fun x => (tendsto_add_atTop_iff_nat 1).2 (pw γ g hgl x))
  simp only [it] at main
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf)] at main
  rw [← tendsto_add_atTop_iff_nat 1]
  have m2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp main
  rw [ENNReal.toReal_ofReal (integral_nonneg hf)] at m2
  refine m2.congr fun n => ?_
  simp only [Function.comp]
  rw [tsum_eq_sum (s := Finset.range (n + 1 + 1)), ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hφ _ _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hφ _ _)]
  intro k hk
  rw [h0 _ _ (by simpa using hk), ENNReal.ofReal_zero]

lemma H_bd {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) - u - u ^ 2 / 2| ≤ 4 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  have hR : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |u| ^ 3 := by positivity
    nlinarith
  have h2 := h.trans hR
  set R := -u + u ^ 2 / 2 + Real.log (1 + u) with hRd
  have e : (1 + u) * Real.log (1 + u) - u - u ^ 2 / 2 = -(u ^ 3 / 2) + (1 + u) * R := by
    rw [hRd]; ring
  rw [e]
  have a3 : |-(u ^ 3 / 2)| = |u| ^ 3 / 2 := by rw [abs_neg, abs_div, abs_pow]; norm_num
  have a1 : |1 + u| ≤ 3 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith
  calc _ ≤ |-(u ^ 3 / 2)| + |(1 + u) * R| := abs_add_le _ _
    _ ≤ |u| ^ 3 / 2 + 3 / 2 * (2 * |u| ^ 3) := by
        rw [a3, abs_mul]
        gcongr
    _ ≤ _ := by
        have : 0 ≤ |u| ^ 3 := by positivity
        linarith

lemma H_lim {t u : ℕ → ℝ} {z : ℝ} (hu : Tendsto u atTop (𝓝 0))
    (ht : ∀ n, 0 ≤ t n) (h : Tendsto (fun n => t n * u n ^ 2) atTop (𝓝 z)) :
    Tendsto (fun n => t n * ((1 + u n) * Real.log (1 + u n) - u n)) atTop (𝓝 (z / 2)) := by
  have hu' : Tendsto (fun n => |u n|) atTop (𝓝 0) := by simpa using hu.abs
  have h1 : Tendsto (fun n => 4 * (t n * u n ^ 2) * |u n|) atTop (𝓝 0) := by
    simpa using (h.const_mul 4).mul hu'
  have h2 : Tendsto (fun n => t n * ((1 + u n) * Real.log (1 + u n) - u n - u n ^ 2 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hu'.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ht n)]
    calc _ ≤ t n * (4 * |u n| ^ 3) := mul_le_mul_of_nonneg_left (H_bd hn) (ht n)
      _ = 4 * (t n * |u n| ^ 2) * |u n| := by ring
      _ = _ := by rw [sq_abs]
  have h3 := h2.add (h.div_const 2)
  rw [zero_add] at h3
  exact h3.congr fun n => by ring

lemma ratio_lim {q x : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((k n : ℝ) - n * q) / √n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 q) := by
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (hk.mul (tendsto_inv_atTop_zero.comp hsq)).add_const q
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : √(n : ℝ) * √n = n := Real.mul_self_sqrt n0.le
  have s0 : 0 < √(n : ℝ) := by positivity
  simp only [Function.comp]
  rw [← div_eq_mul_inv, div_div, this]
  field_simp; ring

lemma ent_lim {q x : ℝ} (h0 : 0 < q) (h1 : q < 1) {k m : ℕ → ℕ} (hkm : ∀ᶠ n in atTop, k n + m n = n)
    (hk : Tendsto (fun n : ℕ => ((k n : ℝ) - n * q) / √n) atTop (𝓝 x))
    (kp : ∀ᶠ n in atTop, k n ≠ 0) (mp : ∀ᶠ n in atTop, m n ≠ 0)
    (hm : Tendsto (fun n : ℕ => ((m n : ℝ) - n * (1 - q)) / √n) atTop (𝓝 (-x))) :
    Tendsto (fun n : ℕ => ((n : ℝ) * q / k n) ^ (k n) * ((n : ℝ) * (1 - q) / m n) ^ (m n)) atTop
      (𝓝 (Real.exp (-(x ^ 2 / (2 * (q * (1 - q))))))) := by
  have q1 : 0 < 1 - q := by linarith
  have gen : ∀ {r y : ℝ} {j : ℕ → ℕ}, 0 < r →
      Tendsto (fun n : ℕ => ((j n : ℝ) - n * r) / √n) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => ((n : ℝ) * r) * ((1 + ((j n : ℝ) / n / r - 1)) *
        Real.log (1 + ((j n : ℝ) / n / r - 1)) - ((j n : ℝ) / n / r - 1))) atTop (𝓝 (y ^ 2 / r / 2)) := by
    intro r y j hr hj
    apply H_lim
    · have := ((ratio_lim hj).div_const r).sub_const 1
      rwa [div_self hr.ne', sub_self] at this
    · intro n; positivity
    · refine ((hj.pow 2).div_const r).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_pow, Real.sq_sqrt n0.le]
      field_simp
  have G := ((gen h0 hk).add (gen q1 hm)).neg
  have e : -(x ^ 2 / q / 2 + (-x) ^ 2 / (1 - q) / 2) = -(x ^ 2 / (2 * (q * (1 - q)))) := by
    field_simp; ring
  rw [e] at G
  refine ((Real.continuous_exp.tendsto _).comp G).congr' ?_
  filter_upwards [hkm, kp, mp, eventually_gt_atTop 0] with n hn hk0 hm0 hn0
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have k0 : (0 : ℝ) < k n := by positivity
  have m0 : (0 : ℝ) < m n := by positivity
  have hs : (k n : ℝ) + m n = n := by exact_mod_cast hn
  have pw : ∀ (y : ℝ) (j : ℕ), 0 < y → y ^ j = Real.exp (j * Real.log y) := by
    intro y j hy; rw [Real.exp_nat_mul, Real.exp_log hy]
  rw [pw _ _ (by positivity), pw _ _ (by positivity), ← Real.exp_add]
  simp only [Function.comp, add_sub_cancel]
  congr 1
  have l1 : Real.log ((n : ℝ) * q / k n) = - Real.log ((k n : ℝ) / n / q) := by
    rw [← Real.log_inv]; congr 1; field_simp
  have l2 : Real.log ((n : ℝ) * (1 - q) / m n) = - Real.log ((m n : ℝ) / n / (1 - q)) := by
    rw [← Real.log_inv]; congr 1; field_simp
  rw [l1, l2]
  have c1 : (n : ℝ) * q * ((k n : ℝ) / n / q) = k n := by field_simp
  have c2 : (n : ℝ) * (1 - q) * ((m n : ℝ) / n / (1 - q)) = m n := by field_simp
  linear_combination (1 - Real.log ((k n : ℝ) / n / q)) * c1 +
    (1 - Real.log ((m n : ℝ) / n / (1 - q))) * c2 + hs

open Stirling in
lemma loc_lim {q x : ℝ} (h0 : 0 < q) (h1 : q < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((k n : ℝ) - n * q) / √n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => √n * b q n (k n)) atTop
      (𝓝 ((√(2 * Real.pi * (q * (1 - q))))⁻¹ * Real.exp (-(x ^ 2 / (2 * (q * (1 - q))))))) := by
  have q1 : 0 < 1 - q := by linarith
  have rk := ratio_lim hk
  have ev : ∀ᶠ n : ℕ in atTop, 0 < k n ∧ k n < n := by
    filter_upwards [rk.eventually_const_lt h0, rk.eventually_lt_const h1, eventually_gt_atTop 0]
      with n a1 a2 a3
    have n0 : (0 : ℝ) < n := by exact_mod_cast a3
    refine ⟨?_, ?_⟩
    · by_contra h
      have : k n = 0 := by omega
      simp [this] at a1
    · rw [div_lt_one n0] at a2; exact_mod_cast a2
  have hkm : ∀ᶠ n in atTop, k n + (n - k n) = n := ev.mono fun n h => by omega
  have kp : ∀ᶠ n in atTop, k n ≠ 0 := ev.mono fun n h => by omega
  have mp : ∀ᶠ n in atTop, n - k n ≠ 0 := ev.mono fun n h => by omega
  have hm : Tendsto (fun n : ℕ => (((n - k n : ℕ) : ℝ) - n * (1 - q)) / √n) atTop (𝓝 (-x)) := by
    refine hk.neg.congr' ?_
    filter_upwards [ev] with n hn
    rw [Nat.cast_sub hn.2.le]; ring
  have rm := ratio_lim hm
  have ck : Tendsto k atTop atTop := by
    have := rk.pos_mul_atTop h0 (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (this.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have cm : Tendsto (fun n => n - k n) atTop atTop := by
    have := rm.pos_mul_atTop q1 (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (this.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have sp : 0 < √Real.pi := by positivity
  have L1 := tendsto_stirlingSeq_sqrt_pi.div
    ((tendsto_stirlingSeq_sqrt_pi.comp ck).mul (tendsto_stirlingSeq_sqrt_pi.comp cm)) (by positivity)
  have L2 : Tendsto (fun n : ℕ => (√(2 * ((k n : ℝ) / n * (((n - k n : ℕ) : ℝ) / n))))⁻¹) atTop
      (𝓝 (√(2 * (q * (1 - q))))⁻¹) :=
    ((Real.continuous_sqrt.tendsto _).comp ((rk.mul rm).const_mul 2)).inv₀ (by simp only [ne_eq]; positivity)
  have L := (L1.mul L2).mul (ent_lim h0 h1 hkm hk kp mp hm)
  have e : √Real.pi / (√Real.pi * √Real.pi) * (√(2 * (q * (1 - q))))⁻¹ =
      (√(2 * Real.pi * (q * (1 - q))))⁻¹ := by
    rw [show 2 * Real.pi * (q * (1 - q)) = Real.pi * (2 * (q * (1 - q))) by ring,
      Real.sqrt_mul Real.pi_pos.le]
    field_simp
  rw [e] at L
  refine L.congr' ?_
  filter_upwards [ev, hkm] with n hn hn2
  obtain ⟨m, hmd⟩ : ∃ m, m = n - k n := ⟨_, rfl⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have k0 : (0 : ℝ) < k n := by exact_mod_cast hn.1
  have m0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hb := b_eq (q := q) (k := k n) (m := m) (by omega) (by omega)
  rw [hmd, hn2, ← hmd] at hb
  rw [hb]
  simp only [Function.comp, Pi.div_apply, ← hmd]
  have e2 : (√(2 * ((k n : ℝ) / n * ((m : ℝ) / n))))⁻¹ = √n * (√(2 * n) / (√(2 * k n) * √(2 * m))) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [e2]; ring

lemma b_shift {q : ℝ} (r n k : ℕ) :
    q ^ r * (b q n k * ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k : ℝ) + i + 1))) =
      b q (n + r) (k + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := b_succ (q := q) (n + r) (k + r)
    rw [← ih] at h
    push_cast at h
    rw [← add_assoc, ← add_assoc, Finset.prod_range_succ]
    have : (0 : ℝ) < (k : ℝ) + r + 1 := by positivity
    rw [← mul_left_inj' this.ne', h, pow_succ]
    field_simp

lemma gauss_int {v : ℝ} (hv : 0 < v) (m : ℕ) :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / (2 * v))) ^ (m + 1)) ∧
    ∫ x : ℝ, Real.exp (-(x ^ 2 / (2 * v))) ^ (m + 1) = √(2 * Real.pi * v) * (√((m + 1 : ℕ) : ℝ))⁻¹ := by
  have e : (fun x : ℝ => Real.exp (-(x ^ 2 / (2 * v))) ^ (m + 1)) =
      fun x : ℝ => Real.exp (-(((m + 1 : ℕ) : ℝ) / (2 * v)) * x ^ 2) := by
    ext x
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e]
  refine ⟨integrable_exp_neg_mul_sq (by positivity), ?_⟩
  rw [integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp

lemma g_bd {g : ℕ → ℝ} {c : ℝ} {r : ℕ} (hg : ∀ k, 0 ≤ g k)
    (h : Tendsto (fun k : ℕ => g k * √k ^ r) atTop (𝓝 c)) :
    ∃ G : ℝ, 0 < G ∧ ∀ n k : ℕ, k ≤ n →
      g k * √n ^ r ≤ G * ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k : ℝ) + i + 1)) := by
  obtain ⟨B, hB⟩ := h.bddAbove_range
  have hB' : ∀ k : ℕ, g k * √k ^ r ≤ B := fun k => hB ⟨k, rfl⟩
  have B0 : 0 ≤ B := le_trans (mul_nonneg (hg 0) (by positivity)) (hB' 0)
  have g1 : ∀ k : ℕ, g k * √((k : ℝ) + 1) ^ r ≤ g 0 + √2 ^ r * B := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; positivity
    · have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : √((k : ℝ) + 1) ≤ √2 * √k := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
      calc g k * √((k : ℝ) + 1) ^ r ≤ g k * (√2 * √k) ^ r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this r) (hg k)
        _ = √2 ^ r * (g k * √k ^ r) := by rw [mul_pow]; ring
        _ ≤ √2 ^ r * B := mul_le_mul_of_nonneg_left (hB' k) (by positivity)
        _ ≤ _ := by linarith [hg 0]
  refine ⟨(g 0 + √2 ^ r * B + 1) * r.factorial, by have := hg 0; positivity, fun n k hkn => ?_⟩
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have k0 : (0 : ℝ) ≤ k := by positivity
  have h1 : √(n : ℝ) ≤ √((k : ℝ) + 1) * ((n + 1) / (k + 1)) := by
    have : √((n : ℝ) + 1) ≤ √((k : ℝ) + 1) * ((n + 1) / (k + 1)) := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have : 0 ≤ ((n : ℝ) + 1) * (k + 1) * (n - k) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    exact (Real.sqrt_le_sqrt (by linarith)).trans this
  have h2 : (((n : ℝ) + 1) / (k + 1)) ^ r ≤
      r.factorial * ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k : ℝ) + i + 1)) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, ← Finset.prod_mul_distrib,
      ← Finset.card_range r, ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
    push_cast
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have i0 : (0 : ℝ) ≤ i := by positivity
    have n0 : (0 : ℝ) ≤ n := by positivity
    have : 0 ≤ (i : ℝ) * k * n := by positivity
    have : 0 ≤ (i : ℝ) * k := by positivity
    have : 0 ≤ (i : ℝ) * i * k := by positivity
    nlinarith
  have hP : 0 ≤ ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k : ℝ) + i + 1)) :=
    Finset.prod_nonneg fun i _ => by positivity
  calc g k * √n ^ r ≤ g k * (√((k : ℝ) + 1) * ((n + 1) / (k + 1))) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 r) (hg k)
    _ = (g k * √((k : ℝ) + 1) ^ r) * (((n : ℝ) + 1) / (k + 1)) ^ r := by rw [mul_pow]; ring
    _ ≤ (g 0 + √2 ^ r * B + 1) *
        (r.factorial * ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k : ℝ) + i + 1))) :=
        mul_le_mul (by linarith [g1 k]) h2 (by positivity) (by have := hg 0; positivity)
    _ = _ := by ring

lemma tendsto_of_dev {q x : ℝ} (h0 : 0 < q) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((k n : ℝ) - n * q) / √n) atTop (𝓝 x)) : Tendsto k atTop atTop := by
  have := (ratio_lim hk).pos_mul_atTop h0 (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (this.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

lemma step {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m r : ℕ) {g : ℕ → ℝ} {c : ℝ} (hg : ∀ k, 0 ≤ g k)
    (h : Tendsto (fun k : ℕ => g k * √k ^ r) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), b q n k ^ (m + 1) * g k) * √n ^ (r + m)) atTop
      (𝓝 (c * (√q ^ r)⁻¹ * (√(2 * Real.pi * (q * (1 - q))))⁻¹ ^ m * (√((m + 1 : ℕ) : ℝ))⁻¹)) := by
  have q1 : 0 < 1 - q := by linarith
  have hv : 0 < q * (1 - q) := by positivity
  have c0 : 0 ≤ c := ge_of_tendsto' h fun k => mul_nonneg (hg k) (by positivity)
  obtain ⟨C, hC, hbC⟩ := b_bd h0 h1
  obtain ⟨G, hG, hgG⟩ := g_bd hg h
  obtain ⟨A, hA⟩ : ∃ A, A = (√(2 * Real.pi * (q * (1 - q))))⁻¹ := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨I1, I2⟩ := gauss_int hv m
  obtain ⟨J1, J2⟩ := gauss_int hv 0
  simp only [zero_add, pow_one, Nat.cast_one, Real.sqrt_one, inv_one, mul_one] at J1 J2
  have AA : A * √(2 * Real.pi * (q * (1 - q))) = 1 := by rw [hA]; exact inv_mul_cancel₀ (by positivity)
  have M := riem (q := q) h0
    (φ := fun n k => b q n k ^ (m + 1) * g k * √n ^ (r + m))
    (γ := fun n k => C ^ m * G * (b q n k * ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k : ℝ) + i + 1))))
    (f := fun x => (A ^ (m + 1) * (c * (√q ^ r)⁻¹)) * Real.exp (-(x ^ 2 / (2 * (q * (1 - q))))) ^ (m + 1))
    (g := fun x => (C ^ m * G * A * (q⁻¹) ^ r) * Real.exp (-(x ^ 2 / (2 * (q * (1 - q))))))
    (fun n k => mul_nonneg (mul_nonneg (pow_nonneg (b_nonneg h0 h1 n k) _) (hg k)) (by positivity))
    (fun x => by positivity) (fun x => by positivity)
    (fun n k => by
      have hb := b_nonneg h0 h1 n k
      rcases lt_or_ge n k with hk | hk
      · simp [b_zero hk]
      · calc b q n k ^ (m + 1) * g k * √n ^ (r + m)
            = b q n k * ((√n * b q n k) ^ m * (g k * √n ^ r)) := by
              rw [mul_pow, pow_add, pow_succ]; ring
          _ ≤ b q n k * (C ^ m * (G * ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k : ℝ) + i + 1)))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) (hbC n k) m)
                (hgG n k hk) (mul_nonneg (hg k) (by positivity)) (by positivity)) hb
          _ = _ := by ring)
    (fun n k hk => by simp [b_zero hk])
    (I1.const_mul _) (J1.const_mul _) (by fun_prop)
    (fun n => by
      rw [integral_const_mul, J2, tsum_eq_sum (s := Finset.range (n + 1))]
      · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by positivity)
          (mul_nonneg (b_nonneg h0 h1 n k) (Finset.prod_nonneg fun i _ => by positivity))]
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        have : C ^ m * G * A * (q⁻¹) ^ r * √(2 * Real.pi * (q * (1 - q))) = C ^ m * G * (q⁻¹) ^ r := by
          linear_combination (C ^ m * G * (q⁻¹) ^ r) * AA
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e : ∀ k, b q n k * ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k : ℝ) + i + 1)) =
            (q⁻¹) ^ r * b q (n + r) (k + r) := by
          intro k
          rw [← b_shift, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0.ne', one_pow, one_mul]
        simp only [e]
        rw [← Finset.mul_sum]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [← b_sum q (n + r), show n + r + 1 = r + (n + 1) by ring, Finset.sum_range_add _ r]
        refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => b_nonneg h0 h1 _ _) (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => by rw [add_comm k r]
      · intro k hk
        rw [b_zero (by simpa using hk)]; simp)
    (fun x k hk => by
      have l1 := (loc_lim h0 h1 hk).pow (m + 1)
      rw [← hA] at l1
      have rk := ratio_lim hk
      have l2 := (h.comp (tendsto_of_dev h0 hk)).mul
        ((((Real.continuous_sqrt.tendsto _).comp rk).pow r).inv₀ (by positivity))
      have l := l1.mul l2
      rw [mul_pow] at l
      have ee : A ^ (m + 1) * (c * (√q ^ r)⁻¹) * Real.exp (-(x ^ 2 / (2 * (q * (1 - q))))) ^ (m + 1) =
        A ^ (m + 1) * Real.exp (-(x ^ 2 / (2 * (q * (1 - q))))) ^ (m + 1) * (c * (√q ^ r)⁻¹) := by ring
      simp only [ee]
      refine l.congr' ?_
      filter_upwards [eventually_gt_atTop 0, (tendsto_of_dev h0 hk).eventually_gt_atTop 0] with n hn hkn
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have k0 : (0 : ℝ) < k n := by exact_mod_cast hkn
      simp only [Function.comp]
      rw [Real.sqrt_div k0.le, div_pow, mul_pow, pow_succ, pow_add]
      have : 0 < √(k n : ℝ) := by positivity
      field_simp
      ring)
    (fun x k hk => by
      have l1 := loc_lim h0 h1 hk
      rw [← hA] at l1
      have rk := ratio_lim hk
      have l2 : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range r, (((n : ℝ) + i + 1) / ((k n : ℝ) + i + 1)))
          atTop (𝓝 (∏ _i ∈ Finset.range r, q⁻¹)) := by
        refine tendsto_finsetProd _ fun i _ => ?_
        have inv0 := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
        have a1 := (tendsto_const_nhds (x := (1 : ℝ))).add (inv0.const_mul ((i : ℝ) + 1))
        have a2 := rk.add (inv0.const_mul ((i : ℝ) + 1))
        rw [mul_zero, add_zero] at a1 a2
        have a3 := a1.div a2 h0.ne'
        rw [one_div] at a3
        refine a3.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have n0 : (0 : ℝ) < n := by exact_mod_cast hn
        simp only [Pi.div_apply]
        have : (0 : ℝ) < k n + i + 1 := by positivity
        have : (0 : ℝ) < k n + (i + 1) := by positivity
        field_simp
        ring_nf
      rw [Finset.prod_const, Finset.card_range] at l2
      have l := (l1.mul l2).const_mul (C ^ m * G)
      have ee : C ^ m * G * A * (q⁻¹) ^ r * Real.exp (-(x ^ 2 / (2 * (q * (1 - q))))) =
        C ^ m * G * (A * Real.exp (-(x ^ 2 / (2 * (q * (1 - q))))) * (q⁻¹) ^ r) := by ring
      simp only [ee]
      exact l.congr fun n => by ring)
  rw [integral_const_mul, I2] at M
  have ee : A ^ (m + 1) * (c * (√q ^ r)⁻¹) * (√(2 * Real.pi * (q * (1 - q))) * (√((m + 1 : ℕ) : ℝ))⁻¹)
    = c * (√q ^ r)⁻¹ * A ^ m * (√((m + 1 : ℕ) : ℝ))⁻¹ := by
    rw [pow_succ]
    linear_combination (A ^ m * (c * (√q ^ r)⁻¹) * (√((m + 1 : ℕ) : ℝ))⁻¹) * AA
  rw [ee] at M
  rw [← hA]
  exact M.congr fun n => by rw [Finset.sum_mul]

/-- the power sum over an arbitrary index set -/
def T {ι : Type} [DecidableEq ι] (t : Finset ι) (p n : ℕ) : ℕ :=
  ∑ a ∈ t.piAntidiag n, (Nat.multinomial t a) ^ p

lemma T_cons {ι : Type} [DecidableEq ι] {t : Finset ι} {i : ι} (hi : i ∉ t) (p n : ℕ) :
    T (Finset.cons i t hi) p n = ∑ k ∈ Finset.range (n + 1), n.choose k ^ p * T t p k := by
  unfold T
  rw [Finset.piAntidiag_cons, Finset.sum_disjiUnion,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k _ => n.choose k ^ p *
      ∑ a ∈ t.piAntidiag k, (Nat.multinomial t a) ^ p), ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_piAntidiag] at ha
  have ai : a i = 0 := by
    by_contra h
    exact hi (ha.2 i h)
  have hs : ∀ j ∈ t, (a + fun t => if t = i then x.swap.1 else 0) j = a j := by
    intro j hj
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [this]
  have hc : (x.2 + x.1).choose x.2 = n.choose x.1 := by
    rw [← hx, Nat.choose_symm_add, add_comm]
  rw [addRightEmbedding_apply, Nat.multinomial_cons, Finset.sum_congr rfl hs, ha.1,
    Nat.multinomial_congr hs, mul_pow]
  simp only [Pi.add_apply, ai, if_true, zero_add, Prod.fst_swap, hc]

noncomputable def KK (s m : ℕ) : ℝ :=
  (s : ℝ) ^ (s * m) / (((m + 1 : ℕ) : ℝ) ^ (s - 1) * 2 ^ (m * (s - 1)))

lemma const_step (j m : ℕ) :
    √(KK (j + 1) m / Real.pi ^ (j * m)) *
      (√(((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1)) ^ (j * m))⁻¹ *
      (√(2 * Real.pi * (((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1) *
        (1 - ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1)))))⁻¹ ^ m * (√((m + 1 : ℕ) : ℝ))⁻¹ =
    √(KK (j + 1 + 1) m / Real.pi ^ ((j + 1) * m)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ((j + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have e1 : 1 - s / (s + 1) = 1 / (s + 1) := by field_simp; ring
  have hp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  unfold KK
  rw [Nat.cast_add_one (j + 1), ← hs, e1]
  have pi0 := Real.pi_pos
  generalize ((m + 1 : ℕ) : ℝ) = p at *
  refine (pow_left_inj₀ (by positivity) (by positivity) (two_ne_zero)).1 ?_
  have sw : ∀ (y : ℝ) (e : ℕ), 0 ≤ y → (√y ^ e) ^ 2 = y ^ e := by
    intro y e hy; rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hy]
  rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow _ m, inv_pow, inv_pow _ 2, sw _ _ (by positivity),
    sw _ _ (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  simp only [Nat.add_sub_cancel, div_pow, mul_pow, add_mul, mul_add, pow_add, one_mul, mul_one, one_pow,
    pow_one, mul_comm m j]
  field_simp

lemma asym {ι : Type} [DecidableEq ι] (m : ℕ) (t : Finset ι) (ht : t.Nonempty) :
    Tendsto (fun n : ℕ => (T t (m + 1) n : ℝ) / (t.card : ℝ) ^ ((m + 1) * n) * √n ^ ((t.card - 1) * m))
      atTop (𝓝 √(KK t.card m / Real.pi ^ ((t.card - 1) * m))) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    have : ∀ n, T {a} (m + 1) n = 1 := by
      intro n
      have := T_cons (t := ∅) (i := a) (by simp) (m + 1) n
      rw [Finset.cons_empty] at this
      rw [this, Finset.sum_eq_single 0]
      · simp [T]
      · intro k _ hk
        simp [T, hk]
      · simp
    simp [this, KK]
  | cons a t ha ht ih =>
    obtain ⟨j, hj⟩ : ∃ j, t.card = j + 1 := ⟨t.card - 1, by have := ht.card_pos; omega⟩
    rw [hj] at ih
    rw [Finset.card_cons, hj]
    simp only [Nat.add_sub_cancel] at ih ⊢
    have s0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have S := step (q := ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + 1)) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith) m (j * m) (fun k => by positivity) ih
    rw [const_step] at S
    refine S.congr fun n => ?_
    rw [show j * m + m = (j + 1) * m by ring]
    congr 1
    rw [T_cons]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
    have e1 : 1 - ((j : ℝ) + 1) / ((j + 1) + 1) = 1 / ((j + 1) + 1) := by field_simp; ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    unfold b
    rw [e1, Nat.add_sub_cancel_left]
    simp only [mul_pow, div_pow, one_pow, ← pow_mul]
    rw [mul_comm (m + 1) k, show (m + 1) * (k + d) = k * (m + 1) + d * (m + 1) by ring,
      pow_add ((j : ℝ) + 1 + 1)]
    field_simp

end OMA.P_mo_147042_c2

open OMA.P_mo_147042_c2 OMA.S_mo_147042_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_147042_c2.main := by
  intro s p hs hp K
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have A := asym m (Finset.univ : Finset (Fin s)) Finset.univ_nonempty
  rw [Finset.card_univ, Fintype.card_fin] at A
  simp only [Nat.add_sub_cancel]
  rw [mul_comm m (s - 1)]
  have hK : (s : ℝ) ^ (s * m) / (((m + 1 : ℕ) : ℝ) ^ (s - 1) * 2 ^ ((s - 1) * m)) = KK s m := by
    unfold KK; rw [mul_comm m (s - 1)]
  rw [hK]
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have K0 : 0 < KK s m := by unfold KK; positivity
  generalize KK s m = K₀ at *
  generalize (s - 1) * m = e at *
  have pe : 0 < Real.pi ^ e := by positivity
  have c0 : 0 < √(K₀ / Real.pi ^ e) := by positivity
  have hv : ∀ᶠ n : ℕ in atTop, (s : ℝ) ^ ((m + 1) * n) * √(K / (Real.pi * n) ^ e) *
      (√n ^ e / (s : ℝ) ^ ((m + 1) * n)) = √(K / Real.pi ^ e) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : √(n : ℝ) ^ e = √((n : ℝ) ^ e) := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
        Real.mul_self_sqrt n0.le]
    rw [mul_pow, ← div_div, Real.sqrt_div' _ (by positivity), h1]
    have : 0 < √((n : ℝ) ^ e) := by positivity
    field_simp
  have A' : Tendsto (fun n : ℕ => (powerSum s (m + 1) n : ℝ) * (√n ^ e / (s : ℝ) ^ ((m + 1) * n)))
      atTop (𝓝 √(K₀ / Real.pi ^ e)) := A.congr fun n => by
    change (powerSum s (m + 1) n : ℝ) / _ * _ = _
    ring
  constructor
  · intro h
    have h2 := (h.mul (IsEquivalent.refl (u := fun n : ℕ => √n ^ e / (s : ℝ) ^ ((m + 1) * n)))).tendsto_nhds A'
    have h3 : √(K₀ / Real.pi ^ e) = √(K / Real.pi ^ e) :=
      tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (hv.mono fun n hn => hn.symm))
    have Kp : 0 < K / Real.pi ^ e := Real.sqrt_pos.1 (h3 ▸ c0)
    have h4 := (Real.sqrt_inj (by positivity) Kp.le).1 h3
    field_simp at h4
    exact h4.symm
  · rintro rfl
    have B' : Tendsto (fun n : ℕ => (s : ℝ) ^ ((m + 1) * n) * √(K / (Real.pi * n) ^ e) *
      (√n ^ e / (s : ℝ) ^ ((m + 1) * n))) atTop (𝓝 √(K / Real.pi ^ e)) :=
      tendsto_const_nhds.congr' (hv.mono fun n hn => hn.symm)
    have E := ((isEquivalent_const_iff_tendsto c0.ne').2 A').trans
      ((isEquivalent_const_iff_tendsto c0.ne').2 B').symm
    have E2 := E.mul (IsEquivalent.refl (u := fun n : ℕ => (√n ^ e / (s : ℝ) ^ ((m + 1) * n))⁻¹))
    refine (E2.congr_left ?_).congr_right ?_ <;>
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have : √(n : ℝ) ^ e / (s : ℝ) ^ ((m + 1) * n) ≠ 0 := by positivity
      simp only [Pi.mul_apply]
      exact mul_inv_cancel_right₀ this _
