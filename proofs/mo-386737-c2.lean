import OMAStatements.S_mo_386737_c2

namespace OMA.P_mo_386737_c2

open MeasureTheory OMA.S_mo_386737_c2 Set Filter

lemma mp_shift : MeasurePreserving (fun v : ℝ => v + 1) volume volume :=
  measurePreserving_add_right volume 1

lemma me_shift : MeasurableEmbedding (fun v : ℝ => v + 1) :=
  (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding

lemma pre_shift : (fun v : ℝ => v + 1) ⁻¹' Ioi 1 = Ioi 0 := by
  ext v; simp

lemma int_shift (f : ℝ → ℂ) : ∫ v in Ioi (0 : ℝ), f (v + 1) = ∫ t in Ioi (1 : ℝ), f t := by
  rw [← pre_shift]
  exact mp_shift.setIntegral_preimage_emb me_shift f (Ioi 1)

lemma int_scale (f : ℝ → ℂ) :
    ∫ v in Ioi (0 : ℝ), f (2 * v + 1) = 1 / 2 * ∫ t in Ioi (1 : ℝ), f t := by
  rw [integral_comp_mul_left_Ioi (fun u => f (u + 1)) 0 (by norm_num : (0 : ℝ) < 2), mul_zero,
    int_shift]
  simp

lemma int_scale' (f : ℝ → ℂ) :
    ∫ t in Ioi (1 : ℝ), f t = ∫ v in Ioi (0 : ℝ), 2 * f (2 * v + 1) := by
  rw [integral_const_mul, int_scale]; ring

lemma integrable_real (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-r * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := r)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith) one_pos hr
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

lemma norm_exp (p : ℂ) (t : ℝ) : ‖Complex.exp (-p * t)‖ = Real.exp (-p.re * t) := by
  rw [Complex.norm_exp]; simp

lemma zle {x : ℝ} (hx : 1 ≤ x) (n : ℤ) : x ^ n ≤ x ^ n.natAbs := by
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ hx (by omega)

lemma integrable_E (n : ℤ) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-p * t)) (Ioi 1) := by
  have h := (integrable_real n.natAbs hp).mono_set (Ioi_subset_Ioi (zero_le_one' ℝ))
  refine Integrable.mono' h ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have : (t : ℂ) ≠ 0 := by
      have : (0 : ℝ) < t := lt_trans one_pos ht
      exact_mod_cast this.ne'
    exact (((continuousAt_zpow₀ _ n (Or.inl this)).comp
      Complex.continuous_ofReal.continuousAt).mul (by fun_prop)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 : (1 : ℝ) ≤ t := le_of_lt ht
    rw [norm_mul, norm_exp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (zle h1 n) (Real.exp_nonneg _)

lemma cont_g (ν k : ℤ) (α : ℕ) (p : ℂ) : ContinuousOn (g ν k α p) (Ici 0) := by
  intro v hv
  have hv0 : (0 : ℝ) ≤ v := hv
  have h1 : (v : ℂ) + 1 ≠ 0 := by
    have : v + 1 ≠ 0 := by positivity
    exact_mod_cast this
  have h2 : 2 * (v : ℂ) + 1 ≠ 0 := by
    have : 2 * v + 1 ≠ 0 := by positivity
    exact_mod_cast this
  unfold g
  simp only [zpow_natCast]
  refine ContinuousAt.continuousWithinAt ?_
  refine ((ContinuousAt.mul ?_ ?_).mul (by fun_prop)).mul (by fun_prop)
  · exact ContinuousAt.zpow₀ (by fun_prop) _ (Or.inl h1)
  · exact ContinuousAt.zpow₀ (by fun_prop) _ (Or.inl h2)

lemma integrable_g (ν k : ℤ) (α : ℕ) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (g ν k α p) (Ioi 0) := by
  have h0 := (integrable_real (ν.natAbs + k.natAbs + α) hp).mono_set
    (Ioi_subset_Ioi (zero_le_one' ℝ))
  have h := (mp_shift.integrableOn_comp_preimage me_shift).2 h0
  rw [pre_shift] at h
  have h' := h.const_mul (2 ^ k.natAbs * Real.exp p.re)
  refine Integrable.mono' h' (((cont_g ν k α p).mono Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : (0 : ℝ) < v := hv
  have e1 : ‖(v : ℂ) + 1‖ = v + 1 := by
    rw [show (v : ℂ) + 1 = ((v + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have e2 : ‖2 * (v : ℂ) + 1‖ = 2 * v + 1 := by
    rw [show 2 * (v : ℂ) + 1 = ((2 * v + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  unfold g
  rw [norm_mul, norm_mul, norm_mul, norm_exp, norm_zpow, norm_zpow, norm_zpow, e1, e2,
    Complex.norm_real, Real.norm_of_nonneg hv0.le, zpow_natCast]
  have b1 : (v + 1) ^ ν ≤ (v + 1) ^ ν.natAbs := zle (by linarith) ν
  have b2 : (2 * v + 1) ^ k ≤ 2 ^ k.natAbs * (v + 1) ^ k.natAbs := by
    refine (zle (by linarith) k).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have b3 : v ^ α ≤ (v + 1) ^ α := pow_le_pow_left₀ hv0.le (by linarith) _
  have b4 : Real.exp (-p.re * v) = Real.exp p.re * Real.exp (-p.re * (v + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p.re * v)
      ≤ (v + 1) ^ ν.natAbs * (2 ^ k.natAbs * (v + 1) ^ k.natAbs) * (v + 1) ^ α *
        Real.exp (-p.re * v) := by
        gcongr
    _ = _ := by
        rw [b4]; simp only [Function.comp]; ring

lemma not_integrable_g (ν k α : ℤ) (p : ℂ) (hα : α < 0) :
    ¬ IntegrableOn (g ν k α p) (Ioi 0) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, α = -1 - m := ⟨(-1 - α).toNat, by omega⟩
  have h1 : IntegrableOn (g ν k α p) (Ioc 0 1) := h.mono_set Ioc_subset_Ioi_self
  have hc : ContinuousOn (g (-ν) (-k) m (-p)) (Icc 0 1) :=
    (cont_g (-ν) (-k) m (-p)).mono Icc_subset_Ici_self
  have h2 := h1.mul_continuousOn_of_subset hc measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have h3 : IntegrableOn (fun v : ℝ => v⁻¹) (Ioc 0 1) := by
    refine h2.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : (0 : ℝ) < v := hv.1
    have h1 : (v : ℂ) + 1 ≠ 0 := by
      have : v + 1 ≠ 0 := by positivity
      exact_mod_cast this
    have h2 : 2 * (v : ℂ) + 1 ≠ 0 := by
      have : 2 * v + 1 ≠ 0 := by positivity
      exact_mod_cast this
    have h3 : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
    have : g ν k α p v * g (-ν) (-k) m (-p) v = ((v⁻¹ : ℝ) : ℂ) := by
      unfold g
      have e : Complex.exp (-p * v) * Complex.exp (- -p * v) = 1 := by
        rw [← Complex.exp_add]; simp
      have e3 : (v : ℂ) ^ α * (v : ℂ) ^ (m : ℤ) = (v : ℂ)⁻¹ := by
        rw [← zpow_add₀ h3, hm, ← zpow_neg_one]; congr 1; ring
      have e1 : ((v : ℂ) + 1) ^ ν * ((v : ℂ) + 1) ^ (-ν) = 1 := by
        rw [← zpow_add₀ h1]; simp
      have e2 : (2 * (v : ℂ) + 1) ^ k * (2 * (v : ℂ) + 1) ^ (-k) = 1 := by
        rw [← zpow_add₀ h2]; simp
      calc _ = (((v : ℂ) + 1) ^ ν * ((v : ℂ) + 1) ^ (-ν)) *
            ((2 * (v : ℂ) + 1) ^ k * (2 * (v : ℂ) + 1) ^ (-k)) *
            ((v : ℂ) ^ α * (v : ℂ) ^ (m : ℤ)) *
            (Complex.exp (-p * v) * Complex.exp (- -p * v)) := by ring
        _ = _ := by rw [e, e1, e2, e3]; push_cast; ring
    simp only [this, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hv0.le)]
  have h4 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).2 h3
  rw [intervalIntegrable_inv_iff] at h4
  simp at h4

lemma sub_one_pow' (x : ℂ) (n : ℕ) :
    (x - 1) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * (-1) ^ (n - i) * x ^ i := by
  rw [sub_eq_add_neg, add_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma add_one_pow' (x : ℂ) (n : ℕ) :
    (x + 1) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * x ^ i := by
  rw [add_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- integral of a double sum -/
lemma int_sum (M N : ℕ) (c : ℕ → ℕ → ℂ) (e : ℕ → ℕ → ℤ) {p : ℂ} (hp : 0 < p.re) (K : ℂ) :
    ∫ t in Ioi (1 : ℝ), K * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
      c i j * ((t : ℂ) ^ e i j * Complex.exp (-p * t)) =
    K * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, c i j * E (e i j) p := by
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; rfl
    · intro j _
      exact (integrable_E (e i j) hp).const_mul _
  · intro i _
    refine integrable_finsetSum _ fun j _ => ?_
    exact (integrable_E (e i j) hp).const_mul _

lemma L_eq_A (ν : ℤ) (k α : ℕ) {p : ℂ} (hp : 0 < p.re) : L ν k α p = A ν k α p := by
  unfold A
  rw [← int_sum _ _ _ _ hp, ← int_shift]
  unfold L
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  have h1 : (v : ℂ) + 1 ≠ 0 := by
    have : v + 1 ≠ 0 := by positivity
    exact_mod_cast this
  have e1 : (v : ℂ) ^ α = ∑ i ∈ Finset.range (α + 1), (α.choose i : ℂ) * (-1) ^ (α - i) *
      ((v : ℂ) + 1) ^ i := by
    rw [← sub_one_pow' ((v : ℂ) + 1) α]; congr 1; ring
  have e2 : (2 * (v : ℂ) + 1) ^ k = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
      (-1) ^ (k - i) * (2 * ((v : ℂ) + 1)) ^ i := by
    rw [← sub_one_pow' (2 * ((v : ℂ) + 1)) k]; congr 1; ring
  have e3 : Complex.exp (-p * v) = Complex.exp p * Complex.exp (-p * (v + 1)) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [g, zpow_natCast]
  rw [e1, e2, e3]
  push_cast
  rw [mul_assoc (((v : ℂ) + 1) ^ ν), mul_comm (∑ i ∈ Finset.range (k + 1), _),
    Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [zpow_add₀ h1, zpow_add₀ h1, zpow_natCast, zpow_natCast, mul_pow, pow_add]
  ring

lemma L_eq_B (ν : ℕ) (k : ℤ) (α : ℕ) {p : ℂ} (hp : 0 < p.re) : L ν k α p = B ν k α p := by
  have hp2 : 0 < (p / 2).re := by simpa using hp
  unfold B
  rw [← int_sum _ _ _ _ hp2, int_scale']
  unfold L
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  have h1 : 2 * (v : ℂ) + 1 ≠ 0 := by
    have : 2 * v + 1 ≠ 0 := by positivity
    exact_mod_cast this
  have e1 : (v : ℂ) ^ α = (∑ i ∈ Finset.range (α + 1), (α.choose i : ℂ) * (-1) ^ (α - i) *
      (2 * (v : ℂ) + 1) ^ i) / 2 ^ α := by
    rw [← sub_one_pow' (2 * (v : ℂ) + 1) α, ← div_pow]; congr 1; ring
  have e2 : ((v : ℂ) + 1) ^ ν = (∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℂ) *
      (2 * (v : ℂ) + 1) ^ i) / 2 ^ ν := by
    rw [← add_one_pow' (2 * (v : ℂ) + 1) ν, ← div_pow]; congr 1; ring
  have e3 : Complex.exp (-p * v) = Complex.exp (p / 2) * Complex.exp (-(p / 2) * (2 * v + 1)) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [g, zpow_natCast]
  rw [e1, e2, e3]
  push_cast
  have key : ∀ X Y Z U V : ℂ, X / 2 ^ ν * Z * (Y / 2 ^ α) * (U * V) =
      2 * (U / 2 ^ (α + ν + 1) * (Y * X * Z * V)) := by
    intro X Y Z U V
    field_simp
    ring
  rw [key, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [zpow_add₀ h1, zpow_add₀ h1, zpow_natCast, zpow_natCast]
  ring

lemma L_neg (a b α : ℕ) {p : ℂ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 0 < p.re) :
    L (-(a : ℤ)) (-(b : ℤ)) α p =
        (∑ m ∈ Finset.range a, ((a + b - 1).choose m : ℂ) * 2 ^ m * (-1) ^ (a + b - 1 - m) *
          A ((m : ℤ) - a) (a - 1 - m) α p) +
        ∑ m ∈ Finset.Ico a (a + b), ((a + b - 1).choose m : ℂ) * 2 ^ m *
          (-1) ^ (a + b - 1 - m) * B (m - a) ((a : ℤ) - 1 - m) α p := by
  have h1 : L (-(a : ℤ)) (-(b : ℤ)) α p = ∑ m ∈ Finset.range (a + b),
      ((a + b - 1).choose m : ℂ) * 2 ^ m * (-1) ^ (a + b - 1 - m) *
        L ((m : ℤ) - a) ((a : ℤ) - 1 - m) α p := by
    unfold L
    simp only [← integral_const_mul]
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : (0 : ℝ) < v := hv
      have h1 : (v : ℂ) + 1 ≠ 0 := by
        have : v + 1 ≠ 0 := by positivity
        exact_mod_cast this
      have h2 : 2 * (v : ℂ) + 1 ≠ 0 := by
        have : 2 * v + 1 ≠ 0 := by positivity
        exact_mod_cast this
      have one : (1 : ℂ) = ∑ m ∈ Finset.range (a + b), (2 * ((v : ℂ) + 1)) ^ m *
          (-(2 * (v : ℂ) + 1)) ^ (a + b - 1 - m) * ((a + b - 1).choose m : ℂ) := by
        have := add_pow (2 * ((v : ℂ) + 1)) (-(2 * (v : ℂ) + 1)) (a + b - 1)
        rw [show a + b - 1 + 1 = a + b by omega] at this
        rw [← this, show 2 * ((v : ℂ) + 1) + -(2 * (v : ℂ) + 1) = 1 by ring, one_pow]
      change g _ _ _ _ _ = ∑ m ∈ Finset.range (a + b), _
      refine (mul_one _).symm.trans ((congrArg (g (-(a : ℤ)) (-(b : ℤ)) α p v * ·) one).trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      unfold g
      have e1 : ((v : ℂ) + 1) ^ ((m : ℤ) - a) = ((v : ℂ) + 1) ^ (-(a : ℤ)) * ((v : ℂ) + 1) ^ m := by
        rw [← zpow_natCast, ← zpow_add₀ h1]; congr 1; ring
      have e2 : (2 * (v : ℂ) + 1) ^ ((a : ℤ) - 1 - m) =
          (2 * (v : ℂ) + 1) ^ (-(b : ℤ)) * (2 * (v : ℂ) + 1) ^ (a + b - 1 - m) := by
        rw [← zpow_natCast, ← zpow_add₀ h2]; congr 1; omega
      rw [e1, e2, mul_pow, neg_pow (2 * (v : ℂ) + 1)]
      ring
    · intro m _
      exact (integrable_g _ _ α hp).const_mul _
  rw [h1, ← Finset.sum_range_add_sum_Ico _ (show a ≤ a + b by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    rw [← L_eq_A _ _ _ hp, show ((a - 1 - m : ℕ) : ℤ) = (a : ℤ) - 1 - m by omega]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ico.1 hm
    rw [← L_eq_B _ _ _ hp, show ((m - a : ℕ) : ℤ) = (m : ℤ) - a by omega]

lemma tendsto_zero (n : ℤ) {p : ℂ} (hp : 0 < p.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-p * t)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n.natAbs
  have h2 : Tendsto (fun t : ℝ => t ^ n.natAbs * Real.exp (-p.re * t)) atTop (nhds 0) := by
    have h3 := (h.comp (tendsto_id.const_mul_atTop hp)).const_mul ((p.re ^ n.natAbs)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr fun t => ?_
    simp only [Function.comp, id]
    rw [mul_pow, neg_mul]
    field_simp
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t h1
  rw [norm_mul, norm_exp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (zle h1 n) (Real.exp_nonneg _)

lemma deriv_term (n : ℤ) (p : ℂ) {t : ℝ} (ht : (t : ℂ) ≠ 0 ∨ 0 ≤ n) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ n * Complex.exp (-p * t))
      (n * ((t : ℂ) ^ (n - 1) * Complex.exp (-p * t)) -
        p * ((t : ℂ) ^ n * Complex.exp (-p * t))) t := by
  have h1 := hasDerivAt_zpow n (t : ℂ) ht
  have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-p * z)) (Complex.exp (-p * t) * (-p * 1)) t :=
    ((hasDerivAt_id (t : ℂ)).const_mul (-p)).cexp
  have h3 := (h1.mul h2).comp_ofReal
  refine h3.congr_deriv ?_
  ring

lemma E_parts (n : ℤ) {p : ℂ} (hp : 0 < p.re) :
    n * E (n - 1) p - p * E n p = -Complex.exp (-p) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (1 : ℝ)) (m := (0 : ℂ))
    (fun t (ht : t ∈ Ici (1 : ℝ)) => deriv_term n p (t := t) (Or.inl (by
      have : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
      exact_mod_cast this.ne')))
    (((integrable_E (n - 1) hp).const_mul _).sub ((integrable_E n hp).const_mul _))
    (tendsto_zero n hp)
  rw [integral_sub ((integrable_E (n - 1) hp).const_mul _) ((integrable_E n hp).const_mul _),
    integral_const_mul, integral_const_mul] at h
  simpa [E] using h

lemma E_nat (n : ℕ) {p : ℂ} (hp : 0 < p.re) :
    E n p = Complex.exp (-p) *
        ∑ r ∈ Finset.range (n + 1), (n.factorial : ℂ) / (r.factorial : ℂ) / p ^ (n + 1 - r) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  induction n with
  | zero =>
    have h := E_parts 0 hp
    simp at h ⊢
    field_simp
    linear_combination h
  | succ n ih =>
    have h := E_parts (n + 1 : ℕ) hp
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, ih] at h
    have h' : E (n + 1 : ℕ) p = (Complex.exp (-p) + (n + 1) * (Complex.exp (-p) *
        ∑ r ∈ Finset.range (n + 1), (n.factorial : ℂ) / (r.factorial : ℂ) / p ^ (n + 1 - r))) / p := by
      rw [eq_div_iff hp0]
      generalize E ((n + 1 : ℕ) : ℤ) p = X at h ⊢
      push_cast at h
      linear_combination -h
    rw [h', Finset.sum_range_succ _ (n + 1)]
    have hs : ∑ r ∈ Finset.range (n + 1),
        ((n + 1).factorial : ℂ) / (r.factorial : ℂ) / p ^ (n + 1 + 1 - r) =
        (n + 1) / p * ∑ r ∈ Finset.range (n + 1),
          (n.factorial : ℂ) / (r.factorial : ℂ) / p ^ (n + 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.1 hr
      rw [show n + 1 + 1 - r = (n + 1 - r) + 1 by omega, Nat.factorial_succ]
      have : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      push_cast
      field_simp
      ring
    rw [hs, div_self (by exact_mod_cast (n + 1).factorial_ne_zero),
      show n + 1 + 1 - (n + 1) = 1 by omega]
    field_simp
    ring

lemma E_neg (n : ℕ) {p : ℂ} (hp : 0 < p.re) :
    E (-(n : ℤ) - 1) p = (-p) ^ n / (n.factorial : ℂ) * E (-1) p +
        Complex.exp (-p) / (n.factorial : ℂ) *
          ∑ r ∈ Finset.range n, (-p) ^ r * ((n - 1 - r).factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := E_parts (-(n : ℤ) - 1) hp
    rw [ih] at h
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [show -((n + 1 : ℕ) : ℤ) - 1 = -(n : ℤ) - 1 - 1 by push_cast; ring,
      Finset.sum_range_succ', Nat.factorial_succ]
    have hs : ∑ r ∈ Finset.range n, (-p) ^ (r + 1) * ((n + 1 - 1 - (r + 1)).factorial : ℂ) =
        -p * ∑ r ∈ Finset.range n, (-p) ^ r * ((n - 1 - r).factorial : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show n + 1 - 1 - (r + 1) = n - 1 - r by omega]
      ring
    rw [hs]
    push_cast at h ⊢
    simp only [Nat.sub_zero, pow_zero, one_mul]
    generalize ∑ r ∈ Finset.range n, (-p) ^ r * ((n - 1 - r).factorial : ℂ) = T at *
    generalize E (-(n : ℤ) - 1 - 1) p = X at *
    generalize E (-1) p = Y at *
    have hX : X = (Complex.exp (-p) - p * ((-p) ^ n / (n.factorial : ℂ) * Y +
        Complex.exp (-p) / (n.factorial : ℂ) * T)) / (n + 1) := by
      rw [eq_div_iff hn]
      linear_combination -h
    rw [hX, pow_succ]
    field_simp
    ring

lemma integrable_pow (n : ℕ) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ (n : ℤ) * Complex.exp (-p * v)) (Ioi 0) := by
  have h := integrable_g 0 0 n hp
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp [g]

lemma int_pow (n : ℕ) {p : ℂ} (hp : 0 < p.re) :
    ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (n : ℤ) * Complex.exp (-p * v) =
      (n.factorial : ℂ) / p ^ (n + 1) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  induction n with
  | zero =>
    have i0 := integrable_pow 0 hp
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (m := (0 : ℂ))
      (fun t (_ : t ∈ Ici (0 : ℝ)) => deriv_term 0 p (t := t) (Or.inr le_rfl))
      (IntegrableOn.congr_fun (i0.const_mul (-p)) (fun v _ => by simp) measurableSet_Ioi) (tendsto_zero 0 hp)
    simp only [Int.cast_zero, zero_mul, zero_sub, integral_neg, integral_const_mul] at h
    simp at h ⊢
    field_simp
    linear_combination h
  | succ n ih =>
    have i0 := integrable_pow n hp
    have i1 := integrable_pow (n + 1) hp
    have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (m := (0 : ℂ))
      (fun t (_ : t ∈ Ici (0 : ℝ)) => deriv_term (n + 1 : ℕ) p (t := t) (Or.inr (by positivity)))
      (by rw [e]; exact (i0.const_mul _).sub (i1.const_mul _)) (tendsto_zero (n + 1 : ℕ) hp)
    rw [e, integral_sub (i0.const_mul _) (i1.const_mul _), integral_const_mul,
      integral_const_mul, ih] at h
    have z : ((0 : ℝ) : ℂ) ^ ((n + 1 : ℕ) : ℤ) = 0 := by
      rw [zpow_natCast]; simp
    rw [z, zero_mul, sub_zero] at h
    generalize ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((n + 1 : ℕ) : ℤ) * Complex.exp (-p * v) = X at *
    have hX : X = ((n : ℂ) + 1) * ((n.factorial : ℂ) / p ^ (n + 1)) / p := by
      rw [eq_div_iff hp0]
      push_cast at h
      linear_combination -h
    rw [hX, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma L_nat (ν k α : ℕ) {p : ℂ} (hp : 0 < p.re) :
    L ν k α p = ∑ i ∈ Finset.range (ν + 1), ∑ j ∈ Finset.range (k + 1),
        (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
          ((i + j + α).factorial : ℂ) / p ^ (i + j + α + 1) := by
  have h : ∀ i j : ℕ, (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
          ((i + j + α).factorial : ℂ) / p ^ (i + j + α + 1) =
      ∫ v in Ioi (0 : ℝ), (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
        ((v : ℂ) ^ ((i + j + α : ℕ) : ℤ) * Complex.exp (-p * v)) := by
    intro i j
    rw [integral_const_mul, int_pow _ hp]; ring
  simp only [h]
  have hi : ∀ i j : ℕ, IntegrableOn (fun v : ℝ => (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
        ((v : ℂ) ^ ((i + j + α : ℕ) : ℤ) * Complex.exp (-p * v))) (Ioi 0) :=
    fun i j => (integrable_pow _ hp).const_mul _
  have hs : ∀ i ∈ Finset.range (ν + 1), ∑ j ∈ Finset.range (k + 1),
      ∫ v in Ioi (0 : ℝ), (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
        ((v : ℂ) ^ ((i + j + α : ℕ) : ℤ) * Complex.exp (-p * v)) =
      ∫ v in Ioi (0 : ℝ), ∑ j ∈ Finset.range (k + 1), (ν.choose i : ℂ) * (k.choose j : ℂ) * 2 ^ j *
        ((v : ℂ) ^ ((i + j + α : ℕ) : ℤ) * Complex.exp (-p * v)) :=
    fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm
  rw [Finset.sum_congr rfl hs, ← integral_finsetSum _
    fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  unfold L
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  simp only [g, zpow_natCast]
  rw [add_one_pow', add_one_pow', Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

end OMA.P_mo_386737_c2

open OMA.P_mo_386737_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_386737_c2.main := by
  refine ⟨fun ν k α p hp => ⟨fun h => ?_, fun h => ?_⟩, fun ν k α p hp => L_nat ν k α hp,
    fun ν k α p hp => L_eq_A ν k α hp, fun ν k α p hp => L_eq_B ν k α hp,
    fun a b α p ha hb hp => L_neg a b α ha hb hp, fun n p hp => E_nat n hp,
    fun n p hp => E_neg n hp⟩
  · by_contra hα
    exact not_integrable_g ν k α p (not_le.1 hα) h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact integrable_g ν k m hp
