import OMAStatements.S_mo_184890_c2

open MeasureTheory Set Filter Topology OMA.S_mo_184890_c2

namespace OMA.P_mo_184890_c2

theorem ae_diff {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), DifferentiableWithinAt ℝ f (Icc 0 1) x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hf.ae_differentiableAt] with x hx h
  exact (hx (by rwa [uIcc_of_le zero_le_one])).differentiableWithinAt

theorem uD : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one

theorem D_succ (q : ℕ) (f : ℝ → ℝ) (x : ℝ) : D (q+1) f x = derivWithin (D q f) (Icc 0 1) x := by
  unfold D; rw [iteratedDerivWithin_succ]

theorem D_smooth {P : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P) (q : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    D q P x = iteratedDeriv q P x :=
  iteratedDerivWithin_eq_iteratedDeriv uD ((hP.of_le le_top).contDiffAt) hx

theorem smooth_iter {P : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P) (q : ℕ) : ContDiff ℝ ⊤ (iteratedDeriv q P) := by
  induction q with
  | zero => simpa using hP
  | succ n ih => rw [iteratedDeriv_succ]; exact ContDiff.deriv' (by simpa using ih)

theorem smooth_mem {P : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P) (m : ℕ) : InSobolev m P := by
  have e : ∀ q, EqOn (iteratedDeriv q P) (D q P) (Icc 0 1) := fun q x hx => (D_smooth hP q hx).symm
  have c : ∀ q, ContDiffOn ℝ ⊤ (D q P) (Icc 0 1) := fun q =>
    (smooth_iter hP q).contDiffOn.congr fun x hx => (e q hx).symm
  refine ⟨fun q _ => (c q).differentiableOn (by simp), fun q _ => ?_, ?_⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le zero_le_one]
    exact (c q).of_le le_top
  · have h := (c m).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
    exact MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))

theorem iter_bern (k q : ℕ) : iteratedDeriv q (fun x => bernoulliFun k x / (k : ℕ).factorial) =
    fun x => if q ≤ k then bernoulliFun (k - q) x / ((k - q : ℕ).factorial : ℝ) else 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rcases lt_trichotomy q k with h | h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have e1 : q + d + 1 - q = d + 1 := by omega
      have e2 : q + d + 1 - (q + 1) = d := by omega
      have h1 : q ≤ q + d + 1 := by omega
      have h2 : q + 1 ≤ q + d + 1 := by omega
      simp only [e1, e2, h1, h2, if_true]
      rw [deriv_div_const, (hasDerivAt_bernoulliFun (d+1) x).deriv, Nat.factorial_succ]
      have : ((d.factorial : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      try simp
    · subst h
      simp [bernoulliFun_zero]
    · have h1 : ¬ q ≤ k := by omega
      have h2 : ¬ q + 1 ≤ k := by omega
      simp [h1, h2]

theorem iter_cos (c w φ : ℝ) (q : ℕ) : iteratedDeriv q (fun x => c * Real.cos (w * x - φ)) =
    fun x => c * w ^ q * Real.cos (w * x - φ + q * (Real.pi / 2)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have h : HasDerivAt (fun x => c * w ^ q * Real.cos (w * x - φ + q * (Real.pi / 2)))
        (c * w ^ q * (-Real.sin (w * x - φ + q * (Real.pi / 2)) * (w * 1))) x :=
      (((((hasDerivAt_id x).const_mul w).sub_const φ).add_const _).cos).const_mul _
    rw [h.deriv]
    have : w * x - φ + ((q + 1 : ℕ) : ℝ) * (Real.pi / 2) = (w * x - φ + q * (Real.pi / 2)) + Real.pi / 2 := by
      push_cast; ring
    rw [this, Real.cos_add_pi_div_two]
    ring

theorem int_cos (n : ℤ) (θ : ℝ) : ∫ x in (0:ℝ)..1, Real.cos (2 * Real.pi * n * x + θ) =
    if n = 0 then Real.cos θ else 0 := by
  split_ifs with h
  · subst h; simp
  · have h0 : 2 * Real.pi * (n:ℝ) ≠ 0 := by
      have : (n:ℝ) ≠ 0 := by exact_mod_cast h
      positivity
    rw [intervalIntegral.integral_comp_mul_add (f := Real.cos) h0, integral_cos]
    have : 2 * Real.pi * (n:ℝ) * 1 + θ = θ + n * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
    simp

theorem int_cos_cos (n k : ℕ) (a b : ℝ) :
    ∫ x in (0:ℝ)..1, Real.cos (2 * Real.pi * (n + 1) * x + a) * Real.cos (2 * Real.pi * (k + 1) * x + b) =
    if n = k then Real.cos (a - b) / 2 else 0 := by
  have e : ∀ x : ℝ, Real.cos (2 * Real.pi * (n + 1) * x + a) * Real.cos (2 * Real.pi * (k + 1) * x + b)
      = (1/2) * Real.cos (2 * Real.pi * ((n - k : ℤ) : ℝ) * x + (a - b)) +
        (1/2) * Real.cos (2 * Real.pi * ((n + k + 2 : ℤ) : ℝ) * x + (a + b)) := by
    intro x
    have e1 : 2 * Real.pi * ((n - k : ℤ) : ℝ) * x + (a - b) =
      (2 * Real.pi * (n + 1) * x + a) - (2 * Real.pi * (k + 1) * x + b) := by push_cast; ring
    have e2 : 2 * Real.pi * ((n + k + 2 : ℤ) : ℝ) * x + (a + b) =
      (2 * Real.pi * (n + 1) * x + a) + (2 * Real.pi * (k + 1) * x + b) := by push_cast; ring
    rw [e1, e2]
    generalize 2 * Real.pi * (n + 1) * x + a = u
    generalize 2 * Real.pi * (k + 1) * x + b = v
    rw [Real.cos_sub, Real.cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos, int_cos]
  have h2 : ¬ ((n + k + 2 : ℤ) = 0) := by omega
  have h1 : ((n - k : ℤ) = 0) ↔ n = k := by omega
  simp only [h1, h2, if_false]
  split_ifs <;> ring

theorem memLp_ii {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc (0:ℝ) 1))) :
    MemLp g 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
  rwa [restrict_Ioc_eq_restrict_Icc]

theorem ii_of_memLp {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc (0:ℝ) 1))) :
    IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (memLp_ii hg).integrable (by norm_num)

theorem hs_of {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (hf : ∀ n, f n = g n) (ha : a = b) :
    HasSum g b := by
  rw [← ha, ← funext hf]; exact h

theorem parseval_aux {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc (0:ℝ) 1))) :
    HasSum (fun n : ℕ => 2 * ((∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * (n + 1) * x)) ^ 2 +
      (∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * (n + 1) * x)) ^ 2))
      ((∫ x in (0:ℝ)..1, g x ^ 2) - (∫ x in (0:ℝ)..1, g x) ^ 2) := by
  have hi := ii_of_memLp hg
  have h := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) (f := fun x => (g x : ℂ)) (memLp_ii hg).ofReal
  have hc : ∀ n : ℤ, ‖fourierCoeffOn (zero_lt_one' ℝ) (fun x => (g x : ℂ)) n‖ ^ 2 =
      (∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * n * x)) ^ 2 +
      (∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * n * x)) ^ 2 := by
    intro n
    have i1 : IntervalIntegrable (fun x => g x * Real.cos (2 * Real.pi * n * x)) volume 0 1 :=
      hi.mul_continuousOn (by fun_prop)
    have i2 : IntervalIntegrable (fun x => g x * Real.sin (2 * Real.pi * n * x)) volume 0 1 :=
      hi.mul_continuousOn (by fun_prop)
    have j1 : IntervalIntegrable (fun x => ((g x * Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ)) volume 0 1 :=
      ⟨Integrable.ofReal i1.1, Integrable.ofReal i1.2⟩
    have j2 : IntervalIntegrable (fun x => ((g x * Real.sin (2 * Real.pi * n * x) : ℝ) : ℂ)) volume 0 1 :=
      ⟨Integrable.ofReal i2.1, Integrable.ofReal i2.2⟩
    have : fourierCoeffOn (zero_lt_one' ℝ) (fun x => (g x : ℂ)) n =
        ((∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * n * x) : ℝ) : ℂ) -
        ((∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * n * x) : ℝ) : ℂ) * Complex.I := by
      rw [fourierCoeffOn_eq_integral, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub j1 (j2.mul_const _)]
      simp only [sub_zero, div_one, one_smul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [fourier_coe_apply, smul_eq_mul]
      have : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((1 - 0 : ℝ) : ℂ) =
        ((-(2 * Real.pi * n * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [this, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  simp_rw [hc] at h
  have h2 := h.nat_add_neg
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  refine hs_of h3 (fun n => ?_) ?_
  · have e1 : ∀ x : ℝ, 2 * Real.pi * ((-((n+1 : ℕ) : ℤ) : ℤ) : ℝ) * x = -(2 * Real.pi * (n+1) * x) := by
      intro x; push_cast; ring
    simp_rw [e1, Real.cos_neg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg]
    push_cast
    ring
  · simp

theorem parseval {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc (0:ℝ) 1))) (θ : ℝ) :
    HasSum (Sum.elim
      (fun n : ℕ => (√2 * ∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * (n + 1) * x + θ)) ^ 2)
      (fun n : ℕ => (√2 * ∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * (n + 1) * x + θ)) ^ 2))
      ((∫ x in (0:ℝ)..1, g x ^ 2) - (∫ x in (0:ℝ)..1, g x) ^ 2) := by
  have hi := ii_of_memLp hg
  have h := parseval_aux hg
  set F := fun n : ℕ => (√2 * ∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * (n + 1) * x + θ)) ^ 2 with hF
  set G := fun n : ℕ => (√2 * ∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * (n + 1) * x + θ)) ^ 2 with hG
  have hs : ∀ n : ℕ, 2 * ((∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * (n + 1) * x)) ^ 2 +
      (∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * (n + 1) * x)) ^ 2) = F n + G n := by
    intro n
    have i1 : IntervalIntegrable (fun x => g x * Real.cos (2 * Real.pi * (n+1) * x)) volume 0 1 :=
      hi.mul_continuousOn (by fun_prop)
    have i2 : IntervalIntegrable (fun x => g x * Real.sin (2 * Real.pi * (n+1) * x)) volume 0 1 :=
      hi.mul_continuousOn (by fun_prop)
    have e1 : ∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * (n + 1) * x + θ) =
        (∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * (n + 1) * x)) * Real.cos θ -
        (∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * (n + 1) * x)) * Real.sin θ := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub (i1.mul_const _) (i2.mul_const _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Real.cos_add]; ring
    have e2 : ∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * (n + 1) * x + θ) =
        (∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * (n + 1) * x)) * Real.cos θ +
        (∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * (n + 1) * x)) * Real.sin θ := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_add (i2.mul_const _) (i1.mul_const _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Real.sin_add]; ring
    simp only [hF, hG, e1, e2, mul_pow, Real.sq_sqrt (zero_le_two (α := ℝ))]
    linear_combination (-2 * ((∫ x in (0:ℝ)..1, g x * Real.cos (2 * Real.pi * (n + 1) * x)) ^ 2 +
      (∫ x in (0:ℝ)..1, g x * Real.sin (2 * Real.pi * (n + 1) * x)) ^ 2)) * Real.sin_sq_add_cos_sq θ
  simp_rw [hs] at h
  have s1 : Summable F := h.summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => le_add_of_nonneg_right (sq_nonneg _))
  have s2 : Summable G := h.summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => le_add_of_nonneg_left (sq_nonneg _))
  have h' := h.unique (s1.hasSum.add s2.hasSum)
  rw [h']
  exact HasSum.sum (f := Sum.elim F G) s1.hasSum s2.hasSum

/-- frequency part of the basis, uniformly -/
noncomputable def trig (m n : ℕ) (φ : ℝ) : ℝ → ℝ := fun x =>
  √2 / (2 * Real.pi * (n + 1)) ^ m * Real.cos (2 * Real.pi * (n + 1) * x - φ)

theorem basis_l (m : ℕ) (k : Fin (m+1)) :
    basis m (.inl k) = fun x => bernoulliFun k x / (k : ℕ).factorial := rfl

theorem basis_c (m n : ℕ) : basis m (.inr (.inl n)) = trig m n 0 := by
  ext x; simp [basis, trig]

theorem basis_s (m n : ℕ) : basis m (.inr (.inr n)) = trig m n (Real.pi / 2) := by
  ext x; simp [basis, trig, Real.cos_sub_pi_div_two]

theorem smooth_trig (m n : ℕ) (φ : ℝ) : ContDiff ℝ ⊤ (trig m n φ) := by
  unfold trig
  exact contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem smooth_bern (k : ℕ) : ContDiff ℝ ⊤ (fun x => bernoulliFun k x / (k : ℕ).factorial) := by
  simp only [div_eq_mul_inv]
  exact (contDiff_bernoulliFun (k := k)).mul contDiff_const

theorem smooth_basis (m : ℕ) (i) : ContDiff ℝ ⊤ (basis m i) := by
  rcases i with k | n | n
  · rw [basis_l]; exact smooth_bern _
  · rw [basis_c]; exact smooth_trig ..
  · rw [basis_s]; exact smooth_trig ..

theorem int_congr {f g : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, f x = g x) :
    ∫ x in (0:ℝ)..1, f x = ∫ x in (0:ℝ)..1, g x :=
  intervalIntegral.integral_congr fun x hx => h x (by rwa [uIcc_of_le zero_le_one] at hx)

theorem D_l (k q : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    D q (fun x => bernoulliFun k x / (k : ℕ).factorial) x =
      if q ≤ k then bernoulliFun (k - q) x / ((k - q : ℕ).factorial : ℝ) else 0 := by
  rw [D_smooth (smooth_bern k) q hx, iter_bern]

theorem D_t (m n q : ℕ) (φ : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    D q (trig m n φ) x = √2 / (2 * Real.pi * (n + 1)) ^ m * (2 * Real.pi * (n + 1)) ^ q *
      Real.cos (2 * Real.pi * (n + 1) * x + (q * (Real.pi / 2) - φ)) := by
  rw [D_smooth (smooth_trig ..) q hx]
  unfold trig
  rw [iter_cos]
  simp only
  congr 2; ring

theorem D_tm (m n : ℕ) (φ : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    D m (trig m n φ) x = √2 * Real.cos (2 * Real.pi * (n + 1) * x + (m * (Real.pi / 2) - φ)) := by
  rw [D_t m n m φ hx, div_mul_cancel₀]
  positivity

theorem intD_l (k q : ℕ) : ∫ x in (0:ℝ)..1, D q (fun x => bernoulliFun k x / (k : ℕ).factorial) x =
    if q = k then 1 else 0 := by
  rw [int_congr fun x hx => D_l k q hx]
  rcases lt_trichotomy q k with h | h | h
  · have h1 : k - q ≠ 0 := by omega
    simp only [h.le, if_true, h.ne, if_false]
    rw [intervalIntegral.integral_div, integral_bernoulliFun_eq_zero h1, zero_div]
  · subst h; simp [bernoulliFun_zero]
  · have h1 : ¬ q ≤ k := by omega
    have h2 : q ≠ k := by omega
    simp [h1, h2]

theorem int_cos_succ (n : ℕ) (θ : ℝ) : ∫ x in (0:ℝ)..1, Real.cos (2 * Real.pi * (n + 1) * x + θ) = 0 := by
  have := int_cos (n + 1) θ
  have h : ¬ ((n : ℤ) + 1 = 0) := by omega
  rw [if_neg h] at this
  push_cast at this
  exact this

theorem intD_t (m n q : ℕ) (φ : ℝ) : ∫ x in (0:ℝ)..1, D q (trig m n φ) x = 0 := by
  rw [int_congr fun x hx => D_t m n q φ hx, intervalIntegral.integral_const_mul, int_cos_succ, mul_zero]

theorem ip_l (m : ℕ) (k : Fin (m+1)) (f : ℝ → ℝ) :
    ip m f (basis m (.inl k)) = ∫ x in (0:ℝ)..1, D k f x := by
  rw [basis_l]
  unfold ip
  simp_rw [intD_l]
  have h2 : ∫ x in (0:ℝ)..1, D m f x * D m (fun x => bernoulliFun k x / (k : ℕ).factorial) x =
      ∫ x in (0:ℝ)..1, D m f x * (if m ≤ (k:ℕ) then bernoulliFun (k - m) x / ((k - m : ℕ).factorial : ℝ) else 0) :=
    int_congr fun x hx => by rw [D_l k m hx]
  rw [h2]
  rcases Nat.lt_or_ge k m with h | h
  · have h1 : ¬ m ≤ (k:ℕ) := by omega
    simp [h1, h]
  · have h1 : (k:ℕ) = m := by omega
    simp [h1, bernoulliFun_zero]

theorem ip_t (m n : ℕ) (φ : ℝ) (f : ℝ → ℝ) :
    ip m f (trig m n φ) = √2 * ∫ x in (0:ℝ)..1, D m f x *
      Real.cos (2 * Real.pi * (n + 1) * x + (m * (Real.pi / 2) - φ)) := by
  unfold ip
  simp_rw [intD_t]
  rw [← intervalIntegral.integral_const_mul]
  simp only [mul_zero, Finset.sum_const_zero, zero_add]
  exact int_congr fun x hx => by rw [D_tm m n φ hx]; ring

theorem ip_tl (m n : ℕ) (k : Fin (m+1)) (φ : ℝ) : ip m (basis m (.inl k)) (trig m n φ) = 0 := by
  rw [ip_t, basis_l]
  have : ∫ x in (0:ℝ)..1, D m (fun x => bernoulliFun k x / (k : ℕ).factorial) x *
      Real.cos (2 * Real.pi * (n + 1) * x + (m * (Real.pi / 2) - φ)) =
      ∫ x in (0:ℝ)..1, (if m = (k:ℕ) then (1:ℝ) else 0) *
      Real.cos (2 * Real.pi * (n + 1) * x + (m * (Real.pi / 2) - φ)) := by
    refine int_congr fun x hx => ?_
    rw [D_l k m hx]
    congr 1
    rcases Nat.lt_or_ge k m with h | h
    · have h1 : ¬ m ≤ (k:ℕ) := by omega
      have h2 : m ≠ (k:ℕ) := by omega
      simp [h1, h2]
    · have h1 : (k:ℕ) = m := by omega
      simp [h1, bernoulliFun_zero]
  rw [this, intervalIntegral.integral_const_mul, int_cos_succ]
  simp

theorem ip_tt (m n n' : ℕ) (φ φ' : ℝ) : ip m (trig m n φ) (trig m n' φ') =
    if n = n' then Real.cos (φ' - φ) else 0 := by
  rw [ip_t]
  have : ∫ x in (0:ℝ)..1, D m (trig m n φ) x *
      Real.cos (2 * Real.pi * (n' + 1) * x + (m * (Real.pi / 2) - φ')) =
      ∫ x in (0:ℝ)..1, √2 * (Real.cos (2 * Real.pi * (n + 1) * x + (m * (Real.pi / 2) - φ)) *
      Real.cos (2 * Real.pi * (n' + 1) * x + (m * (Real.pi / 2) - φ'))) :=
    int_congr fun x hx => by rw [D_tm m n φ hx]; ring
  rw [this, intervalIntegral.integral_const_mul, int_cos_cos, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
  have e : (m * (Real.pi / 2) - φ) - (m * (Real.pi / 2) - φ') = φ' - φ := by ring
  rw [e]
  split_ifs <;> ring

theorem ip_comm (m : ℕ) (f g : ℝ → ℝ) : ip m f g = ip m g f := by
  unfold ip; simp only [mul_comm]

theorem ortho (m : ℕ) (i j) : ip m (basis m i) (basis m j) = if i = j then 1 else 0 := by
  rcases i with k | n | n <;> rcases j with l | n' | n'
  · rw [ip_l, basis_l, intD_l]
    by_cases h : l = k
    · subst h; simp
    · have h2 : (l:ℕ) ≠ k := fun h' => h (Fin.ext h')
      have h3 : k ≠ l := fun h' => h h'.symm
      simp [h2, h3]
  · rw [basis_c, ip_tl]; simp
  · rw [basis_s, ip_tl]; simp
  · rw [ip_comm, basis_c, ip_tl]; simp
  · rw [basis_c, basis_c, ip_tt]; simp
  · rw [basis_c, basis_s, ip_tt]; simp
  · rw [ip_comm, basis_s, ip_tl]; simp
  · rw [basis_c, basis_s, ip_tt]; simp
  · rw [basis_s, basis_s, ip_tt]; simp

theorem normSq_eq (m : ℕ) (f : ℝ → ℝ) : normSq m f = ip m f f := by
  unfold normSq ip; simp only [sq]

theorem pars (m : ℕ) {f : ℝ → ℝ} (hf : InSobolev m f) :
    HasSum (fun i => ip m f (basis m i) ^ 2) (normSq m f) := by
  have h := parseval hf.2.2 (m * (Real.pi / 2))
  have h1 := hasSum_fintype (fun k : Fin (m+1) => (∫ x in (0:ℝ)..1, D k f x) ^ 2)
  have h2 := HasSum.sum (f := Sum.elim (fun k : Fin (m+1) => (∫ x in (0:ℝ)..1, D k f x) ^ 2) _) h1 h
  have e : (fun i => ip m f (basis m i) ^ 2) = Sum.elim (fun k : Fin (m+1) => (∫ x in (0:ℝ)..1, D k f x) ^ 2)
      (Sum.elim
      (fun n : ℕ => (√2 * ∫ x in (0:ℝ)..1, D m f x * Real.cos (2 * Real.pi * (n + 1) * x + m * (Real.pi / 2))) ^ 2)
      (fun n : ℕ => (√2 * ∫ x in (0:ℝ)..1, D m f x * Real.sin (2 * Real.pi * (n + 1) * x + m * (Real.pi / 2))) ^ 2)) := by
    funext i
    rcases i with k | n | n
    · simp only [Sum.elim_inl, ip_l]
    · simp only [Sum.elim_inl, Sum.elim_inr, basis_c, ip_t, sub_zero]
    · simp only [Sum.elim_inr, basis_s, ip_t, ← add_sub_assoc, Real.cos_sub_pi_div_two]
  rw [e]
  have v : normSq m f = ∑ k : Fin (m+1), (∫ x in (0:ℝ)..1, D k f x) ^ 2 +
      ((∫ x in (0:ℝ)..1, D m f x ^ 2) - (∫ x in (0:ℝ)..1, D m f x) ^ 2) := by
    unfold normSq
    rw [Fin.sum_univ_castSucc, Finset.sum_range]
    simp
  rw [v]
  exact h2

/-! ### Linearity -/

theorem D_sub_lt (m : ℕ) {f P : ℝ → ℝ} (hf : InSobolev m f) (hP : ContDiff ℝ ⊤ P) :
    ∀ q, q < m → ∀ x ∈ Icc (0:ℝ) 1, D q (fun x => f x - P x) x = D q f x - D q P x := by
  intro q
  induction q with
  | zero => intro _ x _; simp [D]
  | succ q ih =>
    intro hq x hx
    have h1 := ih (by omega)
    rw [D_succ, D_succ, D_succ, derivWithin_congr h1 (h1 x hx)]
    exact derivWithin_fun_sub (hf.1 q hq x hx) (((smooth_mem hP (q+2)).1 q (by omega)) x hx)

theorem D_sub_ae (m : ℕ) (hm : 1 ≤ m) {f P : ℝ → ℝ} (hf : InSobolev m f) (hP : ContDiff ℝ ⊤ P) :
    ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), D m (fun x => f x - P x) x = D m f x - D m P x := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  filter_upwards [ae_diff (hf.2.1 q (by omega)), ae_restrict_mem measurableSet_Icc] with x hd hx
  have h1 := D_sub_lt _ hf hP q (by omega)
  rw [D_succ, D_succ, D_succ, derivWithin_congr h1 (h1 x hx)]
  exact derivWithin_fun_sub hd (((smooth_mem hP (q+2)).1 q (by omega)) x hx)

theorem ii_D (m : ℕ) {f : ℝ → ℝ} (hf : InSobolev m f) (q : ℕ) (hq : q < m) :
    IntervalIntegrable (D q f) volume 0 1 := (hf.2.1 q hq).continuousOn.intervalIntegrable

theorem ii_mul (m : ℕ) {f g : ℝ → ℝ} (hf : InSobolev m f) (hg : InSobolev m g) :
    IntervalIntegrable (fun x => D m f x * D m g x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (memLp_ii hf.2.2).integrable_mul (memLp_ii hg.2.2)

theorem normSq_sub (m : ℕ) (hm : 1 ≤ m) {f P : ℝ → ℝ} (hf : InSobolev m f) (hP : ContDiff ℝ ⊤ P) :
    normSq m (fun x => f x - P x) = normSq m f - 2 * ip m f P + normSq m P := by
  have hP' := smooth_mem hP m
  have e1 : ∀ q ∈ Finset.range m, (∫ x in (0:ℝ)..1, D q (fun x => f x - P x) x) ^ 2 =
      (∫ x in (0:ℝ)..1, D q f x) ^ 2 - 2 * ((∫ x in (0:ℝ)..1, D q f x) * (∫ x in (0:ℝ)..1, D q P x))
       + (∫ x in (0:ℝ)..1, D q P x) ^ 2 := by
    intro q hq
    have hq := Finset.mem_range.1 hq
    rw [int_congr (D_sub_lt m hf hP q hq),
      intervalIntegral.integral_sub (ii_D m hf q hq) (ii_D m hP' q hq)]
    ring
  have e2 : ∫ x in (0:ℝ)..1, D m (fun x => f x - P x) x ^ 2 =
      (∫ x in (0:ℝ)..1, D m f x ^ 2) - 2 * (∫ x in (0:ℝ)..1, D m f x * D m P x) +
        ∫ x in (0:ℝ)..1, D m P x ^ 2 := by
    have i1 := ii_mul m hf hf
    have i2 := ii_mul m hf hP'
    have i3 := ii_mul m hP' hP'
    simp only [← sq] at i1 i3
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 (i2.const_mul 2),
      ← intervalIntegral.integral_add (i1.sub (i2.const_mul 2)) i3]
    refine intervalIntegral.integral_congr_ae ?_
    have h := D_sub_ae m hm hf hP
    rw [ae_restrict_iff' measurableSet_Icc] at h
    filter_upwards [h] with x hx hm'
    rw [uIoc_of_le zero_le_one] at hm'
    rw [hx (Ioc_subset_Icc_self hm')]
    ring
  unfold normSq ip
  rw [Finset.sum_congr rfl e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem D_lin {P Q : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P) (hQ : ContDiff ℝ ⊤ Q) (c : ℝ) (q : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : D q (fun x => c * P x + Q x) x = c * D q P x + D q Q x := by
  have h1 : ContDiff ℝ ⊤ (fun x => c * P x) := contDiff_const.mul hP
  rw [D_smooth (h1.add hQ) q hx, D_smooth hP q hx, D_smooth hQ q hx,
    iteratedDeriv_fun_add (h1.of_le le_top).contDiffAt (hQ.of_le le_top).contDiffAt,
    iteratedDeriv_const_mul_field]

theorem ip_lin (m : ℕ) {f P Q : ℝ → ℝ} (hf : InSobolev m f) (hP : ContDiff ℝ ⊤ P)
    (hQ : ContDiff ℝ ⊤ Q) (c : ℝ) :
    ip m f (fun x => c * P x + Q x) = c * ip m f P + ip m f Q := by
  have hP' := smooth_mem hP m
  have hQ' := smooth_mem hQ m
  have e1 : ∀ q ∈ Finset.range m, (∫ x in (0:ℝ)..1, D q f x) * (∫ x in (0:ℝ)..1, D q (fun x => c * P x + Q x) x) =
      c * ((∫ x in (0:ℝ)..1, D q f x) * (∫ x in (0:ℝ)..1, D q P x)) +
      (∫ x in (0:ℝ)..1, D q f x) * (∫ x in (0:ℝ)..1, D q Q x) := by
    intro q hq
    have hq := Finset.mem_range.1 hq
    rw [int_congr (fun x hx => D_lin hP hQ c q hx),
      intervalIntegral.integral_add ((ii_D m hP' q hq).const_mul c) (ii_D m hQ' q hq),
      intervalIntegral.integral_const_mul]
    ring
  have e2 : ∫ x in (0:ℝ)..1, D m f x * D m (fun x => c * P x + Q x) x =
      c * (∫ x in (0:ℝ)..1, D m f x * D m P x) + ∫ x in (0:ℝ)..1, D m f x * D m Q x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((ii_mul m hf hP').const_mul c) (ii_mul m hf hQ')]
    exact int_congr fun x hx => by rw [D_lin hP hQ c m hx]; ring
  unfold ip
  rw [Finset.sum_congr rfl e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem ip_zero (m : ℕ) (f : ℝ → ℝ) : ip m f (fun _ => 0) = 0 := by
  have : ∀ q, ∀ x ∈ Icc (0:ℝ) 1, D q (fun _ => (0:ℝ)) x = 0 := fun q x hx => by
    rw [D_smooth contDiff_const q hx]; simp
  unfold ip
  rw [int_congr (g := fun _ => 0) (fun x hx => by rw [this m x hx, mul_zero]),
    Finset.sum_eq_zero fun q _ => by rw [int_congr (this q)]; simp]
  simp

theorem ip_sum (m : ℕ) {f : ℝ → ℝ} (hf : InSobolev m f) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℝ) (P : ι → ℝ → ℝ) (hP : ∀ i, ContDiff ℝ ⊤ (P i)) :
    ip m f (fun x => ∑ i ∈ s, c i * P i x) = ∑ i ∈ s, c i * ip m f (P i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ip_zero m f
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ip_lin m hf (hP a) (ContDiff.sum fun i _ => contDiff_const.mul (hP i)), ih]

theorem final (m : ℕ) (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : InSobolev m f)
    (s : Finset (Fin (m + 1) ⊕ (ℕ ⊕ ℕ))) :
    normSq m (fun x => f x - ∑ i ∈ s, ip m f (basis m i) * basis m i x) =
      normSq m f - ∑ i ∈ s, ip m f (basis m i) ^ 2 := by
  have hS : ContDiff ℝ ⊤ (fun x => ∑ i ∈ s, ip m f (basis m i) * basis m i x) :=
    ContDiff.sum fun i _ => contDiff_const.mul (smooth_basis m i)
  rw [normSq_sub m hm hf hS, normSq_eq m (fun x => ∑ i ∈ s, ip m f (basis m i) * basis m i x),
    ip_sum m hf s _ _ (smooth_basis m), ip_sum m (smooth_mem hS m) s _ _ (smooth_basis m)]
  have : ∀ j ∈ s, ip m f (basis m j) * ip m (fun x => ∑ i ∈ s, ip m f (basis m i) * basis m i x) (basis m j)
      = ip m f (basis m j) ^ 2 := by
    intro j hj
    rw [ip_comm m (fun x => ∑ i ∈ s, ip m f (basis m i) * basis m i x) (basis m j), ip_sum m (smooth_mem (smooth_basis m j) m) s _ _ (smooth_basis m)]
    simp only [ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hj, if_true]
    ring
  rw [Finset.sum_congr rfl this]
  simp only [← sq]
  ring

end OMA.P_mo_184890_c2

open OMA.P_mo_184890_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_184890_c2.main := by
  intro m hm
  refine ⟨fun i => smooth_mem (smooth_basis m i) m, ortho m, fun f hf => ⟨?_, pars m hf⟩⟩
  simp_rw [final m hm hf]
  have h : Tendsto (fun s => ∑ i ∈ s, ip m f (basis m i) ^ 2) atTop (𝓝 (normSq m f)) := pars m hf
  simpa using h.const_sub (normSq m f)
