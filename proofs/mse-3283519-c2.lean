import OMAStatements.S_mse_3283519_c2

namespace OMA.P_mse_3283519_c2
open OMA.S_mse_3283519_c2

/-- Gaussian recursion. -/
noncomputable def gb (q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => q ^ (k + 1) * gb q n (k + 1) + gb q n k

lemma gb_zero_right (q : ℝ) (n : ℕ) : gb q n 0 = 1 := by cases n <;> simp [gb]

lemma gb_gt (q : ℝ) : ∀ n k : ℕ, n < k → gb q n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; cases k with
    | zero => omega
    | succ k => simp [gb]
  | succ n ih => intro k hk; cases k with
    | zero => omega
    | succ k => simp [gb, ih k (by omega), ih (k+1) (by omega)]

lemma qPoch_succ (q : ℝ) (n : ℕ) : qPoch q q (n+1) = qPoch q q n * (1 - q ^ (n+1)) := by
  simp [qPoch, Finset.prod_range_succ, pow_succ']

lemma gb_mul (q : ℝ) : ∀ n a b : ℕ, a + b = n →
    gb q n a * (qPoch q q a * qPoch q q b) = qPoch q q n := by
  intro n
  induction n with
  | zero => intro a b h
            obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
            simp [gb, qPoch]
  | succ n ih =>
    intro a b h
    rcases a with _ | a
    · obtain rfl : b = n + 1 := by omega
      rw [gb_zero_right]; simp [qPoch]
    · rcases b with _ | b
      · obtain rfl : a = n := by omega
        have h1 := ih a 0 (by omega)
        simp only [gb, gb_gt q a (a+1) (by omega), qPoch_succ]
        linear_combination (1 - q ^ (a+1)) * h1
      · have h1 := ih a (b+1) (by omega)
        have h2 := ih (a+1) b (by omega)
        simp only [gb]
        rw [qPoch_succ q a] at h2 ⊢
        rw [qPoch_succ q b] at h1 ⊢
        rw [qPoch_succ q n]
        obtain rfl : n = a + b + 1 := by omega
        linear_combination (1 - q ^ (a+1)) * h1 + q ^ (a+1) * (1 - q ^ (b+1)) * h2

lemma qPoch_ne (n : ℕ) : qPoch (1/2) (1/2) n ≠ 0 := by
  unfold qPoch
  refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
  have : (1/2:ℝ) * (1/2) ^ j < 1 := by
    rw [← pow_succ']; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

lemma qBinom_eq (n k : ℕ) (h : k ≤ n) : qBinom (1/2) n k = gb (1/2) n k := by
  unfold qBinom
  rw [div_eq_iff (mul_ne_zero (qPoch_ne _) (qPoch_ne _)), gb_mul _ n k (n-k) (by omega)]

lemma qbin_thm (q : ℝ) : ∀ (n : ℕ) (z : ℝ),
    ∑ k ∈ Finset.range (n+1), gb q n k * ((-1) ^ k * q ^ (k.choose 2) * z ^ k)
      = ∏ i ∈ Finset.range n, (1 - z * q ^ i) := by
  intro n
  induction n with
  | zero => intro z; simp [gb]
  | succ n ih =>
    intro z
    rw [Finset.prod_range_succ']
    have : ∀ i, 1 - z * q ^ (i+1) = 1 - (z * q) * q ^ i := by intro i; ring
    simp only [this]
    rw [← ih (z * q)]
    rw [Finset.sum_range_succ']
    simp only [gb]
    have h1 : ∀ k, (k+1).choose 2 = k + k.choose 2 := by
      intro k; rw [Nat.choose_succ_succ' k 1]; simp
    have h2 : ∑ k ∈ Finset.range (n+1), gb q n k * ((-1) ^ k * q ^ (k.choose 2) * (z*q) ^ k)
      = ∑ k ∈ Finset.range (n+1), gb q n (k+1) * ((-1) ^ (k+1) * q ^ ((k+1).choose 2) * (z*q) ^ (k+1)) + 1 := by
      have h3 := Finset.sum_range_succ (fun k => gb q n k * ((-1) ^ k * q ^ (k.choose 2) * (z*q) ^ k)) (n+1)
      rw [Finset.sum_range_succ', gb_gt q n (n+1) (by omega), gb_zero_right] at h3
      simp at h3
      linarith
    have h4 : ∑ k ∈ Finset.range (n+1), (q ^ (k+1) * gb q n (k+1) + gb q n k) * ((-1) ^ (k+1) * q ^ ((k+1).choose 2) * z ^ (k+1))
      = ∑ k ∈ Finset.range (n+1), gb q n (k+1) * ((-1) ^ (k+1) * q ^ ((k+1).choose 2) * (z*q) ^ (k+1))
        - z * ∑ k ∈ Finset.range (n+1), gb q n k * ((-1) ^ k * q ^ (k.choose 2) * (z*q) ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h1 k]; ring
    rw [h4]
    simp
    linear_combination -h2

lemma prod_zero_case (n : ℕ) : ∏ i ∈ Finset.range n, (1 - 2 ^ n * (1/2:ℝ) ^ i)
    = (-1) ^ n * 2 ^ ((n+1).choose 2) * qPoch (1/2) (1/2) n := by
  have h : ∀ n : ℕ, ∏ i ∈ Finset.range n, (1 - (2:ℝ) ^ (i+1))
    = (-1) ^ n * 2 ^ ((n+1).choose 2) * qPoch (1/2) (1/2) n := by
    intro n
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, qPoch_succ, Nat.choose_succ_succ' (n+1) 1]
      have : (2:ℝ) ^ (n+1) * (1/2) ^ (n+1) = 1 := by rw [← mul_pow]; norm_num
      rw [Nat.choose_one_right, pow_add (2:ℝ) (n+1) ((n+1).choose 2)]
      generalize (2:ℝ) ^ (n+1) = u at *
      generalize ((1:ℝ)/2) ^ (n+1) = v at *
      rw [pow_succ (-1:ℝ) n]
      linear_combination (-(-1) ^ n * 2 ^ ((n+1).choose 2) * qPoch (1/2) (1/2) n) * this
  rw [← h n, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have : (2:ℝ) ^ n = 2 ^ (i+1) * 2 ^ (n-1-i) := by rw [← pow_add]; congr 1; omega
  rw [this, mul_assoc, ← mul_pow]; norm_num

/-- Thue--Morse sign. -/
noncomputable def tm (l : ℕ) : ℝ := (-1) ^ s2 l

lemma tm_zero : tm 0 = 1 := by simp [tm, s2]
lemma tm_even (a : ℕ) : tm (2*a) = tm a := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp
  · unfold tm s2
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * a)]
    simp
lemma tm_odd (a : ℕ) : tm (2*a+1) = - tm a := by
  unfold tm s2
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * a + 1)]
  have h1 : (2*a+1) % 2 = 1 := by omega
  have h2 : (2*a+1) / 2 = a := by omega
  rw [h1, h2]; simp [pow_add]

lemma ii {F : ℝ → ℝ} (hF : IsFabius F) (X : ℝ) : IntervalIntegrable F MeasureTheory.volume 0 X := by
  rcases le_or_gt X 0 with hX | hX
  · refine (intervalIntegrable_const (c := (0:ℝ))).congr_ae ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
    intro x hx
    rw [Set.uIoc_of_ge hX] at hx
    exact (hF.eq_zero x hx.2).symm
  · by_contra hcon
    set A : Set ℝ := {y | 0 ≤ y ∧ IntervalIntegrable F MeasureTheory.volume 0 y} with hA
    have mono : ∀ y z, 0 ≤ y → y ≤ z → IntervalIntegrable F MeasureTheory.volume 0 z →
        IntervalIntegrable F MeasureTheory.volume 0 y := by
      intro y z hy hyz h
      refine h.mono_set ?_
      rw [Set.uIcc_of_le hy, Set.uIcc_of_le (hy.trans hyz)]
      exact Set.Icc_subset_Icc le_rfl hyz
    have h2 : (2:ℝ) ∈ A := by
      refine ⟨by norm_num, ?_⟩
      by_contra h
      have := hF.integral_eq 1
      rw [mul_one, intervalIntegral.integral_undef h, hF.map_one] at this
      norm_num at this
    have hb : ∀ y ∈ A, y ≤ X := by
      intro y hy
      by_contra h
      exact hcon (mono X y hX.le (not_le.1 h).le hy.2)
    have hbd : BddAbove A := ⟨X, hb⟩
    have hs : 2 ≤ sSup A := le_csSup hbd h2
    obtain ⟨a, haA, ha⟩ := exists_lt_of_lt_csSup ⟨2, h2⟩ (by linarith : sSup A / 2 < sSup A)
    have hz : ∀ x, a < x → F x = 0 := by
      intro x hx
      rw [hF.integral_eq x]
      refine intervalIntegral.integral_undef fun h => ?_
      have : 2 * x ≤ sSup A := le_csSup hbd ⟨by linarith, h⟩
      linarith
    have h3 : IntervalIntegrable F MeasureTheory.volume a X := by
      refine (intervalIntegrable_const (c := (0:ℝ))).congr_ae ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
      intro x hx
      rw [Set.uIoc_of_le (hb a haA)] at hx
      exact (hz x hx.1).symm
    exact hcon (haA.2.trans h3)

lemma cont {F : ℝ → ℝ} (hF : IsFabius F) : Continuous F := by
  have h : Continuous fun x => ∫ t in (0:ℝ)..x, F t :=
    intervalIntegral.continuous_primitive (fun a b => (ii hF a).symm.trans (ii hF b)) 0
  have h2 : F = fun x => ∫ t in (0:ℝ)..(2*x), F t := funext hF.integral_eq
  rw [h2]
  exact h.comp (continuous_const.mul continuous_id)

lemma hder {F : ℝ → ℝ} (hF : IsFabius F) (x : ℝ) : HasDerivAt F (2 * F (2*x)) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (ii hF (2*x))
    ((cont hF).stronglyMeasurableAtFilter _ _) (cont hF).continuousAt
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have h2 := HasDerivAt.comp x h h1
  rw [mul_comm]
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact hF.integral_eq y

/-- an identity on the open interval extends to the closed one -/
lemma clos {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Ioo (0:ℝ) 1, f x = g x) : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = g x := by
  have h1 : Set.EqOn f g (closure (Set.Ioo (0:ℝ) 1)) := Set.EqOn.closure h hf hg
  rw [closure_Ioo (by norm_num)] at h1
  exact h1

lemma refl {F : ℝ → ℝ} (hF : IsFabius F) : ∀ x ∈ Set.Icc (0:ℝ) 1, F (2 - 2*x) = F (2*x) := by
  have hc := cont hF
  refine clos (by fun_prop) (by fun_prop) fun x hx => ?_
  have h1 : HasDerivAt (fun y => F (1 - y)) (2 * F (2*(1-x)) * (-1)) x :=
    HasDerivAt.comp x (hder hF (1-x)) ((hasDerivAt_id x).const_sub 1)
  have h2 : HasDerivAt (fun y => 1 - F y) (-(2 * F (2*x))) x := (hder hF x).const_sub 1
  have h3 : (fun y => F (1 - y)) =ᶠ[nhds x] fun y => 1 - F y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hF.symm y ⟨hy.1.le, hy.2.le⟩
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 : 2 - 2*x = 2*(1-x) := by ring
  rw [h5]; linarith

lemma dbl {F : ℝ → ℝ} (hF : IsFabius F) (a : ℕ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, F (a + x) = F a + tm a * F x) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, F (2*a + 2*x) = tm a * F (2*x) := by
  have hc := cont hF
  refine clos (by fun_prop) (by fun_prop) fun x hx => ?_
  have h1 : HasDerivAt (fun y => F (a + y)) (2 * F (2*(a+x)) * 1) x :=
    HasDerivAt.comp x (hder hF (a+x)) ((hasDerivAt_id x).const_add (a:ℝ))
  have h2 : HasDerivAt (fun y => F a + tm a * F y) (tm a * (2 * F (2*x))) x :=
    ((hder hF x).const_mul (tm a)).const_add _
  have h3 : (fun y => F (a + y)) =ᶠ[nhds x] fun y => F a + tm a * F y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact h y ⟨hy.1.le, hy.2.le⟩
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 : 2*(a:ℝ) + 2*x = 2*(a+x) := by ring
  rw [h5]; linarith

lemma block {F : ℝ → ℝ} (hF : IsFabius F) (l : ℕ) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, F (l + x) = F l + tm l * F x := by
  have h0 : F 0 = 0 := hF.eq_zero 0 le_rfl
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · intro x _; simp [tm_zero, h0]
    · obtain ⟨a, ha⟩ := Nat.even_or_odd' l
      have hd := dbl hF a (ih a (by omega))
      have e0 := hd 0 (by simp)
      simp only [mul_zero, add_zero, h0] at e0
      rcases ha with rfl | rfl
      · intro x hx
        have := hd (x/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [mul_div_cancel₀ x two_ne_zero] at this
        push_cast
        rw [this, e0, tm_even]; ring
      · intro x hx
        have e1 := hd (1/2) (by constructor <;> norm_num)
        have e2 := hd ((1+x)/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have e3 := refl hF ((1+x)/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have e4 := hF.symm x hx
        rw [mul_div_cancel₀ (1+x) two_ne_zero] at e2 e3
        rw [show 2 - (1+x) = 1 - x by ring] at e3
        rw [show 2 * (1/2:ℝ) = 1 by norm_num, hF.map_one] at e1
        push_cast
        rw [e1, tm_odd, add_assoc, e2, ← e3, e4]; ring

lemma even_int {F : ℝ → ℝ} (hF : IsFabius F) (a : ℕ) : F (2*a) = 0 := by
  have h := dbl hF a (block hF a) 0 (by simp)
  simpa [hF.eq_zero 0 le_rfl] using h

/-- scaled dyadic values -/
noncomputable def g (F : ℝ → ℝ) (l p : ℕ) : ℝ := 2 ^ (p.choose 2) * F (l / 2 ^ p)

lemma ch (p : ℕ) : (p+1).choose 2 = p + p.choose 2 := by
  rw [Nat.choose_succ_succ' p 1]; simp

lemma scale_der {F : ℝ → ℝ} (hF : IsFabius F) (l p : ℕ) (x : ℝ) :
    HasDerivAt (fun h => 2 ^ ((p+1).choose 2) * F ((l + h) / 2 ^ (p+1)))
      (2 ^ (p.choose 2) * F ((l + x) / 2 ^ p)) x := by
  have h1 : HasDerivAt (fun h : ℝ => ((l:ℝ) + h) / 2 ^ (p+1)) (1 / 2 ^ (p+1)) x :=
    ((hasDerivAt_id x).const_add (l:ℝ)).div_const _
  have h2 := (HasDerivAt.comp x (hder hF _) h1).const_mul ((2:ℝ) ^ ((p+1).choose 2))
  have h3 : 2 * (((l:ℝ) + x) / 2 ^ (p+1)) = (l + x) / 2 ^ p := by rw [pow_succ]; field_simp
  rw [h3] at h2
  refine HasDerivAt.congr_deriv h2 ?_
  rw [ch, pow_add, pow_succ]; field_simp

lemma sum_der (c : ℕ → ℝ) (p : ℕ) (x : ℝ) :
    HasDerivAt (fun h : ℝ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p+1), h ^ ij.1 / (ij.1.factorial : ℝ) * c ij.2)
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal p, x ^ ij.1 / (ij.1.factorial : ℝ) * c ij.2) x := by
  simp only [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, Nat.succ_eq_add_one,
    Function.Embedding.refl_apply]
  refine HasDerivAt.const_add _ ?_
  refine HasDerivAt.fun_sum fun ij _ => ?_
  have h := ((hasDerivAt_pow (ij.1+1) x).div_const ((ij.1+1).factorial : ℝ)).mul_const (c ij.2)
  refine h.congr_deriv ?_
  rw [Nat.factorial_succ]; push_cast
  have : (ij.1.factorial : ℝ) ≠ 0 := by positivity
  have : (ij.1 : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma taylor {F : ℝ → ℝ} (hF : IsFabius F) (l p : ℕ) : ∀ x ∈ Set.Icc (0:ℝ) 1,
    2 ^ (p.choose 2) * F ((l + x) / 2 ^ p) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal p, x ^ ij.1 / (ij.1.factorial : ℝ) * g F l ij.2
        + tm l * (2 ^ (p.choose 2) * F (((0:ℕ) + x) / 2 ^ p)) := by
  induction p with
  | zero => intro x hx; simpa [g] using block hF l x hx
  | succ p ih =>
    set D : ℝ → ℝ := fun x => 2 ^ ((p+1).choose 2) * F ((l + x) / 2 ^ (p+1)) -
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p+1), x ^ ij.1 / (ij.1.factorial : ℝ) * g F l ij.2
        + tm l * (2 ^ ((p+1).choose 2) * F (((0:ℕ) + x) / 2 ^ (p+1)))) with hD
    have hd : ∀ x, HasDerivAt D _ x := fun x =>
      (scale_der hF l p x).sub ((sum_der (g F l) p x).add ((scale_der hF 0 p x).const_mul (tm l)))
    have h0 : D 0 = 0 := by
      simp only [hD, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
      simp [g, hF.eq_zero 0 le_rfl]
    have hc := constant_of_has_deriv_right_zero (f := D) (a := 0) (b := 1)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (by
        intro x hx
        have := (hd x).hasDerivWithinAt (s := Set.Ici x)
        rwa [ih x ⟨hx.1, hx.2.le⟩, sub_self] at this)
    intro x hx
    have := hc x hx
    rw [h0] at this
    simp only [hD] at this
    linarith

open PowerSeries in
lemma series {F : ℝ → ℝ} (hF : IsFabius F) : ∃ a : ℕ → ℝ, a 0 = 1 ∧ ∀ N p : ℕ,
    ∑ i ∈ Finset.range N, tm i * (((N:ℝ) - 1/2 - i) ^ p / (p.factorial : ℝ))
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal p, a ij.1 * g F N ij.2 := by
  set δ : PowerSeries ℝ := PowerSeries.mk (g F 1) with hδ
  set G : ℕ → PowerSeries ℝ := fun N => PowerSeries.mk (g F N) with hG
  have hstep : ∀ N, G (N+1) = rescale (1:ℝ) (exp ℝ) * G N + C (tm N) * δ := by
    intro N
    ext p
    have := taylor hF N p 1 (by simp)
    rw [map_add, coeff_C_mul, coeff_mul]
    simp only [hG, hδ, coeff_mk, coeff_rescale, coeff_exp]
    simp only [g]
    push_cast
    simp only [g] at this
    push_cast at this
    rw [zero_add] at this
    rw [this]
    simp
  have hG0 : G 0 = 0 := by
    ext p; simp [hG, g, hF.eq_zero 0 le_rfl]
  have hc : constantCoeff δ ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [hδ, g, hF.map_one]
  have hc1 : constantCoeff δ = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [hδ, g, hF.map_one]
  set a : PowerSeries ℝ := rescale (1/2:ℝ) (exp ℝ) * δ⁻¹ with ha
  have key : ∀ N : ℕ, a * G N = ∑ i ∈ Finset.range N, C (tm i) * rescale ((N:ℝ) - 1/2 - i) (exp ℝ) := by
    intro N
    induction N with
    | zero => simp [hG0]
    | succ N ih =>
      have e1 : a * G (N+1) = rescale (1:ℝ) (exp ℝ) * (a * G N) + C (tm N) * (a * δ) := by
        rw [hstep]; ring
      have e2 : a * δ = rescale (1/2:ℝ) (exp ℝ) := by
        rw [ha, mul_assoc, PowerSeries.inv_mul_cancel δ hc, mul_one]
      rw [e1, e2, ih, Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, exp_mul_exp_eq_exp_add]
        congr 3; push_cast; ring
      · congr 3; push_cast; ring
  refine ⟨fun i => coeff i a, ?_, ?_⟩
  · have hr : constantCoeff (rescale (1/2:ℝ) (exp ℝ)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
    change coeff 0 a = 1
    rw [coeff_zero_eq_constantCoeff_apply, ha, map_mul, hr, constantCoeff_inv, hc1]; norm_num
  · intro N p
    have := congrArg (coeff p) (key N)
    rw [coeff_mul, map_sum] at this
    simp only [hG, coeff_mk, coeff_C_mul, coeff_rescale, coeff_exp] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [div_eq_mul_inv]

open BoundedContinuousFunction in
/-- candidates for the distribution function -/
def cdfSet : Set (ℝ →ᵇ ℝ) := {f | ∀ x : ℝ, (x ≤ 0 → f x = 0) ∧ (1 ≤ x → f x = 1) ∧
  f (1 - x) = 1 - f x ∧ 0 ≤ f x ∧ f x ≤ 1}

open BoundedContinuousFunction in
lemma cdf_closed : IsClosed cdfSet := by
  have hc : ∀ x : ℝ, Continuous fun f : ℝ →ᵇ ℝ => f x := fun x => continuous_eval_const x
  unfold cdfSet
  simp only [Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun x => ?_
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (hc x) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (hc x) continuous_const) ?_
  refine IsClosed.inter (isClosed_eq (hc _) (continuous_const.sub (hc x))) ?_
  exact IsClosed.inter (isClosed_le continuous_const (hc x)) (isClosed_le (hc x) continuous_const)

lemma prim_split {d : ℝ → ℝ} (hd : Continuous d) (u v : ℝ) :
    ∫ t in u..v, d t = (∫ t in (0:ℝ)..v, d t) - ∫ t in (0:ℝ)..u, d t :=
  (intervalIntegral.integral_interval_sub_left (hd.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _)).symm

lemma prim_neg {d : ℝ → ℝ} (h0 : ∀ x ≤ 0, d x = 0) {y : ℝ} (hy : y ≤ 0) :
    ∫ t in (0:ℝ)..y, d t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  · intro x hx
    rw [Set.uIcc_of_ge hy] at hx
    exact h0 x hx.2

lemma half {d : ℝ → ℝ} {M : ℝ} (hd : Continuous d) (h0 : ∀ x ≤ 0, d x = 0) (h1 : ∀ x, 1 ≤ x → d x = 0)
    (hs : ∀ x, d (1 - x) = - d x) (hM : ∀ x, |d x| ≤ M) (y : ℝ) :
    |∫ t in (y-1)..y, d t| ≤ M / 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have p1 : ∫ t in (0:ℝ)..1, d t = 0 := by
    have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) d 1
    simp only [hs, intervalIntegral.integral_neg, sub_self, sub_zero] at e
    linarith
  have hbd : ∀ u v : ℝ, |∫ t in u..v, d t| ≤ M * |v - u| := by
    intro u v
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (f := d) (C := M)
      fun x _ => hM x
    rwa [Real.norm_eq_abs] at this
  have p2 : ∀ y, 1 ≤ y → ∫ t in (0:ℝ)..y, d t = 0 := by
    intro y hy
    have e := prim_split hd 1 y
    rw [p1, sub_zero] at e
    rw [← e, intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le hy] at hx
      exact h1 x hx.1
  have p3 : ∀ y, |∫ t in (0:ℝ)..y, d t| ≤ M / 2 := by
    intro y
    rcases le_total y 0 with h | h
    · rw [prim_neg h0 h]; simp; linarith
    rcases le_total 1 y with h' | h'
    · rw [p2 y h']; simp; linarith
    rcases le_total y (1/2) with h2 | h2
    · refine (hbd 0 y).trans ?_
      rw [sub_zero, abs_of_nonneg h]; nlinarith
    · have e := prim_split hd y 1
      rw [p1, zero_sub] at e
      rw [← abs_neg, ← e]
      refine (hbd y 1).trans ?_
      rw [abs_of_nonneg (by linarith)]; nlinarith
  rw [prim_split hd]
  rcases le_total y 1 with h | h
  · rw [prim_neg h0 (by linarith : y - 1 ≤ 0), sub_zero]; exact p3 y
  · rw [p2 y h, zero_sub, abs_neg]; exact p3 _

open BoundedContinuousFunction in
/-- averaging operator -/
noncomputable def avg (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∫ t in (2*x-1)..(2*x), f t)
    (by
      have h : Continuous fun x => ∫ t in (0:ℝ)..x, f t :=
        intervalIntegral.continuous_primitive (fun a b => f.continuous.intervalIntegrable a b) 0
      have e : (fun x : ℝ => ∫ t in (2*x-1)..(2*x), f t) =
        fun x => (∫ t in (0:ℝ)..(2*x), f t) - ∫ t in (0:ℝ)..(2*x-1), f t :=
        funext fun x => prim_split f.continuous _ _
      rw [e]
      exact (h.comp (by fun_prop : Continuous fun x : ℝ => 2*x)).sub
        (h.comp (by fun_prop : Continuous fun x : ℝ => 2*x-1)))
    ‖f‖ (by
      intro x
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2*x-1) (b := 2*x)
        (f := f) (C := ‖f‖) fun t _ => f.norm_coe_le_norm t
      simpa using this)

open BoundedContinuousFunction in
lemma avg_apply (f : ℝ →ᵇ ℝ) (x : ℝ) : avg f x = ∫ t in (2*x-1)..(2*x), f t := rfl

lemma avg_maps : Set.MapsTo avg cdfSet cdfSet := by
  intro f hf x
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => f.continuous.intervalIntegrable a b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    rw [avg_apply, prim_split f.continuous, prim_neg (fun x h => (hf x).1 h) (by linarith),
      prim_neg (fun x h => (hf x).1 h) (by linarith), sub_zero]
  · intro hx
    rw [avg_apply, intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact (hf t).2.1 (by linarith [ht.1])
  · rw [avg_apply, avg_apply]
    have e := intervalIntegral.integral_comp_sub_left (a := 2*x-1) (b := 2*x) f 1
    have e2 : ∀ t, f (1 - t) = 1 - f t := fun t => (hf t).2.2.1
    simp only [e2] at e
    rw [intervalIntegral.integral_sub (by simp) (hi _ _)] at e
    simp at e
    rw [show 2 * (1 - x) - 1 = 1 - 2*x by ring, show 2 * (1-x) = 1 - (2*x-1) by ring, ← e]
  · rw [avg_apply]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ => (hf t).2.2.2.1
  · rw [avg_apply]
    have := intervalIntegral.integral_mono_on (a := 2*x-1) (b := 2*x) (by linarith) (hi _ _)
      (intervalIntegrable_const (c := (1:ℝ))) fun t _ => (hf t).2.2.2.2
    simpa using this

lemma exists_cdf : ∃ f ∈ cdfSet, avg f = f := by
  have hc : ContractingWith (1/2) (avg_maps.restrict avg cdfSet cdfSet) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨f, hf⟩ ⟨h, hh⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    simp only [Set.MapsTo.val_restrict_apply]
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    have h1 := half (d := fun t => f t - h t) (M := dist f h) (f.continuous.sub h.continuous)
      (fun x hx => by simp [(hf x).1 hx, (hh x).1 hx])
      (fun x hx => by simp [(hf x).2.1 hx, (hh x).2.1 hx])
      (fun x => by simp only [(hf x).2.2.1, (hh x).2.2.1]; ring)
      (fun x => by rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist x) (2*x)
    rw [intervalIntegral.integral_sub (f.continuous.intervalIntegrable _ _)
      (h.continuous.intervalIntegrable _ _)] at h1
    rw [avg_apply, avg_apply, Real.dist_eq]
    refine h1.trans (le_of_eq ?_)
    push_cast; ring
  let f0 : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => max 0 (min 1 x)) (by fun_prop) 1 (by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _))
  have hf0 : f0 ∈ cdfSet := by
    intro x
    change (_ → max 0 (min 1 x) = 0) ∧ (_ → max 0 (min 1 x) = 1) ∧
      max 0 (min 1 (1-x)) = 1 - max 0 (min 1 x) ∧ 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1
    refine ⟨fun h => ?_, fun h => ?_, ?_, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · rw [min_eq_right (by linarith), max_eq_left h]
    · rw [min_eq_left h, max_eq_right (by norm_num)]
    · rcases le_total x 0 with h | h
      · rw [min_eq_right (by linarith : x ≤ 1), max_eq_left h, min_eq_left (by linarith),
          max_eq_right (by norm_num)]; ring
      · rcases le_total x 1 with h' | h'
        · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
        · rw [min_eq_left h', min_eq_right (by linarith), max_eq_left (by linarith),
            max_eq_right (by norm_num)]; ring
  obtain ⟨y, hy, hfix, -⟩ := hc.exists_fixedPoint' cdf_closed.isComplete avg_maps hf0
    (edist_ne_top _ _)
  exact ⟨y, hy, hfix⟩

lemma sum_pairs (f : ℕ → ℝ) (N : ℕ) : ∑ i ∈ Finset.range (2*N), f i
    = ∑ l ∈ Finset.range N, (f (2*l) + f (2*l+1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show 2*(N+1) = 2*N+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; ring

lemma exists_fabius : ∃ F : ℝ → ℝ, IsFabius F := by
  obtain ⟨f, hf, hfix⟩ := exists_cdf
  have h0 : ∀ x ≤ 0, f x = 0 := fun x h => (hf x).1 h
  have hfe : ∀ x, f x = (∫ t in (0:ℝ)..(2*x), f t) - ∫ t in (0:ℝ)..(2*x-1), f t := by
    intro x
    rw [← prim_split f.continuous, ← avg_apply, hfix]
  set F : ℝ → ℝ := fun x => ∑ l ∈ Finset.range ⌈x⌉₊, tm l * f (x - l) with hF
  have hN : ∀ (x : ℝ) (N : ℕ), x ≤ N → F x = ∑ l ∈ Finset.range N, tm l * f (x - l) := by
    intro x N h
    refine Finset.sum_subset (Finset.range_mono (Nat.ceil_le.2 h)) fun l _ hl => ?_
    rw [Finset.mem_range, not_lt] at hl
    have : x ≤ l := Nat.ceil_le.1 hl
    rw [h0 _ (by linarith), mul_zero]
  have hF01 : ∀ x ≤ 1, F x = f x := by
    intro x hx
    rw [hN x 1 (by simpa using hx)]; simp [tm_zero]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [hF01 x (by linarith), h0 x hx]; norm_num
    have b1 := Nat.floor_le (by linarith : 0 ≤ x/2)
    have b2 := Nat.lt_floor_add_one (x/2)
    rw [hN x (2*(⌊x/2⌋₊+1)) (by push_cast; linarith), sum_pairs]
    rw [Finset.sum_eq_single_of_mem ⌊x/2⌋₊ (by simp)]
    · rw [tm_even, tm_odd]
      have c1 := hf (x - (2*⌊x/2⌋₊ : ℕ))
      have c2 := hf (x - (2*⌊x/2⌋₊+1 : ℕ))
      rcases neg_one_pow_eq_or ℝ (s2 ⌊x/2⌋₊) with h | h <;> unfold tm <;> rw [h] <;>
        constructor <;> linarith [c1.2.2.2.1, c1.2.2.2.2, c2.2.2.2.1, c2.2.2.2.2]
    · intro b _ hb
      rw [tm_even, tm_odd]
      rcases lt_or_gt_of_ne hb with h | h
      · have : (b:ℝ) + 1 ≤ ⌊x/2⌋₊ := by exact_mod_cast h
        rw [(hf _).2.1 (by push_cast; linarith), (hf _).2.1 (by push_cast; linarith)]; ring
      · have : (⌊x/2⌋₊:ℝ) + 1 ≤ b := by exact_mod_cast h
        rw [h0 _ (by push_cast; linarith), h0 _ (by push_cast; linarith)]; ring
  · intro x
    have hx := Nat.le_ceil x
    set N := ⌈x⌉₊
    rw [hN x N hx]
    have e : ∫ t in (0:ℝ)..(2*x), F t
        = ∫ t in (0:ℝ)..(2*x), ∑ i ∈ Finset.range (2*N), tm i * f (t - i) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      refine hN t (2*N) ?_
      have := ht.2
      push_cast
      refine this.trans (max_le (by positivity) (by linarith))
    rw [e, intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
      (by fun_prop) _ _), sum_pairs]
    refine Finset.sum_congr rfl fun l _ => ?_
    have pr : ∀ c : ℕ, ∫ t in (0:ℝ)..(2*x), f (t - c) = ∫ t in (0:ℝ)..(2*x-c), f t := by
      intro c
      rw [intervalIntegral.integral_comp_sub_right (fun t => f t) (c:ℝ), prim_split f.continuous,
        prim_neg h0 (by simp : (0:ℝ) - c ≤ 0), sub_zero]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, pr, pr, tm_even,
      tm_odd, hfe (x - l)]
    push_cast
    rw [show 2*(x-(l:ℝ)) = 2*x-2*l by ring, show 2*x-2*(l:ℝ)-1 = 2*x-(2*l+1) by ring]
    ring
  · rw [hF01 1 le_rfl]; exact (hf 1).2.1 le_rfl
  · intro x hx; rw [hF01 x (by linarith)]; exact h0 x hx
  · intro x hx
    rw [hF01 x hx.2, hF01 (1-x) (by linarith [hx.1])]; exact (hf x).2.2.1

lemma e1 (a j : ℕ) : a.choose 2 + (a+j)*j = (a+j).choose 2 + (j+1).choose 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, ch (a+j), ch (j+1)]; linarith

lemma e2 (k : ℕ) : k*(k-1) = 2 * k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ch]; rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at *; linarith

lemma e3 (n k : ℕ) : (n+k).choose 2 = n.choose 2 + k.choose 2 + n*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, ch, ch, ih]; ring

lemma formula {F : ℝ → ℝ} (hF : IsFabius F) (m n : ℕ) : F ((m:ℝ) / 2^n) = calF m n := by
  obtain ⟨a, ha0, ha⟩ := series hF
  set A : ℕ → ℝ := fun j => a j * 2 ^ ((j+1).choose 2) * F (2^j * m / 2^n) * (1/2) ^ (n*j)
    * 2 ^ (n.choose 2) with hA
  have hS : ∀ k, ∑ l ∈ Finset.range (2 ^ k * m),
      (-1 : ℝ) ^ s2 l * ((l : ℝ) - 2 ^ k * (m : ℝ) + 1 / 2) ^ (n + k)
      = (-1) ^ (n+k) * ((n+k).factorial : ℝ) *
        ∑ j ∈ Finset.range (n+1), A j * (2 ^ (n*k) * 2 ^ (k.choose 2) * (1/2) ^ (k*j)) := by
    intro k
    have h1 := ha (2^k*m) (n+k)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    have h2 : ∑ j ∈ Finset.range (n+1), A j * (2 ^ (n*k) * 2 ^ (k.choose 2) * (1/2) ^ (k*j))
        = ∑ j ∈ Finset.range (n+k).succ, a j * g F (2^k*m) (n+k-j) := by
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n+1 ≤ (n+k).succ))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj : j ≤ n := by have := Finset.mem_range.1 hj; omega
        have x1 : (((2^k*m : ℕ)):ℝ) / 2^(n+k-j) = 2^j*m/2^n := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          push_cast
          have : (2:ℝ)^k * 2^n = 2^j * 2^(n+k-j) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          linear_combination (m:ℝ) * this
        have x2 := e1 (n+k-j) j
        rw [show n+k-j+j = n+k by omega, e3 n k] at x2
        have x3 : (2:ℝ)^((n+k-j).choose 2) * 2^((n+k)*j)
          = 2^(n.choose 2) * 2^(k.choose 2) * 2^(n*k) * 2^((j+1).choose 2) := by
          rw [← pow_add, x2]; simp only [pow_add]
        have x4 : (2:ℝ)^((n+k)*j) * ((1/2)^(n*j) * (1/2)^(k*j)) = 1 := by
          rw [← pow_add, ← add_mul, ← mul_pow]; norm_num
        simp only [g, hA]
        rw [x1]
        have x5 : (2:ℝ)^((n+k-j).choose 2) = 2^(n.choose 2) * 2^(k.choose 2) * 2^(n*k) * 2^((j+1).choose 2)
            * ((1/2)^(n*j) * (1/2)^(k*j)) := by
          rw [← x3, mul_assoc, x4, mul_one]
        rw [x5]; ring
      · intro j hj hj'
        have hj1 := Finset.mem_range.1 hj
        have hj2 : n + 1 ≤ j := by simpa using hj'
        have x1 : (((2^k*m : ℕ)):ℝ) / 2^(n+k-j) = 2 * ((2^(j-n-1)*m : ℕ):ℝ) := by
          rw [div_eq_iff (by positivity)]
          push_cast
          have : (2:ℝ)^k = 2 * 2^(j-n-1) * 2^(n+k-j) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [this]; ring
        simp only [g]
        rw [x1, even_int hF]; simp
    rw [h2, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((n+k).factorial : ℝ) ≠ 0 := by positivity
    have y : ((i:ℝ) - 2^k * m + 1/2) = (-1) * (((2^k*m : ℕ):ℝ) - 1/2 - i) := by push_cast; ring
    rw [y, mul_pow]
    simp only [tm]
    field_simp
  have hk : ∀ k ∈ Finset.range (n+1),
      qBinom (1 / 2) n k / (2 ^ (k * (k - 1)) * ((n + k).factorial : ℝ)) *
        ∑ l ∈ Finset.range (2 ^ k * m),
          (-1 : ℝ) ^ s2 l * ((l : ℝ) - 2 ^ k * (m : ℝ) + 1 / 2) ^ (n + k)
      = ∑ j ∈ Finset.range (n+1), (-1)^n * A j *
        (gb (1/2) n k * ((-1)^k * (1/2)^(k.choose 2) * (2^n*(1/2)^j)^k)) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    rw [hS, qBinom_eq n k (by omega), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((n+k).factorial : ℝ) ≠ 0 := by positivity
    have z1 : (2:ℝ)^(k*(k-1)) = 2^(k.choose 2) * 2^(k.choose 2) := by
      rw [e2, ← pow_add]; congr 1; ring
    have z2 : ((1:ℝ)/2)^(k.choose 2) = 1 / 2^(k.choose 2) := by rw [div_pow, one_pow]
    have z3 : ((2:ℝ)^n*(1/2)^j)^k = 2^(n*k) * (1/2)^(k*j) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j k]
    rw [z1, z2, z3, pow_add]
    generalize ((1:ℝ)/2)^(k*j) = w
    field_simp
  unfold calF
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  simp only [← Finset.mul_sum, qbin_thm]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · have hq := qPoch_ne n
    have w1 : (2:ℝ)^(n^2) = 2^(n.choose 2) * 2^((n+1).choose 2) := by
      rw [← pow_add]; congr 1
      have := e1 0 n
      simp at this
      nlinarith [ch n, e2 n, this]
    have w2 : ((-1:ℝ))^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
    simp only [pow_zero, mul_one, prod_zero_case, hA, ha0, one_mul, mul_zero]
    rw [w1]
    simp only [zero_add, Nat.choose_one_right]
    have w3 : (Nat.choose 1 2) = 0 := rfl
    rw [w3]
    field_simp
    linear_combination (- F (m/2^n)) * w2
  · intro j hj hj0
    have hj := Finset.mem_range.1 hj
    rw [Finset.prod_eq_zero (i := n-j) (Finset.mem_range.2 (by omega)), mul_zero]
    rw [mul_assoc, ← pow_add, show j+(n-j) = n by omega, ← mul_pow]; norm_num

lemma unique_fabius {F G : ℝ → ℝ} (hF : IsFabius F) (hG : IsFabius G) : F = G := by
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [hF.eq_zero x hx, hG.eq_zero x hx]
  · have h1 : Filter.Tendsto (fun n : ℕ => (⌊x * 2^n⌋₊ : ℝ) / 2^n) Filter.atTop (nhds x) :=
      (tendsto_nat_floor_mul_div_atTop hx.le).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    have h2 := ((cont hF).tendsto x).comp h1
    have h3 := ((cont hG).tendsto x).comp h1
    refine tendsto_nhds_unique h2 (h3.congr fun n => ?_)
    simp only [Function.comp]
    rw [formula hF, formula hG]

end OMA.P_mse_3283519_c2

open OMA.P_mse_3283519_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_3283519_c2.main := by
  obtain ⟨F, hF⟩ := exists_fabius
  exact ⟨⟨F, hF, fun G hG => unique_fabius hG hF⟩, fun G hG m n => formula hG m n⟩
