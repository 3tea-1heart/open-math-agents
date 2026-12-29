import OMAStatements.S_mo_296403_c2
open MeasureTheory
open OMA.S_mo_296403_c2
namespace OMA.P_mo_296403_c2

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma e_zero : e 0 = 1 := by simp [e]
lemma e_int (n : ℤ) : e n = 1 := by
  unfold e
  rw [← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
lemma e_eq (x : ℝ) : e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold e; congr 1; push_cast; ring
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
lemma cont_e : Continuous e := by unfold e; fun_prop
lemma norm_e_sub (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [e_eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  norm_num; congr 2; ring

lemma int_e {n : ℤ} (hn : n ≠ 0) (a b : ℝ) :
    ∫ x in a..b, e (n * x) = (e (n * b) - e (n * a)) / (2 * Real.pi * Complex.I * n) := by
  have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp [Real.pi_ne_zero, this]
  have := integral_exp_mul_complex (a := a) (b := b) hc
  unfold e
  convert this using 3 <;> push_cast <;> ring_nf

lemma int_e_one (a : ℝ) (n : ℤ) : ∫ x in a..a+1, e (n * x) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [e_zero]
  · rw [int_e h, mul_add, mul_one, e_add, e_int]; simp

lemma int_e_one' (n : ℤ) : ∫ x in (0:ℝ)..1, e (n * x) = if n = 0 then 1 else 0 := by
  have := int_e_one 0 n; simpa using this

lemma key {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) (S : Finset ℤ) (coef : ℤ → ℂ)
    {n : ℤ} (hn : n ∉ S) : ‖∫ x in (0:ℝ)..1, f x * e ((-n : ℤ) * x)‖ ≤ dist1 f S coef := by
  have h1 : ∫ x in (0:ℝ)..1, (∑ r ∈ S, coef r * e (r * x)) * e ((-n : ℤ) * x) = 0 := by
    have : ∀ x : ℝ, (∑ r ∈ S, coef r * e (r * x)) * e ((-n : ℤ) * x)
        = ∑ r ∈ S, coef r * e ((r - n : ℤ) * x) := by
      intro x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ← e_add]; congr 2; push_cast; ring
    simp_rw [this]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun r hr => ?_
      rw [intervalIntegral.integral_const_mul, int_e_one', if_neg, mul_zero]
      intro h; apply hn; rwa [← sub_eq_zero.mp h]
    · intro r _; exact (Continuous.intervalIntegrable (by fun_prop [e]) _ _)
  have hfe : IntervalIntegrable (fun x => f x * e ((-n : ℤ) * x)) volume 0 1 :=
    hf.mul_continuousOn (by fun_prop [e])
  have h2 : ∫ x in (0:ℝ)..1, f x * e ((-n : ℤ) * x)
      = ∫ x in (0:ℝ)..1, (f x - ∑ r ∈ S, coef r * e (r * x)) * e ((-n : ℤ) * x) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hfe, h1, sub_zero]
    exact (Continuous.intervalIntegrable (by fun_prop [e]) _ _)
  rw [h2]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
  unfold dist1
  simp only [norm_mul, norm_e, mul_one]

lemma ii_ind (a b : ℝ) : IntervalIntegrable (ind a b) volume 0 1 := by
  rw [intervalIntegrable_iff]
  unfold ind
  exact IntegrableOn.indicator (by simp) measurableSet_Icc

lemma ii_saw : IntervalIntegrable saw volume 0 1 := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
  · unfold saw; exact (Complex.measurable_ofReal.comp measurable_fract).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    unfold saw
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le

lemma coef_ind {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {n : ℤ} (hn : 0 < n) :
    ‖∫ x in (0:ℝ)..1, ind a b x * e ((-n : ℤ) * x)‖ = ‖e (n * (b - a)) - 1‖ / (2 * Real.pi * n) := by
  have h1 : ∫ x in (0:ℝ)..1, ind a b x * e ((-n : ℤ) * x) = ∫ x in a..b, e ((-n : ℤ) * x) := by
    have : ∀ x, ind a b x * e ((-n : ℤ) * x) = (Set.Icc a b).indicator (fun x => e ((-n : ℤ) * x)) x := by
      intro x; unfold ind; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]
    simp_rw [this]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr (Set.Icc_subset_Icc ha hb)]
  rw [h1, int_e (by omega)]
  have h2 : e ((-n : ℤ) * b) - e ((-n : ℤ) * a) = - (e ((-n : ℤ) * b) * (e (n * (b - a)) - 1)) := by
    rw [mul_sub, ← e_add]; push_cast; ring_nf
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [h2, norm_div, norm_neg, norm_mul, norm_e, one_mul]
  congr 1
  simp [abs_of_pos Real.pi_pos, abs_of_pos hn']

lemma coef_saw {n : ℤ} (hn : 0 < n) :
    ‖∫ x in (0:ℝ)..1, saw x * e ((-n : ℤ) * x)‖ = 1 / (2 * Real.pi * n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set w : ℂ := 2 * Real.pi * Complex.I * (-n : ℤ) with hw
  have hw0 : w ≠ 0 := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [hw, Real.pi_ne_zero, this]
  have h1 : ∫ x in (0:ℝ)..1, saw x * e ((-n : ℤ) * x) = ∫ x in (0:ℝ)..1, (x:ℂ) * e ((-n : ℤ) * x) := by
    apply intervalIntegral.integral_congr_ae
    have : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [this] with x hx hx'
    rw [Set.uIoc_of_le zero_le_one] at hx'
    unfold saw
    rw [Int.fract_eq_self.mpr ⟨hx'.1.le, lt_of_le_of_ne hx'.2 hx⟩]
  have h2 : ∫ x in (0:ℝ)..1, (x:ℂ) * e ((-n : ℤ) * x) = 1 / w := by
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => (x:ℂ) * (e ((-n : ℤ) * x) / w) - e ((-n : ℤ) * x) / w ^ 2)
        ((x:ℂ) * e ((-n : ℤ) * x)) x := by
      intro x _
      have he : HasDerivAt (fun x : ℝ => e ((-n : ℤ) * x)) (e ((-n : ℤ) * x) * w) x := by
        have h0 : HasDerivAt (fun x : ℝ => w * (x:ℂ)) (w * 1) x := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul w
        have := h0.cexp
        convert this using 1
        · ext y; unfold e; congr 1; rw [hw]; push_cast; ring
        · rw [mul_one]; congr 1; unfold e; congr 1; rw [hw]; push_cast; ring
      have h3 := (Complex.ofRealCLM.hasDerivAt (x := x)).mul (he.div_const w)
      have h4 := h3.sub (he.div_const (w^2))
      have h5 := h4.congr_deriv (g' := (x:ℂ) * e ((-n : ℤ) * x)) (by
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
        field_simp; ring)
      exact h5
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop [e]) _ _)]
    have := e_int (-n)
    simp only [mul_one, mul_zero, e_zero, this]
    simp
  rw [h1, h2, norm_div, hw]
  simp [abs_of_pos Real.pi_pos, abs_of_pos hn']

lemma saw_lower (R : ℕ) (S : Finset ℤ) (hS : S.card ≤ 2 * R + 1) (coef : ℤ → ℂ) :
    1 / 100 * (1 / ((R:ℝ) + 1)) ≤ dist1 saw S coef := by
  obtain ⟨n, hn, hnS⟩ : ∃ n ∈ Finset.Icc (1:ℤ) (2 * R + 2), n ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show Finset.Icc (1:ℤ) (2 * R + 2) ⊆ S from h)
    simp at this; omega
  rw [Finset.mem_Icc] at hn
  refine le_trans ?_ (key ii_saw S coef hnS)
  rw [coef_saw (by omega)]
  have h1 : (n:ℝ) ≤ 2 * R + 2 := by exact_mod_cast hn.2
  have h0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [Real.pi_pos, Real.pi_lt_four, mul_pos Real.pi_pos h0]

lemma shift_aux (n : ℤ) (m : ℕ) (L : ℝ) : e (m * L) - 1
    = e (-(n * L)) * ((e (((n + m : ℤ):ℝ) * L) - 1) - (e (n * L) - 1)) := by
  rw [sub_sub_sub_cancel_right, mul_sub, ← e_add, ← e_add, neg_add_cancel, e_zero]
  congr 2; push_cast; ring

/-- a good multiplier -/
lemma good_mult (R : ℕ) {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 1) : ∃ m : ℕ, m ≤ R + 1 ∧
    min 1 ((R + 1) * min L (1 - L)) ≤ ‖e (m * L) - 1‖ := by
  wlog h : L ≤ 1 / 2 generalizing L
  · obtain ⟨m, hm, hm'⟩ := this (L := 1 - L) (by linarith) (by linarith) (by linarith)
    refine ⟨m, hm, ?_⟩
    rw [sub_sub_cancel, min_comm (1 - L)] at hm'
    refine hm'.trans (le_of_eq ?_)
    rw [norm_e_sub, norm_e_sub]
    have : Real.pi * (m * (1 - L)) = m * Real.pi - Real.pi * (m * L) := by ring
    rw [this, Real.sin_nat_mul_pi_sub]
    simp [abs_mul]
  rw [min_eq_left (show L ≤ 1 - L by linarith)]
  by_cases hR : (R + 1) * L ≤ 1 / 2
  · refine ⟨R + 1, le_rfl, (min_le_right _ _).trans ?_⟩
    have hp : 0 ≤ (R + 1) * L := by positivity
    have := Real.mul_le_sin (x := Real.pi * ((R + 1) * L)) (by positivity) (by nlinarith [Real.pi_pos])
    have e1 : 2 / Real.pi * (Real.pi * ((R + 1) * L)) = 2 * ((R + 1) * L) := by field_simp
    rw [e1] at this
    rw [norm_e_sub]; push_cast
    nlinarith [le_abs_self (Real.sin (Real.pi * ((R + 1) * L)))]
  · push Not at hR
    have hL : 0 < L := by
      rcases h0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hR; norm_num at hR
    refine ⟨⌈1 / (4 * L)⌉₊, ?_, (min_le_left _ _).trans ?_⟩
    · rw [Nat.ceil_le, div_le_iff₀ (by positivity)]; push_cast; nlinarith
    · set m := ⌈1 / (4 * L)⌉₊
      have a1 : 1 / (4 * L) ≤ m := Nat.le_ceil _
      have a2 : (m:ℝ) < 1 / (4 * L) + 1 := Nat.ceil_lt_add_one (by positivity)
      have b1 : 1 / 4 ≤ m * L := by
        have := mul_le_mul_of_nonneg_right a1 hL.le
        have e1 : 1 / (4 * L) * L = 1 / 4 := by field_simp
        linarith
      have b2 : m * L ≤ 3 / 4 := by
        have := mul_le_mul_of_nonneg_right a2.le hL.le
        have e1 : (1 / (4 * L) + 1) * L = 1 / 4 + L := by field_simp
        linarith
      rw [norm_e_sub]
      have : 1 / 2 ≤ Real.sin (Real.pi * (m * L)) := by
        by_cases hh : m * L ≤ 1 / 2
        · have := Real.mul_le_sin (x := Real.pi * (m * L)) (by positivity) (by nlinarith [Real.pi_pos])
          have e1 : 2 / Real.pi * (Real.pi * (m * L)) = 2 * (m * L) := by field_simp
          linarith
        · have := Real.mul_le_sin (x := Real.pi - Real.pi * (m * L)) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
          have e1 : 2 / Real.pi * (Real.pi - Real.pi * (m * L)) = 2 * (1 - m * L) := by field_simp
          rw [Real.sin_pi_sub] at this
          linarith
      linarith [le_abs_self (Real.sin (Real.pi * (m * L)))]

lemma ind_lower (R : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (S : Finset ℤ)
    (hS : S.card ≤ 2 * R + 1) (coef : ℤ → ℂ) :
    1 / 100 * min (min (b - a) (1 - (b - a))) (1 / ((R:ℝ) + 1)) ≤ dist1 (ind a b) S coef := by
  obtain ⟨m, hm, hm'⟩ := good_mult R (L := b - a) (by linarith) (by linarith)
  set L := b - a
  set d := min 1 (((R:ℝ) + 1) * min L (1 - L))
  have hd : min (min L (1 - L)) (1 / ((R:ℝ) + 1)) = d / (R + 1) := by
    have hp : (0:ℝ) < R + 1 := by positivity
    rw [min_comm, ← min_div_div_right hp.le]; congr 1; field_simp
  have hd0 : 0 ≤ d := le_min zero_le_one (mul_nonneg (by positivity) (le_min (by simp [L, hab]) (by simp only [L]; linarith)))
  obtain ⟨n, hn1, hn2, hnS, hng⟩ : ∃ n : ℤ, 0 < n ∧ n ≤ 5 * (R + 1) ∧ n ∉ S ∧ d / 2 ≤ ‖e (n * L) - 1‖ := by
    by_contra hcon; push Not at hcon
    set K := Finset.Icc (1:ℤ) (4 * (R + 1))
    have hK : K.card = 4 * (R + 1) := by simp [K]; omega
    classical
    have c1 : (K.filter (fun n => n ∈ S)).card ≤ S.card :=
      Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
    have c2 : (K.filter (fun n => ¬ n ∈ S)).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun n => n + m) ?_ (fun x _ y _ h => by simpa using h)
      intro n hn
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, K, Finset.mem_Icc] at hn
      by_contra hnm
      have h1 := hcon n (by omega) (by omega) hn.2
      have h2 := hcon (n + m) (by omega) (by omega) hnm
      have h3 : e (m * L) - 1 = e (-(n * L)) * ((e (((n + m : ℤ):ℝ) * L) - 1) - (e (n * L) - 1)) :=
        shift_aux n m L
      have h4 := norm_sub_le (e (((n + m : ℤ):ℝ) * L) - 1) (e (n * L) - 1)
      rw [h3, norm_mul, norm_e, one_mul] at hm'
      linarith
    have := Finset.card_filter_add_card_filter_not (s := K) (fun n => n ∈ S)
    omega
  refine le_trans ?_ (key (ii_ind a b) S coef hnS)
  rw [coef_ind ha hab hb hn1, hd]
  have h1 : (n:ℝ) ≤ 5 * (R + 1) := by exact_mod_cast hn2
  have h0 : (0:ℝ) < n := by exact_mod_cast hn1
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hng
  have hp : (0:ℝ) < R + 1 := by positivity
  have : 2 * Real.pi * n ≤ 50 * (R + 1) := by nlinarith [Real.pi_pos, Real.pi_lt_four, Real.pi_lt_d2]
  calc _ ≤ 1 / 100 * (d / (R + 1)) * (50 * (R + 1)) := by gcongr
    _ = d / 2 := by field_simp; ring

end OMA.P_mo_296403_c2

namespace OMA.P_mo_296403_c2

/-- trigonometric polynomials of degree at most `R` -/
def T (R : ℕ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∃ c : ℤ → ℂ, ∀ x, f x = ∑ r ∈ Finset.Icc (-R : ℤ) R, c r * e (r * x)}
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨fun r => c r + d r, fun x => by simp [hc, hd, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ => 0, fun x => by simp⟩
  smul_mem' := by
    rintro a f ⟨c, hc⟩
    exact ⟨fun r => a * c r, fun x => by simp [hc, Finset.mul_sum, mul_assoc]⟩

lemma T_mono {R : ℕ} {n : ℤ} (h1 : -(R:ℤ) ≤ n) (h2 : n ≤ R) : (fun x : ℝ => e (n * x)) ∈ T R := by
  refine ⟨fun r => if r = n then 1 else 0, fun x => ?_⟩
  simp [ite_mul, h1, h2]

lemma T_const {R : ℕ} (c : ℂ) : (fun _ : ℝ => c) ∈ T R := by
  have := (T R).smul_mem c (T_mono (R := R) (n := 0) (by omega) (by omega))
  convert this using 1
  ext x; simp [e_zero]

lemma T_shift {R : ℕ} {f : ℝ → ℂ} (hf : f ∈ T R) (a : ℝ) : (fun x => f (x - a)) ∈ T R := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun r => c r * e (-(r * a)), fun x => ?_⟩
  show f (x - a) = _
  rw [hc]; refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_assoc, ← e_add]; congr 2; ring

lemma T_cont {R : ℕ} {f : ℝ → ℂ} (hf : f ∈ T R) : Continuous f := by
  obtain ⟨c, hc⟩ := hf
  rw [funext hc]; fun_prop [e]

lemma T_per {R : ℕ} {f : ℝ → ℂ} (hf : f ∈ T R) : Function.Periodic f 1 := by
  obtain ⟨c, hc⟩ := hf
  intro x
  rw [hc, hc]; refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_add, mul_one, e_add, e_int, mul_one]

/-- Dirichlet type sum -/
noncomputable def D (m : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Finset.range m, e (k * t)
noncomputable def K (m : ℕ) (t : ℝ) : ℝ := ‖D m t‖ ^ 4

lemma cont_D (m : ℕ) : Continuous (D m) := by unfold D; fun_prop [e, D, K]
lemma cont_K (m : ℕ) : Continuous (K m) := by unfold K; fun_prop [e, D, K]
lemma K_nonneg (m : ℕ) (t : ℝ) : 0 ≤ K m t := by unfold K; positivity

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  simp [h2]

lemma sq_D (m : ℕ) (t : ℝ) : ((‖D m t‖ ^ 2 : ℝ) : ℂ)
    = ∑ p ∈ Finset.range m ×ˢ Finset.range m, e (((p.1:ℤ) - p.2 : ℤ) * t) := by
  have : ((‖D m t‖ ^ 2 : ℝ) : ℂ) = D m t * (starRingEnd ℂ) (D m t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this]; unfold D
  rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conj_e, ← e_add]; congr 1; push_cast; ring

lemma K_exp (m : ℕ) (t : ℝ) : (K m t : ℂ) = ∑ q ∈ (Finset.range m ×ˢ Finset.range m) ×ˢ
    (Finset.range m ×ˢ Finset.range m), e (((q.1.1:ℤ) - q.1.2 + (q.2.1 - q.2.2) : ℤ) * t) := by
  have : (K m t : ℂ) = ((‖D m t‖ ^ 2 : ℝ) : ℂ) * ((‖D m t‖ ^ 2 : ℝ) : ℂ) := by
    unfold K; push_cast; ring
  rw [this, sq_D, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e_add]; congr 1; push_cast; ring

lemma K_per (m : ℕ) : Function.Periodic (K m) 1 := by
  intro x
  have : D m (x + 1) = D m x := by
    unfold D; refine Finset.sum_congr rfl fun r _ => ?_
    have := e_int (r:ℤ)
    push_cast at this
    rw [mul_add, mul_one, e_add, this, mul_one]
  unfold K; rw [this]

lemma int_sq_D (m : ℕ) : ∫ t in (-(1/2):ℝ)..1/2, ‖D m t‖ ^ 2 = m := by
  have : ((∫ t in (-(1/2):ℝ)..1/2, ‖D m t‖ ^ 2 : ℝ) : ℂ) = m := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [sq_D]
    rw [intervalIntegral.integral_finsetSum]
    · have h : ∀ n : ℤ, ∫ x in (-(1/2):ℝ)..1/2, e (n * x) = if n = 0 then 1 else 0 := by
        intro n; have := int_e_one (-(1/2)) n; rw [← this]; norm_num
      simp_rw [h]
      rw [Finset.sum_product]
      simp only [sub_eq_zero, Nat.cast_inj, Finset.sum_ite_eq, Finset.mem_range]
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℂ)) (fun x hx => if_pos (Finset.mem_range.mp hx))]
      simp
    · intro r _; exact (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _)
  exact_mod_cast this

lemma D_le (m : ℕ) (t : ℝ) : ‖D m t‖ ≤ m := by
  unfold D; refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

lemma D_decay (m : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) : |t| * ‖D m t‖ ≤ 1 / 2 := by
  have h1 : D m t * (e t - 1) = e (m * t) - 1 := by
    have : D m t = ∑ k ∈ Finset.range m, e t ^ k := by
      unfold D; refine Finset.sum_congr rfl fun k hk => ?_
      clear hk
      induction k with
      | zero => simp [e_zero]
      | succ k ih => rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring
    rw [this, geom_sum_mul]; congr 1
    clear this
    induction m with
    | zero => simp [e_zero]
    | succ k ih => rw [pow_succ, ih, ← e_add]; congr 1; push_cast; ring
  have h2 : ‖e (m * t) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_e]; norm_num
  have h3 : 4 * |t| ≤ ‖e t - 1‖ := by
    rw [norm_e_sub]
    have h4 := Real.mul_le_sin (x := Real.pi * |t|) (by positivity) (by nlinarith [Real.pi_pos])
    have e1 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
    rw [e1] at h4
    have h5 : |Real.sin (Real.pi * |t|)| = |Real.sin (Real.pi * t)| := by
      rcases abs_choice t with h | h <;> rw [h]
      rw [mul_neg, Real.sin_neg, abs_neg]
    rw [← h5]; linarith [le_abs_self (Real.sin (Real.pi * |t|))]
  rw [← h1, norm_mul] at h2
  nlinarith [norm_nonneg (D m t)]

lemma int_tK (m : ℕ) : ∫ t in (-(1/2):ℝ)..1/2, |t| * K m t ≤ m ^ 2 / 2 := by
  have : ∫ t in (-(1/2):ℝ)..1/2, |t| * K m t ≤ ∫ t in (-(1/2):ℝ)..1/2, m / 2 * ‖D m t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _)
    · exact (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _)
    · intro t ht
      have h1 := D_decay m (abs_le.mpr ht)
      have h2 := D_le m t
      have h0 := norm_nonneg (D m t)
      have : |t| * K m t = (|t| * ‖D m t‖) * ‖D m t‖ * ‖D m t‖ ^ 2 := by unfold K; ring
      rw [this]
      have : (|t| * ‖D m t‖) * ‖D m t‖ ≤ 1 / 2 * m := by gcongr
      have h3 : 0 ≤ ‖D m t‖ ^ 2 := by positivity
      nlinarith
  refine this.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, int_sq_D]; ring

lemma int_K (m : ℕ) (hm : 1 ≤ m) : (m:ℝ) ^ 3 / 48 ≤ ∫ t in (-(1/2):ℝ)..1/2, K m t := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 1 / (6 * (m:ℝ)) ≤ 1 / 6 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hd0 : 0 < 1 / (6 * (m:ℝ)) := by positivity
  have h1 : ∫ t in (-(1 / (6 * (m:ℝ))))..(1 / (6 * (m:ℝ))), K m t ≤ ∫ t in (-(1/2):ℝ)..1/2, K m t := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall fun t => K_nonneg m t
    · exact (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _)
  have h2 : ∫ t in (-(1 / (6 * (m:ℝ))))..(1 / (6 * (m:ℝ))), ((m:ℝ) / 2) ^ 4
      ≤ ∫ t in (-(1 / (6 * (m:ℝ))))..(1 / (6 * (m:ℝ))), K m t := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _)
    · exact (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _)
    · intro t ht
      unfold K; gcongr
      refine le_trans ?_ (Complex.re_le_norm _)
      unfold D
      rw [Complex.re_sum]
      have : ∀ k ∈ Finset.range m, (1:ℝ) / 2 ≤ (e (k * t)).re := by
        intro k hk
        have hk' : (k:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hk).le
        have hre : (e (k * t)).re = Real.cos (2 * Real.pi * (k * t)) := by
          rw [e_eq, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
        have hab : |2 * Real.pi * (k * t)| ≤ Real.pi / 3 := by
          rw [abs_mul (2 * Real.pi), abs_mul (k:ℝ), abs_of_pos (show (0:ℝ) < 2 * Real.pi by positivity), Nat.abs_cast]
          have : (k:ℝ) * |t| ≤ m * (1 / (6 * m)) := by
            gcongr; exact abs_le.mpr ht
          have e1 : (m:ℝ) * (1 / (6 * m)) = 1 / 6 := by field_simp
          nlinarith [Real.pi_pos]
        rw [hre, ← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hab
      have := Finset.sum_le_sum this
      simp at this
      linarith
  refine le_trans (le_of_eq ?_) (h2.trans h1)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp; norm_num

/-- unnormalised Jackson type convolution -/
noncomputable def P0 (m : ℕ) (x : ℝ) : ℂ := ∫ s in (0:ℝ)..1, saw s * (K m (x - s) : ℂ)

lemma P0_mem {R m : ℕ} (hm : 2 * m ≤ R + 2) : P0 m ∈ T R := by
  have h : P0 m = ∑ q ∈ (Finset.range m ×ˢ Finset.range m) ×ˢ (Finset.range m ×ˢ Finset.range m),
      (∫ s in (0:ℝ)..1, saw s * e (-(((q.1.1:ℤ) - q.1.2 + (q.2.1 - q.2.2) : ℤ) * s))) •
        (fun x : ℝ => e (((q.1.1:ℤ) - q.1.2 + (q.2.1 - q.2.2) : ℤ) * x)) := by
    ext x
    unfold P0
    simp_rw [K_exp, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum, Finset.sum_apply]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← intervalIntegral.integral_mul_const]
      congr 1; ext s
      rw [mul_assoc, ← e_add]; congr 2; ring
    · intro q _
      exact ii_saw.mul_continuousOn (by fun_prop [e, D, K])
  rw [h]
  refine (T R).sum_mem fun q hq => (T R).smul_mem _ (T_mono ?_ ?_) <;>
  · simp only [Finset.mem_product, Finset.mem_range] at hq
    omega

lemma saw_per : Function.Periodic saw 1 := by
  intro x; unfold saw; rw [Int.fract_add_one]

lemma P0_eq (m : ℕ) (x : ℝ) : P0 m x = ∫ t in (-(1/2):ℝ)..1/2, saw (x - t) * (K m t : ℂ) := by
  have h1 : P0 m x = ∫ s in (0:ℝ)..1, (fun t => saw (x - t) * (K m t : ℂ)) (x - s) := by
    unfold P0; simp
  rw [h1, intervalIntegral.integral_comp_sub_left (fun t => saw (x - t) * (K m t : ℂ))]
  have hp : Function.Periodic (fun t => saw (x - t) * (K m t : ℂ)) 1 := by
    intro t
    have := saw_per (x - (t + 1))
    simp only [K_per m t, ← this]; congr 2; ring
  have := hp.intervalIntegral_add_eq (x - 1) (-(1/2))
  convert this using 2 <;> ring

lemma norm_saw_sub_le (x y : ℝ) : ‖saw x - saw y‖ ≤ 1 := by
  unfold saw
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x, Int.fract_nonneg y, Int.fract_lt_one y]

lemma meas_saw : Measurable saw := by
  unfold saw; exact Complex.measurable_ofReal.comp measurable_fract

lemma omega_le {t : ℝ} (ht : |t| ≤ 1 / 2) : ∫ x in (0:ℝ)..1, ‖saw x - saw (x - t)‖ ≤ 3 * |t| := by
  have hle : ∀ x ∈ Set.Ioo (0:ℝ) 1, ‖saw x - saw (x - t)‖ ≤
      |t| + (Set.Icc 0 |t|).indicator (fun _ => (1:ℝ)) x + (Set.Icc (1 - |t|) 1).indicator (fun _ => (1:ℝ)) x := by
    intro x hx
    have hi1 : 0 ≤ (Set.Icc 0 |t|).indicator (fun _ => (1:ℝ)) x := Set.indicator_nonneg (by simp) _
    have hi2 : 0 ≤ (Set.Icc (1 - |t|) 1).indicator (fun _ => (1:ℝ)) x := Set.indicator_nonneg (by simp) _
    by_cases h1 : x ∈ Set.Icc 0 |t|
    · rw [Set.indicator_of_mem h1]; linarith [norm_saw_sub_le x (x - t), abs_nonneg t]
    by_cases h2 : x ∈ Set.Icc (1 - |t|) 1
    · rw [Set.indicator_of_mem h2]; linarith [norm_saw_sub_le x (x - t), abs_nonneg t]
    have h1' : |t| < x := by
      by_contra h; exact h1 ⟨hx.1.le, not_lt.mp h⟩
    have h2' : x < 1 - |t| := by
      by_contra h; exact h2 ⟨not_lt.mp h, hx.2.le⟩
    have := neg_abs_le t
    have := le_abs_self t
    have : ‖saw x - saw (x - t)‖ = |t| := by
      unfold saw
      rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      congr 1; ring
    linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable ((Set.Icc a b).indicator (fun _ => (1:ℝ))) volume 0 1 := by
    intro a b; rw [intervalIntegrable_iff]
    exact IntegrableOn.indicator (by simp) measurableSet_Icc
  have hval : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ x in (0:ℝ)..1, (Set.Icc a b).indicator (fun _ => (1:ℝ)) x = b - a := by
    intro a b ha hab hb
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr (Set.Icc_subset_Icc ha hb)]
    simp [hab]
  have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one ?_ ?_ hle
  · refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add _ (hint _ _), intervalIntegral.integral_add _ (hint _ _),
      hval _ _ le_rfl (abs_nonneg t) (by linarith), hval _ _ (by linarith) (by linarith [abs_nonneg t]) le_rfl]
    · simp; ring
    · simp
    · exact IntervalIntegrable.add (by simp) (hint _ _)
  · rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
    · exact (meas_saw.sub (meas_saw.comp (measurable_id.sub_const t))).norm.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_norm]; exact norm_saw_sub_le _ _
  · exact (IntervalIntegrable.add (by simp) (hint _ _)).add (hint _ _)

lemma saw_conv (m : ℕ) : ∫ x in (0:ℝ)..1, ‖((∫ t in (-(1/2):ℝ)..1/2, K m t : ℝ) : ℂ) * saw x - P0 m x‖
    ≤ 3 / 2 * m ^ 2 := by
  set Z := ∫ t in (-(1/2):ℝ)..1/2, K m t
  have hh : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  have hsm : ∀ x : ℝ, IntervalIntegrable (fun t => saw (x - t) * (K m t : ℂ)) volume (-(1/2)) (1/2) := by
    intro x
    refine IntervalIntegrable.mul_continuousOn ?_ (by fun_prop [e, D, K])
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) (meas_saw.comp (measurable_id.const_sub x)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t => ?_
    have := norm_saw_sub_le (x - t) 0
    simpa [saw] using this
  have hpt : ∀ x : ℝ, ‖(Z:ℂ) * saw x - P0 m x‖ ≤ ∫ t in (-(1/2):ℝ)..1/2, ‖saw x - saw (x - t)‖ * K m t := by
    intro x
    have : (Z:ℂ) * saw x - P0 m x = ∫ t in (-(1/2):ℝ)..1/2, (saw x - saw (x - t)) * (K m t : ℂ) := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _) (hsm x), P0_eq,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, mul_comm]
    rw [this]
    refine (intervalIntegral.norm_integral_le_integral_norm hh).trans (le_of_eq ?_)
    congr 1; ext t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K_nonneg m t)]
  have hF : Integrable (Function.uncurry fun x t : ℝ => ‖saw x - saw (x - t)‖ * K m t)
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod (volume.restrict (Set.Ioc (-(1/2):ℝ) (1/2)))) := by
    refine Integrable.of_bound (C := (m:ℝ)^4) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have : Measurable (K m) := (cont_K m).measurable
      exact (meas_saw.comp measurable_fst |>.sub (meas_saw.comp (measurable_fst.sub measurable_snd))).norm.mul
        (this.comp measurable_snd)
    · refine Filter.Eventually.of_forall fun p => ?_
      unfold Function.uncurry
      rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg (K_nonneg m _)]
      have h1 : K m p.2 ≤ (m:ℝ)^4 := by unfold K; gcongr; exact D_le _ _
      have := norm_saw_sub_le p.1 (p.1 - p.2)
      calc _ ≤ 1 * (m:ℝ)^4 := by gcongr; exact K_nonneg m _
        _ = _ := one_mul _
  calc _ ≤ ∫ x in (0:ℝ)..1, ∫ t in (-(1/2):ℝ)..1/2, ‖saw x - saw (x - t)‖ * K m t := by
        apply intervalIntegral.integral_mono_on zero_le_one
        · refine ((ii_saw.const_mul _).sub (Continuous.intervalIntegrable ?_ _ _)).norm
          exact T_cont (P0_mem (R := 2 * m) (by omega))
        · rw [intervalIntegrable_iff, Set.uIoc_of_le zero_le_one]
          have := hF.integral_prod_left
          simpa only [IntegrableOn, Function.uncurry, intervalIntegral.integral_of_le hh] using this
        · intro x _; exact hpt x
    _ = ∫ t in (-(1/2):ℝ)..1/2, ∫ x in (0:ℝ)..1, ‖saw x - saw (x - t)‖ * K m t := by
        simp only [intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
        exact integral_integral_swap hF
    _ ≤ ∫ t in (-(1/2):ℝ)..1/2, 3 * (|t| * K m t) := by
        apply intervalIntegral.integral_mono_on hh
        · rw [intervalIntegrable_iff, Set.uIoc_of_le hh]
          have := hF.integral_prod_right
          simpa only [IntegrableOn, Function.uncurry, intervalIntegral.integral_of_le (zero_le_one (α := ℝ))] using this
        · exact (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _)
        · intro t ht
          rw [intervalIntegral.integral_mul_const, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (omega_le (abs_le.mpr ht)) (K_nonneg m t)
    _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]; linarith [int_tK m]

lemma saw_upper' (R : ℕ) : ∃ P ∈ T R, ∫ x in (0:ℝ)..1, ‖saw x - P x‖ ≤ 144 * (1 / ((R:ℝ) + 1)) := by
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m : ℕ, 1 ≤ m ∧ 2 * m ≤ R + 2 ∧ R + 1 ≤ 2 * m := ⟨R / 2 + 1, by omega, by omega, by omega⟩
  have hZ := int_K m hm1
  have hc := saw_conv m
  set Z := ∫ t in (-(1/2):ℝ)..1/2, K m t
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  refine ⟨(Z:ℂ)⁻¹ • P0 m, (T R).smul_mem _ (P0_mem hm2), ?_⟩
  have : ∀ x, ‖saw x - ((Z:ℂ)⁻¹ • P0 m) x‖ = Z⁻¹ * ‖(Z:ℂ) * saw x - P0 m x‖ := by
    intro x
    have hz : (Z:ℂ) ≠ 0 := by exact_mod_cast hZ0.ne'
    have : saw x - ((Z:ℂ)⁻¹ • P0 m) x = (Z:ℂ)⁻¹ * ((Z:ℂ) * saw x - P0 m x) := by
      rw [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [this, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ0]
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  have h3 : (R:ℝ) + 1 ≤ 2 * m := by exact_mod_cast hm3
  calc _ ≤ ((m:ℝ) ^ 3 / 48)⁻¹ * (3 / 2 * (m:ℝ) ^ 2) := by
        gcongr
        exact intervalIntegral.integral_nonneg zero_le_one fun x _ => norm_nonneg _
    _ = 144 * (1 / (2 * (m:ℝ))) := by field_simp; norm_num
    _ ≤ _ := by gcongr

lemma saw_upper (R : ℕ) : ∃ coef : ℤ → ℂ, dist1 saw (Finset.Icc (-R : ℤ) R) coef ≤ 1000 * (1 / ((R:ℝ) + 1)) := by
  obtain ⟨P, ⟨c, hc⟩, hP⟩ := saw_upper' R
  refine ⟨c, ?_⟩
  unfold dist1
  simp_rw [← hc]
  refine hP.trans ?_
  gcongr; norm_num

lemma ind_eq {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h0 : 0 < x) (h1 : x < 1) (hxb : x ≠ b) :
    ind a b x = ((b - a : ℝ) : ℂ) + saw (x - b) - saw (x - a) := by
  have f1 : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c ≤ x → saw (x - c) = ((x - c : ℝ) : ℂ) := by
    intro c hc hc1 h; unfold saw; rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have f2 : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → x < c → saw (x - c) = ((x - c + 1 : ℝ) : ℂ) := by
    intro c hc hc1 h; rw [← saw_per]; unfold saw; rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  unfold ind
  by_cases hxa : a ≤ x
  · rw [f1 a ha (by linarith) hxa]
    by_cases h : x < b
    · rw [f2 b (by linarith) hb h, Set.indicator_of_mem (show x ∈ Set.Icc a b from ⟨hxa, h.le⟩)]; push_cast; ring
    · rw [f1 b (by linarith) hb (not_lt.mp h), Set.indicator_of_notMem]
      · push_cast; ring
      · intro h'; exact hxb (le_antisymm h'.2 (not_lt.mp h))
  · push Not at hxa
    rw [f2 a ha (by linarith) hxa, f2 b (by linarith) hb (by linarith), Set.indicator_of_notMem]
    · push_cast; ring
    · intro h'; exact absurd h'.1 (not_le.mpr hxa)

lemma ind_upper1 (R : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ P ∈ T R, ∫ x in (0:ℝ)..1, ‖ind a b x - P x‖ ≤ 288 * (1 / ((R:ℝ) + 1)) := by
  obtain ⟨P, hP, hP'⟩ := saw_upper' R
  have hper : ∀ c : ℝ, ∫ x in (0:ℝ)..1, ‖saw (x - c) - P (x - c)‖ = ∫ x in (0:ℝ)..1, ‖saw x - P x‖ := by
    intro c
    rw [intervalIntegral.integral_comp_sub_right (fun x => ‖saw x - P x‖)]
    have hp : Function.Periodic (fun x => ‖saw x - P x‖) 1 := by
      intro x; simp only [saw_per x, T_per hP x]
    have := hp.intervalIntegral_add_eq (0 - c) 0
    convert this using 2 <;> ring
  have hii : ∀ c : ℝ, IntervalIntegrable (fun x => ‖saw (x - c) - P (x - c)‖) volume 0 1 := by
    intro c
    have h1 : IntervalIntegrable (fun x => saw (x - c)) volume 0 1 := by
      rw [intervalIntegrable_iff]
      refine Measure.integrableOn_of_bounded (M := 1) (by simp) (meas_saw.comp (measurable_id.sub_const c)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun t => ?_
      have := norm_saw_sub_le (t - c) 0
      simpa [saw] using this
    have := T_cont hP
    exact (h1.sub (Continuous.intervalIntegrable (by fun_prop [e, D, K]) _ _)).norm
  set Q : ℝ → ℂ := (fun _ => ((b - a : ℝ) : ℂ)) + (fun x => P (x - b)) - (fun x => P (x - a)) with hQ
  refine ⟨Q, (T R).sub_mem ((T R).add_mem (T_const _) (T_shift hP b)) (T_shift hP a), ?_⟩
  have hae : ∫ x in (0:ℝ)..1, ‖ind a b x - Q x‖
      ≤ ∫ x in (0:ℝ)..1, (‖saw (x - b) - P (x - b)‖ + ‖saw (x - a) - P (x - a)‖) := by
    apply intervalIntegral.integral_mono_ae_restrict zero_le_one
    · refine ((ii_ind a b).sub (Continuous.intervalIntegrable ?_ _ _)).norm
      have := T_cont hP
      rw [hQ]; fun_prop [e, D, K]
    · exact (hii b).add (hii a)
    · have e1 : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
      have e2 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
      have e3 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae e1, ae_restrict_of_ae e2, ae_restrict_of_ae e3,
        ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4
      rw [ind_eq ha hab hb (lt_of_le_of_ne h4.1 (Ne.symm h2)) (lt_of_le_of_ne h4.2 h3) h1]
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      congr 1
      simp only [hQ, Pi.sub_apply, Pi.add_apply]; ring
  refine hae.trans ?_
  rw [intervalIntegral.integral_add (hii b) (hii a), hper, hper]
  linarith

lemma ind_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in (0:ℝ)..1, ‖ind a b x‖ = b - a ∧ ∫ x in (0:ℝ)..1, ‖ind a b x - 1‖ = 1 - (b - a) := by
  have h1 : ∫ x in (0:ℝ)..1, ‖ind a b x‖ = b - a := by
    have : ∀ x, ‖ind a b x‖ = (Set.Icc a b).indicator (fun _ => (1:ℝ)) x := by
      intro x; unfold ind; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]
    simp_rw [this]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr (Set.Icc_subset_Icc ha hb)]
    simp [hab]
  refine ⟨h1, ?_⟩
  have : ∀ x, ‖ind a b x - 1‖ = 1 - ‖ind a b x‖ := by
    intro x; unfold ind; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]
  simp_rw [this]
  rw [intervalIntegral.integral_sub (by simp) (ii_ind a b).norm, h1]; simp

lemma ind_upper (R : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ coef : ℤ → ℂ, dist1 (ind a b) (Finset.Icc (-R : ℤ) R) coef
      ≤ 1000 * min (min (b - a) (1 - (b - a))) (1 / ((R:ℝ) + 1)) := by
  have hp : 0 < 1 / ((R:ℝ) + 1) := by positivity
  obtain ⟨P, ⟨c, hc⟩, hP⟩ : ∃ P ∈ T R, ∫ x in (0:ℝ)..1, ‖ind a b x - P x‖
      ≤ 1000 * min (min (b - a) (1 - (b - a))) (1 / ((R:ℝ) + 1)) := by
    rcases min_choice (min (b - a) (1 - (b - a))) (1 / ((R:ℝ) + 1)) with h | h
    · rw [h]
      rcases min_choice (b - a) (1 - (b - a)) with h' | h'
      · rw [h']
        refine ⟨_, T_const 0, ?_⟩
        simp only [sub_zero]
        rw [(ind_int ha hab hb).1]; linarith
      · rw [h']
        refine ⟨_, T_const 1, ?_⟩
        rw [(ind_int ha hab hb).2]; linarith
    · rw [h]
      obtain ⟨P, hP, hP'⟩ := ind_upper1 R ha hab hb
      exact ⟨P, hP, hP'.trans (by linarith)⟩
  refine ⟨c, ?_⟩
  unfold dist1
  simp_rw [← hc]
  exact hP

end OMA.P_mo_296403_c2

theorem OMA.solution : type_of% @OMA.S_mo_296403_c2.main := by
  refine ⟨1 / 100, 1000, by norm_num, by norm_num, fun R => ⟨fun a b ha hab hb => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact OMA.P_mo_296403_c2.ind_upper R ha hab hb
  · exact fun S hS coef => OMA.P_mo_296403_c2.ind_lower R ha hab hb S hS coef
  · exact OMA.P_mo_296403_c2.saw_upper R
  · exact fun S hS coef => OMA.P_mo_296403_c2.saw_lower R S hS coef
