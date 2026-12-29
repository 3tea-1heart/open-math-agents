import OMAStatements.S_mo_214846_c2
namespace OMA.P_mo_214846_c2
open Finset ArithmeticFunction Filter Asymptotics
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- triangular numbers -/
noncomputable def S (m : ℕ) : ℝ := (m : ℝ) * (m + 1) / 2

noncomputable def T (N : ℕ) : ℝ := ∑ a ∈ Ioc 0 N, (a : ℝ) * S (N / a)

noncomputable def M (x : ℝ) : ℝ := x ^ 2 / 2 * Real.log x + (Real.eulerMascheroniConstant - 1 / 4) * x ^ 2

lemma sum_id (m : ℕ) : ∑ b ∈ Ioc 0 m, (b : ℝ) = S m := by
  induction m with
  | zero => simp [S]
  | succ k ih => rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp), ih]; simp only [S]; push_cast; ring

lemma S_floor {y : ℝ} (hy : 0 ≤ y) : |S ⌊y⌋₊ - y ^ 2 / 2| ≤ y / 2 := by
  have h1 := Nat.floor_le hy
  have h2 := Nat.lt_floor_add_one y
  have h3 : (0 : ℝ) ≤ ⌊y⌋₊ := by positivity
  unfold S
  generalize (⌊y⌋₊ : ℝ) = m at *
  rw [abs_le]
  constructor
  · rcases le_total y 1 with h | h
    · nlinarith
    · nlinarith
  · nlinarith

lemma harm {s : ℝ} (hs : 1 ≤ s) :
    |(∑ a ∈ Ioc 0 ⌊s⌋₊, (1 : ℝ) / a) - Real.log s - Real.eulerMascheroniConstant| ≤ 2 / s := by
  have h1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ s)
  have h2 := Nat.lt_floor_add_one s
  have hr : 1 ≤ ⌊s⌋₊ := Nat.one_le_floor_iff _ |>.2 hs
  have e1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant ⌊s⌋₊
  have e2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' ⌊s⌋₊
  have hH : (∑ a ∈ Ioc 0 ⌊s⌋₊, (1 : ℝ) / a) = (harmonic ⌊s⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp only [one_div]; rfl
  rw [hH]
  unfold Real.eulerMascheroniSeq at e1
  unfold Real.eulerMascheroniSeq' at e2
  rw [if_neg (by omega)] at e2
  have hr' : (1 : ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast hr
  generalize (harmonic ⌊s⌋₊ : ℝ) = H at *
  generalize (⌊s⌋₊ : ℝ) = r at *
  have l1 : Real.log r ≤ Real.log s := Real.log_le_log (by linarith) h1
  have l2 : Real.log s ≤ Real.log (r + 1) := Real.log_le_log (by linarith) h2.le
  have l3 : Real.log (r + 1) - Real.log r ≤ 1 / r := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < (r + 1) / r by positivity)
    have h : (r + 1) / r - 1 = 1 / r := by field_simp; ring
    linarith
  have l4 : 1 / r ≤ 2 / s := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  rw [abs_le]; constructor <;> linarith

lemma T_eq (N : ℕ) : T N = ∑ p ∈ (Ioc 0 N ×ˢ Ioc 0 N) with p.1 * p.2 ≤ N, (p.1 : ℝ) * p.2 := by
  unfold T
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_id, mul_sum, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext b
  simp only [mem_Ioc, mem_filter] at *
  rw [Nat.le_div_iff_mul_le ha.1, mul_comm]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by nlinarith⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

lemma hyper (N r : ℕ) (h1 : r * r ≤ N) (h2 : N < (r + 1) * (r + 1)) :
    T N = 2 * ∑ a ∈ Ioc 0 r, (a : ℝ) * S (N / a) - S r ^ 2 := by
  have hrN : r ≤ N := by nlinarith
  set P := (Ioc 0 N ×ˢ Ioc 0 N).filter fun p : ℕ × ℕ => p.1 * p.2 ≤ N with hP
  let f : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) * p.2
  have hA : ∑ p ∈ P with p.1 ≤ r, f p = ∑ a ∈ Ioc 0 r, (a : ℝ) * S (N / a) := by
    have : ∀ a ∈ Ioc 0 r, (a : ℝ) * S (N / a) = ∑ b ∈ Ioc 0 (N / a), f (a, b) := by
      intro a _; rw [← sum_id, mul_sum]
    rw [sum_congr rfl this, ← sum_finset_product']
    rintro ⟨a, b⟩
    simp only [hP, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨ha, _⟩, hb, _⟩, h⟩, h'⟩
      exact ⟨⟨ha, h'⟩, hb, (Nat.le_div_iff_mul_le ha).2 (by linarith)⟩
    · rintro ⟨⟨ha, h'⟩, hb, h⟩
      rw [Nat.le_div_iff_mul_le ha] at h
      exact ⟨⟨⟨⟨ha, by omega⟩, hb, by nlinarith⟩, by linarith⟩, h'⟩
  have hB : ∑ p ∈ P with p.2 ≤ r, f p = ∑ p ∈ P with p.1 ≤ r, f p := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) ?_
    · rintro ⟨a, b⟩; simp only [hP, mem_filter, mem_product, mem_Ioc, Prod.swap]
      rintro ⟨⟨⟨h, h'⟩, h''⟩, h3⟩; exact ⟨⟨⟨h', h⟩, by linarith⟩, h3⟩
    · rintro ⟨a, b⟩; simp only [hP, mem_filter, mem_product, mem_Ioc, Prod.swap]
      rintro ⟨⟨⟨h, h'⟩, h''⟩, h3⟩; exact ⟨⟨⟨h', h⟩, by linarith⟩, h3⟩
    · rintro ⟨a, b⟩ _; simp [f, mul_comm]
  have hC : ∑ p ∈ P with (p.1 ≤ r ∧ p.2 ≤ r), f p = S r ^ 2 := by
    have : S r ^ 2 = ∑ p ∈ Ioc 0 r ×ˢ Ioc 0 r, f p := by
      rw [sq, ← sum_id, sum_mul_sum, sum_product]
    rw [this]
    refine sum_congr ?_ fun _ _ => rfl
    ext ⟨a, b⟩
    simp only [hP, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨ha, _⟩, hb, _⟩, _⟩, h1, h2⟩; exact ⟨⟨ha, h1⟩, hb, h2⟩
    · rintro ⟨⟨ha, h1'⟩, hb, h2'⟩
      exact ⟨⟨⟨⟨ha, by omega⟩, hb, by omega⟩, by nlinarith [Nat.mul_le_mul h1' h2']⟩, h1', h2'⟩
  have hD : ∑ p ∈ P, f p + ∑ p ∈ P with (p.1 ≤ r ∧ p.2 ≤ r), f p
      = ∑ p ∈ P with p.1 ≤ r, f p + ∑ p ∈ P with p.2 ≤ r, f p := by
    simp only [sum_filter (s := P)]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have : p.1 ≤ r ∨ p.2 ≤ r := by
      by_contra h
      push Not at h
      have h3 := (mem_filter.1 hp).2
      have := Nat.mul_le_mul (Nat.succ_le_of_lt h.1) (Nat.succ_le_of_lt h.2)
      simp only [Nat.succ_eq_add_one] at this
      omega
    by_cases h1 : p.1 ≤ r <;> by_cases h2 : p.2 ≤ r <;>
      first | (exfalso; omega) | simp [h1, h2]
  have h0 : T N = ∑ p ∈ P, f p := T_eq N
  rw [h0]; linarith

lemma T_bound {s : ℝ} (hs : 0 < s) : |T ⌊s ^ 2⌋₊ - M (s ^ 2)| ≤ 4 * s ^ 3 := by
  have hγ1 := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 := Real.eulerMascheroniConstant_lt_two_thirds
  have hM : M (s ^ 2) = s ^ 4 * Real.log s + (Real.eulerMascheroniConstant - 1 / 4) * s ^ 4 := by
    unfold M; rw [Real.log_pow]; push_cast; ring
  rw [hM]
  rcases lt_or_ge s 1 with h | h
  · have h0 : ⌊s ^ 2⌋₊ = 0 := Nat.floor_eq_zero.2 (by nlinarith)
    rw [h0]
    have hT : T 0 = 0 := by simp [T]
    rw [hT]
    have := Real.abs_log_mul_self_lt s hs h.le
    rw [abs_lt] at this
    have h3 : 0 < s ^ 3 := by positivity
    have e : s ^ 4 = s ^ 3 * s := by ring
    rw [e, abs_le]
    constructor <;> nlinarith [mul_pos h3 hs]
  · set r := ⌊s⌋₊ with hr
    have h1 := Nat.floor_le hs.le
    have h2 := Nat.lt_floor_add_one s
    rw [← hr] at h1 h2
    have hr0 : (0 : ℝ) ≤ r := by positivity
    have k1 : r * r ≤ ⌊s ^ 2⌋₊ := by
      apply Nat.le_floor; push_cast; nlinarith
    have k2 : ⌊s ^ 2⌋₊ < (r + 1) * (r + 1) := by
      rw [Nat.floor_lt (by positivity)]; push_cast; nlinarith
    rw [hyper _ r k1 k2]
    have hS := S_floor hs.le
    rw [← hr] at hS
    have hH := harm h
    rw [← hr] at hH
    set H := ∑ a ∈ Ioc 0 r, (1 : ℝ) / a
    have hA : |2 * ∑ a ∈ Ioc 0 r, (a : ℝ) * S (⌊s ^ 2⌋₊ / a) - s ^ 4 * H| ≤ s ^ 3 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ a ∈ Ioc 0 r, |2 * ((a : ℝ) * S (⌊s ^ 2⌋₊ / a)) - s ^ 4 * (1 / a)| ≤ s ^ 2 := by
        intro a ha
        have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.1 ha).1
        have q := S_floor (show 0 ≤ s ^ 2 / (a : ℝ) by positivity)
        rw [Nat.floor_div_natCast] at q
        have e : 2 * ((a : ℝ) * S (⌊s ^ 2⌋₊ / a)) - s ^ 4 * (1 / a)
            = 2 * a * (S (⌊s ^ 2⌋₊ / a) - (s ^ 2 / a) ^ 2 / 2) := by
          field_simp
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * a)]
        calc _ ≤ 2 * (a : ℝ) * (s ^ 2 / a / 2) := by gcongr
          _ = s ^ 2 := by field_simp
      refine (sum_le_sum this).trans ?_
      simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
      nlinarith [sq_nonneg s]
    have hH' : |s ^ 4 * H - s ^ 4 * (Real.log s + Real.eulerMascheroniConstant)| ≤ 2 * s ^ 3 := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < s ^ 4)]
      calc _ ≤ s ^ 4 * (2 / s) := by
            gcongr; rw [← sub_sub]; exact hH
        _ = 2 * s ^ 3 := by field_simp
    have hS2 : |S r ^ 2 - s ^ 4 / 4| ≤ s ^ 3 := by
      have e : S r ^ 2 - s ^ 4 / 4 = (S r - s ^ 2 / 2) * (S r + s ^ 2 / 2) := by ring
      have hS0 : 0 ≤ S r := by unfold S; positivity
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ S r + s ^ 2 / 2)]
      have : S r + s ^ 2 / 2 ≤ 2 * s ^ 2 := by
        have := (abs_le.1 hS).2; nlinarith
      calc _ ≤ s / 2 * (2 * s ^ 2) := by gcongr
        _ = s ^ 3 := by ring
    rw [abs_le] at *
    constructor <;> linarith [hA.1, hA.2, hH'.1, hH'.2, hS2.1, hS2.2]

/-- `μ * id` with real values -/
noncomputable def Φ : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) * (ArithmeticFunction.id : ArithmeticFunction ℝ)

lemma Φ_zeta : Φ * (ζ : ArithmeticFunction ℝ) = (ArithmeticFunction.id : ArithmeticFunction ℝ) := by
  unfold Φ
  rw [mul_right_comm, coe_moebius_mul_coe_zeta, one_mul]

lemma gcd_eq (n i j : ℕ) (hi : i ∈ Ioc 0 n) :
    ((Nat.gcd i j : ℕ) : ℝ) = ∑ d ∈ Ioc 0 n, if d ∣ i ∧ d ∣ j then Φ d else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F (Nat.gcd i j)) Φ_zeta
  simp only [coe_mul_zeta_apply, natCoe_apply, id_apply] at h
  rw [← h, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  rw [mem_Ioc] at hi
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Ioc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hi.1, (Nat.le_of_dvd hi.1 h.1).trans hi.2⟩, h⟩
  · rintro ⟨_, h⟩
    exact ⟨h, (Nat.gcd_pos_of_pos_left _ hi.1).ne'⟩

lemma G_eq (n : ℕ) : ((∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, Nat.gcd i j : ℕ) : ℝ)
    = 2 * ∑ d ∈ Ioc 0 n, (μ d : ℝ) * T (n / d) - S n := by
  have h1 : ((∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, Nat.gcd i j : ℕ) : ℝ)
      = ∑ d ∈ Ioc 0 n, Φ d * ((n / d : ℕ) : ℝ) ^ 2 := by
    push_cast
    change ∑ i ∈ Ioc 0 n, ∑ j ∈ Ioc 0 n, _ = _
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j _ => gcd_eq n i j hi]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    have : ∀ i j : ℕ, (if d ∣ i ∧ d ∣ j then Φ d else 0)
        = Φ d * ((if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0)) := by
      intro i j; by_cases h : d ∣ i <;> by_cases h' : d ∣ j <;> simp [h, h']
    simp_rw [this, ← mul_sum, ← sum_mul]
    rw [sq, sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
  have h2 : ∑ d ∈ Ioc 0 n, Φ d * ((n / d : ℕ) : ℝ) = S n := by
    rw [← sum_Ioc_mul_zeta_eq_sum, Φ_zeta, ← sum_id]
    simp [natCoe_apply]
  have h3 : ∑ d ∈ Ioc 0 n, Φ d * S (n / d) = ∑ d ∈ Ioc 0 n, (μ d : ℝ) * T (n / d) := by
    have a : ∀ m : ℕ, S m = ∑ b ∈ Ioc 0 m, (ArithmeticFunction.id : ArithmeticFunction ℝ) b := by
      intro m; rw [← sum_id]; simp [natCoe_apply]
    have b : ∀ m : ℕ, T m = ∑ b ∈ Ioc 0 m, ((ArithmeticFunction.id : ArithmeticFunction ℝ)
        * (ArithmeticFunction.id : ArithmeticFunction ℝ)) b := by
      intro m; rw [sum_Ioc_mul_eq_sum_sum]; unfold T; simp_rw [← a]; simp [natCoe_apply]
    simp_rw [a, b]
    rw [← sum_Ioc_mul_eq_sum_sum]
    unfold Φ
    rw [mul_assoc, sum_Ioc_mul_eq_sum_sum]
    simp [intCoe_apply]
  rw [h1, ← h3, ← h2, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [S]; ring

lemma moeb_sum : HasSum (fun d : ℕ => ((μ d : ℤ) : ℂ) / (d : ℂ) ^ 2) (1 / riemannZeta 2) := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have h := (LSeriesSummable_moebius_iff.2 h2).hasSum
  have e : ∑' n, LSeries.term (fun n => ((μ n : ℤ) : ℂ)) 2 n = 1 / riemannZeta 2 := by
    have := LSeries_zeta_mul_Lseries_moebius h2
    rw [LSeries_zeta_eq_riemannZeta h2] at this
    exact eq_one_div_of_mul_eq_one_right this
  rw [e] at h
  convert h using 2 with d
  rw [LSeries.term_def]
  split_ifs with hd
  · simp [hd]
  · norm_cast

lemma moeb_log_sum : HasSum (fun d : ℕ => ((μ d : ℤ) : ℂ) * (Real.log d : ℂ) / (d : ℂ) ^ 2)
    (deriv riemannZeta 2 / riemannZeta 2 ^ 2) := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have ha : LSeries.abscissaOfAbsConv (fun n => ((μ n : ℤ) : ℂ)) < (2 : ℂ).re := by
    rw [abscissaOfAbsConv_moebius]; exact EReal.coe_lt_coe_iff.2 h2
  have h := (LSeriesSummable_logMul_of_lt_re ha).hasSum
  have e : ∑' n, LSeries.term (LSeries.logMul (fun n => ((μ n : ℤ) : ℂ))) 2 n
      = deriv riemannZeta 2 / riemannZeta 2 ^ 2 := by
    have h1 := LSeries_deriv ha
    have h3 : LSeries (fun n => ((μ n : ℤ) : ℂ)) =ᶠ[nhds 2] fun s => (riemannZeta s)⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2] with s hs
      have := LSeries_zeta_mul_Lseries_moebius hs
      rw [LSeries_zeta_eq_riemannZeta hs] at this
      exact eq_inv_of_mul_eq_one_right this
    rw [h3.deriv_eq, deriv_fun_inv'' (differentiableAt_riemannZeta (by norm_num))
      (riemannZeta_ne_zero_of_one_lt_re h2)] at h1
    change LSeries _ 2 = _
    rw [← neg_neg (LSeries _ 2), ← h1]; ring
  rw [e] at h
  convert h using 2 with d
  rw [LSeries.term_def]
  split_ifs with hd
  · simp [hd]
  · simp only [LSeries.logMul]
    rw [← Complex.natCast_log, mul_comm]
    norm_cast

noncomputable def mt (n : ℕ) : ℂ :=
  (n : ℂ) ^ 2 / riemannZeta 2 *
      ((Real.log n : ℂ) + 2 * (Real.eulerMascheroniConstant : ℂ) - 1 / 2
        - deriv riemannZeta 2 / riemannZeta 2)
    - (n : ℂ) ^ 2 / 2

lemma M_sum (n : ℕ) (hn : 0 < n) :
    HasSum (fun d : ℕ => ((μ d : ℤ) : ℂ) * ((M ((n : ℝ) / d) : ℝ) : ℂ))
      ((mt n + (n : ℂ) ^ 2 / 2) / 2) := by
  have h := ((moeb_sum.mul_left ((n : ℂ) ^ 2 / 2 * ((Real.log n : ℂ)
    + 2 * (Real.eulerMascheroniConstant : ℂ) - 1 / 2))).sub
      (moeb_log_sum.mul_left ((n : ℂ) ^ 2 / 2)))
  have hz : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have e1 : (fun d : ℕ => ((μ d : ℤ) : ℂ) * ((M ((n : ℝ) / d) : ℝ) : ℂ)) = fun d : ℕ =>
      (n : ℂ) ^ 2 / 2 * ((Real.log n : ℂ) + 2 * (Real.eulerMascheroniConstant : ℂ) - 1 / 2)
        * (((μ d : ℤ) : ℂ) / (d : ℂ) ^ 2)
      - (n : ℂ) ^ 2 / 2 * (((μ d : ℤ) : ℂ) * (Real.log d : ℂ) / (d : ℂ) ^ 2) := by
    funext d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      unfold M
      rw [Real.log_div (by positivity) (by positivity)]
      push_cast
      field_simp
      ring
  have e2 : (mt n + (n : ℂ) ^ 2 / 2) / 2 =
      (n : ℂ) ^ 2 / 2 * ((Real.log n : ℂ) + 2 * (Real.eulerMascheroniConstant : ℂ) - 1 / 2)
        * (1 / riemannZeta 2)
      - (n : ℂ) ^ 2 / 2 * (deriv riemannZeta 2 / riemannZeta 2 ^ 2) := by
    unfold mt
    generalize deriv riemannZeta 2 = z'
    field_simp
    ring
  rw [e1, e2]
  exact h

lemma key : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ‖((∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, Nat.gcd i j : ℕ) : ℂ) - mt n‖ ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hs : Summable fun d : ℕ => 1 / (d : ℝ) ^ (3 / 2 : ℝ) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  refine ⟨2 * (4 * ∑' d : ℕ, 1 / (d : ℝ) ^ (3 / 2 : ℝ)) + 1, fun n hn => ?_⟩
  have hT : HasSum (fun d : ℕ => ((μ d : ℤ) : ℂ) * ((T (n / d) : ℝ) : ℂ))
      (∑ d ∈ Ioc 0 n, ((μ d : ℤ) : ℂ) * ((T (n / d) : ℝ) : ℂ)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro d hd
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp
    · have : n / d = 0 := Nat.div_eq_of_lt (by simp only [mem_Ioc] at hd; omega)
      rw [this]; simp [T]
  have hG := congrArg (fun x : ℝ => (x : ℂ)) (G_eq n)
  simp only [Complex.ofReal_natCast] at hG
  have hsub := hT.sub (M_sum n hn)
  have hb : ‖∑ d ∈ Ioc 0 n, ((μ d : ℤ) : ℂ) * ((T (n / d) : ℝ) : ℂ) - (mt n + (n : ℂ) ^ 2 / 2) / 2‖
      ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) * ∑' d : ℕ, 1 / (d : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← hsub.tsum_eq]
    refine tsum_of_norm_bounded (hs.hasSum.mul_left (4 * (n : ℝ) ^ (3 / 2 : ℝ))) fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hx : 0 < (n : ℝ) / d := by positivity
      have q := T_bound (Real.sqrt_pos.2 hx)
      rw [Real.sq_sqrt hx.le, Nat.floor_div_natCast, Nat.floor_natCast] at q
      have e : √((n : ℝ) / d) ^ 3 = (n : ℝ) ^ (3 / 2 : ℝ) * (1 / (d : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [mul_one_div, ← Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        norm_num
      have hμ : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
      calc _ ≤ 1 * (4 * √((n : ℝ) / d) ^ 3) := by gcongr
        _ = _ := by rw [e]; ring
  have e : ((∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, Nat.gcd i j : ℕ) : ℂ) - mt n
      = 2 * (∑ d ∈ Ioc 0 n, ((μ d : ℤ) : ℂ) * ((T (n / d) : ℝ) : ℂ)
        - (mt n + (n : ℂ) ^ 2 / 2) / 2) - (n : ℂ) / 2 := by
    rw [hG]; unfold S; push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h3 : ‖(n : ℂ) / 2‖ = n / 2 := by simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  rw [h2, h3]
  linarith

lemma key_O : (fun n : ℕ => ((∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, Nat.gcd i j : ℕ) : ℂ) - mt n)
    =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := key
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC n hn

lemma key_equiv : IsEquivalent atTop
    (fun n : ℕ => ((∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, Nat.gcd i j : ℕ) : ℂ))
    (fun n : ℕ => (n : ℂ) ^ 2 * (Real.log n : ℂ) / riemannZeta 2) := by
  have hz : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- everything is `o(n^2 log n)`
  have hsq : (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop]
      (fun n : ℕ => (n : ℂ) ^ 2 * (Real.log n : ℂ) / riemannZeta 2) := by
    have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => Real.log n) :=
      (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hlog)))
    have h2 := (isBigO_refl (fun n : ℕ => (n : ℝ) ^ 2) atTop).mul_isLittleO h1
    simp only [mul_one] at h2
    refine h2.trans_isBigO ?_
    refine IsBigO.of_bound ‖riemannZeta 2‖ (Eventually.of_forall fun n => ?_)
    have : 0 < ‖riemannZeta 2‖ := norm_pos_iff.2 hz
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real]
    simp only [norm_pow, Complex.norm_natCast, Real.norm_natCast]
    rw [mul_div_cancel₀ _ this.ne']
  have hO : (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  let c : ℂ := (2 * (Real.eulerMascheroniConstant : ℂ) - 1 / 2
        - deriv riemannZeta 2 / riemannZeta 2) / riemannZeta 2 - 1 / 2
  have hc : (fun n : ℕ => c * (n : ℂ) ^ 2) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
    refine IsBigO.of_bound ‖c‖ (Eventually.of_forall fun n => ?_)
    simp
  have := ((key_O.trans hO).add hc).trans_isLittleO hsq
  refine this.congr_left fun n => ?_
  simp only [Pi.sub_apply]
  unfold mt
  simp only [c]
  ring

end OMA.P_mo_214846_c2

theorem OMA.solution : type_of% @OMA.S_mo_214846_c2.main :=
  ⟨OMA.P_mo_214846_c2.key_equiv, OMA.P_mo_214846_c2.key_O⟩
