import OMAStatements.S_mo_109229_c2
import Mathlib

namespace OMA.P_mo_109229_c2
open OMA.S_mo_109229_c2 Filter Asymptotics Topology

lemma poch (n i : ℕ) : (ascPochhammer ℝ i).eval (-(n : ℝ)) = (-1) ^ i * ((i.factorial : ℝ) * (n.choose i : ℝ)) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

lemma F_eq (n r N : ℕ) (hN : ∀ i, N ≤ i → n.choose i * r.choose i = 0) :
    F n r = ∑ i ∈ Finset.range N, (n.choose i : ℝ) * (r.choose i : ℝ) * 2 ^ i := by
  have key : ∀ i : ℕ, ((i.factorial : ℝ)⁻¹ * (ascPochhammer ℝ i).eval (-(n : ℝ)) *
      (ascPochhammer ℝ i).eval (-(r : ℝ)) * ((ascPochhammer ℝ i).eval (1 : ℝ))⁻¹) • (2 : ℝ) ^ i
      = (n.choose i : ℝ) * (r.choose i : ℝ) * 2 ^ i := by
    intro i
    have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
    rw [poch, poch, ascPochhammer_eval_one]
    have h2 : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    rw [smul_eq_mul]
    field_simp
    linear_combination ((n.choose i : ℝ) * (r.choose i : ℝ)) * h2
  rw [F, ordinaryHypergeometric_eq_tsum]
  simp only [key]
  apply tsum_eq_sum
  intro i hi
  have := hN i (by simpa using hi)
  have h3 : (n.choose i : ℝ) * (r.choose i : ℝ) = 0 := by exact_mod_cast this
  rw [h3, zero_mul]

lemma part1 (r : ℕ) :
    (fun n : ℕ => F n r) ~[atTop] (fun n : ℕ => (2 * (n : ℝ)) ^ r / (r.factorial : ℝ)) := by
  have hF : ∀ n, F n r = ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) * (r.choose i : ℝ) * 2 ^ i :=
    fun n => F_eq n r _ (fun i hi => by rw [Nat.choose_eq_zero_of_lt (n := r) (by omega), mul_zero])
  simp only [hF, Finset.sum_range_succ]
  have hmain : (fun n : ℕ => (n.choose r : ℝ) * (r.choose r : ℝ) * 2 ^ r) ~[atTop]
      (fun n : ℕ => (2 * (n : ℝ)) ^ r / (r.factorial : ℝ)) := by
    have := (isEquivalent_choose r).mul (IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ) ^ r))
    refine (this.congr_left ?_).congr_right ?_
    · exact Eventually.of_forall fun n => by simp
    · exact Eventually.of_forall fun n => by simp [mul_pow]; ring
  have hsmall : (fun n : ℕ => ∑ i ∈ Finset.range r, (n.choose i : ℝ) * (r.choose i : ℝ) * 2 ^ i) =o[atTop]
      (fun n : ℕ => (2 * (n : ℝ)) ^ r / (r.factorial : ℝ)) := by
    have e : (fun n : ℕ => ∑ i ∈ Finset.range r, (n.choose i : ℝ) * (r.choose i : ℝ) * 2 ^ i) =
        ∑ i ∈ Finset.range r, fun n : ℕ => (n.choose i : ℝ) * (r.choose i : ℝ) * 2 ^ i := by
      ext n; simp [Finset.sum_apply]
    rw [e]
    apply IsLittleO.sum
    intro i hi
    have hi' : i < r := by simpa using hi
    have h1 : (fun n : ℕ => (n.choose i : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ i) :=
      (isTheta_choose i).1
    have h2 : (fun n : ℕ => (n : ℝ) ^ i) =o[atTop] (fun n : ℕ => (n : ℝ) ^ r) :=
      (isLittleO_pow_pow_atTop_of_lt hi').comp_tendsto tendsto_natCast_atTop_atTop
    have h3 := (h1.trans_isLittleO h2).const_mul_left ((r.choose i : ℝ) * 2 ^ i)
    have h4 := h3.const_mul_right (c := (2 : ℝ) ^ r / (r.factorial : ℝ)) (by positivity)
    refine h4.congr (fun n => by ring) (fun n => by rw [mul_pow]; ring)
  have := hmain.add_isLittleO hsmall
  refine this.congr_left (Eventually.of_forall fun n => by simp [add_comm])

lemma int_exp (k : ℤ) : ∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) * Complex.I) * θ) =
    if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 := by simp [h]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℝ)) = Complex.exp ((k : ℂ) * Complex.I * ((-Real.pi : ℝ))) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [this]; simp

lemma cauchy1 (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (i r : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ i /
      (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (i + 1) * Complex.exp (-(r * Complex.I * θ)) =
      2 * (Real.pi : ℂ) * ((r.choose i : ℂ) * (ρ : ℂ) ^ r) := by
  have hn : ∀ θ : ℝ, ‖(ρ : ℂ) * Complex.exp (Complex.I * θ)‖ = ρ := by
    intro θ
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp [abs_of_pos h0]
  let f : ℕ → ℝ → ℂ := fun m θ => (((m + i).choose i : ℂ) * (ρ : ℂ) ^ (m + i)) *
    Complex.exp ((((m + i : ℤ) - r : ℤ) * Complex.I) * θ)
  have hf : ∀ θ : ℝ, HasSum (fun m => f m θ) (((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ i /
      (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (i + 1) * Complex.exp (-(r * Complex.I * θ))) := by
    intro θ
    have := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) i
      (r := (ρ : ℂ) * Complex.exp (Complex.I * θ)) (by rw [hn]; exact h1)
    have := (this.mul_left (((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ i)).mul_right
      (Complex.exp (-(r * Complex.I * θ)))
    convert! this using 1
    · funext m
      simp only [f]
      have e : Complex.exp ((((m + i : ℤ) - r : ℤ) * Complex.I) * θ) =
        Complex.exp (Complex.I * θ) ^ (m + i) * Complex.exp (-(r * Complex.I * θ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [e]; ring
    · ring
  have hs : Summable fun m : ℕ => ((m + i).choose i : ℝ) * ρ ^ (m + i) := by
    have := (summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) i (r := ρ)
      (by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1)).mul_right (ρ ^ i)
    refine this.congr (fun m => by ring)
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := -Real.pi) (b := Real.pi) (F := f)
    (fun m (_ : ℝ) => ((m + i).choose i : ℝ) * ρ ^ (m + i))
    (fun m => by apply Continuous.aestronglyMeasurable; simp only [f]; fun_prop)
    (fun m => Eventually.of_forall fun θ _ => by
      simp only [f]
      rw [norm_mul, show ((((m + i : ℤ) - r : ℤ) * Complex.I) * θ : ℂ) = (((((m + i : ℤ) - r : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      simp [abs_of_pos h0])
    (Eventually.of_forall fun θ _ => hs)
    (by simp)
    (Eventually.of_forall fun θ _ => hf θ)
  have hint : ∀ m, ∫ θ in (-Real.pi)..Real.pi, f m θ =
      if m + i = r then 2 * (Real.pi : ℂ) * ((r.choose i : ℂ) * (ρ : ℂ) ^ r) else 0 := by
    intro m
    simp only [f]
    rw [intervalIntegral.integral_const_mul, int_exp]
    by_cases h : m + i = r
    · rw [if_pos (by omega), if_pos h, h]; ring
    · rw [if_neg (by omega), if_neg h, mul_zero]
  simp only [hint] at H
  rw [← H.tsum_eq]
  by_cases h : i ≤ r
  · rw [tsum_eq_single (r - i)]
    · rw [if_pos (by omega)]
    · intro m hm; rw [if_neg (by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    have : ∀ m, m + i ≠ r := by intro m; omega
    simp

lemma cauchy (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (n r : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, (1 + (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ n /
      (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (n + 1) * Complex.exp (-(r * Complex.I * θ)) =
      2 * (Real.pi : ℂ) * ((F n r : ℂ) * (ρ : ℂ) ^ r) := by
  have hn : ∀ θ : ℝ, ‖(ρ : ℂ) * Complex.exp (Complex.I * θ)‖ = ρ := by
    intro θ
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp [abs_of_pos h0]
  have hne : ∀ θ : ℝ, 1 - (ρ : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 := by
    intro θ h
    have := hn θ
    rw [← sub_eq_zero.1 h] at this
    simp at this; linarith
  have e : ∀ θ : ℝ, (1 + (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ n /
      (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (n + 1) * Complex.exp (-(r * Complex.I * θ)) =
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℂ) * 2 ^ i) * (((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ i /
      (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (i + 1) * Complex.exp (-(r * Complex.I * θ))) := by
    intro θ
    have := hne θ
    generalize (ρ : ℂ) * Complex.exp (Complex.I * θ) = z at *
    rw [show 1 + z = 2 * z + (1 - z) by ring, add_pow, Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show i + k - i = k by omega]
    field_simp
    ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, cauchy1 ρ h0 h1]
    rw [F_eq n r (n + 1) (fun i hi => by rw [Nat.choose_eq_zero_of_lt (n := n) (by omega), zero_mul])]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  · intro i _
    apply Continuous.intervalIntegrable
    have := fun θ => pow_ne_zero (i + 1) (hne θ)
    fun_prop (disch := assumption)

end OMA.P_mo_109229_c2

namespace OMA.P_mo_109229_c2
open OMA.S_mo_109229_c2 Filter Asymptotics Topology

lemma norm_rw (ρ : ℝ) (h0 : 0 < ρ) (θ : ℝ) : ‖(ρ : ℂ) * Complex.exp (Complex.I * θ)‖ = ρ := by
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp [abs_of_pos h0]

lemma ne_rw (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) :
    1 - (ρ : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 := by
  intro h
  have := norm_rw ρ h0 θ
  rw [← sub_eq_zero.1 h] at this
  simp at this; linarith

lemma norm_w1 (θ : ℝ) : ‖Complex.exp (Complex.I * θ) - 1‖ ≤ |θ| := by
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)

lemma exp3 (y : ℝ) (hy : |y| ≤ 1) :
    ‖Complex.exp (Complex.I * y) - (1 + Complex.I * y - (y : ℂ) ^ 2 / 2)‖ ≤ |y| ^ 3 := by
  have := Complex.exp_bound (x := Complex.I * y) (by simpa using hy) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  have e : (0 + (Complex.I * (y : ℂ)) ^ 0 / ((Nat.factorial 0 : ℕ) : ℂ) + (Complex.I * (y : ℂ)) ^ 1 / ((Nat.factorial 1 : ℕ) : ℂ)
      + (Complex.I * (y : ℂ)) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ)) = 1 + Complex.I * y - (y : ℂ) ^ 2 / 2 := by
    simp [Nat.factorial, mul_pow]; ring
  rw [e] at this
  refine this.trans ?_
  have h2 : ‖Complex.I * (y : ℂ)‖ = |y| := by simp
  rw [h2]
  have : (0 : ℝ) ≤ |y| ^ 3 := by positivity
  norm_num [Nat.factorial]
  linarith

/-- second order expansion of a centred factor -/
lemma Hexp (v θ : ℝ) (h1 : |θ| ≤ 1) (h2 : |v * θ| ≤ 1) :
    ‖(1 - (v : ℂ) * (Complex.exp (Complex.I * θ) - 1)) * Complex.exp (Complex.I * (v * θ : ℝ)) -
      (1 + ((v * (1 + v) * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ 5 * (|v| + |v| ^ 3) * |θ| ^ 3 := by
  obtain ⟨E1, hE1⟩ : ∃ E, E = Complex.exp (Complex.I * θ) - (1 + Complex.I * θ - (θ : ℂ) ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E, E = Complex.exp (Complex.I * (v * θ : ℝ)) -
    (1 + Complex.I * (v * θ : ℝ) - ((v * θ : ℝ) : ℂ) ^ 2 / 2) := ⟨_, rfl⟩
  have b1 : ‖E1‖ ≤ |θ| ^ 3 := by rw [hE1]; exact exp3 θ h1
  have b2 : ‖E2‖ ≤ |v| ^ 3 * |θ| ^ 3 := by rw [hE2, ← mul_pow, ← abs_mul]; exact exp3 _ h2
  have hW : ‖Complex.exp (Complex.I * (v * θ : ℝ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have e1 : Complex.exp (Complex.I * θ) = E1 + (1 + Complex.I * θ - (θ : ℂ) ^ 2 / 2) := by rw [hE1]; ring
  have key : (1 - (v : ℂ) * (Complex.exp (Complex.I * θ) - 1)) * Complex.exp (Complex.I * (v * θ : ℝ)) -
      (1 + ((v * (1 + v) * θ ^ 2 / 2 : ℝ) : ℂ)) =
      E2 * (1 - Complex.I * (v * θ : ℝ) + (v * θ : ℝ) * θ / 2) + Complex.I * v ^ 3 * θ ^ 3 / 2
      + Complex.I * v ^ 2 * θ ^ 3 / 2 - v ^ 3 * θ ^ 3 * θ / 4
      - v * E1 * Complex.exp (Complex.I * (v * θ : ℝ)) := by
    have : (1 - (v : ℂ) * (Complex.exp (Complex.I * θ) - 1)) * Complex.exp (Complex.I * (v * θ : ℝ)) =
      (1 - (v : ℂ) * (Complex.I * θ - (θ : ℂ) ^ 2 / 2)) * Complex.exp (Complex.I * (v * θ : ℝ))
      - v * E1 * Complex.exp (Complex.I * (v * θ : ℝ)) := by rw [e1]; ring
    rw [this]
    have e2 : Complex.exp (Complex.I * (v * θ : ℝ)) = E2 + (1 + Complex.I * (v * θ : ℝ) - ((v * θ : ℝ) : ℂ) ^ 2 / 2) := by
      rw [hE2]; ring
    have hI := Complex.I_sq
    generalize v * E1 * Complex.exp (Complex.I * (v * θ : ℝ)) = Z
    rw [e2]
    push_cast
    linear_combination (-(v : ℂ) ^ 2 * θ ^ 2) * hI
  rw [key]
  have a0 := abs_nonneg θ
  have v0 := abs_nonneg v
  have n1 : ‖(1 - Complex.I * ((v * θ : ℝ) : ℂ) + ((v * θ : ℝ) : ℂ) * θ / 2)‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    have : ‖(1 - Complex.I * ((v * θ : ℝ) : ℂ))‖ ≤ 1 + 1 := by
      refine (norm_sub_le _ _).trans ?_
      gcongr
      · simp
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact h2
    have : ‖((v * θ : ℝ) : ℂ) * θ / 2‖ ≤ 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_mul h2 h1 a0 zero_le_one
      norm_num at this ⊢
      linarith
    linarith
  have m1 : ‖E2 * (1 - Complex.I * ((v * θ : ℝ) : ℂ) + ((v * θ : ℝ) : ℂ) * θ / 2)‖ ≤ |v| ^ 3 * |θ| ^ 3 * 3 := by
    rw [norm_mul]; gcongr
  have m2 : ‖Complex.I * (v : ℂ) ^ 3 * θ ^ 3 / 2‖ = |v| ^ 3 * |θ| ^ 3 / 2 := by simp
  have m3 : ‖Complex.I * (v : ℂ) ^ 2 * θ ^ 3 / 2‖ = |v| ^ 2 * |θ| ^ 3 / 2 := by simp
  have m4 : ‖(v : ℂ) ^ 3 * θ ^ 3 * θ / 4‖ ≤ |v| ^ 3 * |θ| ^ 3 / 4 := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have : |v| ^ 3 * |θ| ^ 3 * |θ| ≤ |v| ^ 3 * |θ| ^ 3 * 1 := by gcongr
    norm_num
    linarith
  have m5 : ‖(v : ℂ) * E1 * Complex.exp (Complex.I * (v * θ : ℝ))‖ ≤ |v| * |θ| ^ 3 := by
    rw [norm_mul, norm_mul, hW, Complex.norm_real, Real.norm_eq_abs, mul_one]; gcongr
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _).trans ?_
  rw [m2, m3]
  have h3 : |v| ^ 2 ≤ |v| + |v| ^ 3 := by
    have := mul_nonneg v0 (sq_nonneg (|v| - 1))
    have := sq_nonneg |v|
    linarith
  have h4 : |v| ^ 2 * |θ| ^ 3 ≤ (|v| + |v| ^ 3) * |θ| ^ 3 := by gcongr
  have h5 : 0 ≤ |v| * |θ| ^ 3 := by positivity
  have h6 : 0 ≤ |v| ^ 3 * |θ| ^ 3 := by positivity
  linarith

lemma pow_diff (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖a‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
    have h2 : ‖a‖ ^ n * ‖a - b‖ ≤ 1 * ‖a - b‖ := by gcongr
    have h3 : ‖a ^ n - b ^ n‖ * ‖b‖ ≤ ‖a ^ n - b ^ n‖ * 1 := by gcongr
    push_cast; linarith

noncomputable def phi (n r : ℕ) (ρ θ : ℝ) : ℂ :=
  ((1 + (ρ : ℂ) * Complex.exp (Complex.I * θ)) / (1 + ρ)) ^ n *
    ((1 - ρ) / (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ))) ^ (n + 1) * Complex.exp (-(r * Complex.I * θ))

lemma normA (ρ : ℝ) (h0 : 0 < ρ) (θ : ℝ) :
    ‖(1 + (ρ : ℂ) * Complex.exp (Complex.I * θ)) / (1 + ρ)‖ ≤ 1 := by
  rw [norm_div, show (1 + (ρ : ℂ)) = ((1 + ρ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith), div_le_one (by linarith)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_rw ρ h0]; simp

lemma normSqB (ρ θ : ℝ) :
    ‖1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 = (1 - ρ) ^ 2 + 2 * ρ * (1 - Real.cos θ) := by
  rw [← Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.exp_mul_I, Complex.normSq_apply]
  simp
  rw [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ

lemma normB (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ‖(1 - (ρ : ℂ)) / (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 * (1 + 4 * ρ * θ ^ 2 / (Real.pi ^ 2 * (1 - ρ) ^ 2)) ≤ 1 := by
  have hc := Real.cos_le_one_sub_mul_cos_sq hθ
  have h2 : 0 < (1 - ρ) ^ 2 := by have : 0 < 1 - ρ := by linarith
                                  positivity
  have hpi := Real.pi_pos
  have hpos : 0 < ‖1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 := by
    have := norm_pos_iff.2 (ne_rw ρ h0 h1 θ); positivity
  rw [norm_div, div_pow, show (1 - (ρ : ℂ)) = ((1 - ρ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_mul_eq_mul_div, div_le_one hpos, normSqB]
  have : (1 - ρ) ^ 2 * (1 + 4 * ρ * θ ^ 2 / (Real.pi ^ 2 * (1 - ρ) ^ 2)) = (1 - ρ) ^ 2 + 2 * ρ * (2 / Real.pi ^ 2 * θ ^ 2) := by
    have hne : 1 - ρ ≠ 0 := by linarith
    field_simp; ring
  rw [this]
  have : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by linarith
  gcongr

lemma phi_bound (n r : ℕ) (hn : 2 ≤ n) (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ‖phi n r ρ θ‖ ≤ (1 + n / 3 * (4 * ρ * θ ^ 2 / (Real.pi ^ 2 * (1 - ρ) ^ 2)))⁻¹ := by
  have hA := normA ρ h0 θ
  have hB := normB ρ h0 h1 θ hθ
  have hpi := Real.pi_pos
  have hu : 0 ≤ 4 * ρ * θ ^ 2 / (Real.pi ^ 2 * (1 - ρ) ^ 2) := by positivity
  have hE : ‖Complex.exp (-(r * Complex.I * θ))‖ = 1 := by
    rw [show (-(r * Complex.I * θ) : ℂ) = ((-(r * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [phi, norm_mul, norm_mul, hE, mul_one, norm_pow, norm_pow]
  generalize 4 * ρ * θ ^ 2 / (Real.pi ^ 2 * (1 - ρ) ^ 2) = u at *
  have hx0 := norm_nonneg ((1 - (ρ : ℂ)) / (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)))
  generalize ‖(1 - (ρ : ℂ)) / (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ))‖ = x at *
  have hx1 : x ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sq_nonneg x) hu]
  have s1 : ‖(1 + (ρ : ℂ) * Complex.exp (Complex.I * θ)) / (1 + ρ)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hA
  have s2 : x ^ (n + 1) ≤ x ^ (2 * (n / 2)) := pow_le_pow_of_le_one hx0 hx1 (by omega)
  have s3 : x ^ (2 * (n / 2)) * (1 + ((n / 2 : ℕ) : ℝ) * u) ≤ 1 := by
    calc x ^ (2 * (n / 2)) * (1 + ((n / 2 : ℕ) : ℝ) * u) ≤ x ^ (2 * (n / 2)) * (1 + u) ^ (n / 2) := by
          gcongr
          exact one_add_mul_le_pow (by linarith) _
      _ = (x ^ 2 * (1 + u)) ^ (n / 2) := by rw [mul_pow, pow_mul]
      _ ≤ 1 := pow_le_one₀ (by positivity) hB
  have s4 : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n ≤ (n / 2) * 3)
  calc _ ≤ 1 * x ^ (2 * (n / 2)) := by gcongr
    _ = x ^ (2 * (n / 2)) := one_mul _
    _ ≤ _ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      refine le_trans ?_ s3
      gcongr

lemma int_phi (n r : ℕ) (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∫ θ in (-Real.pi)..Real.pi, phi n r ρ θ =
      ((2 * Real.pi * (F n r * ρ ^ r * (1 - ρ) ^ (n + 1) / (1 + ρ) ^ n) : ℝ) : ℂ) := by
  have e : ∀ θ : ℝ, phi n r ρ θ = ((1 - ρ : ℂ) ^ (n + 1) / (1 + ρ) ^ n) * ((1 + (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ n /
      (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (n + 1) * Complex.exp (-(r * Complex.I * θ))) := by
    intro θ
    rw [phi, div_pow, div_pow]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, cauchy ρ h0 h1]
  push_cast; ring

end OMA.P_mo_109229_c2

namespace OMA.P_mo_109229_c2
open OMA.S_mo_109229_c2 Filter Asymptotics Topology

lemma one_step (A h e : ℂ) (a b c K : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b = c)
    (HA' : ‖A - (1 - (a : ℂ))‖ ≤ K) (HB : ‖h - (1 + (b : ℂ))‖ ≤ K) (ne1 : ‖e‖ ≤ 1)
    (hEc : ‖e - 1 - ((-c : ℝ) : ℂ)‖ ≤ c ^ 2) (hc1 : c ≤ 1) :
    ‖A - h * e‖ ≤ 2 * K + 3 * c ^ 2 := by
  have hc0 : 0 ≤ c := by linarith
  have hK : 0 ≤ K := (norm_nonneg _).trans HB
  have id : A - h * e = (A - (1 - (a : ℂ))) + ((b * c : ℝ) : ℂ) - ((1 + b : ℝ) : ℂ) * (e - 1 - ((-c : ℝ) : ℂ))
      - (h - (1 + (b : ℂ))) * e := by
    rw [← hab]; push_cast; ring
  rw [id]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ b * c), abs_of_nonneg (by positivity : 0 ≤ 1 + b)]
  have hbc : b ≤ c := by linarith
  have k1 : b * c ≤ c ^ 2 := by nlinarith
  have k2 : (1 + b) * ‖e - 1 - ((-c : ℝ) : ℂ)‖ ≤ 2 * c ^ 2 := by
    gcongr; linarith
  have k3 : ‖h - (1 + (b : ℂ))‖ * ‖e‖ ≤ K * 1 := by gcongr
  linarith


lemma real_step (n v q θ t D c : ℝ) (hn' : 0 < n) (hv0 : 0 < v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcdef : c = t ^ 2 / (2 * n)) (ht : n * (q * (1 - q) + v * (1 + v)) * θ ^ 2 = t ^ 2)
    (hδ : (1 + v) * |θ| ≤ D) :
    n * (2 * (5 * (v + v ^ 3) * |θ| ^ 3) + 3 * c ^ 2) ≤ 10 * t ^ 2 * D + t ^ 4 / n := by
  have h5 : (n : ℝ) * (3 * c ^ 2) ≤ t ^ 4 / n := by
    rw [hcdef, le_div_iff₀ hn']
    have : (n : ℝ) * (3 * (t ^ 2 / (2 * n)) ^ 2) * n = 3 / 4 * t ^ 4 := by field_simp; ring
    rw [this]
    have : 0 ≤ t ^ 4 := by positivity
    linarith
  have h6 : (n : ℝ) * (v * (1 + v)) * θ ^ 2 ≤ t ^ 2 := by
    rw [← ht]
    have : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
    gcongr
    linarith
  have h7 : (n : ℝ) * ((v + v ^ 3) * |θ| ^ 3) ≤ t ^ 2 * D := by
    calc (n : ℝ) * ((v + v ^ 3) * |θ| ^ 3) ≤ n * ((v * (1 + v) ^ 2) * |θ| ^ 3) := by
          gcongr; nlinarith
      _ = (n * (v * (1 + v)) * θ ^ 2) * ((1 + v) * |θ|) := by rw [← sq_abs θ]; ring
      _ ≤ t ^ 2 * D := by gcongr
  linarith

set_option maxHeartbeats 1000000 in
lemma lim_bound (n r : ℕ) (hn : 1 ≤ n) (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (θ t : ℝ)
    (hr : (r : ℝ) = n * (ρ / (1 + ρ) + ρ / (1 - ρ)))
    (ht : n * (ρ / (1 + ρ) * (1 - ρ / (1 + ρ)) + ρ / (1 - ρ) * (1 + ρ / (1 - ρ))) * θ ^ 2 = t ^ 2)
    (hD : |t| / √(n * ρ) ≤ 1) (hc : t ^ 2 ≤ 2 * n) :
    ‖phi n r ρ θ - Complex.exp ((-(t ^ 2 / 2) : ℝ))‖ ≤ (10 * t ^ 2 + 1) * (|t| / √(n * ρ)) + t ^ 4 / n := by
  have hρ1 : 0 < 1 - ρ := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨D, hDdef⟩ : ∃ D, D = |t| / √(n * ρ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ρ / (1 + ρ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ρ / (1 - ρ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hv0 : 0 < v := by rw [hv]; positivity
  have hqv : q ≤ v := by rw [hq, hv]; gcongr; linarith
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; linarith
  have hvρ : v = ρ * (1 + v) := by rw [hv]; field_simp; ring
  rw [← hDdef] at hD ⊢
  rw [← hq, ← hv] at hr ht
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  -- δ ≤ D
  have hδ : (1 + v) * |θ| ≤ D := by
    apply le_of_sq_le_sq _ hD0 |> fun h => h
    rw [hDdef, div_pow, Real.sq_sqrt (by positivity), sq_abs, le_div_iff₀ (by positivity), mul_pow, sq_abs, ← ht]
    have : (1 + v) ^ 2 * θ ^ 2 * (n * ρ) = n * (v * (1 + v)) * θ ^ 2 := by
      linear_combination (-(1 + v) * θ ^ 2 * n) * hvρ
    rw [this]
    have : 0 ≤ q * (1 - q) := mul_nonneg hq0.le (by linarith)
    gcongr
    linarith
  have a0 := abs_nonneg θ
  have hvθ0 : 0 ≤ v * |θ| := mul_nonneg hv0.le a0
  have hδ' : |θ| + v * |θ| ≤ D := by linarith
  have hvθ : v * |θ| ≤ D := by linarith
  have hθ1 : |θ| ≤ 1 := by linarith
  have hqθ : q * |θ| ≤ 1 := (mul_le_mul_of_nonneg_right hqv a0).trans (hvθ.trans hD)
  obtain ⟨w, hw⟩ : ∃ w, w = Complex.exp (Complex.I * θ) := ⟨_, rfl⟩
  have HA := Hexp (-q) θ hθ1 (by rw [abs_mul, abs_neg, abs_of_pos hq0]; exact hqθ)
  have HB := Hexp v θ hθ1 (by rw [abs_mul, abs_of_pos hv0]; linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = (1 - ((-q : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) - 1)) * Complex.exp (Complex.I * (-q * θ : ℝ)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - (v : ℂ) * (Complex.exp (Complex.I * θ) - 1)) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = g * Complex.exp (Complex.I * (v * θ : ℝ)) := ⟨_, rfl⟩
  rw [← hA, abs_neg, abs_of_pos hq0] at HA
  rw [← hg, ← hh, abs_of_pos hv0] at HB
  have c1 : (1 + (ρ : ℂ)) ≠ 0 := by
    rw [show (1 + (ρ : ℂ)) = ((1 + ρ : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by linarith : (1 + ρ : ℝ) ≠ 0)
  have c2 : (1 - (ρ : ℂ)) ≠ 0 := by
    rw [show (1 - (ρ : ℂ)) = ((1 - ρ : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast hρ1.ne'
  have gA : (1 + (ρ : ℂ) * Complex.exp (Complex.I * θ)) / (1 + ρ) = 1 - ((-q : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) - 1) := by
    rw [hq]; push_cast; field_simp; ring
  have gB : (1 - (ρ : ℂ)) / (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) = 1 / g := by
    have := ne_rw ρ h0 h1 θ
    have e : g = (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) / (1 - ρ) := by
      rw [hg, hv]; push_cast; field_simp; ring
    rw [e, one_div_div]
  have nA : ‖A‖ ≤ 1 := by
    rw [hA, norm_mul, ← gA, mul_comm Complex.I ((-q * θ : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact normA ρ h0 θ
  have ng : 1 ≤ ‖g‖ := by
    have e : g = (1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)) / ((1 - ρ : ℝ) : ℂ) := by
      rw [hg, hv]; push_cast; field_simp; ring
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ1, one_le_div hρ1]
    have := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * Complex.exp (Complex.I * θ))
    rw [norm_rw ρ h0] at this
    simpa using this
  have nh : ‖h‖ = ‖g‖ := by
    rw [hh, norm_mul, mul_comm Complex.I ((v * θ : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have g0 : g ≠ 0 := by rw [← norm_pos_iff]; linarith
  have h00 : h ≠ 0 := by rw [← norm_pos_iff, nh]; linarith
  have hphi : phi n r ρ θ = (A / h) ^ n * (1 / g) := by
    have hE : Complex.exp (-(r * Complex.I * θ)) =
        (Complex.exp (Complex.I * (-q * θ : ℝ)) / Complex.exp (Complex.I * (v * θ : ℝ))) ^ n := by
      rw [← Complex.exp_sub, ← Complex.exp_nat_mul]
      congr 1
      have : (r : ℂ) = n * (q + v) := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hr
      rw [this]; push_cast; ring
    rw [phi, gA, gB, hE, hA, hh, pow_succ]
    simp only [div_pow, mul_pow, one_pow]
    field_simp
  obtain ⟨c, hcdef⟩ : ∃ c, c = t ^ 2 / (2 * n) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one (by positivity)]; exact hc
  have hnc : n * c = t ^ 2 / 2 := by rw [hcdef]; field_simp
  have hexp : Complex.exp ((-(t ^ 2 / 2) : ℝ)) = Complex.exp ((-c : ℝ)) ^ n := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [← hnc]; push_cast; ring
  have ne1 : ‖Complex.exp ((-c : ℝ))‖ ≤ 1 := by
    rw [Complex.norm_exp_ofReal]; exact Real.exp_le_one_iff.2 (by linarith)
  have hEc : ‖Complex.exp ((-c : ℝ)) - 1 - ((-c : ℝ) : ℂ)‖ ≤ c ^ 2 := by
    have := Complex.norm_exp_sub_one_sub_id_le (x := ((-c : ℝ) : ℂ)) (by simpa [abs_of_nonneg hc0] using hc1)
    refine this.trans ?_
    simp
  obtain ⟨e, he⟩ : ∃ e, e = Complex.exp ((-c : ℝ)) := ⟨_, rfl⟩
  rw [← he] at ne1 hEc hexp
  -- main one-step estimate
  obtain ⟨a, ha⟩ : ∃ a, a = q * (1 - q) * θ ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v * (1 + v) * θ ^ 2 / 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; have := mul_nonneg hq0.le (by linarith : (0 : ℝ) ≤ 1 - q); positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hab : a + b = c := by
    have : n * (a + b) = n * c := by rw [hnc, ha, hb]; linear_combination ht / 2
    exact mul_left_cancel₀ hn'.ne' this
  have HA' : ‖A - (1 - (a : ℂ))‖ ≤ 5 * (v + v ^ 3) * |θ| ^ 3 := by
    have : (1 + ((-q * (1 + -q) * θ ^ 2 / 2 : ℝ) : ℂ)) = 1 - (a : ℂ) := by rw [ha]; push_cast; ring
    rw [this] at HA
    refine HA.trans ?_
    gcongr
  rw [← hb] at HB
  have one := one_step A h e a b c (5 * (v + v ^ 3) * |θ| ^ 3) ha0 hb0 hab HA' HB ne1 hEc hc1
  have two : ‖A / h - e‖ ≤ ‖A - h * e‖ := by
    have : A / h - e = (A - h * e) / h := by field_simp
    rw [this, norm_div]
    exact div_le_self (norm_nonneg _) (by rw [nh]; exact ng)
  have nAh : ‖A / h‖ ≤ 1 := by
    rw [norm_div, nh]; exact (div_le_one (by linarith)).2 (nA.trans ng)
  have three : ‖(A / h) ^ n - e ^ n‖ ≤ 10 * t ^ 2 * D + t ^ 4 / n := by
    refine (pow_diff _ _ nAh ne1 n).trans ?_
    have h4 : n * ‖A / h - e‖ ≤ n * (2 * (5 * (v + v ^ 3) * |θ| ^ 3) + 3 * c ^ 2) :=
      mul_le_mul_of_nonneg_left (two.trans one) hn'.le
    exact h4.trans (real_step n v q θ t D c hn' hv0 hq0.le hq1 hcdef ht hδ)
  have ng' : ‖1 / g‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact (div_le_one (by linarith)).2 ng
  have four : ‖1 / g - 1‖ ≤ D := by
    have : 1 / g - 1 = (v : ℂ) * (Complex.exp (Complex.I * θ) - 1) * (1 / g) := by
      field_simp; rw [hg]; ring
    rw [this, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv0]
    calc v * ‖Complex.exp (Complex.I * θ) - 1‖ * ‖1 / g‖ ≤ v * |θ| * 1 := by
          gcongr; exact norm_w1 θ
      _ ≤ D := by linarith
  rw [hphi, hexp]
  have : (A / h) ^ n * (1 / g) - e ^ n = ((A / h) ^ n - e ^ n) * (1 / g) + e ^ n * (1 / g - 1) := by ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow e]
  have p1 : ‖e‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) ne1
  have p2 : ‖(A / h) ^ n - e ^ n‖ * ‖1 / g‖ ≤ (10 * t ^ 2 * D + t ^ 4 / n) * 1 := by gcongr
  have p3 : ‖e‖ ^ n * ‖1 / g - 1‖ ≤ 1 * D := by gcongr
  linarith

noncomputable def rho (n r : ℕ) : ℝ := (√((n : ℝ) ^ 2 + (r : ℝ) ^ 2) - n) / r
noncomputable def sig (n r : ℕ) : ℝ := √(r * √((n : ℝ) ^ 2 + (r : ℝ) ^ 2) / n)

lemma facts (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    0 < rho n r ∧ rho n r < 1 ∧ 0 < sig n r ∧
    (r : ℝ) = n * (rho n r / (1 + rho n r) + rho n r / (1 - rho n r)) ∧
    n * (rho n r / (1 + rho n r) * (1 - rho n r / (1 + rho n r)) + rho n r / (1 - rho n r) * (1 + rho n r / (1 - rho n r))) = sig n r ^ 2 ∧
    min (n : ℝ) r ≤ 3 * (n * rho n r) ∧
    F n r / G n r = F n r * rho n r ^ r * (1 - rho n r) ^ (n + 1) / (1 + rho n r) ^ n * sig n r * √(2 * Real.pi) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨s, hs⟩ : ∃ s, s = √((n : ℝ) ^ 2 + (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = (n : ℝ) ^ 2 + (r : ℝ) ^ 2 := by rw [hs, Real.sq_sqrt (by positivity)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsn : (n : ℝ) < s := lt_of_pow_lt_pow_left₀ 2 hs0.le (by rw [hs2]; have := pow_pos hr' 2; linarith)
  have hsnr : s < n + r := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hs2]; have := mul_pos hn' hr'; linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rho n r := ⟨_, rfl⟩
  have hρs : s = n + r * ρ := by rw [hρ, rho, ← hs]; field_simp; ring
  have h0 : 0 < ρ := by rw [hρ, rho, ← hs]; exact div_pos (by linarith) hr'
  have h1 : ρ < 1 := by rw [hρ, rho, ← hs, div_lt_one hr']; linarith
  have h2 : 0 < 1 - ρ := by linarith
  have quad : 2 * n * ρ = r * (1 - ρ ^ 2) := by
    have : r * (r * ρ ^ 2 + 2 * n * ρ - r) = 0 := by
      rw [hρs] at hs2; linear_combination hs2
    have := (mul_eq_zero.1 this).resolve_left hr'.ne'
    linarith
  have hsig : sig n r ^ 2 = r * s / n := by rw [sig, ← hs, Real.sq_sqrt (by positivity)]
  have hsig0 : 0 < sig n r := by rw [sig, ← hs]; positivity
  have q2 : (0 : ℝ) < 1 - ρ ^ 2 := by have := mul_pos h2 (by linarith : 0 < 1 + ρ); linarith
  have hrr : (r : ℝ) = 2 * n * ρ / (1 - ρ ^ 2) := by rw [quad]; field_simp
  have hss : s = n * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
    rw [hρs, eq_div_iff q2.ne']; linear_combination (-ρ) * quad
  rw [← hρ]
  refine ⟨h0, h1, hsig0, ?_, ?_, ?_, ?_⟩
  · rw [hrr, show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring]; field_simp; ring
  · rw [hsig, hrr, hss, show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring]; field_simp; ring
  · by_cases h : 1 / 3 ≤ ρ
    · refine (min_le_left _ _).trans ?_; have := mul_le_mul_of_nonneg_left h hn'.le; linarith
    · refine (min_le_right _ _).trans ?_
      push Not at h
      have : ρ ^ 2 ≤ 1 / 9 := by have := pow_le_pow_left₀ h0.le h.le 2; norm_num at this; linarith
      have := mul_le_mul_of_nonneg_left this hr'.le
      linarith
  · have e1 : ((r : ℝ) + s) / n = (1 + ρ) / (1 - ρ) := by
      rw [hrr, hss, show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring]; field_simp; ring
    have e2 : ((n : ℝ) + s) / r = 1 / ρ := by
      rw [div_eq_div_iff hr'.ne' h0.ne', hρs]; linear_combination quad
    have e3 : ((n : ℝ) + r + s) = 2 * n / (1 - ρ) := by
      rw [hrr, hss, show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring]; field_simp; ring
    have e4 : √(2 * Real.pi * n * r * s) = n * (sig n r * √(2 * Real.pi)) := by
      rw [Real.sqrt_eq_iff_eq_sq (by have := Real.pi_pos; positivity) (by positivity), mul_pow, mul_pow, hsig,
        Real.sq_sqrt (by have := Real.pi_pos; positivity)]
      field_simp
    have hG : G n r = ((1 + ρ) / (1 - ρ)) ^ n * (1 / ρ) ^ r * (2 * n / (1 - ρ)) / (2 * (n * (sig n r * √(2 * Real.pi)))) := by
      unfold G; simp only [← hs]; rw [e1, e2, e3, e4]
    have hp : 0 < √(2 * Real.pi) := by have := Real.pi_pos; positivity
    rw [hG, div_pow, div_pow, one_pow, pow_succ]
    field_simp

lemma tend_key : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * rho p.1 p.2) atTop atTop := by
  have h1 : Tendsto (fun p : ℕ × ℕ => min (p.1 : ℝ) p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    rw [tendsto_atTop]
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_fst |>.eventually_ge_atTop b,
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_snd |>.eventually_ge_atTop b] with p h1 h2
    exact le_min h1 h2
  have h2 : Tendsto (fun p : ℕ × ℕ => min (p.1 : ℝ) p.2 / 3) atTop atTop := h1.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [eventually_ge_atTop (1, 1)] with p hp
  have := (facts p.1 p.2 hp.1 hp.2).2.2.2.2.2.1
  linarith

lemma tend_fst : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_natCast_atTop_atTop.comp tendsto_fst

lemma tend_int : Tendsto (fun p : ℕ × ℕ => ∫ t : ℝ, Set.indicator (Set.Ioc (-(Real.pi * sig p.1 p.2)) (Real.pi * sig p.1 p.2))
    (fun t => phi p.1 p.2 (rho p.1 p.2) (t / sig p.1 p.2)) t) atTop (𝓝 (∫ t : ℝ, Complex.exp ((-(t ^ 2 / 2) : ℝ)))) := by
  have hpi := Real.pi_pos
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => (1 + (t / 4) ^ 2)⁻¹)
  · filter_upwards [eventually_ge_atTop (1, 1)] with p hp
    obtain ⟨h0, h1, -⟩ := facts p.1 p.2 hp.1 hp.2
    refine MeasureTheory.AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    apply Continuous.aestronglyMeasurable
    have hne := fun t : ℝ => ne_rw _ h0 h1 (t / sig p.1 p.2)
    unfold phi
    fun_prop (disch := assumption)
  · filter_upwards [eventually_ge_atTop (2, 1)] with p hp
    obtain ⟨h0, h1, hs, -, hsig, -⟩ := facts p.1 p.2 (le_trans (by norm_num) hp.1) hp.2
    have hn' : (0 : ℝ) < p.1 := by exact_mod_cast lt_of_lt_of_le (by norm_num) hp.1
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Set.Ioc (-(Real.pi * sig p.1 p.2)) (Real.pi * sig p.1 p.2)
    · rw [Set.indicator_of_mem ht]
      refine (phi_bound _ _ hp.1 _ h0 h1 _ ?_).trans ?_
      · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]; exact ⟨ht.1.le, ht.2⟩
      · generalize rho p.1 p.2 = ρ at *
        generalize sig p.1 p.2 = σ at *
        generalize (p.1 : ℝ) = n at *
        have h2 : 0 < 1 - ρ := by linarith
        have k : σ ^ 2 * (1 - ρ) ^ 2 ≤ 2 * (n * ρ) := by
          rw [← hsig]
          have : n * (ρ / (1 + ρ) * (1 - ρ / (1 + ρ)) + ρ / (1 - ρ) * (1 + ρ / (1 - ρ))) * (1 - ρ) ^ 2 =
            n * ρ * (((1 - ρ) / (1 + ρ)) ^ 2 + 1) := by field_simp; ring
          rw [this]
          have k1 : ((1 - ρ) / (1 + ρ)) ^ 2 ≤ 1 := by
            apply pow_le_one₀ (by positivity)
            rw [div_le_one (by linarith)]; linarith
          have : 0 < n * ρ := by positivity
          have := mul_le_mul_of_nonneg_left k1 this.le
          linarith
        apply inv_anti₀ (by positivity)
        gcongr 1 + ?_
        have e : n / 3 * (4 * ρ * (t / σ) ^ 2 / (Real.pi ^ 2 * (1 - ρ) ^ 2)) =
          (4 * (n * ρ) * t ^ 2) / (3 * Real.pi ^ 2 * (σ ^ 2 * (1 - ρ) ^ 2)) := by field_simp
        rw [e, le_div_iff₀ (by positivity)]
        have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
        have ht0 := sq_nonneg t
        calc (t / 4) ^ 2 * (3 * Real.pi ^ 2 * (σ ^ 2 * (1 - ρ) ^ 2)) ≤ (t / 4) ^ 2 * (3 * 10 * (2 * (n * ρ))) := by gcongr
          _ ≤ 4 * (n * ρ) * t ^ 2 := by
            have : 0 ≤ (n * ρ) * t ^ 2 := by positivity
            linarith
    · rw [Set.indicator_of_notMem ht, norm_zero]; positivity
  · have := integrable_inv_one_add_sq.comp_div (R := (4 : ℝ)) (by norm_num)
    exact this
  · refine Eventually.of_forall fun t => ?_
    have hsq : Tendsto (fun p : ℕ × ℕ => √((p.1 : ℝ) * rho p.1 p.2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tend_key
    have hD : Tendsto (fun p : ℕ × ℕ => |t| / √((p.1 : ℝ) * rho p.1 p.2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq
    have hlim : Tendsto (fun p : ℕ × ℕ => (10 * t ^ 2 + 1) * (|t| / √((p.1 : ℝ) * rho p.1 p.2)) + t ^ 4 / (p.1 : ℝ)) atTop (𝓝 0) := by
      have := (hD.const_mul (10 * t ^ 2 + 1)).add ((tendsto_const_nhds (x := t ^ 4)).div_atTop tend_fst)
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1, 1), hD.eventually_le_const zero_lt_one,
      tend_fst.eventually_ge_atTop (t ^ 2), hsq.eventually_gt_atTop |t|] with p hp hp1 hp2 hp3
    obtain ⟨h0, h1, hs, hr, hsig, -⟩ := facts p.1 p.2 hp.1 hp.2
    have hn' : (0 : ℝ) < p.1 := by exact_mod_cast lt_of_lt_of_le (by norm_num) hp.1
    have hle : √((p.1 : ℝ) * rho p.1 p.2) ≤ sig p.1 p.2 := by
      apply Real.sqrt_le_iff.2 ⟨hs.le, ?_⟩
      rw [← hsig]
      have h2 : 0 < 1 - rho p.1 p.2 := by linarith
      generalize rho p.1 p.2 = ρ at *
      gcongr
      have a1 : 0 ≤ ρ / (1 + ρ) * (1 - ρ / (1 + ρ)) := by
        apply mul_nonneg (by positivity)
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have a2 : ρ ≤ ρ / (1 - ρ) := by rw [le_div_iff₀ h2]; have := mul_nonneg h0.le h0.le; linarith
      have a3 : 0 ≤ ρ / (1 - ρ) := by positivity
      have := mul_nonneg a3 a3
      linarith
    have hmem : t ∈ Set.Ioc (-(Real.pi * sig p.1 p.2)) (Real.pi * sig p.1 p.2) := by
      have h3 : |t| < Real.pi * sig p.1 p.2 := by
        have := mul_lt_mul_of_pos_right Real.pi_gt_three hs
        linarith
      have := abs_lt.1 h3
      exact ⟨this.1, this.2.le⟩
    rw [Set.indicator_of_mem hmem]
    refine lim_bound p.1 p.2 hp.1 _ h0 h1 _ t hr ?_ hp1 (by linarith)
    rw [hsig]; field_simp

lemma part2 : (fun p : ℕ × ℕ => F p.1 p.2) ~[atTop] (fun p : ℕ × ℕ => G p.1 p.2) := by
  have hpi := Real.pi_pos
  have hgauss : ∫ t : ℝ, Complex.exp ((-(t ^ 2 / 2) : ℝ)) = ((√(2 * Real.pi) : ℝ) : ℂ) := by
    have := integral_gaussian (1 / 2)
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at this
    rw [← this, ← integral_complex_ofReal]
    congr 1; ext t; push_cast; congr 1; ring
  have H := tend_int
  rw [hgauss] at H
  have hGpos : ∀ᶠ p : ℕ × ℕ in atTop, G p.1 p.2 ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1, 1)] with p hp
    have hn' : (0 : ℝ) < p.1 := by exact_mod_cast lt_of_lt_of_le (by norm_num) hp.1
    have hr' : (0 : ℝ) < p.2 := by exact_mod_cast lt_of_lt_of_le (by norm_num) hp.2
    unfold G; positivity
  rw [isEquivalent_iff_tendsto_one hGpos]
  have H2 := (Complex.continuous_re.tendsto _).comp H
  have H3 := H2.div_const (√(2 * Real.pi))
  have hp : 0 < √(2 * Real.pi) := by positivity
  rw [Complex.ofReal_re, div_self hp.ne'] at H3
  refine H3.congr' ?_
  filter_upwards [eventually_ge_atTop (1, 1)] with p hp'
  obtain ⟨h0, h1, hs, -, -, -, hFG⟩ := facts p.1 p.2 hp'.1 hp'.2
  simp only [Function.comp, Pi.div_apply]
  rw [hFG, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith), intervalIntegral.integral_comp_div _ hs.ne',
    show -(Real.pi * sig p.1 p.2) / sig p.1 p.2 = -Real.pi by field_simp,
    show (Real.pi * sig p.1 p.2) / sig p.1 p.2 = Real.pi by field_simp, int_phi _ _ _ h0 h1]
  rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_iff hp.ne']
  have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  generalize √(2 * Real.pi) = x at *
  rw [← this]; ring

end OMA.P_mo_109229_c2

theorem OMA.solution : type_of% @OMA.S_mo_109229_c2.main := by
  exact ⟨OMA.P_mo_109229_c2.part1, OMA.P_mo_109229_c2.part2⟩
