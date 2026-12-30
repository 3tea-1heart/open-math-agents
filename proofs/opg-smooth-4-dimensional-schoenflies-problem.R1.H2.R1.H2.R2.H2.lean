import OMAReductions.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1_H2_R2

-- Credit: @ordinarybob

/-!
# Scalar Approximation on S^3 in the Divided-Difference Seminorm

We prove `OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1_H2_R2.H2`:
any scalar function `g : (Fin 4 → ℝ) → ℝ` whose normalized divided differences on the
unit 3-sphere `S` extend continuously to the compactified chord space `K` can be
approximated arbitrarily closely in the divided-difference seminorm by a rational
multivariate polynomial `p : MvPolynomial (Fin 4) ℚ`.

The proof proceeds in five self-contained steps:
1. Extend `g` to `G(x) = cut (∑ i, x i ^ 2) * g (x / √(∑ i, x i ^ 2))`, where `cut` is a
   piecewise-linear radial cutoff equal to `1` on `[1/2, 3/2]` and `0` outside `[1/4, 7/4]`.
   We show `G` is globally Lipschitz on `ℝ⁴` (hence continuous) and vanishes for `‖x‖ ≥ 3/2`.
2. Establish an exact algebraic identity for radial projection under small translations `u`:
   `proj (x + u) - proj (y + u) - (x - y) = (a⁻¹ - 1) • (x - y) + (a⁻¹ - b⁻¹) • (y + u)`,
   showing `dist (z (proj (x + u)) (proj (y + u))) (z x y) ≤ 86 * ‖u‖` uniformly on `S`.
   Combined with uniform continuity of `d` on compact `K`, the divided differences of
   `G (· + u)` converge uniformly on `S` to `d (z x y)` as `u → 0`.
3. Convolve `G` over `[-2, 2]⁴` via iterated 1D `intervalIntegral` with the 4D product
   Landau kernel `∏ i, k_m (t i - x i)`, where `k_m(s) = I_m⁻¹ (1 - s² / 16)^m`.
   One-line integration by parts (FTC) gives the second-moment bound
   `∫_{-3}^3 s² k_m(s) ds ≤ 8 / (m + 1)`, yielding uniform `ε / 2` divided-difference
   approximation for large `m`.
4. Expand `∏ i, k_m (t i - x i)` explicitly via the binomial theorem into a 4-fold finite
   sum of monomials `x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3` with real integral coefficients.
5. Round each real coefficient to a rational number using a telescoping Lipschitz bound for
   monomials on `‖x‖ ≤ 1`, obtaining `p : MvPolynomial (Fin 4) ℚ` within total error `ε`.
-/

namespace SchoenfliesH2

open Set Metric Finset Filter Topology
open scoped BigOperators

noncomputable section

private abbrev V := Fin 4 → ℝ
private abbrev W := V × V × V

private def S : Set V := {x : V | ∑ i, x i ^ 2 = 1}
private def z (x y : V) : W := (x, y, ‖x - y‖⁻¹ • (x - y))
private def K : Set W := closure {w | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ w = z x y}

private def r2 (x : V) : ℝ := ∑ i : Fin 4, x i ^ 2
private def rad (x : V) : ℝ := Real.sqrt (r2 x)
private def proj (x : V) : V := (rad x)⁻¹ • x
private def cut (s : ℝ) : ℝ := max 0 (min 1 (3 - 4 * |s - 1|))
private def extG (g : V → ℝ) (x : V) : ℝ := cut (r2 x) * g (proj x)

/-! ### Section 1: Norm, radial projection, and compactness of K -/

private lemma r2_nonneg (x : V) : 0 ≤ r2 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sq_lower (x : V) : ‖x‖ ^ 2 ≤ r2 x := by
  have h : ‖x‖ ≤ Real.sqrt (r2 x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (r2_nonneg x), sq_abs]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (r2_nonneg x)).mp h

private lemma sq_upper (x : V) : r2 x ≤ 4 * ‖x‖ ^ 2 := by
  calc
    r2 x ≤ ∑ _i : Fin 4, ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at hi
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = 4 * ‖x‖ ^ 2 := by simp

private lemma abs_apply_le_norm (x : V) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

private lemma norm_le_one_of_mem_S {x : V} (hx : x ∈ S) : ‖x‖ ≤ 1 := by
  have h := sq_lower x
  rw [show r2 x = 1 from hx] at h
  nlinarith [norm_nonneg x]

private lemma rad_nonneg (x : V) : 0 ≤ rad x := Real.sqrt_nonneg _

private lemma rad_sq (x : V) : rad x ^ 2 = r2 x := Real.sq_sqrt (r2_nonneg x)

private lemma norm_le_rad (x : V) : ‖x‖ ≤ rad x := by
  have h1 := sq_lower x
  rw [← rad_sq x] at h1
  nlinarith [norm_nonneg x, rad_nonneg x]

private lemma rad_le_two_norm (x : V) : rad x ≤ 2 * ‖x‖ := by
  have h1 := sq_upper x
  rw [← rad_sq x] at h1
  nlinarith [norm_nonneg x, rad_nonneg x]

private lemma proj_mem_S {x : V} (hx : 0 < r2 x) : proj x ∈ S := by
  have hrad : 0 < rad x := Real.sqrt_pos.mpr hx
  change ∑ i : Fin 4, ((rad x)⁻¹ * x i) ^ 2 = 1
  calc
    ∑ i : Fin 4, ((rad x)⁻¹ * x i) ^ 2 = ((rad x) ^ 2)⁻¹ * ∑ i : Fin 4, x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = (r2 x)⁻¹ * r2 x := by rw [rad_sq, r2]
    _ = 1 := inv_mul_cancel₀ hx.ne'

private lemma r2_sub_le (a b : V) : |r2 a - r2 b| ≤ 4 * (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have hsub : r2 a - r2 b = ∑ i : Fin 4, (a i + b i) * (a i - b i) := by
    unfold r2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsub]
  calc
    |∑ i : Fin 4, (a i + b i) * (a i - b i)|
        ≤ ∑ i : Fin 4, |(a i + b i) * (a i - b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, (‖a‖ + ‖b‖) * ‖a - b‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      have h1 : |a i + b i| ≤ ‖a‖ + ‖b‖ :=
        (abs_add_le _ _).trans (add_le_add (abs_apply_le_norm a i) (abs_apply_le_norm b i))
      have h2 : |a i - b i| ≤ ‖a - b‖ := by
        simpa [Pi.sub_apply] using abs_apply_le_norm (a - b) i
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 4 * (‖a‖ + ‖b‖) * ‖a - b‖ := by simp [mul_assoc]

private lemma rad_sub_le {a b : V} (ha : 1 / 2 ≤ rad a) (hb : 1 / 2 ≤ rad b) :
    |rad a - rad b| ≤ 4 * (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have hpos : 1 ≤ rad a + rad b := by linarith
  have hmul : |rad a - rad b| * (rad a + rad b) = |r2 a - r2 b| := by
    rw [← abs_of_pos (show 0 < rad a + rad b by linarith), ← abs_mul]
    congr 1
    nlinarith [rad_sq a, rad_sq b]
  calc
    |rad a - rad b| ≤ |rad a - rad b| * (rad a + rad b) :=
      le_mul_of_one_le_right (abs_nonneg _) hpos
    _ = |r2 a - r2 b| := hmul
    _ ≤ 4 * (‖a‖ + ‖b‖) * ‖a - b‖ := r2_sub_le a b

private lemma proj_sub_le {a b : V} (ha1 : 1 / 2 ≤ rad a) (ha2 : rad a ≤ 2)
    (hb1 : 1 / 2 ≤ rad b) (hb2 : rad b ≤ 2) :
    ‖proj a - proj b‖ ≤ 130 * ‖a - b‖ := by
  have ha0 : 0 < rad a := by linarith
  have hb0 : 0 < rad b := by linarith
  have hna : ‖a‖ ≤ 2 := (norm_le_rad a).trans ha2
  have hnb : ‖b‖ ≤ 2 := (norm_le_rad b).trans hb2
  have hid : proj a - proj b = (rad a)⁻¹ • (a - b) + ((rad a)⁻¹ - (rad b)⁻¹) • b := by
    ext i
    simp only [proj, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hid]
  have hinv_a : |(rad a)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr ha0)]
    exact (inv_le_comm₀ ha0 (by norm_num)).mpr (by linarith)
  have hinv_diff : |(rad a)⁻¹ - (rad b)⁻¹| ≤ 64 * ‖a - b‖ := by
    have heq : (rad a)⁻¹ - (rad b)⁻¹ = (rad b - rad a) / (rad a * rad b) := by
      field_simp [ha0.ne', hb0.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos ha0 hb0), abs_sub_comm]
    have hab : 1 / 4 ≤ rad a * rad b := by nlinarith
    have hrad := rad_sub_le ha1 hb1
    rw [div_le_iff₀ (mul_pos ha0 hb0)]
    have h1 : 4 * (‖a‖ + ‖b‖) * ‖a - b‖ ≤ 16 * ‖a - b‖ := by
      nlinarith [norm_nonneg (a - b)]
    nlinarith [norm_nonneg (a - b)]
  calc
    ‖(rad a)⁻¹ • (a - b) + ((rad a)⁻¹ - (rad b)⁻¹) • b‖
        ≤ ‖(rad a)⁻¹ • (a - b)‖ + ‖((rad a)⁻¹ - (rad b)⁻¹) • b‖ := norm_add_le _ _
    _ = |(rad a)⁻¹| * ‖a - b‖ + |(rad a)⁻¹ - (rad b)⁻¹| * ‖b‖ := by
      simp [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * ‖a - b‖ + (64 * ‖a - b‖) * 2 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hinv_a (norm_nonneg _)
      · exact mul_le_mul hinv_diff hnb (norm_nonneg _) (by positivity)
    _ = 130 * ‖a - b‖ := by ring

private lemma compact_K : IsCompact K := by
  refine (isCompact_closedBall (0 : W) 1).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [mem_closedBall, dist_zero_right, z, Prod.norm_def, Prod.norm_def]
  refine max_le (norm_le_one_of_mem_S hx) (max_le (norm_le_one_of_mem_S hy) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]

/-! ### Section 2: Cutoff and global Lipschitz extension G -/

private lemma cut_nonneg (s : ℝ) : 0 ≤ cut s := le_max_left _ _

private lemma cut_le_one (s : ℝ) : cut s ≤ 1 := by
  unfold cut
  exact max_le (by norm_num) (min_le_left _ _)

private lemma cut_eq_one {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 3 / 2) : cut s = 1 := by
  have habs : |s - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hge : 1 ≤ 3 - 4 * |s - 1| := by linarith
  unfold cut
  rw [min_eq_left hge, max_eq_right (by norm_num)]

private lemma cut_eq_zero_of_le {s : ℝ} (h : s ≤ 1 / 4) : cut s = 0 := by
  have habs : 3 / 4 ≤ |s - 1| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hle : 3 - 4 * |s - 1| ≤ 0 := by linarith
  unfold cut
  rw [min_eq_right (by linarith), max_eq_left hle]

private lemma cut_eq_zero_of_ge {s : ℝ} (h : 7 / 4 ≤ s) : cut s = 0 := by
  have habs : 3 / 4 ≤ |s - 1| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hle : 3 - 4 * |s - 1| ≤ 0 := by linarith
  unfold cut
  rw [min_eq_right (by linarith), max_eq_left hle]

private lemma cut_lip (s t : ℝ) : |cut s - cut t| ≤ 4 * |s - t| := by
  have h1 : |cut s - cut t| ≤ |min 1 (3 - 4 * |s - 1|) - min 1 (3 - 4 * |t - 1|)| := by
    unfold cut
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ 0
  have h2 : |min 1 (3 - 4 * |s - 1|) - min 1 (3 - 4 * |t - 1|)|
      ≤ |(3 - 4 * |s - 1|) - (3 - 4 * |t - 1|)| := by
    set u := 3 - 4 * |s - 1|
    set v := 3 - 4 * |t - 1|
    rw [abs_le]
    rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv]; constructor <;> linarith [abs_nonneg (u - v)]
    · rw [min_eq_left hu, min_eq_right hv]
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    · rw [min_eq_right hu, min_eq_left hv]
      constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    · rw [min_eq_right hu, min_eq_right hv]; exact abs_le.mp le_rfl
  have h3 : |(3 - 4 * |s - 1|) - (3 - 4 * |t - 1|)| = 4 * |(|s - 1| - |t - 1|)| := by
    rw [show (3 - 4 * |s - 1|) - (3 - 4 * |t - 1|) = -(4 * (|s - 1| - |t - 1|)) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h4 : |(|s - 1| - |t - 1|)| ≤ |(s - 1) - (t - 1)| := abs_abs_sub_abs_le_abs_sub _ _
  rw [show (s - 1) - (t - 1) = s - t by ring] at h4
  linarith

private lemma extG_eq_zero_of_norm_ge (g : V → ℝ) {x : V} (h : 3 / 2 ≤ ‖x‖) :
    extG g x = 0 := by
  have hr : 7 / 4 ≤ r2 x := by
    have hsq := sq_lower x
    nlinarith
  simp [extG, cut_eq_zero_of_ge hr]

private lemma extG_eq_zero_of_abs_ge (g : V → ℝ) {x : V} {i : Fin 4} (h : 3 / 2 ≤ |x i|) :
    extG g x = 0 :=
  extG_eq_zero_of_norm_ge g (h.trans (abs_apply_le_norm x i))

private lemma extG_lip (g : V → ℝ) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hg_lip : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ M * ‖x - y‖)
    (hg_bdd : ∀ x ∈ S, |g x| ≤ B) :
    ∀ a b : V, |extG g a - extG g b| ≤ (66 * B + 130 * M) * ‖a - b‖ := by
  have h_one_side : ∀ a b : V, 1 / 4 < r2 a → r2 a < 7 / 4 →
      (r2 b ≤ 1 / 4 ∨ 7 / 4 ≤ r2 b) → |extG g a - extG g b| ≤ (66 * B + 130 * M) * ‖a - b‖ := by
    intro a b ha1 ha2 hb
    have hcutb : cut (r2 b) = 0 := by
      rcases hb with hb | hb
      · exact cut_eq_zero_of_le hb
      · exact cut_eq_zero_of_ge hb
    have hgb : extG g b = 0 := by simp [extG, hcutb]
    have hpa : proj a ∈ S := proj_mem_S (by linarith)
    have hga : |g (proj a)| ≤ B := hg_bdd _ hpa
    have hna : ‖a‖ ≤ 3 / 2 := by
      have hsq := sq_lower a
      nlinarith [norm_nonneg a]
    rw [hgb, sub_zero]
    by_cases hnb : ‖b‖ ≤ 2
    · have hdiff : |extG g a| = |cut (r2 a) - cut (r2 b)| * |g (proj a)| := by
        simp [extG, hcutb, abs_mul]
      rw [hdiff]
      have hc : |cut (r2 a) - cut (r2 b)| ≤ 64 * ‖a - b‖ := by
        have h1 := cut_lip (r2 a) (r2 b)
        have h2 := r2_sub_le a b
        nlinarith [norm_nonneg (a - b)]
      calc
        |cut (r2 a) - cut (r2 b)| * |g (proj a)| ≤ (64 * ‖a - b‖) * B :=
          mul_le_mul hc hga (abs_nonneg _) (by positivity)
        _ ≤ (66 * B + 130 * M) * ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]
    · push Not at hnb
      have hdist : 1 / 2 ≤ ‖a - b‖ := by
        have htri := norm_sub_norm_le b a
        rw [norm_sub_rev] at htri
        linarith
      have hga' : |extG g a| ≤ B := by
        unfold extG
        rw [abs_mul, abs_of_nonneg (cut_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (cut_le_one _) (abs_nonneg _)).trans (by linarith)
      nlinarith [norm_nonneg (a - b)]
  intro a b
  by_cases ha : 1 / 4 < r2 a ∧ r2 a < 7 / 4
  · by_cases hb : 1 / 4 < r2 b ∧ r2 b < 7 / 4
    · have hra1 : 1 / 2 ≤ rad a := by
        rw [rad, Real.le_sqrt (by norm_num) (r2_nonneg a)]; linarith
      have hra2 : rad a ≤ 2 := by
        rw [rad, Real.sqrt_le_left (by norm_num)]; linarith
      have hrb1 : 1 / 2 ≤ rad b := by
        rw [rad, Real.le_sqrt (by norm_num) (r2_nonneg b)]; linarith
      have hrb2 : rad b ≤ 2 := by
        rw [rad, Real.sqrt_le_left (by norm_num)]; linarith
      have hna : ‖a‖ ≤ 2 := (norm_le_rad a).trans hra2
      have hnb : ‖b‖ ≤ 2 := (norm_le_rad b).trans hrb2
      have hpa : proj a ∈ S := proj_mem_S (by linarith)
      have hpb : proj b ∈ S := proj_mem_S (by linarith)
      have hid : extG g a - extG g b =
          (cut (r2 a) - cut (r2 b)) * g (proj a) + cut (r2 b) * (g (proj a) - g (proj b)) := by
        unfold extG; ring
      rw [hid]
      have h1 : |(cut (r2 a) - cut (r2 b)) * g (proj a)| ≤ 64 * B * ‖a - b‖ := by
        rw [abs_mul]
        have hc : |cut (r2 a) - cut (r2 b)| ≤ 64 * ‖a - b‖ := by
          have := cut_lip (r2 a) (r2 b)
          have := r2_sub_le a b
          nlinarith [norm_nonneg (a - b)]
        calc
          |cut (r2 a) - cut (r2 b)| * |g (proj a)| ≤ (64 * ‖a - b‖) * B :=
            mul_le_mul hc (hg_bdd _ hpa) (abs_nonneg _) (by positivity)
          _ = 64 * B * ‖a - b‖ := by ring
      have h2 : |cut (r2 b) * (g (proj a) - g (proj b))| ≤ 130 * M * ‖a - b‖ := by
        rw [abs_mul, abs_of_nonneg (cut_nonneg _)]
        have hp := proj_sub_le hra1 hra2 hrb1 hrb2
        have hgl := hg_lip _ hpa _ hpb
        have h3 : |g (proj a) - g (proj b)| ≤ 130 * M * ‖a - b‖ := by
          calc
            |g (proj a) - g (proj b)| ≤ M * ‖proj a - proj b‖ := hgl
            _ ≤ M * (130 * ‖a - b‖) := mul_le_mul_of_nonneg_left hp hM
            _ = 130 * M * ‖a - b‖ := by ring
        calc
          cut (r2 b) * |g (proj a) - g (proj b)| ≤ 1 * |g (proj a) - g (proj b)| :=
            mul_le_mul_of_nonneg_right (cut_le_one _) (abs_nonneg _)
          _ ≤ 130 * M * ‖a - b‖ := by linarith
      calc
        |(cut (r2 a) - cut (r2 b)) * g (proj a) + cut (r2 b) * (g (proj a) - g (proj b))|
            ≤ |(cut (r2 a) - cut (r2 b)) * g (proj a)| +
              |cut (r2 b) * (g (proj a) - g (proj b))| := abs_add_le _ _
        _ ≤ 64 * B * ‖a - b‖ + 130 * M * ‖a - b‖ := add_le_add h1 h2
        _ ≤ (66 * B + 130 * M) * ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]
    · have hb' : r2 b ≤ 1 / 4 ∨ 7 / 4 ≤ r2 b := by
        by_contra h
        push Not at h
        exact hb h
      exact h_one_side a b ha.1 ha.2 hb'
  · have ha' : r2 a ≤ 1 / 4 ∨ 7 / 4 ≤ r2 a := by
      by_contra h
      push Not at h
      exact ha h
    by_cases hb : 1 / 4 < r2 b ∧ r2 b < 7 / 4
    · rw [abs_sub_comm, norm_sub_rev]
      exact h_one_side b a hb.1 hb.2 ha'
    · have hb' : r2 b ≤ 1 / 4 ∨ 7 / 4 ≤ r2 b := by
        by_contra h
        push Not at h
        exact hb h
      have hca : cut (r2 a) = 0 := ha'.elim cut_eq_zero_of_le cut_eq_zero_of_ge
      have hcb : cut (r2 b) = 0 := hb'.elim cut_eq_zero_of_le cut_eq_zero_of_ge
      simp only [extG, hca, hcb, zero_mul, sub_self, abs_zero]
      positivity

private lemma continuous_of_lip {f : V → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b : V, |f a - f b| ≤ L * ‖a - b‖) : Continuous f := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε / (L + 1), by positivity, fun b hb => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hb
  calc
    |f b - f a| ≤ L * ‖b - a‖ := hf b a
    _ ≤ (L + 1) * ‖b - a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hb (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Section 3: Exact algebraic translation equivariance on S -/

private lemma r2_add_bounds {x u : V} (hx : x ∈ S) (hu : ‖u‖ ≤ 1 / 32) :
    5 / 8 ≤ r2 (x + u) ∧ r2 (x + u) ≤ 4 / 3 ∧ |r2 (x + u) - 1| ≤ 9 * ‖u‖ := by
  have hnx : ‖x‖ ≤ 1 := norm_le_one_of_mem_S hx
  have hexp : r2 (x + u) - 1 = 2 * (∑ i : Fin 4, x i * u i) + r2 u := by
    have h1 : r2 x = 1 := hx
    unfold r2 at h1 ⊢
    calc
      (∑ i : Fin 4, (x i + u i) ^ 2) - 1
          = (∑ i : Fin 4, (x i ^ 2 + 2 * (x i * u i) + u i ^ 2)) - ∑ i : Fin 4, x i ^ 2 := by
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * (∑ i : Fin 4, x i * u i) + ∑ i : Fin 4, u i ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
  have hcross : |∑ i : Fin 4, x i * u i| ≤ 4 * ‖u‖ := by
    calc
      |∑ i : Fin 4, x i * u i| ≤ ∑ i : Fin 4, |x i * u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, ‖u‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        calc
          |x i| * |u i| ≤ 1 * ‖u‖ :=
            mul_le_mul ((abs_apply_le_norm x i).trans hnx) (abs_apply_le_norm u i)
              (abs_nonneg _) zero_le_one
          _ = ‖u‖ := one_mul _
      _ = 4 * ‖u‖ := by simp
  have hru : r2 u ≤ 4 * ‖u‖ ^ 2 := sq_upper u
  have hru0 : 0 ≤ r2 u := r2_nonneg u
  have habs : |r2 (x + u) - 1| ≤ 9 * ‖u‖ := by
    rw [hexp]
    calc
      |2 * (∑ i : Fin 4, x i * u i) + r2 u|
          ≤ |2 * (∑ i : Fin 4, x i * u i)| + |r2 u| := abs_add_le _ _
      _ = 2 * |∑ i : Fin 4, x i * u i| + r2 u := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hru0]
      _ ≤ 2 * (4 * ‖u‖) + 4 * ‖u‖ ^ 2 := by linarith
      _ ≤ 9 * ‖u‖ := by nlinarith [norm_nonneg u]
  have habs' := abs_le.mp habs
  exact ⟨by linarith, by linarith, habs⟩

private lemma extG_eq_g_proj_of_small (g : V → ℝ) {x u : V} (hx : x ∈ S) (hu : ‖u‖ ≤ 1 / 32) :
    extG g (x + u) = g (proj (x + u)) := by
  obtain ⟨hlo, hhi, _⟩ := r2_add_bounds hx hu
  have hc : cut (r2 (x + u)) = 1 := cut_eq_one (by linarith) (by linarith)
  simp [extG, hc]

private lemma proj_shift_est {x y u : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hu : ‖u‖ ≤ 1 / 128) :
    proj (x + u) ∈ S ∧ proj (y + u) ∈ S ∧ proj (x + u) ≠ proj (y + u) ∧
      |‖proj (x + u) - proj (y + u)‖ / ‖x - y‖ - 1| ≤ 32 * ‖u‖ ∧
      dist (z (proj (x + u)) (proj (y + u))) (z x y) ≤ 86 * ‖u‖ := by
  have hu32 : ‖u‖ ≤ 1 / 32 := by linarith
  obtain ⟨hxlo, hxhi, hxabs⟩ := r2_add_bounds hx hu32
  obtain ⟨hylo, hyhi, hyabs⟩ := r2_add_bounds hy hu32
  set a := rad (x + u)
  set b := rad (y + u)
  have ha_lo : 3 / 4 ≤ a := by
    rw [show a = Real.sqrt (r2 (x + u)) from rfl, Real.le_sqrt (by norm_num) (r2_nonneg _)]
    linarith
  have ha_hi : a ≤ 5 / 4 := by
    rw [show a = Real.sqrt (r2 (x + u)) from rfl, Real.sqrt_le_left (by norm_num)]
    linarith
  have hb_lo : 3 / 4 ≤ b := by
    rw [show b = Real.sqrt (r2 (y + u)) from rfl, Real.le_sqrt (by norm_num) (r2_nonneg _)]
    linarith
  have hb_hi : b ≤ 5 / 4 := by
    rw [show b = Real.sqrt (r2 (y + u)) from rfl, Real.sqrt_le_left (by norm_num)]
    linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpx : proj (x + u) ∈ S := proj_mem_S (by linarith)
  have hpy : proj (y + u) ∈ S := proj_mem_S (by linarith)
  have ha1 : |a - 1| ≤ 9 * ‖u‖ := by
    have hmul : |a - 1| * (a + 1) = |r2 (x + u) - 1| := by
      rw [← abs_of_pos (show 0 < a + 1 by linarith), ← abs_mul]
      congr 1
      nlinarith [rad_sq (x + u)]
    have hge : 1 ≤ a + 1 := by linarith
    calc
      |a - 1| ≤ |a - 1| * (a + 1) := le_mul_of_one_le_right (abs_nonneg _) hge
      _ = |r2 (x + u) - 1| := hmul
      _ ≤ 9 * ‖u‖ := hxabs
  have hb1 : |b - 1| ≤ 9 * ‖u‖ := by
    have hmul : |b - 1| * (b + 1) = |r2 (y + u) - 1| := by
      rw [← abs_of_pos (show 0 < b + 1 by linarith), ← abs_mul]
      congr 1
      nlinarith [rad_sq (y + u)]
    have hge : 1 ≤ b + 1 := by linarith
    calc
      |b - 1| ≤ |b - 1| * (b + 1) := le_mul_of_one_le_right (abs_nonneg _) hge
      _ = |r2 (y + u) - 1| := hmul
      _ ≤ 9 * ‖u‖ := hyabs
  have hinv_a : |a⁻¹ - 1| ≤ 12 * ‖u‖ := by
    have heq : a⁻¹ - 1 = (1 - a) / a := by field_simp [ha0.ne']
    rw [heq, abs_div, abs_of_pos ha0, abs_sub_comm, div_le_iff₀ ha0]
    nlinarith only [ha1, ha_lo, norm_nonneg u]
  have hinv_b : |b⁻¹ - 1| ≤ 12 * ‖u‖ := by
    have heq : b⁻¹ - 1 = (1 - b) / b := by field_simp [hb0.ne']
    rw [heq, abs_div, abs_of_pos hb0, abs_sub_comm, div_le_iff₀ hb0]
    nlinarith only [hb1, hb_lo, norm_nonneg u]
  have hdx : ‖proj (x + u) - x‖ ≤ 14 * ‖u‖ := by
    have hid : proj (x + u) - x = (a⁻¹ - 1) • x + a⁻¹ • u := by
      ext i; simp only [proj, a, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hid]
    have ha_inv : |a⁻¹| ≤ 4 / 3 := by
      rw [abs_of_pos (inv_pos.mpr ha0)]
      exact (inv_le_comm₀ ha0 (by norm_num)).mpr (by linarith)
    calc
      ‖(a⁻¹ - 1) • x + a⁻¹ • u‖ ≤ ‖(a⁻¹ - 1) • x‖ + ‖a⁻¹ • u‖ := norm_add_le _ _
      _ = |a⁻¹ - 1| * ‖x‖ + |a⁻¹| * ‖u‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ (12 * ‖u‖) * 1 + (4 / 3) * ‖u‖ :=
        add_le_add (mul_le_mul hinv_a (norm_le_one_of_mem_S hx) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right ha_inv (norm_nonneg _))
      _ ≤ 14 * ‖u‖ := by nlinarith only [norm_nonneg u]
  have hdy : ‖proj (y + u) - y‖ ≤ 14 * ‖u‖ := by
    have hid : proj (y + u) - y = (b⁻¹ - 1) • y + b⁻¹ • u := by
      ext i; simp only [proj, b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hid]
    have hb_inv : |b⁻¹| ≤ 4 / 3 := by
      rw [abs_of_pos (inv_pos.mpr hb0)]
      exact (inv_le_comm₀ hb0 (by norm_num)).mpr (by linarith)
    calc
      ‖(b⁻¹ - 1) • y + b⁻¹ • u‖ ≤ ‖(b⁻¹ - 1) • y‖ + ‖b⁻¹ • u‖ := norm_add_le _ _
      _ = |b⁻¹ - 1| * ‖y‖ + |b⁻¹| * ‖u‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ (12 * ‖u‖) * 1 + (4 / 3) * ‖u‖ :=
        add_le_add (mul_le_mul hinv_b (norm_le_one_of_mem_S hy) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hb_inv (norm_nonneg _))
      _ ≤ 14 * ‖u‖ := by nlinarith only [norm_nonneg u]
  -- Exact algebraic identity for difference of projections
  have hb2a2 : |b ^ 2 - a ^ 2| ≤ 8 * ‖u‖ * ‖x - y‖ := by
    have hdiff : b ^ 2 - a ^ 2 = 2 * ∑ i : Fin 4, (y i - x i) * u i := by
      rw [rad_sq (y + u), rad_sq (x + u)]
      have hx1 : r2 x = 1 := hx
      have hy1 : r2 y = 1 := hy
      unfold r2 at hx1 hy1 ⊢
      simp only [Pi.add_apply]
      have hsub : (∑ i : Fin 4, (y i + u i) ^ 2) - ∑ i : Fin 4, (x i + u i) ^ 2
          = (∑ i : Fin 4, y i ^ 2) - (∑ i : Fin 4, x i ^ 2) +
            2 * ∑ i : Fin 4, (y i - x i) * u i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hx1, hy1]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |∑ i : Fin 4, (y i - x i) * u i| ≤ 4 * ‖x - y‖ * ‖u‖ := by
      calc
        |∑ i : Fin 4, (y i - x i) * u i| ≤ ∑ i : Fin 4, |(y i - x i) * u i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 4, ‖x - y‖ * ‖u‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_sub_comm]
          have h1 : |x i - y i| ≤ ‖x - y‖ := by
            simpa [Pi.sub_apply] using abs_apply_le_norm (x - y) i
          exact mul_le_mul h1 (abs_apply_le_norm u i) (abs_nonneg _) (norm_nonneg _)
        _ = 4 * ‖x - y‖ * ‖u‖ := by simp [mul_assoc]
    linarith
  have hinv_ab : |a⁻¹ - b⁻¹| ≤ 10 * ‖u‖ * ‖x - y‖ := by
    have heq : a⁻¹ - b⁻¹ = (b ^ 2 - a ^ 2) / ((a + b) * (a * b)) := by
      have hab0 : a + b ≠ 0 := by linarith
      field_simp [ha0.ne', hb0.ne', hab0]
      ring
    rw [heq, abs_div, abs_of_pos (mul_pos (by linarith) (mul_pos ha0 hb0)),
      div_le_iff₀ (mul_pos (by linarith) (mul_pos ha0 hb0))]
    have hab_mul : 9 / 16 ≤ a * b := by nlinarith only [ha_lo, hb_lo]
    have hden : 4 / 5 ≤ (a + b) * (a * b) := by nlinarith only [ha_lo, hb_lo, hab_mul]
    have hprod0 : 0 ≤ ‖u‖ * ‖x - y‖ := mul_nonneg (norm_nonneg u) (norm_nonneg (x - y))
    nlinarith only [hb2a2, hden, hprod0]
  have hchord : ‖(proj (x + u) - proj (y + u)) - (x - y)‖ ≤ 32 * ‖u‖ * ‖x - y‖ := by
    have hid : (proj (x + u) - proj (y + u)) - (x - y) =
        (a⁻¹ - 1) • (x - y) + (a⁻¹ - b⁻¹) • (y + u) := by
      ext i; simp only [proj, a, b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hid]
    have hyu : ‖y + u‖ ≤ 2 := by
      calc
        ‖y + u‖ ≤ ‖y‖ + ‖u‖ := norm_add_le y u
        _ ≤ 1 + 1 / 32 := add_le_add (norm_le_one_of_mem_S hy) hu32
        _ ≤ 2 := by norm_num
    calc
      ‖(a⁻¹ - 1) • (x - y) + (a⁻¹ - b⁻¹) • (y + u)‖
          ≤ ‖(a⁻¹ - 1) • (x - y)‖ + ‖(a⁻¹ - b⁻¹) • (y + u)‖ := norm_add_le _ _
      _ = |a⁻¹ - 1| * ‖x - y‖ + |a⁻¹ - b⁻¹| * ‖y + u‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (12 * ‖u‖) * ‖x - y‖ + (10 * ‖u‖ * ‖x - y‖) * 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hinv_a (norm_nonneg _))
          (mul_le_mul hinv_ab hyu (norm_nonneg _) (by positivity))
      _ = 32 * ‖u‖ * ‖x - y‖ := by ring
  set dx := x - y
  set dpu := proj (x + u) - proj (y + u)
  have hdx_pos : 0 < ‖dx‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnorm_diff : |‖dpu‖ - ‖dx‖| ≤ 32 * ‖u‖ * ‖dx‖ :=
    (abs_norm_sub_norm_le dpu dx).trans hchord
  have hdpu_lo : 3 / 4 * ‖dx‖ ≤ ‖dpu‖ := by
    have h1 := (abs_le.mp hnorm_diff).1
    nlinarith only [h1, hu, hdx_pos]
  have hdpu_pos : 0 < ‖dpu‖ := by linarith only [hdpu_lo, hdx_pos]
  have hne : proj (x + u) ≠ proj (y + u) :=
    sub_ne_zero.mp (norm_pos_iff.mp hdpu_pos)
  have hratio : |‖dpu‖ / ‖dx‖ - 1| ≤ 32 * ‖u‖ := by
    rw [show ‖dpu‖ / ‖dx‖ - 1 = (‖dpu‖ - ‖dx‖) / ‖dx‖ by field_simp [hdx_pos.ne'],
      abs_div, abs_of_pos hdx_pos, div_le_iff₀ hdx_pos]
    exact hnorm_diff
  have hdir : ‖‖dpu‖⁻¹ • dpu - ‖dx‖⁻¹ • dx‖ ≤ 86 * ‖u‖ := by
    have hid : ‖dpu‖⁻¹ • dpu - ‖dx‖⁻¹ • dx =
        ‖dpu‖⁻¹ • (dpu - dx) + (‖dpu‖⁻¹ - ‖dx‖⁻¹) • dx := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hid]
    have hstep : 32 * ‖u‖ * ‖dx‖ ≤ 43 * ‖u‖ * ‖dpu‖ := by
      calc
        32 * ‖u‖ * ‖dx‖ ≤ (43 * ‖u‖) * (3 / 4 * ‖dx‖) := by
          have h0 : 0 ≤ ‖u‖ * ‖dx‖ := mul_nonneg (norm_nonneg u) hdx_pos.le
          linarith
        _ ≤ (43 * ‖u‖) * ‖dpu‖ := mul_le_mul_of_nonneg_left hdpu_lo (by positivity)
        _ = 43 * ‖u‖ * ‖dpu‖ := by ring
    have h1 : ‖‖dpu‖⁻¹ • (dpu - dx)‖ ≤ 43 * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdpu_pos), inv_mul_eq_div,
        div_le_iff₀ hdpu_pos]
      exact hchord.trans hstep
    have h2 : ‖(‖dpu‖⁻¹ - ‖dx‖⁻¹) • dx‖ ≤ 43 * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have heq : (‖dpu‖⁻¹ - ‖dx‖⁻¹) * ‖dx‖ = (‖dx‖ - ‖dpu‖) / ‖dpu‖ := by
        field_simp [hdpu_pos.ne', hdx_pos.ne']
      have hrew : |‖dpu‖⁻¹ - ‖dx‖⁻¹| * ‖dx‖ = |‖dpu‖ - ‖dx‖| / ‖dpu‖ := by
        calc
          |‖dpu‖⁻¹ - ‖dx‖⁻¹| * ‖dx‖ = |‖dpu‖⁻¹ - ‖dx‖⁻¹| * |‖dx‖| := by rw [abs_of_pos hdx_pos]
          _ = |(‖dpu‖⁻¹ - ‖dx‖⁻¹) * ‖dx‖| := (abs_mul _ _).symm
          _ = |(‖dx‖ - ‖dpu‖) / ‖dpu‖| := by rw [heq]
          _ = |‖dpu‖ - ‖dx‖| / ‖dpu‖ := by rw [abs_div, abs_of_pos hdpu_pos, abs_sub_comm]
      rw [hrew, div_le_iff₀ hdpu_pos]
      exact hnorm_diff.trans hstep
    calc
      ‖‖dpu‖⁻¹ • (dpu - dx) + (‖dpu‖⁻¹ - ‖dx‖⁻¹) • dx‖
          ≤ ‖‖dpu‖⁻¹ • (dpu - dx)‖ + ‖(‖dpu‖⁻¹ - ‖dx‖⁻¹) • dx‖ := norm_add_le _ _
      _ ≤ 43 * ‖u‖ + 43 * ‖u‖ := add_le_add h1 h2
      _ = 86 * ‖u‖ := by ring
  have hdist : dist (z (proj (x + u)) (proj (y + u))) (z x y) ≤ 86 * ‖u‖ := by
    rw [z, z, Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    refine max_le (by linarith [norm_nonneg u]) (max_le (by linarith [norm_nonneg u]) hdir)
  exact ⟨hpx, hpy, hne, hratio, hdist⟩

/-! ### Section 4: 1D Landau kernel and 4D iterated interval integrals -/

private def wKern (m : ℕ) (s : ℝ) : ℝ := (1 - s ^ 2 / 16) ^ m
private def mass1D (m : ℕ) : ℝ := ∫ s in (-3 : ℝ)..3, wKern m s
private def kern1D (m : ℕ) (s : ℝ) : ℝ := (mass1D m)⁻¹ * wKern m s

private lemma continuous_wKern (m : ℕ) : Continuous (wKern m) := by
  unfold wKern; fun_prop

private lemma continuous_kern1D (m : ℕ) : Continuous (kern1D m) := by
  unfold kern1D; exact continuous_const.mul (continuous_wKern m)

private lemma wKern_bounds {m : ℕ} {s : ℝ} (hs : s ∈ Icc (-3 : ℝ) 3) :
    (7 / 16 : ℝ) ^ m ≤ wKern m s ∧ wKern m s ≤ 1 := by
  have hs2 : s ^ 2 ≤ 9 := by nlinarith [hs.1, hs.2]
  have hlo : (7 / 16 : ℝ) ≤ 1 - s ^ 2 / 16 := by linarith
  have hhi : 1 - s ^ 2 / 16 ≤ 1 := by nlinarith
  exact ⟨pow_le_pow_left₀ (by norm_num) hlo m, pow_le_one₀ (by linarith) hhi⟩

private lemma mass1D_pos (m : ℕ) : 0 < mass1D m := by
  have hle : ∫ _s in (-3 : ℝ)..3, (7 / 16 : ℝ) ^ m ≤ mass1D m := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const ((continuous_wKern m).intervalIntegrable _ _)
    intro s hs
    exact (wKern_bounds hs).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hpos : 0 < (3 - (-3 : ℝ)) * (7 / 16 : ℝ) ^ m := by positivity
  linarith

private lemma kern1D_nonneg {m : ℕ} {s : ℝ} (hs : s ∈ Icc (-3 : ℝ) 3) : 0 ≤ kern1D m s := by
  unfold kern1D
  have h1 : 0 ≤ (mass1D m)⁻¹ := inv_nonneg.mpr (mass1D_pos m).le
  have h2 : 0 ≤ wKern m s := le_trans (by positivity) (wKern_bounds hs).1
  exact mul_nonneg h1 h2

private lemma integral_kern1D (m : ℕ) : ∫ s in (-3 : ℝ)..3, kern1D m s = 1 := by
  unfold kern1D
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ (mass1D_pos m).ne'

private lemma integral_sq_mul_kern1D_le (m : ℕ) :
    ∫ s in (-3 : ℝ)..3, s ^ 2 * kern1D m s ≤ 8 / ((m : ℝ) + 1) := by
  let F : ℝ → ℝ := fun s => s * (1 - s ^ 2 / 16) ^ (m + 1)
  let F' : ℝ → ℝ := fun s =>
    wKern (m + 1) s - (((m : ℝ) + 1) / 8) * (s ^ 2 * wKern m s)
  have hderiv : ∀ s ∈ uIcc (-3 : ℝ) 3, HasDerivAt F (F' s) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 16) (-(s / 8)) s := by
      have ha : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 16) ((2 * s) / 16) s := ha.div_const 16
      have hc : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 16) (0 - (2 * s) / 16) s :=
        (hasDerivAt_const s (1 : ℝ)).sub hb
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2 / 16) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - s ^ 2 / 16) ^ m * (-(s / 8))) s :=
      (h1.pow (m + 1)).congr_deriv (by simp)
    have h3 := (hasDerivAt_id s).mul h2
    exact h3.congr_deriv (by dsimp only [F', wKern, id]; push_cast; ring)
  have hint1 : IntervalIntegrable (wKern (m + 1)) MeasureTheory.volume (-3) 3 :=
    (continuous_wKern (m + 1)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s => (((m : ℝ) + 1) / 8) * (s ^ 2 * wKern m s))
      MeasureTheory.volume (-3) 3 :=
    (by unfold wKern; fun_prop : Continuous fun s : ℝ =>
      (((m : ℝ) + 1) / 8) * (s ^ 2 * wKern m s)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hF_nonneg : 0 ≤ F 3 - F (-3) := by
    dsimp only [F]
    have hval : 3 * (1 - (3 : ℝ) ^ 2 / 16) ^ (m + 1) - (-3) * (1 - (-3 : ℝ) ^ 2 / 16) ^ (m + 1)
        = 6 * (7 / 16 : ℝ) ^ (m + 1) := by ring
    rw [hval]
    positivity
  have hmono : ∫ s in (-3 : ℝ)..3, wKern (m + 1) s ≤ mass1D m := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint1
      ((continuous_wKern m).intervalIntegrable _ _)
    intro s hs
    have hb := wKern_bounds (m := m) hs
    have hbase := wKern_bounds (m := 1) hs
    unfold wKern at hbase ⊢
    rw [pow_succ]
    have h1 : 0 ≤ (1 - s ^ 2 / 16) ^ m := le_trans (by positivity) hb.1
    nlinarith [hbase.2]
  have hsq_w : (((m : ℝ) + 1) / 8) * ∫ s in (-3 : ℝ)..3, s ^ 2 * wKern m s ≤ mass1D m := by
    linarith
  have heq : ∫ s in (-3 : ℝ)..3, s ^ 2 * kern1D m s =
      (mass1D m)⁻¹ * ∫ s in (-3 : ℝ)..3, s ^ 2 * wKern m s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    unfold kern1D; ring
  rw [heq]
  have hm0 : 0 < (m : ℝ) + 1 := by positivity
  have hM0 : 0 < mass1D m := mass1D_pos m
  have h1 : ∫ s in (-3 : ℝ)..3, s ^ 2 * wKern m s ≤ 8 / ((m : ℝ) + 1) * mass1D m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith
  calc
    (mass1D m)⁻¹ * ∫ s in (-3 : ℝ)..3, s ^ 2 * wKern m s
        ≤ (mass1D m)⁻¹ * (8 / ((m : ℝ) + 1) * mass1D m) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM0.le)
    _ = 8 / ((m : ℝ) + 1) := by field_simp [hM0.ne']

private lemma continuous_param_int {α : Type*} [PseudoMetricSpace α] [ProperSpace α]
    {a b : ℝ} (hab : a ≤ b) {f : α → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  rw [Metric.continuous_iff]
  intro x0 ε hε
  have hcomp : IsCompact (closedBall x0 1 ×ˢ Icc a b) :=
    (isCompact_closedBall x0 1).prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hf.continuousOn
  have hden : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (b - a + 1)) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx => ?_⟩
  have hx1 : x ∈ closedBall x0 1 := mem_closedBall.mpr (lt_of_lt_of_le hx (min_le_right _ _)).le
  have hx0 : x0 ∈ closedBall x0 1 := mem_closedBall_self zero_le_one
  have hxd : dist x x0 < δ := lt_of_lt_of_le hx (min_le_left _ _)
  have hint_x : IntervalIntegrable (f x) MeasureTheory.volume a b :=
    (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hint_x0 : IntervalIntegrable (f x0) MeasureTheory.volume a b :=
    (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_x hint_x0]
  have hpt : ∀ t ∈ Icc a b, |f x t - f x0 t| ≤ ε / (b - a + 1) := by
    intro t ht
    have hpt' := hu (x, t) ⟨hx1, ht⟩ (x0, t) ⟨hx0, ht⟩
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxd)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hpt'
    exact hpt'.le
  have hle_pos : ∫ t in a..b, (f x t - f x0 t) ≤ ∫ _t in a..b, ε / (b - a + 1) :=
    intervalIntegral.integral_mono_on hab (hint_x.sub hint_x0) intervalIntegrable_const
      fun t ht => (le_abs_self _).trans (hpt t ht)
  have hle_neg : -(∫ t in a..b, (f x t - f x0 t)) ≤ ∫ _t in a..b, ε / (b - a + 1) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hab (hint_x.sub hint_x0).neg intervalIntegrable_const
      fun t ht => (neg_le_abs _).trans (hpt t ht)
  have hconst : ∫ _t in a..b, ε / (b - a + 1) = (b - a) * (ε / (b - a + 1)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have habs_le : |∫ t in a..b, (f x t - f x0 t)| ≤ (b - a) * (ε / (b - a + 1)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlt : (b - a) * (ε / (b - a + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  exact habs_le.trans_lt hlt

private def vec4 (t0 t1 t2 t3 : ℝ) : V := ![t0, t1, t2, t3]

private lemma continuous_vec4 :
    Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => vec4 p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> dsimp [vec4] <;> fun_prop

private lemma vec4_eta (t : V) : vec4 (t 0) (t 1) (t 2) (t 3) = t := by
  ext i; fin_cases i <;> rfl

private lemma vec4_add (x : V) (u0 u1 u2 u3 : ℝ) :
    x + vec4 u0 u1 u2 u3 = vec4 (x 0 + u0) (x 1 + u1) (x 2 + u2) (x 3 + u3) := by
  ext i; fin_cases i <;> rfl

private def int4 (a b : ℝ) (f : V → ℝ) : ℝ :=
  ∫ t0 in a..b, ∫ t1 in a..b, ∫ t2 in a..b, ∫ t3 in a..b, f (vec4 t0 t1 t2 t3)

private lemma int4_layers_continuous {a b : ℝ} (hab : a ≤ b) {f : V → ℝ} (hf : Continuous f) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ t3 in a..b, f (vec4 p.1.1 p.1.2 p.2 t3)) ∧
    Continuous (fun p : ℝ × ℝ => ∫ t2 in a..b, ∫ t3 in a..b, f (vec4 p.1 p.2 t2 t3)) ∧
    Continuous (fun t0 : ℝ => ∫ t1 in a..b, ∫ t2 in a..b, ∫ t3 in a..b, f (vec4 t0 t1 t2 t3)) := by
  have hc3 : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ t3 in a..b, f (vec4 p.1.1 p.1.2 p.2 t3)) :=
    continuous_param_int hab (f := fun (p : (ℝ × ℝ) × ℝ) t3 => f (vec4 p.1.1 p.1.2 p.2 t3))
      (hf.comp continuous_vec4)
  have hc2 : Continuous (fun p : ℝ × ℝ => ∫ t2 in a..b, ∫ t3 in a..b, f (vec4 p.1 p.2 t2 t3)) :=
    continuous_param_int hab (f := fun (p : ℝ × ℝ) t2 => ∫ t3 in a..b, f (vec4 p.1 p.2 t2 t3)) hc3
  have hc1 : Continuous (fun t0 : ℝ =>
      ∫ t1 in a..b, ∫ t2 in a..b, ∫ t3 in a..b, f (vec4 t0 t1 t2 t3)) :=
    continuous_param_int hab
      (f := fun (t0 : ℝ) t1 => ∫ t2 in a..b, ∫ t3 in a..b, f (vec4 t0 t1 t2 t3)) hc2
  exact ⟨hc3, hc2, hc1⟩

private lemma int4_const_mul (a b c : ℝ) (f : V → ℝ) :
    int4 a b (fun t => c * f t) = c * int4 a b f := by
  simp only [int4, intervalIntegral.integral_const_mul]

private lemma int4_mul_const (a b c : ℝ) (f : V → ℝ) :
    int4 a b (fun t => f t * c) = int4 a b f * c := by
  simp only [int4, intervalIntegral.integral_mul_const]

private lemma continuous_vec4_t3 (t0 t1 t2 : ℝ) : Continuous (fun t3 => vec4 t0 t1 t2 t3) :=
  continuous_vec4.comp ((continuous_const (y := ((t0, t1), t2))).prodMk continuous_id)

private lemma int4_sub {a b : ℝ} (hab : a ≤ b) {f h : V → ℝ}
    (hf : Continuous f) (hh : Continuous h) :
    int4 a b (fun t => f t - h t) = int4 a b f - int4 a b h := by
  obtain ⟨hf3, hf2, hf1⟩ := int4_layers_continuous hab hf
  obtain ⟨hh3, hh2, hh1⟩ := int4_layers_continuous hab hh
  have hsub3 : ∀ t0 t1 t2,
      (∫ t3 in a..b, (f (vec4 t0 t1 t2 t3) - h (vec4 t0 t1 t2 t3))) =
      (∫ t3 in a..b, f (vec4 t0 t1 t2 t3)) - (∫ t3 in a..b, h (vec4 t0 t1 t2 t3)) := by
    intro t0 t1 t2
    exact intervalIntegral.integral_sub
      ((hf.comp (continuous_vec4_t3 t0 t1 t2)).intervalIntegrable a b)
      ((hh.comp (continuous_vec4_t3 t0 t1 t2)).intervalIntegrable a b)
  have hsub2 : ∀ t0 t1,
      (∫ t2 in a..b, ((∫ t3 in a..b, f (vec4 t0 t1 t2 t3)) - (∫ t3 in a..b, h (vec4 t0 t1 t2 t3)))) =
      (∫ t2 in a..b, ∫ t3 in a..b, f (vec4 t0 t1 t2 t3)) -
        (∫ t2 in a..b, ∫ t3 in a..b, h (vec4 t0 t1 t2 t3)) := by
    intro t0 t1
    exact intervalIntegral.integral_sub
      ((hf3.comp ((continuous_const (y := (t0, t1))).prodMk continuous_id)).intervalIntegrable a b)
      ((hh3.comp ((continuous_const (y := (t0, t1))).prodMk continuous_id)).intervalIntegrable a b)
  have hsub1 : ∀ t0,
      (∫ t1 in a..b, ((∫ t2 in a..b, ∫ t3 in a..b, f (vec4 t0 t1 t2 t3)) -
        (∫ t2 in a..b, ∫ t3 in a..b, h (vec4 t0 t1 t2 t3)))) =
      (∫ t1 in a..b, ∫ t2 in a..b, ∫ t3 in a..b, f (vec4 t0 t1 t2 t3)) -
        (∫ t1 in a..b, ∫ t2 in a..b, ∫ t3 in a..b, h (vec4 t0 t1 t2 t3)) := by
    intro t0
    exact intervalIntegral.integral_sub
      ((hf2.comp ((continuous_const (y := t0)).prodMk continuous_id)).intervalIntegrable a b)
      ((hh2.comp ((continuous_const (y := t0)).prodMk continuous_id)).intervalIntegrable a b)
  unfold int4
  simp_rw [hsub3, hsub2, hsub1]
  exact intervalIntegral.integral_sub (hf1.intervalIntegrable a b) (hh1.intervalIntegrable a b)

private lemma int4_add {a b : ℝ} (hab : a ≤ b) {f h : V → ℝ}
    (hf : Continuous f) (hh : Continuous h) :
    int4 a b (fun t => f t + h t) = int4 a b f + int4 a b h := by
  have heq : (fun t => f t + h t) = fun t => f t - (-h t) := by ext t; ring
  have hneg_c : Continuous (fun t => -h t) := hh.neg
  rw [heq, int4_sub hab hf hneg_c]
  have hneg : int4 a b (fun t => -h t) = -int4 a b h := by
    simp only [int4, intervalIntegral.integral_neg]
  linarith

private lemma int4_finset_sum {ι : Type*} {a b : ℝ} (hab : a ≤ b) (s : Finset ι)
    {f : ι → V → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    int4 a b (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, int4 a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [int4]
  | @insert j s hj ih =>
    have hfj : Continuous (f j) := hf j (Finset.mem_insert_self j s)
    have hfs : Continuous (fun t => ∑ i ∈ s, f i t) :=
      continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    rw [int4_add hab hfj hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma int4_mono_on {a b : ℝ} (hab : a ≤ b) {f h : V → ℝ}
    (hf : Continuous f) (hh : Continuous h)
    (hle : ∀ t : V, (∀ i, t i ∈ Icc a b) → f t ≤ h t) :
    int4 a b f ≤ int4 a b h := by
  obtain ⟨hf3, hf2, hf1⟩ := int4_layers_continuous hab hf
  obtain ⟨hh3, hh2, hh1⟩ := int4_layers_continuous hab hh
  refine intervalIntegral.integral_mono_on hab (hf1.intervalIntegrable a b)
    (hh1.intervalIntegrable a b) fun t0 ht0 => ?_
  refine intervalIntegral.integral_mono_on hab
    ((hf2.comp ((continuous_const (y := t0)).prodMk continuous_id)).intervalIntegrable a b)
    ((hh2.comp ((continuous_const (y := t0)).prodMk continuous_id)).intervalIntegrable a b) fun t1 ht1 => ?_
  refine intervalIntegral.integral_mono_on hab
    ((hf3.comp ((continuous_const (y := (t0, t1))).prodMk continuous_id)).intervalIntegrable a b)
    ((hh3.comp ((continuous_const (y := (t0, t1))).prodMk continuous_id)).intervalIntegrable a b) fun t2 ht2 => ?_
  refine intervalIntegral.integral_mono_on hab
    ((hf.comp (continuous_vec4_t3 t0 t1 t2)).intervalIntegrable a b)
    ((hh.comp (continuous_vec4_t3 t0 t1 t2)).intervalIntegrable a b)
    fun t3 ht3 => ?_
  apply hle
  intro i
  fin_cases i <;> assumption

private lemma abs_int4_le {a b : ℝ} (hab : a ≤ b) {f h : V → ℝ}
    (hf : Continuous f) (hh : Continuous h)
    (hle : ∀ t : V, (∀ i, t i ∈ Icc a b) → |f t| ≤ h t) :
    |int4 a b f| ≤ int4 a b h := by
  have h1 : int4 a b f ≤ int4 a b h :=
    int4_mono_on hab hf hh fun t ht => (le_abs_self _).trans (hle t ht)
  have h2 : -int4 a b f ≤ int4 a b h := by
    have hneg : -int4 a b f = int4 a b (fun t => -f t) := by
      simp only [int4, intervalIntegral.integral_neg]
    rw [hneg]
    exact int4_mono_on hab hf.neg hh fun t ht => (neg_le_abs _).trans (hle t ht)
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma int4_prod (a b : ℝ) (f : Fin 4 → ℝ → ℝ) :
    int4 a b (fun u => ∏ i : Fin 4, f i (u i)) = ∏ i : Fin 4, ∫ s in a..b, f i s := by
  unfold int4
  have hprod : ∀ t0 t1 t2 t3, (∏ i : Fin 4, f i (vec4 t0 t1 t2 t3 i)) =
      f 0 t0 * (f 1 t1 * (f 2 t2 * f 3 t3)) := by
    intro t0 t1 t2 t3
    rw [Fin.prod_univ_four]
    simp only [vec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  simp_rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [Fin.prod_univ_four]
  ring

private lemma shift_1d {x : ℝ} (hx : |x| ≤ 1) {h : ℝ → ℝ} (hc : Continuous h)
    (hsupp : ∀ t : ℝ, 3 / 2 ≤ |t| → h t = 0) :
    ∫ t in (-2 : ℝ)..2, h t = ∫ u in (-3 : ℝ)..3, h (x + u) := by
  rw [intervalIntegral.integral_comp_add_left (f := h) x]
  have hax := abs_le.mp hx
  have h1 : IntervalIntegrable h MeasureTheory.volume (x + -3) (-2) := hc.intervalIntegrable _ _
  have h2 : IntervalIntegrable h MeasureTheory.volume (-2) 2 := hc.intervalIntegrable _ _
  have h3 : IntervalIntegrable h MeasureTheory.volume 2 (x + 3) := hc.intervalIntegrable _ _
  have h12 : IntervalIntegrable h MeasureTheory.volume (x + -3) 2 := hc.intervalIntegrable _ _
  have hsplit : (∫ t in (x + -3)..(x + 3), h t) =
      (∫ t in (x + -3)..(-2), h t) + (∫ t in (-2 : ℝ)..2, h t) + (∫ t in (2 : ℝ)..(x + 3), h t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals h12 h3]
  have hz1 : ∫ t in (x + -3)..(-2), h t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    apply hsupp t
    rw [abs_of_neg (by linarith [ht.2])]
    linarith [ht.2]
  have hz2 : ∫ t in (2 : ℝ)..(x + 3), h t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    apply hsupp t
    rw [abs_of_pos (by linarith [ht.1])]
    linarith [ht.1]
  linarith

private lemma integral_eq_zero_of_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, f t = 0) : ∫ t in a..b, f t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => hf t,
    intervalIntegral.integral_zero]

private lemma int4_shift_conv {f : V → ℝ} (hf : Continuous f)
    (hsupp : ∀ t : V, ∀ i : Fin 4, 3 / 2 ≤ |t i| → f t = 0)
    {k : ℝ → ℝ} (hk : Continuous k) {x : V} (hx : ‖x‖ ≤ 1) :
    int4 (-2) 2 (fun t => f t * ∏ i : Fin 4, k (t i - x i)) =
    int4 (-3) 3 (fun u => f (x + u) * ∏ i : Fin 4, k (u i)) := by
  let F : V → ℝ := fun t => f t * ∏ i : Fin 4, k (t i - x i)
  have hF : Continuous F :=
    hf.mul (continuous_finsetProd _ fun i _ => hk.comp ((continuous_apply i).sub continuous_const))
  have hFsupp : ∀ t : V, ∀ i : Fin 4, 3 / 2 ≤ |t i| → F t = 0 := by
    intro t i hi; simp [F, hsupp t i hi]
  have hF_shift : ∀ u0 u1 u2 u3 : ℝ,
      F (vec4 (x 0 + u0) (x 1 + u1) (x 2 + u2) (x 3 + u3)) =
      f (x + vec4 u0 u1 u2 u3) * ∏ i : Fin 4, k (vec4 u0 u1 u2 u3 i) := by
    intro u0 u1 u2 u3
    rw [← vec4_add]
    dsimp only [F]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Pi.add_apply]
  have hx0 : |x 0| ≤ 1 := (abs_apply_le_norm x 0).trans hx
  have hx1 : |x 1| ≤ 1 := (abs_apply_le_norm x 1).trans hx
  have hx2 : |x 2| ≤ 1 := (abs_apply_le_norm x 2).trans hx
  have hx3 : |x 3| ≤ 1 := (abs_apply_le_norm x 3).trans hx
  -- Shift innermost coordinate t3
  have step3 : ∀ t0 t1 t2 : ℝ,
      (∫ t3 in (-2 : ℝ)..2, F (vec4 t0 t1 t2 t3)) =
      ∫ u3 in (-3 : ℝ)..3, F (vec4 t0 t1 t2 (x 3 + u3)) := by
    intro t0 t1 t2
    exact shift_1d hx3
      (hF.comp (continuous_vec4_t3 t0 t1 t2))
      fun t3 ht3 => hFsupp (vec4 t0 t1 t2 t3) 3 (by simpa [vec4] using ht3)
  -- Define shifted partial functions for remaining coordinates
  let G3 : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun p => F (vec4 p.1.1.1 p.1.1.2 p.1.2 (x 3 + p.2))
  have hG3 : Continuous G3 :=
    hF.comp (continuous_vec4.comp
      ((continuous_fst).prodMk (continuous_const.add continuous_snd)))
  have hI3 : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ u3 in (-3 : ℝ)..3, G3 (p, u3)) :=
    continuous_param_int (by norm_num) (f := fun p u3 => G3 (p, u3)) hG3
  have step2 : ∀ t0 t1 : ℝ,
      (∫ t2 in (-2 : ℝ)..2, ∫ u3 in (-3 : ℝ)..3, F (vec4 t0 t1 t2 (x 3 + u3))) =
      ∫ u2 in (-3 : ℝ)..3, ∫ u3 in (-3 : ℝ)..3, F (vec4 t0 t1 (x 2 + u2) (x 3 + u3)) := by
    intro t0 t1
    refine shift_1d hx2 (hI3.comp ((continuous_const (y := (t0, t1))).prodMk continuous_id)) fun t2 ht2 => ?_
    exact integral_eq_zero_of_eq_zero fun u3 =>
      hFsupp (vec4 t0 t1 t2 (x 3 + u3)) 2 (by simpa [vec4] using ht2)
  let G2 : (ℝ × ℝ) × ℝ → ℝ :=
    fun p => ∫ u3 in (-3 : ℝ)..3, F (vec4 p.1.1 p.1.2 (x 2 + p.2) (x 3 + u3))
  have hG2 : Continuous G2 :=
    hI3.comp ((continuous_fst).prodMk (continuous_const.add continuous_snd))
  have hI2 : Continuous (fun p : ℝ × ℝ => ∫ u2 in (-3 : ℝ)..3, G2 (p, u2)) :=
    continuous_param_int (by norm_num) (f := fun p u2 => G2 (p, u2)) hG2
  have step1 : ∀ t0 : ℝ,
      (∫ t1 in (-2 : ℝ)..2, ∫ u2 in (-3 : ℝ)..3, ∫ u3 in (-3 : ℝ)..3,
        F (vec4 t0 t1 (x 2 + u2) (x 3 + u3))) =
      ∫ u1 in (-3 : ℝ)..3, ∫ u2 in (-3 : ℝ)..3, ∫ u3 in (-3 : ℝ)..3,
        F (vec4 t0 (x 1 + u1) (x 2 + u2) (x 3 + u3)) := by
    intro t0
    refine shift_1d hx1 (hI2.comp ((continuous_const (y := t0)).prodMk continuous_id)) fun t1 ht1 => ?_
    exact integral_eq_zero_of_eq_zero fun u2 => integral_eq_zero_of_eq_zero fun u3 =>
      hFsupp (vec4 t0 t1 (x 2 + u2) (x 3 + u3)) 1 (by simpa [vec4] using ht1)
  let G1 : ℝ × ℝ → ℝ := fun p =>
    ∫ u2 in (-3 : ℝ)..3, ∫ u3 in (-3 : ℝ)..3, F (vec4 p.1 (x 1 + p.2) (x 2 + u2) (x 3 + u3))
  have hG1 : Continuous G1 :=
    hI2.comp ((continuous_fst).prodMk (continuous_const.add continuous_snd))
  have hI1 : Continuous (fun t0 : ℝ => ∫ u1 in (-3 : ℝ)..3, G1 (t0, u1)) :=
    continuous_param_int (by norm_num) (f := fun t0 u1 => G1 (t0, u1)) hG1
  have step0 :
      (∫ t0 in (-2 : ℝ)..2, ∫ u1 in (-3 : ℝ)..3, ∫ u2 in (-3 : ℝ)..3, ∫ u3 in (-3 : ℝ)..3,
        F (vec4 t0 (x 1 + u1) (x 2 + u2) (x 3 + u3))) =
      ∫ u0 in (-3 : ℝ)..3, ∫ u1 in (-3 : ℝ)..3, ∫ u2 in (-3 : ℝ)..3, ∫ u3 in (-3 : ℝ)..3,
        F (vec4 (x 0 + u0) (x 1 + u1) (x 2 + u2) (x 3 + u3)) := by
    refine shift_1d hx0 hI1 fun t0 ht0 => ?_
    exact integral_eq_zero_of_eq_zero fun u1 => integral_eq_zero_of_eq_zero fun u2 =>
      integral_eq_zero_of_eq_zero fun u3 =>
        hFsupp (vec4 t0 (x 1 + u1) (x 2 + u2) (x 3 + u3)) 0 (by simpa [vec4] using ht0)
  change (∫ t0 in (-2 : ℝ)..2, ∫ t1 in (-2 : ℝ)..2, ∫ t2 in (-2 : ℝ)..2, ∫ t3 in (-2 : ℝ)..2,
      F (vec4 t0 t1 t2 t3)) = _
  simp_rw [step3, step2, step1]
  rw [step0]
  unfold int4
  simp_rw [hF_shift]

/-! ### Section 5: Binomial expansion and rational polynomial rounding -/

private def coeff1D (m k : ℕ) (s : ℝ) : ℝ :=
  (mass1D m)⁻¹ * ∑ j ∈ range (m + 1),
    if k ≤ 2 * j then
      (m.choose j : ℝ) * (-1 / 16 : ℝ) ^ j * ((2 * j).choose k : ℝ) * (-1 : ℝ) ^ k *
        s ^ (2 * j - k)
    else 0

private lemma continuous_coeff1D (m k : ℕ) : Continuous (coeff1D m k) := by
  unfold coeff1D
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  split_ifs <;> fun_prop

private lemma kern1D_sub_eq_sum (m : ℕ) (s y : ℝ) :
    kern1D m (s - y) = ∑ k ∈ range (2 * m + 1), coeff1D m k s * y ^ k := by
  unfold kern1D wKern coeff1D
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have h1 : (1 - (s - y) ^ 2 / 16) ^ m =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (-1 / 16 : ℝ) ^ j * (s - y) ^ (2 * j) := by
    rw [show 1 - (s - y) ^ 2 / 16 = (-1 / 16 : ℝ) * (s - y) ^ 2 + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_pow, ← pow_mul]
    ring
  have h2 : ∀ j ∈ range (m + 1), (s - y) ^ (2 * j) =
      ∑ k ∈ range (2 * m + 1),
        (if k ≤ 2 * j then ((2 * j).choose k : ℝ) * (-1 : ℝ) ^ k * s ^ (2 * j - k) else 0) *
          y ^ k := by
    intro j hj
    have hjm : 2 * j ≤ 2 * m := by
      have := Finset.mem_range.mp hj
      omega
    rw [show s - y = (-y) + s by ring, add_pow]
    symm
    have hfilt : (range (2 * m + 1)).filter (fun k => k ≤ 2 * j) = range (2 * j + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hzero : ∑ k ∈ range (2 * m + 1),
        (if k ≤ 2 * j then ((2 * j).choose k : ℝ) * (-1 : ℝ) ^ k * s ^ (2 * j - k) else 0) *
          y ^ k =
        ∑ k ∈ (range (2 * m + 1)).filter (fun k => k ≤ 2 * j),
          ((2 * j).choose k : ℝ) * (-1 : ℝ) ^ k * s ^ (2 * j - k) * y ^ k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hzero, hfilt]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (-y) ^ k = (-1 : ℝ) ^ k * y ^ k by rw [← mul_pow]; ring]
    ring
  rw [h1]
  calc
    ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (-1 / 16 : ℝ) ^ j * (s - y) ^ (2 * j)
        = ∑ j ∈ range (m + 1), ∑ k ∈ range (2 * m + 1),
            (if k ≤ 2 * j then
              (m.choose j : ℝ) * (-1 / 16 : ℝ) ^ j * ((2 * j).choose k : ℝ) * (-1 : ℝ) ^ k *
                s ^ (2 * j - k)
            else 0) * y ^ k := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h2 j hj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    _ = ∑ k ∈ range (2 * m + 1),
          (∑ j ∈ range (m + 1),
            if k ≤ 2 * j then
              (m.choose j : ℝ) * (-1 / 16 : ℝ) ^ j * ((2 * j).choose k : ℝ) * (-1 : ℝ) ^ k *
                s ^ (2 * j - k)
            else 0) * y ^ k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => congrArg (· * y ^ k)
        (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)

private lemma pow_sub_pow_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by ring
    rw [hid]
    have hak : |a ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
    calc
      |a ^ k * (a - b) + (a ^ k - b ^ k) * b|
          ≤ |a ^ k * (a - b)| + |(a ^ k - b ^ k) * b| := abs_add_le _ _
      _ = |a ^ k| * |a - b| + |a ^ k - b ^ k| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |a - b| + ((k : ℝ) * |a - b|) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_right hak (abs_nonneg _))
          (mul_le_mul ih hb (abs_nonneg _) (by positivity))
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma monomial4_sub_le (k0 k1 k2 k3 : ℕ) {x y : V} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3 - y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2 * y 3 ^ k3|
      ≤ ((k0 + k1 + k2 + k3 : ℕ) : ℝ) * ‖x - y‖ := by
  have hx' : ∀ i : Fin 4, |x i| ≤ 1 := fun i => (abs_apply_le_norm x i).trans hx
  have hy' : ∀ i : Fin 4, |y i| ≤ 1 := fun i => (abs_apply_le_norm y i).trans hy
  have hxp : ∀ (i : Fin 4) (k : ℕ), |x i ^ k| ≤ 1 := fun i k => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx' i)
  have hyp : ∀ (i : Fin 4) (k : ℕ), |y i ^ k| ≤ 1 := fun i k => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy' i)
  have hsub : ∀ (i : Fin 4) (k : ℕ), |x i ^ k - y i ^ k| ≤ (k : ℝ) * ‖x - y‖ := fun i k =>
    (pow_sub_pow_le (hx' i) (hy' i) k).trans
      (mul_le_mul_of_nonneg_left (by simpa [Pi.sub_apply] using abs_apply_le_norm (x - y) i)
        (Nat.cast_nonneg k))
  have htel : x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3 -
      y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2 * y 3 ^ k3 =
      (x 0 ^ k0 - y 0 ^ k0) * (x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3) +
      y 0 ^ k0 * (x 1 ^ k1 - y 1 ^ k1) * (x 2 ^ k2 * x 3 ^ k3) +
      (y 0 ^ k0 * y 1 ^ k1) * (x 2 ^ k2 - y 2 ^ k2) * x 3 ^ k3 +
      (y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2) * (x 3 ^ k3 - y 3 ^ k3) := by ring
  rw [htel]
  have t0 : |(x 0 ^ k0 - y 0 ^ k0) * (x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3)| ≤ (k0 : ℝ) * ‖x - y‖ := by
    rw [abs_mul, abs_mul, abs_mul]
    have hprod : |x 1 ^ k1| * |x 2 ^ k2| * |x 3 ^ k3| ≤ 1 := by
      have h12 : |x 1 ^ k1| * |x 2 ^ k2| ≤ 1 :=
        (mul_le_mul (hxp 1 k1) (hxp 2 k2) (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact (mul_le_mul h12 (hxp 3 k3) (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul (hsub 0 k0) hprod (by positivity) (by positivity)).trans (by linarith)
  have t1 : |y 0 ^ k0 * (x 1 ^ k1 - y 1 ^ k1) * (x 2 ^ k2 * x 3 ^ k3)| ≤ (k1 : ℝ) * ‖x - y‖ := by
    rw [abs_mul, abs_mul, abs_mul]
    have hprod : |x 2 ^ k2| * |x 3 ^ k3| ≤ 1 :=
      (mul_le_mul (hxp 2 k2) (hxp 3 k3) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hleft : |y 0 ^ k0| * |x 1 ^ k1 - y 1 ^ k1| ≤ (k1 : ℝ) * ‖x - y‖ :=
      (mul_le_mul (hyp 0 k0) (hsub 1 k1) (abs_nonneg _) zero_le_one).trans (by linarith)
    exact (mul_le_mul hleft hprod (by positivity) (by positivity)).trans (by linarith)
  have t2 : |(y 0 ^ k0 * y 1 ^ k1) * (x 2 ^ k2 - y 2 ^ k2) * x 3 ^ k3| ≤ (k2 : ℝ) * ‖x - y‖ := by
    rw [abs_mul, abs_mul, abs_mul]
    have hprod : |y 0 ^ k0| * |y 1 ^ k1| ≤ 1 :=
      (mul_le_mul (hyp 0 k0) (hyp 1 k1) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hleft : |y 0 ^ k0| * |y 1 ^ k1| * |x 2 ^ k2 - y 2 ^ k2| ≤ (k2 : ℝ) * ‖x - y‖ :=
      (mul_le_mul hprod (hsub 2 k2) (abs_nonneg _) zero_le_one).trans (by linarith)
    exact (mul_le_mul hleft (hxp 3 k3) (abs_nonneg _) (by positivity)).trans (by linarith)
  have t3 : |(y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2) * (x 3 ^ k3 - y 3 ^ k3)| ≤ (k3 : ℝ) * ‖x - y‖ := by
    rw [abs_mul, abs_mul, abs_mul]
    have hprod : |y 0 ^ k0| * |y 1 ^ k1| * |y 2 ^ k2| ≤ 1 := by
      have h01 : |y 0 ^ k0| * |y 1 ^ k1| ≤ 1 :=
        (mul_le_mul (hyp 0 k0) (hyp 1 k1) (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact (mul_le_mul h01 (hyp 2 k2) (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul hprod (hsub 3 k3) (abs_nonneg _) zero_le_one).trans (by linarith)
  have htri1 := abs_add_le
    ((x 0 ^ k0 - y 0 ^ k0) * (x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3) +
      y 0 ^ k0 * (x 1 ^ k1 - y 1 ^ k1) * (x 2 ^ k2 * x 3 ^ k3) +
      (y 0 ^ k0 * y 1 ^ k1) * (x 2 ^ k2 - y 2 ^ k2) * x 3 ^ k3)
    ((y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2) * (x 3 ^ k3 - y 3 ^ k3))
  have htri2 := abs_add_le
    ((x 0 ^ k0 - y 0 ^ k0) * (x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3) +
      y 0 ^ k0 * (x 1 ^ k1 - y 1 ^ k1) * (x 2 ^ k2 * x 3 ^ k3))
    ((y 0 ^ k0 * y 1 ^ k1) * (x 2 ^ k2 - y 2 ^ k2) * x 3 ^ k3)
  have htri3 := abs_add_le
    ((x 0 ^ k0 - y 0 ^ k0) * (x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3))
    (y 0 ^ k0 * (x 1 ^ k1 - y 1 ^ k1) * (x 2 ^ k2 * x 3 ^ k3))
  push_cast
  linarith

/-! ### Section 6: Main theorem -/

private lemma conv_eq_sum (g : V → ℝ) (hG_cont : Continuous (extG g)) (m : ℕ) (x : V) :
    int4 (-2) 2 (fun t => extG g t * ∏ i : Fin 4, kern1D m (t i - x i)) =
    ∑ k0 ∈ range (2 * m + 1), ∑ k1 ∈ range (2 * m + 1),
      ∑ k2 ∈ range (2 * m + 1), ∑ k3 ∈ range (2 * m + 1),
        (int4 (-2) 2 fun t =>
          extG g t * (coeff1D m k0 (t 0) * coeff1D m k1 (t 1) *
            coeff1D m k2 (t 2) * coeff1D m k3 (t 3))) *
        (x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3) := by
  have hexp : ∀ t : V, extG g t * ∏ i : Fin 4, kern1D m (t i - x i) =
      ∑ k0 ∈ range (2 * m + 1), ∑ k1 ∈ range (2 * m + 1),
        ∑ k2 ∈ range (2 * m + 1), ∑ k3 ∈ range (2 * m + 1),
          (extG g t * (coeff1D m k0 (t 0) * coeff1D m k1 (t 1) *
            coeff1D m k2 (t 2) * coeff1D m k3 (t 3))) *
          (x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3) := by
    intro t
    rw [Fin.prod_univ_four, kern1D_sub_eq_sum, kern1D_sub_eq_sum,
      kern1D_sub_eq_sum, kern1D_sub_eq_sum]
    rw [show extG g t * ((∑ k0 ∈ range (2 * m + 1), coeff1D m k0 (t 0) * x 0 ^ k0) *
        (∑ k1 ∈ range (2 * m + 1), coeff1D m k1 (t 1) * x 1 ^ k1) *
        (∑ k2 ∈ range (2 * m + 1), coeff1D m k2 (t 2) * x 2 ^ k2) *
        (∑ k3 ∈ range (2 * m + 1), coeff1D m k3 (t 3) * x 3 ^ k3)) =
      (∑ k0 ∈ range (2 * m + 1), coeff1D m k0 (t 0) * x 0 ^ k0) *
        ((∑ k1 ∈ range (2 * m + 1), coeff1D m k1 (t 1) * x 1 ^ k1) *
          ((∑ k2 ∈ range (2 * m + 1), coeff1D m k2 (t 2) * x 2 ^ k2) *
            ((∑ k3 ∈ range (2 * m + 1), coeff1D m k3 (t 3) * x 3 ^ k3) * extG g t))) by ring]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k0 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k3 _ => by ring
  have hcont_term : ∀ k0 k1 k2 k3 : ℕ, Continuous (fun t : V =>
      (extG g t * (coeff1D m k0 (t 0) * coeff1D m k1 (t 1) *
        coeff1D m k2 (t 2) * coeff1D m k3 (t 3))) *
      (x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3)) := by
    intro k0 k1 k2 k3
    have hc0 : Continuous (fun t : V => coeff1D m k0 (t 0)) :=
      (continuous_coeff1D m k0).comp (continuous_apply 0)
    have hc1 : Continuous (fun t : V => coeff1D m k1 (t 1)) :=
      (continuous_coeff1D m k1).comp (continuous_apply 1)
    have hc2 : Continuous (fun t : V => coeff1D m k2 (t 2)) :=
      (continuous_coeff1D m k2).comp (continuous_apply 2)
    have hc3 : Continuous (fun t : V => coeff1D m k3 (t 3)) :=
      (continuous_coeff1D m k3).comp (continuous_apply 3)
    exact (hG_cont.mul (((hc0.mul hc1).mul hc2).mul hc3)).mul continuous_const
  simp_rw [hexp]
  rw [int4_finset_sum (by norm_num) _ fun k0 _ =>
    continuous_finsetSum _ fun k1 _ => continuous_finsetSum _ fun k2 _ =>
      continuous_finsetSum _ fun k3 _ => hcont_term k0 k1 k2 k3]
  refine Finset.sum_congr rfl fun k0 _ => ?_
  rw [int4_finset_sum (by norm_num) _ fun k1 _ =>
    continuous_finsetSum _ fun k2 _ => continuous_finsetSum _ fun k3 _ =>
      hcont_term k0 k1 k2 k3]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [int4_finset_sum (by norm_num) _ fun k2 _ =>
    continuous_finsetSum _ fun k3 _ => hcont_term k0 k1 k2 k3]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [int4_finset_sum (by norm_num) _ fun k3 _ => hcont_term k0 k1 k2 k3]
  refine Finset.sum_congr rfl fun k3 _ => int4_mul_const _ _ _ _

theorem main_proof :
    OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1_H2_R2.H2 := by
  intro g ⟨d, hd, hde⟩ ε hε
  change ContinuousOn d K at hd
  change ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d (z x y) = ‖x - y‖⁻¹ * (g x - g y) at hde
  -- Step 1: Uniform bound M on d over compact K, Lipschitz and uniform bound on g over S
  obtain ⟨C0, hC0⟩ := compact_K.exists_bound_of_continuousOn hd
  set M := max 0 C0
  have hM0 : 0 ≤ M := le_max_left _ _
  have hd_bdd : ∀ w ∈ K, |d w| ≤ M := fun w hw => by
    have := hC0 w hw
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)
  have hg_lip : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ M * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst y; simp
    have hzK : z x y ∈ K := subset_closure ⟨x, hx, y, hy, hxy, rfl⟩
    have h1 : |‖x - y‖⁻¹ * (g x - g y)| ≤ M := by
      rw [← hde x hx y hy hxy]; exact hd_bdd _ hzK
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div, div_le_iff₀ hpos] at h1
    exact h1
  let x0 : V := fun i => if i = 0 then 1 else 0
  have hx0 : x0 ∈ S := by
    change ∑ i : Fin 4, (if i = (0 : Fin 4) then (1 : ℝ) else 0) ^ 2 = 1
    simp
  set B := |g x0| + 2 * M
  have hB0 : 0 ≤ B := by positivity
  have hg_bdd : ∀ x ∈ S, |g x| ≤ B := by
    intro x hx
    have hdiff := hg_lip x hx x0 hx0
    have hnorm : ‖x - x0‖ ≤ 2 := by
      calc
        ‖x - x0‖ ≤ ‖x‖ + ‖x0‖ := norm_sub_le x x0
        _ ≤ 1 + 1 := add_le_add (norm_le_one_of_mem_S hx) (norm_le_one_of_mem_S hx0)
        _ = 2 := by norm_num
    have h1 := abs_sub_abs_le_abs_sub (g x) (g x0)
    nlinarith
  set L := 66 * B + 130 * M
  have hL0 : 0 ≤ L := by positivity
  have hG_lip : ∀ a b : V, |extG g a - extG g b| ≤ L * ‖a - b‖ :=
    extG_lip g hM0 hB0 hg_lip hg_bdd
  have hG_cont : Continuous (extG g) := continuous_of_lip hL0 hG_lip
  -- Step 2: Uniform small-translation accuracy via uniform continuity of d on compact K
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (compact_K.uniformContinuousOn_of_continuous hd) (ε / 8) (by positivity)
  set δ := min (1 / 128 : ℝ) (min (η / 100) (ε / (256 * (M + 1))))
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_small : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ u : V, ‖u‖ < δ →
      |‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u)) - d (z x y)| ≤ ε / 4 := by
    intro x hx y hy hxy u hu
    have hu128 : ‖u‖ ≤ 1 / 128 := (hu.le).trans (min_le_left _ _)
    have hu32 : ‖u‖ ≤ 1 / 32 := by linarith
    obtain ⟨hpx, hpy, hpne, hratio, hdist⟩ := proj_shift_est hx hy hxy hu128
    rw [extG_eq_g_proj_of_small g hx hu32, extG_eq_g_proj_of_small g hy hu32]
    have hpos_xy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hpos_p : 0 < ‖proj (x + u) - proj (y + u)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpne)
    have hrew : ‖x - y‖⁻¹ * (g (proj (x + u)) - g (proj (y + u))) =
        (‖proj (x + u) - proj (y + u)‖ / ‖x - y‖) * d (z (proj (x + u)) (proj (y + u))) := by
      rw [hde _ hpx _ hpy hpne]
      field_simp [hpos_xy.ne', hpos_p.ne']
    rw [hrew]
    have hz1 : z (proj (x + u)) (proj (y + u)) ∈ K :=
      subset_closure ⟨_, hpx, _, hpy, hpne, rfl⟩
    have hz2 : z x y ∈ K := subset_closure ⟨x, hx, y, hy, hxy, rfl⟩
    have hdist_lt : dist (z (proj (x + u)) (proj (y + u))) (z x y) < η := by
      have hu_eta : ‖u‖ < η / 100 :=
        lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hd_close : |d (z (proj (x + u)) (proj (y + u))) - d (z x y)| < ε / 8 := by
      simpa only [Real.dist_eq] using huc _ hz1 _ hz2 hdist_lt
    have hd_bound : |d (z (proj (x + u)) (proj (y + u)))| ≤ M := hd_bdd _ hz1
    have hu_eps : ‖u‖ < ε / (256 * (M + 1)) :=
      lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_right _ _))
    have hterm1 : |(‖proj (x + u) - proj (y + u)‖ / ‖x - y‖ - 1) *
        d (z (proj (x + u)) (proj (y + u)))| ≤ ε / 8 := by
      rw [abs_mul]
      calc
        |‖proj (x + u) - proj (y + u)‖ / ‖x - y‖ - 1| * |d (z (proj (x + u)) (proj (y + u)))|
            ≤ (32 * ‖u‖) * M := mul_le_mul hratio hd_bound (abs_nonneg _) (by positivity)
        _ ≤ 32 * (ε / (256 * (M + 1))) * (M + 1) := by
          have : 32 * ‖u‖ * M ≤ 32 * ‖u‖ * (M + 1) := by nlinarith [norm_nonneg u]
          have : 32 * ‖u‖ * (M + 1) ≤ 32 * (ε / (256 * (M + 1))) * (M + 1) := by
            nlinarith [hu_eps]
          linarith
        _ = ε / 8 := by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; ring
    have hsplit : (‖proj (x + u) - proj (y + u)‖ / ‖x - y‖) *
        d (z (proj (x + u)) (proj (y + u))) - d (z x y) =
        (‖proj (x + u) - proj (y + u)‖ / ‖x - y‖ - 1) * d (z (proj (x + u)) (proj (y + u))) +
        (d (z (proj (x + u)) (proj (y + u))) - d (z x y)) := by ring
    rw [hsplit]
    calc
      |(‖proj (x + u) - proj (y + u)‖ / ‖x - y‖ - 1) * d (z (proj (x + u)) (proj (y + u))) +
          (d (z (proj (x + u)) (proj (y + u))) - d (z x y))|
          ≤ |(‖proj (x + u) - proj (y + u)‖ / ‖x - y‖ - 1) *
              d (z (proj (x + u)) (proj (y + u)))| +
            |d (z (proj (x + u)) (proj (y + u))) - d (z x y)| := abs_add_le _ _
      _ ≤ ε / 8 + ε / 8 := add_le_add hterm1 hd_close.le
      _ = ε / 4 := by ring
  -- Step 3: Choose Landau kernel degree m large enough so second-moment tail <= ε / 4
  obtain ⟨m, hm⟩ := exists_nat_gt (128 * (L + M) / (ε * δ ^ 2))
  let P : V → ℝ := fun x =>
    int4 (-2) 2 (fun t => extG g t * ∏ i : Fin 4, kern1D m (t i - x i))
  have hP_err : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      |‖x - y‖⁻¹ * (P x - P y) - ‖x - y‖⁻¹ * (g x - g y)| ≤ ε / 2 := by
    intro x hx y hy hxy
    rw [← hde x hx y hy hxy]
    have hPx : P x = int4 (-3) 3 (fun u => extG g (x + u) * ∏ i : Fin 4, kern1D m (u i)) :=
      int4_shift_conv hG_cont (fun t i hi => extG_eq_zero_of_abs_ge g hi)
        (continuous_kern1D m) (norm_le_one_of_mem_S hx)
    have hPy : P y = int4 (-3) 3 (fun u => extG g (y + u) * ∏ i : Fin 4, kern1D m (u i)) :=
      int4_shift_conv hG_cont (fun t i hi => extG_eq_zero_of_abs_ge g hi)
        (continuous_kern1D m) (norm_le_one_of_mem_S hy)
    have hK_cont : Continuous (fun u : V => ∏ i : Fin 4, kern1D m (u i)) :=
      continuous_finsetProd _ fun i _ => (continuous_kern1D m).comp (continuous_apply i)
    have hK_int : int4 (-3) 3 (fun u : V => ∏ i : Fin 4, kern1D m (u i)) = 1 := by
      rw [int4_prod]
      simp [integral_kern1D]
    have hGx_cont : Continuous (fun u : V => extG g (x + u) * ∏ i : Fin 4, kern1D m (u i)) :=
      (hG_cont.comp (continuous_const.add continuous_id)).mul hK_cont
    have hGy_cont : Continuous (fun u : V => extG g (y + u) * ∏ i : Fin 4, kern1D m (u i)) :=
      (hG_cont.comp (continuous_const.add continuous_id)).mul hK_cont
    have hdiff_eq : ‖x - y‖⁻¹ * (P x - P y) - d (z x y) =
        int4 (-3) 3 (fun u =>
          (‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u)) - d (z x y)) *
            ∏ i : Fin 4, kern1D m (u i)) := by
      have h1 : ‖x - y‖⁻¹ * (P x - P y) =
          int4 (-3) 3 (fun u =>
            (‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u))) * ∏ i : Fin 4, kern1D m (u i)) := by
        rw [hPx, hPy, ← int4_sub (by norm_num) hGx_cont hGy_cont, ← int4_const_mul]
        congr 1; ext u; ring
      have h2 : d (z x y) =
          int4 (-3) 3 (fun u => d (z x y) * ∏ i : Fin 4, kern1D m (u i)) := by
        rw [int4_const_mul, hK_int, mul_one]
      have h1_cont : Continuous (fun u : V =>
          (‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u))) * ∏ i : Fin 4, kern1D m (u i)) :=
        (continuous_const.mul
          ((hG_cont.comp (continuous_const.add continuous_id)).sub
            (hG_cont.comp (continuous_const.add continuous_id)))).mul hK_cont
      have h2_cont : Continuous (fun u : V => d (z x y) * ∏ i : Fin 4, kern1D m (u i)) :=
        continuous_const.mul hK_cont
      have hsub_int : ‖x - y‖⁻¹ * (P x - P y) - d (z x y) =
          int4 (-3) 3 (fun u =>
            (‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u))) * ∏ i : Fin 4, kern1D m (u i)) -
          int4 (-3) 3 (fun u => d (z x y) * ∏ i : Fin 4, kern1D m (u i)) :=
        congrArg₂ (· - ·) h1 h2
      rw [hsub_int, ← int4_sub (by norm_num) h1_cont h2_cont]
      congr 1; ext u; ring
    rw [hdiff_eq]
    -- Pointwise continuous majorant: ε / 4 + (L + M) / δ^2 * ∑ j, (u j)^2
    let maj : V → ℝ := fun u =>
      (ε / 4 + ((L + M) / δ ^ 2) * ∑ j : Fin 4, (u j) ^ 2) * ∏ i : Fin 4, kern1D m (u i)
    have hmaj_cont : Continuous maj :=
      (continuous_const.add (continuous_const.mul
        (continuous_finsetSum _ fun j _ => ((continuous_apply j).pow 2)))).mul hK_cont
    have herr_cont : Continuous (fun u : V =>
        (‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u)) - d (z x y)) *
          ∏ i : Fin 4, kern1D m (u i)) :=
      ((continuous_const.mul
        ((hG_cont.comp (continuous_const.add continuous_id)).sub
          (hG_cont.comp (continuous_const.add continuous_id)))).sub continuous_const).mul hK_cont
    have hpt_le : ∀ u : V, (∀ i, u i ∈ Icc (-3 : ℝ) 3) →
        |(‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u)) - d (z x y)) *
          ∏ i : Fin 4, kern1D m (u i)| ≤ maj u := by
      intro u hu
      have hK_nn : 0 ≤ ∏ i : Fin 4, kern1D m (u i) :=
        Finset.prod_nonneg fun i _ => kern1D_nonneg (hu i)
      rw [abs_mul, abs_of_nonneg hK_nn]
      apply mul_le_mul_of_nonneg_right _ hK_nn
      by_cases hlt : ‖u‖ < δ
      · have h1 := hδ_small x hx y hy hxy u hlt
        have h2 : 0 ≤ ((L + M) / δ ^ 2) * ∑ j : Fin 4, (u j) ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      · push Not at hlt
        have hpos_xy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hG_bd : |‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u))| ≤ L := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hpos_xy)]
          have hl := hG_lip (x + u) (y + u)
          rw [show (x + u) - (y + u) = x - y by abel] at hl
          calc
            ‖x - y‖⁻¹ * |extG g (x + u) - extG g (y + u)|
                ≤ ‖x - y‖⁻¹ * (L * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hpos_xy.le)
            _ = L := by field_simp [hpos_xy.ne']
        have hd_bd : |d (z x y)| ≤ M := hd_bdd _ (subset_closure ⟨x, hx, y, hy, hxy, rfl⟩)
        have hsum_ge : δ ^ 2 ≤ ∑ j : Fin 4, (u j) ^ 2 := by
          have hsq := sq_lower u
          have h1 : δ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hδ0.le hlt 2
          exact h1.trans hsq
        have hge : L + M ≤ ((L + M) / δ ^ 2) * ∑ j : Fin 4, (u j) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ0 2)]
          have : (L + M) * δ ^ 2 ≤ (L + M) * ∑ j : Fin 4, (u j) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
          linarith
        calc
          |‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u)) - d (z x y)|
              ≤ |‖x - y‖⁻¹ * (extG g (x + u) - extG g (y + u))| + |d (z x y)| :=
            abs_sub _ _
          _ ≤ L + M := add_le_add hG_bd hd_bd
          _ ≤ ε / 4 + ((L + M) / δ ^ 2) * ∑ j : Fin 4, (u j) ^ 2 := by linarith
    have habs := abs_int4_le (by norm_num) herr_cont hmaj_cont hpt_le
    -- Evaluate int4 (-3) 3 maj
    have hmaj_split : ∀ u : V, maj u =
        (ε / 4) * (∏ i : Fin 4, kern1D m (u i)) +
        ((L + M) / δ ^ 2) * ∑ j : Fin 4, ((u j) ^ 2 * ∏ i : Fin 4, kern1D m (u i)) := by
      intro u
      dsimp only [maj]
      rw [add_mul, mul_assoc, Finset.sum_mul]
    have hterm_sq : ∀ j : Fin 4,
        int4 (-3) 3 (fun u : V => (u j) ^ 2 * ∏ i : Fin 4, kern1D m (u i)) ≤
          8 / ((m : ℝ) + 1) := by
      intro j
      let fj : Fin 4 → ℝ → ℝ := fun i s => if i = j then s ^ 2 * kern1D m s else kern1D m s
      have heq_f : ∀ u : V, (u j) ^ 2 * ∏ i : Fin 4, kern1D m (u i) = ∏ i : Fin 4, fj i (u i) := by
        intro u
        fin_cases j <;> simp [fj, Fin.prod_univ_four] <;> ring
      simp_rw [heq_f]
      rw [int4_prod]
      have hprod_eq : (∏ i : Fin 4, ∫ s in (-3 : ℝ)..3, fj i s) =
          ∫ s in (-3 : ℝ)..3, s ^ 2 * kern1D m s := by
        fin_cases j <;> simp [fj, Fin.prod_univ_four, integral_kern1D]
      rw [hprod_eq]
      exact integral_sq_mul_kern1D_le m
    have hmaj_eval : int4 (-3) 3 maj ≤ ε / 4 + ((L + M) / δ ^ 2) * (32 / ((m : ℝ) + 1)) := by
      have hmaj_eq : maj = fun u : V =>
          (ε / 4) * (∏ i : Fin 4, kern1D m (u i)) +
          ((L + M) / δ ^ 2) * ∑ j : Fin 4, ((u j) ^ 2 * ∏ i : Fin 4, kern1D m (u i)) :=
        funext hmaj_split
      have h1 : int4 (-3) 3 maj =
          int4 (-3) 3 (fun u => (ε / 4) * ∏ i : Fin 4, kern1D m (u i)) +
          int4 (-3) 3 (fun u =>
            ((L + M) / δ ^ 2) * ∑ j : Fin 4, ((u j) ^ 2 * ∏ i : Fin 4, kern1D m (u i))) := by
        rw [hmaj_eq]
        exact int4_add (by norm_num) (continuous_const.mul hK_cont)
          (continuous_const.mul (continuous_finsetSum _ fun j _ =>
            ((continuous_apply j).pow 2).mul hK_cont))
      rw [h1, int4_const_mul, hK_int, mul_one, int4_const_mul,
        int4_finset_sum (by norm_num) Finset.univ
          (f := fun (j : Fin 4) (u : V) => (u j) ^ 2 * ∏ i : Fin 4, kern1D m (u i))
          fun j _ => ((continuous_apply j).pow 2).mul hK_cont]
      have hsum_le : (∑ j : Fin 4,
          int4 (-3) 3 (fun u : V => (u j) ^ 2 * ∏ i : Fin 4, kern1D m (u i)))
          ≤ 32 / ((m : ℝ) + 1) := by
        calc
          _ ≤ ∑ _j : Fin 4, 8 / ((m : ℝ) + 1) := Finset.sum_le_sum fun j _ => hterm_sq j
          _ = 32 / ((m : ℝ) + 1) := by simp; ring
      have hmul_le := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (L + M) / δ ^ 2 by positivity)
      linarith
    have htail_le : ((L + M) / δ ^ 2) * (32 / ((m : ℝ) + 1)) ≤ ε / 4 := by
      have hden : 0 < ε * δ ^ 2 := by positivity
      have hm_gt : 128 * (L + M) < ε * δ ^ 2 * (m : ℝ) := by
        have := (div_lt_iff₀ hden).mp hm
        linarith
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      rw [show ((L + M) / δ ^ 2) * (32 / ((m : ℝ) + 1)) =
        (32 * (L + M)) / (δ ^ 2 * ((m : ℝ) + 1)) by rw [div_mul_div_comm]; ring,
        div_le_iff₀ (mul_pos (pow_pos hδ0 2) hm1)]
      nlinarith [pow_pos hδ0 2]
    linarith
  -- Step 4 & 5: Explicit coefficient rounding from real polynomial P to rational polynomial p
  let c : ℕ → ℕ → ℕ → ℕ → ℝ := fun k0 k1 k2 k3 =>
    int4 (-2) 2 fun t =>
      extG g t * (coeff1D m k0 (t 0) * coeff1D m k1 (t 1) *
        coeff1D m k2 (t 2) * coeff1D m k3 (t 3))
  set N : ℝ := ((2 * m + 1 : ℕ) : ℝ) ^ 4 * ((8 * m + 1 : ℕ) : ℝ)
  have hN0 : 0 < N := by positivity
  set τ : ℝ := ε / (2 * N)
  have hτ0 : 0 < τ := by positivity
  have hrat : ∀ k0 k1 k2 k3 : ℕ, ∃ q : ℚ, |(q : ℝ) - c k0 k1 k2 k3| ≤ τ := by
    intro k0 k1 k2 k3
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c k0 k1 k2 k3 - τ < c k0 k1 k2 k3 + τ by linarith)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  let p : MvPolynomial (Fin 4) ℚ :=
    ∑ k0 ∈ range (2 * m + 1), ∑ k1 ∈ range (2 * m + 1),
      ∑ k2 ∈ range (2 * m + 1), ∑ k3 ∈ range (2 * m + 1),
        MvPolynomial.C (q k0 k1 k2 k3) *
        (MvPolynomial.X 0 ^ k0 * MvPolynomial.X 1 ^ k1 *
          MvPolynomial.X 2 ^ k2 * MvPolynomial.X 3 ^ k3)
  refine ⟨p, fun x hx y hy hxy => ?_⟩
  have haeval : ∀ v : V, MvPolynomial.aeval v p =
      ∑ k0 ∈ range (2 * m + 1), ∑ k1 ∈ range (2 * m + 1),
        ∑ k2 ∈ range (2 * m + 1), ∑ k3 ∈ range (2 * m + 1),
          (q k0 k1 k2 k3 : ℝ) * (v 0 ^ k0 * v 1 ^ k1 * v 2 ^ k2 * v 3 ^ k3) := by
    intro v
    simp only [p, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      eq_ratCast]
  have hP_eq : ∀ v : V, P v =
      ∑ k0 ∈ range (2 * m + 1), ∑ k1 ∈ range (2 * m + 1),
        ∑ k2 ∈ range (2 * m + 1), ∑ k3 ∈ range (2 * m + 1),
          c k0 k1 k2 k3 * (v 0 ^ k0 * v 1 ^ k1 * v 2 ^ k2 * v 3 ^ k3) := fun v =>
    conv_eq_sum g hG_cont m v
  have hround : |‖x - y‖⁻¹ * (MvPolynomial.aeval x p - MvPolynomial.aeval y p) -
      ‖x - y‖⁻¹ * (P x - P y)| ≤ ε / 2 := by
    have hpos_xy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hrew : ‖x - y‖⁻¹ * (MvPolynomial.aeval x p - MvPolynomial.aeval y p) -
        ‖x - y‖⁻¹ * (P x - P y) =
        ‖x - y‖⁻¹ * ((MvPolynomial.aeval x p - P x) - (MvPolynomial.aeval y p - P y)) := by ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hpos_xy), inv_mul_eq_div, div_le_iff₀ hpos_xy]
    have hsub : (MvPolynomial.aeval x p - P x) - (MvPolynomial.aeval y p - P y) =
        ∑ k0 ∈ range (2 * m + 1), ∑ k1 ∈ range (2 * m + 1),
          ∑ k2 ∈ range (2 * m + 1), ∑ k3 ∈ range (2 * m + 1),
            ((q k0 k1 k2 k3 : ℝ) - c k0 k1 k2 k3) *
              (x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3 -
                y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2 * y 3 ^ k3) := by
      rw [haeval x, haeval y, hP_eq x, hP_eq y]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun k1 _ =>
        Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k3 _ => by ring
    rw [hsub]
    have hterm : ∀ k0 ∈ range (2 * m + 1), ∀ k1 ∈ range (2 * m + 1),
        ∀ k2 ∈ range (2 * m + 1), ∀ k3 ∈ range (2 * m + 1),
        |((q k0 k1 k2 k3 : ℝ) - c k0 k1 k2 k3) *
          (x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3 -
            y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2 * y 3 ^ k3)| ≤
          τ * ((8 * m + 1 : ℕ) : ℝ) * ‖x - y‖ := by
      intro k0 hk0 k1 hk1 k2 hk2 k3 hk3
      rw [abs_mul]
      have hdeg : ((k0 + k1 + k2 + k3 : ℕ) : ℝ) ≤ ((8 * m + 1 : ℕ) : ℝ) := by
        have := Finset.mem_range.mp hk0
        have := Finset.mem_range.mp hk1
        have := Finset.mem_range.mp hk2
        have := Finset.mem_range.mp hk3
        exact_mod_cast (show k0 + k1 + k2 + k3 ≤ 8 * m + 1 by omega)
      have hm4 := monomial4_sub_le k0 k1 k2 k3 (norm_le_one_of_mem_S hx) (norm_le_one_of_mem_S hy)
      have hm4' : |x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3 -
          y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2 * y 3 ^ k3| ≤ ((8 * m + 1 : ℕ) : ℝ) * ‖x - y‖ :=
        hm4.trans (mul_le_mul_of_nonneg_right hdeg (norm_nonneg _))
      calc
        |(q k0 k1 k2 k3 : ℝ) - c k0 k1 k2 k3| *
            |x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3 -
              y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2 * y 3 ^ k3|
            ≤ τ * (((8 * m + 1 : ℕ) : ℝ) * ‖x - y‖) :=
          mul_le_mul (hq k0 k1 k2 k3) hm4' (abs_nonneg _) hτ0.le
        _ = τ * ((8 * m + 1 : ℕ) : ℝ) * ‖x - y‖ := by ring
    calc
      |∑ k0 ∈ range (2 * m + 1), ∑ k1 ∈ range (2 * m + 1),
          ∑ k2 ∈ range (2 * m + 1), ∑ k3 ∈ range (2 * m + 1),
            ((q k0 k1 k2 k3 : ℝ) - c k0 k1 k2 k3) *
              (x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3 -
                y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2 * y 3 ^ k3)|
          ≤ ∑ k0 ∈ range (2 * m + 1), ∑ k1 ∈ range (2 * m + 1),
              ∑ k2 ∈ range (2 * m + 1), ∑ k3 ∈ range (2 * m + 1),
                |((q k0 k1 k2 k3 : ℝ) - c k0 k1 k2 k3) *
                  (x 0 ^ k0 * x 1 ^ k1 * x 2 ^ k2 * x 3 ^ k3 -
                    y 0 ^ k0 * y 1 ^ k1 * y 2 ^ k2 * y 3 ^ k3)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k0 _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k1 _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k2 _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k0 ∈ range (2 * m + 1), ∑ _k1 ∈ range (2 * m + 1),
            ∑ _k2 ∈ range (2 * m + 1), ∑ _k3 ∈ range (2 * m + 1),
              τ * ((8 * m + 1 : ℕ) : ℝ) * ‖x - y‖ :=
        Finset.sum_le_sum fun k0 hk0 => Finset.sum_le_sum fun k1 hk1 =>
          Finset.sum_le_sum fun k2 hk2 => Finset.sum_le_sum fun k3 hk3 =>
            hterm k0 hk0 k1 hk1 k2 hk2 k3 hk3
      _ = ((2 * m + 1 : ℕ) : ℝ) ^ 4 * (τ * ((8 * m + 1 : ℕ) : ℝ) * ‖x - y‖) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ = ε / 2 * ‖x - y‖ := by
        dsimp only [τ, N]
        field_simp [hN0.ne']
  have htri := abs_add_le
    (‖x - y‖⁻¹ * (MvPolynomial.aeval x p - MvPolynomial.aeval y p) - ‖x - y‖⁻¹ * (P x - P y))
    (‖x - y‖⁻¹ * (P x - P y) - ‖x - y‖⁻¹ * (g x - g y))
  have hsum : (‖x - y‖⁻¹ * (MvPolynomial.aeval x p - MvPolynomial.aeval y p) -
      ‖x - y‖⁻¹ * (P x - P y)) +
      (‖x - y‖⁻¹ * (P x - P y) - ‖x - y‖⁻¹ * (g x - g y)) =
      ‖x - y‖⁻¹ * (MvPolynomial.aeval x p - MvPolynomial.aeval y p) -
        ‖x - y‖⁻¹ * (g x - g y) := by ring
  rw [hsum] at htri
  linarith [hP_err x hx y hy hxy]

end

end SchoenfliesH2

theorem OMA.solution : OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1_H2_R2.H2 :=
  SchoenfliesH2.main_proof
