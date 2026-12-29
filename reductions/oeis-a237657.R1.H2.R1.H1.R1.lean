import OMAReductions.R_oeis_a237657_R1_H2_R1
import Mathlib

/-!
A237657(ii), first assertion, intermediate range. Credit: @GearoidDC.
Parent split by @eltociear. The initial cover uses the factorial test
inspired by @anywheredoor's primorial test in OeisA233864.conjecture_1.R2.H1.R1.
The analytic argument adapts the integrated psi method of @Cameron-Lyons
in oeis-a240886.R1.H3.R2.H2, with a second difference on adjacent intervals.

The two error budgets apply pointwise at all three sample points, so an
interval crossing the boundary at log t = 835 is covered. The largest
sample may be slightly beyond exp 1800. The short initial segment from
four million to 2^26 is certified directly below.
-/

namespace OMA.R_oeis_a237657_R1_H2_R1_H1_R1
open Real MeasureTheory

def H1 : Prop :=
  ∀ n : ℕ, 2^26 ≤ n → n < 2^46 →
    ∃ q : ℕ, q.Prime ∧ n < q ∧ 64 * (q-n) ≤ n

def H2 : Prop :=
  ∀ t : ℝ, (2:ℝ)^46 ≤ t → log t < 835 →
    (log t)^2 * |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤ t^2/70

def H3 : Prop :=
  ∀ t : ℝ, 0 < t → 835 ≤ log t → log t < 1801 →
    (log t)^2 * |(∫ u in (0:ℝ)..t, Chebyshev.psi u) - t^2/2| ≤ t^2*0.0155

theorem estimate (hm : H2) (hu : H3) {x y : ℝ} (hx : (2:ℝ)^46 ≤ x)
    (hl : 30 ≤ log x) (hlt : log x < 1800) (hy : x ≤ y)
    (hy2 : y ≤ x + x/(4*log x) + x/(4*log x)) :
    |(log x)^2 * ((∫ u in (0:ℝ)..y, Chebyshev.psi u) - y^2/2)| ≤ x^2*0.01555 := by
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans_le hy
  have hl0 : 0 < log x := by linarith
  have heq : log x * (x/(4*log x)) = x/4 := by field_simp
  have hh : 0 ≤ x/(4*log x) := by positivity
  have hs : y ≤ 1.017*x := by
    linarith only [hy2,heq,mul_le_mul_of_nonneg_right hl hh,hx0]
  have he := Real.log_le_log hx0 hy
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) he 2) (abs_nonneg _)).trans
  rcases lt_or_ge (log y) 835 with hb|hb
  · apply (hm y (hx.trans hy) hb).trans
    linarith only [pow_le_pow_left₀ hy0.le hs 2,sq_nonneg x]
  have hxy := Real.log_le_log hy0 (show y ≤ 2*x by linarith only [hx0,hs])
  rw [Real.log_mul (by norm_num) hx0.ne'] at hxy
  have hx' : 834 ≤ log x := by linarith only [hxy,hb,Real.log_two_lt_d9]
  have hs' : y ≤ 1.00061*x := by
    linarith only [hy2,heq,mul_le_mul_of_nonneg_right hx' hh,hx0]
  apply (hu y hy0 hb (by linarith only [hlt,hxy,Real.log_two_lt_d9])).trans
  linarith only [pow_le_pow_left₀ hy0.le hs' 2,sq_nonneg x]

theorem log_control {t : ℝ} (ht : 0 < t) (hl : 30 ≤ log t) :
    2000 * (log t)^2 ≤ √t := by
  have hb : (1800000:ℝ) ≤ exp 15 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 15
    rw [← exp_nat_mul] at hh
    norm_num at hh
    linarith
  have hc : log t/30 ≤ exp (log t/4 - 15/2) := by
    linarith [add_one_le_exp (log t/4 - 15/2)]
  have he := mul_le_mul hb (pow_le_pow_left₀ (by linarith) hc 2)
    (sq_nonneg _) (exp_pos _).le
  rw [← exp_nat_mul, ← exp_add, show 15 + (↑(2:ℕ):ℝ)*(log t/4 - 15/2) = log t/2 by norm_num; ring,
    exp_half,exp_log ht] at he
  linarith


theorem squeeze (mid : H2) (up : H3) {x : ℝ} (hx : (2:ℝ)^46 ≤ x)
    (hl : 30 ≤ log x) (hlt : log x < 1800) :
    Chebyshev.theta x < Chebyshev.theta (x+x/(2*log x)) := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < log x := by linarith
  let h := x / (4 * log x)
  have hh : 0 < h := by unfold h; positivity
  have he : log x*h = x/4 := by unfold h; field_simp
  have hs : x+h+h ≤ 1.017*x := by
    linarith only [he,mul_le_mul_of_nonneg_right hl hh.le,hx0]
  have ha := abs_le.mp (estimate mid up hx hl hlt (le_refl x) (show x ≤ x+h+h by linarith))
  have hb := abs_le.mp (estimate mid up hx hl hlt (show x ≤ x+h by linarith) (show x+h ≤ x+h+h by linarith))
  have hc := abs_le.mp (estimate mid up hx hl hlt (show x ≤ x+h+h by linarith) le_rfl)
  have hm := intervalIntegral.integral_mono_on
    (μ := volume) (f := fun _ => Chebyshev.psi x) (g := Chebyshev.psi)
    (show x ≤ x+h by linarith) intervalIntegrable_const
    Chebyshev.psi_mono.intervalIntegrable (fun _ h' => Chebyshev.psi_mono h'.1)
  have hn := intervalIntegral.integral_mono_on
    (μ := volume) (f := Chebyshev.psi) (g := fun _ => Chebyshev.psi (x+h+h))
    (show x+h ≤ x+h+h by linarith) Chebyshev.psi_mono.intervalIntegrable
    intervalIntegrable_const (fun _ h' => Chebyshev.psi_mono h'.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hm hn
  have hi (a : ℝ) : (∫ u in (0:ℝ)..a, Chebyshev.psi u) + (∫ u in a..a+h, Chebyshev.psi u) =
      (∫ u in (0:ℝ)..a+h, Chebyshev.psi u) :=
    intervalIntegral.integral_add_adjacent_intervals Chebyshev.psi_mono.intervalIntegrable
      Chebyshev.psi_mono.intervalIntegrable
  have hsec : (log x)^2 * h^2 - 4*x^2*0.01555 ≤
      (log x)^2 * h * (Chebyshev.psi (x+h+h) - Chebyshev.psi x) := by
    linarith only [ha.1,hb.2,hc.1,
      mul_le_mul_of_nonneg_left hm (sq_nonneg (log x)),
      mul_le_mul_of_nonneg_left hn (sq_nonneg (log x)),
      congrArg (fun t : ℝ => (log x)^2*t) (hi x),
      congrArg (fun t : ℝ => (log x)^2*t) (hi (x+h))]
  have hL : 0.0012*x ≤ log x * (Chebyshev.psi (x+h+h) - Chebyshev.psi x) := by
    apply (mul_le_mul_iff_right₀ hx0).mp
    linarith only [hsec,congrArg (fun t => t * log x * (Chebyshev.psi (x+h+h) - Chebyshev.psi x)) he,
      congrArg (fun t : ℝ => t^2) he, sq_nonneg x]
  have hlog := Real.log_le_log hx0 (show x ≤ x+h+h by linarith)
  have err (y : ℝ) (hy : 1 ≤ y) (hl' : 30 ≤ log y) :
      log y * (Chebyshev.psi y - Chebyshev.theta y) ≤ y / 1000 := by
    have e := mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hy) (show 0 ≤ log y by linarith)
    have hctrl := log_control (by linarith : 0 < y) hl'
    nlinarith only [e,mul_le_mul_of_nonneg_right hctrl (Real.sqrt_nonneg y),Real.sq_sqrt (by linarith : 0 ≤ y)]
  have hm' := mul_le_mul_of_nonneg_right hlog
    (sub_nonneg.mpr (Chebyshev.theta_le_psi (x+h+h)))
  rw [show x+x/(2*log x) = x+h+h by unfold h; ring]
  apply (mul_lt_mul_iff_right₀ hl0).mp
  linarith only [mul_le_mul_of_nonneg_left (Chebyshev.theta_le_psi x) hl0.le,
    hL,err (x+h+h) (by linarith) (hl.trans hlog),hm',hs,hx0]

theorem high (mid : H2) (up : H3) (n : ℕ) (hn : 2^46 ≤ n) (hlt : log n < 1800) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ (q : ℝ) ≤ n + (n : ℝ) / (2 * log n) := by
  let x : ℝ := n
  have hx : (2:ℝ)^46 ≤ x := by unfold x; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hl : 30 ≤ log x := by
    have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^46)
      (show (2:ℝ)^46 ≤ x from hx)
    rw [log_pow] at hh
    norm_num at hh
    linarith [log_two_gt_d9]
  have hl0 : 0 < log x := by linarith
  let h := x / (2 * log x)
  have hh : 0 < h := by unfold h; positivity
  have ht : Chebyshev.theta x < Chebyshev.theta (x+h) := squeeze mid up hx hl hlt
  by_contra! hno
  apply ht.not_ge
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  have heq : Nat.primesLE ⌊x+h⌋₊ = Nat.primesLE ⌊x⌋₊ := by
    ext q
    simp only [Nat.mem_primesLE,Nat.le_floor_iff (by positivity : 0 ≤ x+h),
      Nat.le_floor_iff hx0.le]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨?_,h2⟩
      by_contra! hh'
      exact (hno q h2 (by exact_mod_cast (show (n:ℝ) < q from hh'))).not_ge h1
    · exact fun hq => ⟨hq.1.trans (by linarith only [hh]),hq.2⟩
  rw [heq]

theorem fact_test (b d : ℕ) (_hl : d < b) (hu : b < (d+1)^2)
    (hg : b.Coprime d.factorial) (hb : 2 ≤ b) : b.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hb, ?_⟩
  intro i hi hs hd
  have hs' : b.sqrt < d + 1 := Nat.sqrt_lt'.2 hu
  have hh := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < i) (by omega : i ≤ d))
  rw [show b.gcd d.factorial = 1 from hg] at hh
  have := Nat.dvd_one.mp hh
  omega
theorem chain (xs : List ℕ) (n : ℕ) (hn : 4000000 ≤ n) :
    let step := fun (a b : ℕ) =>
      if a < b ∧ b < 8193^2 ∧ b.Coprime (Nat.factorial 8192) ∧
          38*(b-a) ≤ a then b else a
    n < xs.foldl step 4000000 →
    ∃ q : ℕ, q.Prime ∧ n < q ∧ 38 * (q-n) ≤ n := by
  intro step
  have aux : ∀ (ys : List ℕ) (a : ℕ), 4000000 ≤ a → a ≤ n →
      n < ys.foldl step a → ∃ q : ℕ, q.Prime ∧ n < q ∧ 38 * (q-n) ≤ n := by
    intro ys
    induction ys with
    | nil => intro a _ ha h; exact False.elim ((not_lt_of_ge ha) h)
    | cons b ys ih =>
      intro a ha han h
      rw [List.foldl_cons] at h
      unfold step at h
      split at h
      · rename_i ht
        obtain ⟨hab, hd, hg, hw⟩ := ht
        by_cases hbn : b ≤ n
        · exact ih b (by omega) hbn h
        · exact ⟨b, fact_test b 8192 (by omega) hd hg (by omega), by omega, by omega⟩
      · exact ih a ha han h
  exact aux xs 4000000 (le_refl _) hn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem finite_gap (n : ℕ) (hn : 4000000 ≤ n) (hu : n < 67108864) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ (q : ℝ) ≤ n + (n : ℝ) / (2 * log n) := by
  have hc : ∃ q : ℕ, q.Prime ∧ n < q ∧ 38 * (q-n) ≤ n := by
    apply chain [4105259, 4213277, 4324127, 4437913, 4554677, 4674529, 4797539, 4923769, 5053313, 5186287, 5322763, 5462827, 5606581, 5754113, 5905519, 6060911, 6220399, 6384071, 6552061, 6724477, 6901429, 7083017, 7269373, 7460669, 7656991, 7858483, 8065283, 8277509, 8495329, 8718887, 8948323, 9183803, 9425473, 9673511, 9928069, 10189327, 10457459, 10732649, 11015077, 11304941, 11602439, 11907743, 12221089, 12542657, 12872711, 13211437, 13559099, 13915907, 14282101, 14657933, 15043661, 15439511, 15845813, 16262801, 16690763, 17129989, 17580769, 18043393, 18518209, 19005523, 19505641, 20018941, 20545711, 21086381, 21641281, 22210777, 22795271, 23395123, 24010729, 24642557, 25291039, 25956571, 26639623, 27340661, 28060133, 28798541, 29556389, 30334181, 31132433, 31951691, 32792509, 33655451, 34541081, 35450039, 36382909, 37340353, 38322971, 39331447, 40366429, 41428697, 42518869, 43637773, 44786107, 45964627, 47174221, 48415637, 49689727, 50997347, 52339369, 53716709, 55130279, 56581067, 58070029, 59598139, 61166489, 62776127, 64428127, 66123599, 67118861] n hn
    dsimp only
    apply lt_of_lt_of_le hu
    decide +kernel
  obtain ⟨q,hq,hlt,hb⟩ := hc
  refine ⟨q,hq,hlt,?_⟩
  have h := Real.log_le_log (show (0:ℝ) < n by positivity)
    (show (n:ℝ) ≤ 2 ^ 26 by exact_mod_cast (show n ≤ 2 ^ 26 by omega))
  rw [Real.log_pow] at h
  norm_num at h
  have hl : 2 * log n ≤ 38 := by linarith [Real.log_two_lt_d9]
  have h0 := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have hq' : (n:ℝ) ≤ q := by exact_mod_cast hlt.le
  have hw : 38 * ((q:ℝ)-n) ≤ n := by
    rw [← Nat.cast_sub hlt.le]
    exact_mod_cast hb
  rw [← sub_le_iff_le_add',le_div_iff₀] <;> try positivity
  nlinarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hq')]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a237657_R1_H2_R1.H1 := by
  intro small mid up n hn hlt
  rcases lt_or_ge n (2^26) with h|h
  · exact finite_gap n hn h
  rcases lt_or_ge n (2^46) with h'|h'
  · obtain ⟨q,hq,hqn,hb⟩ := small n h h'
    refine ⟨q,hq,hqn,?_⟩
    have hc := Real.log_le_log (show (0:ℝ) < n by positivity)
      (show (n:ℝ) ≤ 2^46 by exact_mod_cast h'.le)
    rw [Real.log_pow] at hc
    norm_num at hc
    have hl : 2 * log n ≤ 64 := by linarith [Real.log_two_lt_d9]
    have h0 := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
    have hq' : (n:ℝ) ≤ q := by exact_mod_cast hqn.le
    have hw : 64 * ((q:ℝ)-n) ≤ n := by
      rw [← Nat.cast_sub hqn.le]
      exact_mod_cast hb
    rw [← sub_le_iff_le_add',le_div_iff₀] <;> try positivity
    nlinarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hq')]
  · exact high mid up n h' hlt

end OMA.R_oeis_a237657_R1_H2_R1_H1_R1
