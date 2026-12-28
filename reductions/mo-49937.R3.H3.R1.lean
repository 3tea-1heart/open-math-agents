import OMAReductions.R_mo_49937_R3

-- Reduction mo-49937.R3.H3.R1 of step mo-49937.R3.H3
-- Credit: @qtyan0721, with OpenAI Codex (GPT-6).
-- The analytic inputs are independent. The first is a bounded-height
-- consequence of OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine.
-- The second uses the ordinary first integral explicit formula and
-- the real logarithmic derivative (Grenié--Molteni arXiv:1312.4463v4,
-- (2.6), Lemma 2.2 and section 4). No sharp or smoothed PNT is assumed.

namespace OMA.R_mo_49937_R3_H3_R1
open scoped NumberField Classical
open Real Finset MeasureTheory

/-- Only a rectangle is needed. Neither critical-line equality nor
a bound on the real parts at arbitrarily large height is required. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ 24 →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 →
        |s.im| ≤ 1000000 * (log ((NumberField.discr K).natAbs : ℝ) + 1000) →
          1/4 ≤ s.re ∧ s.re ≤ 3/4

/-- An explicit formula with no zero location assumption. In the usual
formula the zeros are repeated with multiplicity, r is the number of real
places, and the two affine constants absorb the residues and the choice
of lower integration limit. The positive sum is a real-axis estimate. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ 24 →
    ∀ g : ℂ → ℂ, Differentiable ℂ g → g 1 ≠ 0 →
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) →
    let P := fun t : ℝ =>
      ∑ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime,
        ∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K),
          (⌊log t / log (Ideal.absNorm Q : ℝ)⌋₊ : ℝ) * log (Ideal.absNorm Q : ℝ)
    ∃ (z : ℕ → ℂ) (a b r : ℝ), 0 ≤ r ∧ r ≤ 24 ∧
      (∀ j, 0 < (z j).re ∧ (z j).re < 1 ∧ g (z j) = 0) ∧
      (∀ s : ℝ, 2 ≤ s → ∃ m : ℝ,
        HasSum (fun j => (s - (z j).re) / ((s - (z j).re)^2 + (z j).im^2)) m ∧
        2*m ≤ log ((NumberField.discr K).natAbs : ℝ) + 3 + 24*log s) ∧
      ∀ x : ℝ, 3/2 ≤ x → ∃ Z : ℝ,
        HasSum (fun j => ((x:ℂ) ^ (z j + 1) / (z j * (z j + 1))).re) Z ∧
        (∫ t in (3/2 : ℝ)..x, P t) =
          x^2/2 + a*x + b - Z + x*log x
            - (Module.finrank ℚ K : ℝ)/2 * ((x-1)*log (x-1))
            - r/2 * ((x+1)*log (x+1))

lemma weight_pos {s : ℝ} (hs : 2 ≤ s) {z : ℂ} (hz : z.re < 1) :
    0 < (s-z.re) / ((s-z.re)^2 + z.im^2) := by
  have : 0 < s-z.re := by linarith
  positivity

lemma den_bound (z : ℂ) (h : 0 < z.re) :
    z.re^2 + z.im^2 ≤ ‖z‖ * ‖z+1‖ := by
  have ha := Complex.sq_norm_sub_sq_re z
  have hb := Complex.sq_norm_sub_sq_re (z+1)
  rw [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at hb
  have he : ‖z‖ ≤ ‖z+1‖ := by nlinarith [norm_nonneg (z+1)]
  nlinarith [mul_le_mul_of_nonneg_left he (norm_nonneg z)]

lemma low_den (z : ℂ) (hl : 1/4 ≤ z.re) (hu : z.re < 1) :
    1 / (‖z‖ * ‖z+1‖) ≤ 64 * ((2-z.re) / ((2-z.re)^2 + z.im^2)) := by
  have hp : 0 < z.re := by linarith
  have hq : 0 < 2 - z.re := by linarith
  have hn := den_bound z hp
  have hd : 0 < ‖z‖ * ‖z+1‖ := lt_of_lt_of_le (by positivity) hn
  rw [← mul_div_assoc, div_le_div_iff₀ hd (by positivity)]
  have ha := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2-z.re by linarith) hd.le
  nlinarith [sq_nonneg z.im]

lemma high_den (z : ℂ) (hl : 0 < z.re) (hu : z.re < 1) {T : ℝ} (ht : 2 ≤ T)
    (h : T ≤ |z.im|) :
    1 / (‖z‖ * ‖z+1‖) ≤ 4 / T * ((T-z.re) / ((T-z.re)^2 + z.im^2)) := by
  have ht0 : 0 < T := by linarith
  have hq : 0 < T - z.re := by linarith
  have hn := den_bound z hl
  have hd : 0 < ‖z‖ * ‖z+1‖ := lt_of_lt_of_le (by positivity) hn
  have hi : (T-z.re)^2 ≤ z.im^2 := by
    have hi' := pow_le_pow_left₀ hq.le (show T-z.re ≤ |z.im| by linarith) 2
    simpa only [sq_abs] using hi'
  rw [div_mul_div_comm, div_le_div_iff₀ hd (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left
    (show (T-z.re)^2 + z.im^2 ≤ 2*(‖z‖ * ‖z+1‖) by nlinarith [sq_nonneg z.re]) ht0.le
  have h2 := mul_le_mul_of_nonneg_right (show 2*T ≤ 4*(T-z.re) by linarith) hd.le
  linarith only [h1,h2]

lemma height_log {d : ℝ} (hd : 1000 ≤ d) :
    log (1000000*d) ≤ 32+d/256 := by
  have hd0 : 0 < d := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hd0 (by norm_num : (0:ℝ) < 256))
  rw [log_div hd0.ne' (by norm_num)] at hl
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hu := log_le_log (by norm_num : (0:ℝ) < 1000000)
    (by norm_num : (1000000:ℝ) ≤ 2^24)
  rw [log_pow] at hu
  rw [show (256:ℝ) = 2^8 by norm_num,log_pow] at hl
  rw [log_mul (by norm_num) hd0.ne']
  norm_num at hl hu
  linarith

lemma mass_cap {d s m : ℝ} (hd : 1000 ≤ d) (hs : 2 ≤ s) (hs' : s ≤ 1000000*d)
    (h : 2*m ≤ d - 1000 + 3 + 24*log s) : m ≤ d := by
  have ht := (log_le_log (by linarith : 0 < s) hs').trans (height_log hd)
  linarith

lemma eighth {y : ℝ} (hy : 10^64 ≤ y) :
    ∃ v : ℝ, 10^8 ≤ v ∧ y = v^8 ∧ log y ≤ v/500 := by
  have h0 : 0 < y := by linarith
  let v := y ^ (1/8 : ℝ)
  have hv : 0 < v := Real.rpow_pos_of_pos h0 _
  have he : y = v^8 := by
    dsimp [v]
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  have hm : 10^8 ≤ v := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hv.le (by decide : (8:ℕ) ≠ 0)
    rw [← he] at hh
    norm_num at hh hy
    exact (not_lt.mpr hy) hh
  refine ⟨v,hm,he,?_⟩
  have ht := log_le_sub_one_of_pos (div_pos hv (by norm_num : (0:ℝ) < 10000))
  rw [log_div hv.ne' (by norm_num)] at ht
  rw [he,log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000)]

lemma low_pow {x v β : ℝ} (hx : 3/2 ≤ x) (hv : 10^8 ≤ v) (hx' : x ≤ 2*v^8)
    (hb : β ≤ 3/4) : x ^ (β+1) ≤ x * (2*v^6) := by
  have hx1 : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have hv0 : 0 < v := by linarith
  rw [Real.rpow_add hp,Real.rpow_one,mul_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine (Real.rpow_le_rpow_of_exponent_le hx1 hb).trans ?_
  refine (Real.rpow_le_rpow hp.le hx' (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hv0.le]
  have ha : (2:ℝ)^(3/4:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (3/4:ℝ) ≤ 1)
  rw [show (↑(8:ℕ):ℝ)*(3/4) = ↑(6:ℕ) by norm_num,Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

set_option maxHeartbeats 900000 in
lemma one_zero {x v T : ℝ} (hx : 3/2 ≤ x) (hv : 10^8 ≤ v) (hx' : x ≤ 2*v^8)
    (ht : 2 ≤ T) (z : ℂ) (hl : 0 < z.re) (hu : z.re < 1)
    (h : |z.im| ≤ T → 1/4 ≤ z.re ∧ z.re ≤ 3/4) :
    |((x : ℂ)^(z+1)/(z*(z+1))).re| ≤
      (x*(2*v^6)*64) * ((2-z.re) / ((2-z.re)^2+z.im^2)) +
      (x^2*(4/T)) * ((T-z.re) / ((T-z.re)^2+z.im^2)) := by
  have hp : 0 < x := by linarith
  have ht0 : 0 < T := by linarith
  have hv0 : 0 < v := by linarith
  have h2 := weight_pos (by norm_num : (2:ℝ) ≤ 2) hu
  have hT := weight_pos ht hu
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.add_re,Complex.one_re,
    div_eq_mul_one_div]
  by_cases hh : |z.im| ≤ T
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_assoc (x*(2*v^6)) 64]
    exact mul_le_mul (low_pow hx hv hx' (h hh).2) (low_den z (h hh).1 hu)
      (by positivity) (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc (x^2) (4/T)]
    have he : x ^ (z.re + 1) ≤ x^2 := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      norm_num
      linarith
    exact mul_le_mul he (high_den z hl hu ht (le_of_not_ge hh))
      (by positivity) (by positivity)

lemma sum_absolute {f F : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hF : HasSum F b) (h : ∀ i, |f i| ≤ F i) : |a| ≤ b := by
  have h1 := hasSum_le (fun i => (abs_le.mp (h i)).2) hf hF
  have h2 := hasSum_le (fun i => (abs_le.mp (h i)).1) hF.neg hf
  exact abs_le.mpr ⟨h2,h1⟩


set_option maxHeartbeats 1200000 in
lemma zeros {x v d T : ℝ} (hx : 3/2 ≤ x) (hv : 10^8 ≤ v) (hx' : x ≤ 2*v^8)
    (hd : 1000 ≤ d) (hd' : d ≤ v) (he : T = 1000000*d)
    (z : ℕ → ℂ) (hz : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hband : ∀ i, |(z i).im| ≤ T → 1/4 ≤ (z i).re ∧ (z i).re ≤ 3/4)
    (hm : ∀ s : ℝ, 2 ≤ s → ∃ m : ℝ,
        HasSum (fun j => (s - (z j).re) / ((s - (z j).re)^2 + (z j).im^2)) m ∧
        2*m ≤ (d-1000) + 3 + 24*log s)
    {Z : ℝ} (hZ : HasSum (fun j => ((x:ℂ) ^ (z j + 1) / (z j * (z j + 1))).re) Z) :
    |Z| ≤ 128*x*v^7 + 8/1000000*x*v^8 := by
  have ht : 2 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hv0 : 0 < v := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨m,hm1,hm2⟩ := hm 2 le_rfl
  obtain ⟨n,hn1,hn2⟩ := hm T ht
  have hm' := (mass_cap hd le_rfl (by linarith) hm2).trans hd'
  have hn' := mass_cap hd ht he.le hn2
  have hsum := (hm1.mul_left (x*(2*v^6)*64)).add (hn1.mul_left (x^2*(4/T)))
  apply (sum_absolute hZ hsum
    (fun j => one_zero hx hv hx' ht (z j) (hz j).1 (hz j).2 (hband j))).trans
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ x*(2*v^6)*64)).trans
    exact le_of_eq (by ring)
  · apply (mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ x^2*(4/T))).trans
    have hratio : 4/T*d = 4/1000000 := by
      rw [div_mul_eq_mul_div,div_eq_div_iff ht0.ne' (by norm_num)]
      linarith
    rw [mul_assoc,hratio]
    linarith only [mul_le_mul_of_nonneg_left hx' hx0.le]

lemma log_cap {v u : ℝ} (hv : 10^8 ≤ v) (hl : log (v^8) ≤ v/500)
    (hu : 1/2 ≤ u) (hu' : u ≤ 3*v^8) : |log u| ≤ v := by
  have h0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hi : u⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h0]; linarith
  have ha := (log_le_log (inv_pos.mpr h0) hi).trans
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
  rw [log_inv] at ha
  have hb := log_le_log h0 hu'
  rw [log_mul (by norm_num) (by positivity)] at hb
  rw [abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

lemma arch_piece {v x u c : ℝ} (hv : 10^8 ≤ v) (hl : log (v^8) ≤ v/500)
    (hx : 3/2 ≤ x) (hx' : x ≤ 2*v^8) (hu : x-1 ≤ u) (hu' : u ≤ x+1)
    (hc : 0 ≤ c) (hc' : c ≤ 12) : |c*(u*log u)| ≤ 24*x*v := by
  have hx0 : 0 < x := by linarith
  have hv0 : 0 < v := by linarith
  have h1 : 1 ≤ v^8 := one_le_pow₀ (by linarith)
  have hp : 0 ≤ u := by linarith
  have hm := log_cap hv hl (show 1/2 ≤ u by linarith) (by linarith)
  rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hp]
  have h2 := mul_le_mul (show u ≤ 2*x by linarith) hm (abs_nonneg _) (by positivity)
  apply (mul_le_mul hc' h2 (by positivity) (by norm_num)).trans
  exact le_of_eq (by ring)

set_option maxHeartbeats 900000 in
lemma smoothed {v x z a b n r S : ℝ} (hv : 10^8 ≤ v) (hl : log (v^8) ≤ v/500)
    (hx : 3/2 ≤ x) (hx' : x ≤ 2*v^8)
    (hn : 0 ≤ n) (hn' : n ≤ 24) (hr : 0 ≤ r) (hr' : r ≤ 24)
    (hz : |z| ≤ 128*x*v^7 + 8/1000000*x*v^8)
    (h : S = x^2/2 + a*x + b - z + x*log x
            - n/2 * ((x-1)*log (x-1)) - r/2 * ((x+1)*log (x+1))) :
    |S - (x^2/2 + a*x + b)| ≤ x*v^8/50000 := by
  have ha := arch_piece (u:=x) (c:=1) hv hl hx hx' (by linarith) (by linarith)
    (by norm_num) (by norm_num)
  have hb := arch_piece (u:=x-1) (c:=n/2) hv hl hx hx' le_rfl (by linarith)
    (by linarith) (by linarith)
  have hc := arch_piece (u:=x+1) (c:=r/2) hv hl hx hx' (by linarith) le_rfl
    (by linarith) (by linarith)
  have hv0 : 0 < v := by linarith
  have hx0 : 0 < x := by linarith
  have h7 : v ≤ v^7 := le_self_pow₀ (by linarith) (by decide)
  have hm := mul_le_mul_of_nonneg_left h7 hx0.le
  have hp := mul_le_mul_of_nonneg_left hv (show 0 ≤ x*v^7 by positivity)
  rw [abs_le] at ha hb hc hz ⊢
  constructor <;> linarith only [h,ha,hb,hc,hz,hm,hp,show 0 ≤ x*v^7 by positivity]


lemma monotone_count (K : Type) [Field K] [NumberField K] (P : ℝ → ℝ)
    (hp : ∀ t, P t =
      ∑ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime,
        ∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K),
          (⌊log t / log (Ideal.absNorm Q : ℝ)⌋₊ : ℝ) * log (Ideal.absNorm Q : ℝ)) :
    MonotoneOn P (Set.Ici (3/2)) ∧ (∀ t, 3/2 ≤ t → t < 2 → P t = 0) := by
  constructor
  · intro s hs t _ hst
    change 3/2 ≤ s at hs
    have he : (range (⌊s⌋₊+1)).filter Nat.Prime ⊆ (range (⌊t⌋₊+1)).filter Nat.Prime :=
      filter_subset_filter _ (range_mono (Nat.add_le_add_right (Nat.floor_mono hst) _))
    rw [hp s,hp t]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun p _ _ =>
      sum_nonneg fun Q _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
    apply sum_le_sum
    intro p _
    apply sum_le_sum
    intro Q _
    have hq := log_natCast_nonneg (Ideal.absNorm Q)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.floor_mono
      (div_le_div_of_nonneg_right (log_le_log (by linarith) hst) hq))) hq
  · intro t ht ht'
    have hh : ⌊t⌋₊ < 2 := (Nat.floor_lt (by linarith : 0 ≤ t)).mpr (by norm_num; exact ht')
    rw [hp]
    apply sum_eq_zero
    intro p h
    obtain ⟨hi,hpr⟩ := mem_filter.mp h
    have h2 := hpr.two_le
    rw [mem_range] at hi
    omega

lemma integrate_mono {P : ℝ → ℝ} (hp : MonotoneOn P (Set.Ici (3/2)))
    {x y : ℝ} (hx : 3/2 ≤ x) (hy : x ≤ y) :
    (y-x)*P x ≤ (∫ t in (3/2:ℝ)..y, P t) - (∫ t in (3/2:ℝ)..x, P t) ∧
    (∫ t in (3/2:ℝ)..y, P t) - (∫ t in (3/2:ℝ)..x, P t) ≤ (y-x)*P y := by
  have hab {a b : ℝ} (ha : 3/2 ≤ a) (hb : a ≤ b) :
      IntervalIntegrable P volume a b := by
    apply MonotoneOn.intervalIntegrable
    apply hp.mono
    rw [Set.uIcc_of_le hb]
    exact fun _ ht => ha.trans ht.1
  have hi := hab hx hy
  have he := intervalIntegral.integral_add_adjacent_intervals (hab le_rfl hx) hi
  rw [← he,add_sub_cancel_left]
  have h1 := intervalIntegral.integral_mono_on hy
    (intervalIntegrable_const (c:=P x)) hi (fun t h => hp hx (hx.trans h.1) h.1)
  have h2 := intervalIntegral.integral_mono_on hy hi
    (intervalIntegrable_const (c:=P y)) (fun t h => hp (hx.trans h.1) (hx.trans hy) h.2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using And.intro h1 h2

lemma anchor {P : ℝ → ℝ} (h : ∀ t, 3/2 ≤ t → t < 2 → P t = 0) :
    (∫ t in (3/2:ℝ)..(2:ℝ), P t) = 0 := by
  calc
    _ = ∫ _ in (3/2:ℝ)..(2:ℝ), (0:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun t ht => h t ht.1.le ht.2)
    _ = 0 := by simp

/- Two values of the primitive determine its affine ambiguity up to a
small error. This avoids any separate input on the regular parts at 0 or -1. -/
set_option maxHeartbeats 900000 in
lemma recover {P : ℝ → ℝ} (hp : MonotoneOn P (Set.Ici (3/2)))
    (hp' : ∀ t, 3/2 ≤ t → t < 2 → P t = 0) {y a b : ℝ} (hy : 10^64 ≤ y)
    (h : ∀ x : ℝ, 3/2 ≤ x → x ≤ 2*y →
      |(∫ t in (3/2:ℝ)..x, P t) - (x^2/2 + a*x+b)| ≤ x*y/50000) :
    49*y ≤ 50*P y ∧ 50*P y ≤ 51*y := by
  have h0 : 0 < y := by linarith
  have h1 := abs_le.mp (h (3/2) le_rfl (by linarith))
  have h2 := abs_le.mp (h 2 (by norm_num) (by linarith))
  rw [intervalIntegral.integral_same] at h1
  rw [anchor hp'] at h2
  have ha : -y/1000 ≤ a ∧ a ≤ y/1000 := by constructor <;> linarith
  have ha' := mul_le_mul_of_nonneg_right ha.1 h0.le
  have ha'' := mul_le_mul_of_nonneg_right ha.2 h0.le
  have hc := abs_le.mp (h y (by linarith) (by linarith))
  have hl := abs_le.mp (h (49*y/50) (by linarith) (by linarith))
  have hr := abs_le.mp (h (51*y/50) (by linarith) (by linarith))
  have hd := (integrate_mono hp (x:=49*y/50) (y:=y) (by linarith) (by linarith)).2
  have hu := (integrate_mono hp (x:=y) (y:=51*y/50) (by linarith) (by linarith)).1
  constructor
  · apply le_of_mul_le_mul_left _ h0
    linarith only [hd,hl,hc,ha',sq_nonneg y]
  · apply le_of_mul_le_mul_left _ h0
    linarith only [hu,hr,hc,ha'',sq_nonneg y]


set_option maxHeartbeats 1100000 in
lemma field_bound (h₁ : H1) (h₂ : H2) (K : Type) [Field K] [NumberField K]
    (hn : Module.finrank ℚ K ≤ 24) {y : ℝ} (hy : 10^64 ≤ y)
    (hD : ((NumberField.discr K).natAbs : ℝ) ≤ y^192) :
    let P := fun t : ℝ =>
      ∑ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime,
        ∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K),
          (⌊log t / log (Ideal.absNorm Q : ℝ)⌋₊ : ℝ) * log (Ideal.absNorm Q : ℝ)
    49*y ≤ 50*P y ∧ 50*P y ≤ 51*y := by
  intro P
  obtain ⟨g,hg,hg1,hge,hstrip⟩ := h₁ K hn
  obtain ⟨z,a,b,r,hr,hr',hz,hm,hf⟩ := h₂ K hn g hg hg1 hge
  obtain ⟨hp,hp'⟩ := monotone_count K P (fun _ => rfl)
  apply recover (a:=a) (b:=b) hp hp' hy
  intro x hx hx'
  obtain ⟨v,hv,hyv,hlog⟩ := eighth hy
  let d := log ((NumberField.discr K).natAbs : ℝ) + 1000
  have hD1 : 1 ≤ ((NumberField.discr K).natAbs : ℝ) := by
    exact_mod_cast (show 1 ≤ (NumberField.discr K).natAbs from
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hd : 1000 ≤ d := by unfold d; linarith [log_nonneg hD1]
  have hdl := log_le_log (by linarith : 0 < ((NumberField.discr K).natAbs : ℝ)) hD
  rw [log_pow] at hdl
  rw [show (↑(192:ℕ):ℝ) = 192 by norm_num] at hdl
  have hd' : d ≤ v := by unfold d; linarith
  have hb (i : ℕ) := hstrip (z i) (hz i).1 (hz i).2.1 (hz i).2.2
  obtain ⟨Z,hZ,hval⟩ := hf x hx
  rw [hyv] at hlog hx' ⊢
  have hn' : (Module.finrank ℚ K : ℝ) ≤ 24 := by exact_mod_cast hn
  refine smoothed (a:=a) (b:=b) (z:=Z) hv hlog hx hx' (Nat.cast_nonneg _) hn' hr hr' ?_ hval
  refine zeros hx hv hx' hd hd' rfl z (fun i => ⟨(hz i).1,(hz i).2.1⟩) hb ?_ hZ
  intro s hs
  obtain ⟨m,h1,h2⟩ := hm s hs
  exact ⟨m,h1,by unfold d; linarith⟩

theorem main : H1 → H2 → OMA.R_mo_49937_R3.H3 := by
  intro h₁ h₂
  refine ⟨10^64,?_⟩
  intro y hy L fL nL _ hn hd K
  have hdeg : Module.finrank ℚ K ≤ 24 := by
    refine le_trans ?_ hn
    rw [← Module.finrank_mul_finrank ℚ K L]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hdis : (NumberField.discr K).natAbs ≤ (NumberField.discr L).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
      (Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr K L))
  exact field_bound h₁ h₂ K hdeg hy ((Nat.cast_le.mpr hdis).trans hd)

end OMA.R_mo_49937_R3_H3_R1

