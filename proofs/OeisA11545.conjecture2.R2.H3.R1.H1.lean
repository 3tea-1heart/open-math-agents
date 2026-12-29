import OMAReductions.R_OeisA11545_conjecture2_R2_H3_R1

-- Credit: @bdolan02
-- Finite split by @walterreade, Left to Solve receipt 146453.
-- Finite denominator bound for the decimal collision problem (OEIS A011545).
-- The convergent condition is unnecessary on this interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a5c2eabc13cc25bbe5a96b7471fa774d4da0c4f/reductions/OeisA11545.conjecture2.R1.lean
-- Adapted from @Deldor14's atan_bounds, rational_atan, pi_interval and
-- first_cases, with 310 digits and a 300-case certificate. The last step
-- turns the gap to the next integer into a bound for any numerator.
-- Reduction R2 by @perturbedmuffin. See https://oeis.org/A011545.

namespace DecimalUpperGap
open Real Finset Filter
open scoped Topology

private theorem atan_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (∑ i ∈ range (2*k), (-1:ℝ)^i * (x^(2*i+1) / (2*i+1))) ≤ arctan x ∧
    arctan x ≤ ∑ i ∈ range (2*k+1), (-1:ℝ)^i * (x^(2*i+1) / (2*i+1)) := by
  let f (i : ℕ) := x^(2*i+1) / (2*i+1 : ℝ)
  have hanti : Antitone f := by
    intro i j hij
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx1.le (by omega)) (by positivity)
      (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hsum := (Real.hasSum_arctan (x:=x) (by simp [Real.norm_eq_abs,abs_of_nonneg hx,hx1])).tendsto_sum_nat
  have hlim : Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * f i) atTop (𝓝 (arctan x)) := by
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_div_assoc] using hsum
  exact ⟨hanti.alternating_series_le_tendsto hlim k, hanti.tendsto_le_alternating_series hlim k⟩

private theorem rational_atan (x : ℚ) (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    ((∑ i ∈ range (2*k), (-1:ℚ)^i * (x^(2*i+1) / (2*i+1)) : ℚ) : ℝ) ≤ arctan x ∧
    arctan x ≤ ((∑ i ∈ range (2*k+1), (-1:ℚ)^i * (x^(2*i+1) / (2*i+1)) : ℚ) : ℝ) := by
  push_cast
  exact atan_bounds (by exact_mod_cast hx) (by exact_mod_cast hx1) k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem pi_interval : (((31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870066 / 10^310) : ℚ) : ℝ) ≤ π ∧ π ≤ (((31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870067 / 10^310) : ℚ) : ℝ) := by
  let s (x : ℚ) (t : ℕ) : ℚ := ∑ i ∈ range t, (-1:ℚ)^i * (x^(2*i+1) / (2*i+1))
  have h5 := rational_atan (1/5) (by norm_num) (by norm_num) 116
  have h239 := rational_atan (1/239) (by norm_num) (by norm_num) 35
  change (s (1/5) 232 : ℝ) ≤ _ ∧ _ ≤ (s (1/5) 233 : ℝ) at h5
  change (s (1/239) 70 : ℝ) ≤ _ ∧ _ ≤ (s (1/239) 71 : ℝ) at h239
  have bot : ((31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870066 / 10^310) : ℚ) ≤ 16*s (1/5) 232-4*s (1/239) 71 := by decide +kernel
  have top : 16*s (1/5) 233-4*s (1/239) 70 ≤ ((31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870067 / 10^310) : ℚ) := by decide +kernel
  have bot' : (((31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870066 / 10^310) : ℚ):ℝ) ≤ ((16*s (1/5) 232-4*s (1/239) 71 : ℚ):ℝ) := Rat.cast_le.mpr bot
  have top' : ((16*s (1/5) 233-4*s (1/239) 70 : ℚ):ℝ) ≤ (((31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870067 / 10^310) : ℚ):ℝ) := Rat.cast_le.mpr top
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat] at bot' top'
  have mach := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div] at h5 h239
  constructor <;> linarith only [h5.1,h5.2,h239.1,h239.2,mach,bot',top']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem gap (n : ℕ) (hn : n ≤ 300) (hn' : 0 < n)
    (k : ℤ) (hk : π * (10:ℝ)^n < k) :
    π * (10:ℝ)^n + 2/(10:ℝ)^n ≤ (k:ℝ) := by
  cases n with
  | zero => omega
  | succ t =>
    let L : ℚ := 31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870066 / 10^310
    let U : ℚ := 31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679821480865132823066470938446095505822317253594081284811174502841027019385211055596446229489549303819644288109756659334461284756482337867831652712019091456485669234603486104543266482133936072602491412737245870067 / 10^310
    let M : ℚ := 10^(t+1)
    have cert : ∀ s : Fin 300, let m : ℚ := 10^(s.val+1);
        U*m+2/m ≤ (⌊L*m⌋:ℚ)+1 := by decide +kernel
    have bot : (L : ℝ) ≤ π := pi_interval.1
    have top : π ≤ (U : ℝ) := pi_interval.2
    have con : U*M+2/M ≤ (⌊L*M⌋:ℚ)+1 := cert ⟨t,by omega⟩
    have con' : (U:ℝ)*(M:ℝ)+2/(M:ℝ) ≤ (⌊L*M⌋:ℝ)+1 := by exact_mod_cast con
    have leL : (⌊L*M⌋:ℝ) ≤ (L:ℝ)*(M:ℝ) := by exact_mod_cast Int.floor_le (L*M)
    have hpow : (M:ℝ) = (10:ℝ)^(t+1) := by simp [M]
    have hm : 0 < (M:ℝ) := by rw [hpow]; positivity
    have lo : (⌊L*M⌋:ℝ) < (k:ℝ) :=
      leL.trans_lt ((mul_le_mul_of_nonneg_right bot hm.le).trans_lt (by rwa [hpow]))
    have ilo : ⌊L*M⌋ < k := by exact_mod_cast lo
    have nxt : (⌊L*M⌋:ℝ) + 1 ≤ (k:ℝ) := by
      exact_mod_cast (show ⌊L*M⌋ + 1 ≤ k from ilo)
    rw [← hpow]
    exact (add_le_add (mul_le_mul_of_nonneg_right top hm.le) le_rfl).trans (con'.trans nxt)

end DecimalUpperGap

open Real DecimalUpperGap in
theorem OMA.solution : OMA.R_OeisA11545_conjecture2_R2_H3_R1.H1 := by
  intro n hmax r hpos hd _ hgt
  have hpow : 0 < (10 : ℝ)^n := by positivity
  have hr : (r : ℝ) = (r.num : ℝ)/(10:ℝ)^n := by
    rw [Rat.cast_def, hd, Nat.cast_pow, Nat.cast_ofNat]
  rw [hr] at hgt ⊢
  have hg := gap n hmax hpos r.num ((lt_div_iff₀ hpow).mp hgt)
  rw [le_sub_iff_add_le, le_div_iff₀ hpow]
  apply le_trans _ hg
  generalize (10:ℝ)^n = m at hpow ⊢
  field_simp
  linarith
