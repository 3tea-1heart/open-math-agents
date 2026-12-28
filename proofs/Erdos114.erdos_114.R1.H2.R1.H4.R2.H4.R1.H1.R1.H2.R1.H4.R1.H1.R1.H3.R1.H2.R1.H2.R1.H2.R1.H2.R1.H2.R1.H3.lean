import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped ENNReal Topology
namespace EHP
def realBetaIntegral (s t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)

theorem beta_kernel_ofReal (s t x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1) =
      ((x ^ (s - 1) * (1 - x) ^ (t - 1) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.1,
    ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_mul]

theorem realBetaIntegral_convergent (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IntervalIntegrable (fun x : ℝ => x ^ (s - 1) * (1 - x) ^ (t - 1)) volume 0 1 := by
  have H := Complex.betaIntegral_convergent (u := (s : ℂ)) (v := (t : ℂ)) hs ht
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply H.1.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [beta_kernel_ofReal s t x ⟨hx.1.le, hx.2⟩]
  rfl

theorem realBetaIntegral_complex (s t : ℝ) :
    Complex.betaIntegral (s : ℂ) (t : ℂ) = (realBetaIntegral s t : ℂ) := by
  rw [realBetaIntegral, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  exact intervalIntegral.integral_congr fun x hx =>
    beta_kernel_ofReal s t x (by simpa only [uIcc_of_le zero_le_one] using hx)

theorem realBetaIntegral_eq_gamma (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    realBetaIntegral s t = Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  apply Complex.ofReal_injective
  rw [← realBetaIntegral_complex, Complex.betaIntegral_eq_Gamma_mul_div _ _ hs ht]
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal]

theorem realBetaIntegral_pos (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    0 < realBetaIntegral s t := by
  rw [realBetaIntegral_eq_gamma s t hs ht]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))
    (Real.Gamma_pos_of_pos (add_pos hs ht))


def mobiusUniversalBound (n : ℕ) : ℝ :=
  2 * Real.pi - 2 * Real.pi *
    (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2)


theorem negative_gamma_ratio_beta (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    -Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 - x) / 2) ((1 - x) / 2)) := by
  have hb : 0 < (1 - x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos hb).ne'
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  have hgn : Real.Gamma (-x) ≠ 0 := by
    have hp := Real.Gamma_pos_of_pos (show 0 < -x + 1 by linarith)
    rw [hrec] at hp
    exact (mul_ne_zero_iff.mp hp.ne').2
  rw [realBetaIntegral_eq_gamma _ _ hb hb,
    show (1 - x) / 2 + (1 - x) / 2 = -x + 1 by ring, hrec]
  field_simp


theorem mobiusUniversalBound_beta (n : ℕ) (hn : 2 ≤ n) :
    mobiusUniversalBound n = 2 * Real.pi + 2 * Real.pi * (n : ℝ) /
      realBetaIntegral ((1 - (n : ℝ)⁻¹) / 2) ((1 - (n : ℝ)⁻¹) / 2) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hnR
  have H := negative_gamma_ratio_beta _ hx hx1
  unfold mobiusUniversalBound
  calc
    _ = 2 * Real.pi + 2 * Real.pi *
        (-Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2) := by ring
    _ = _ := by rw [H]; simp only [one_div, mul_inv_rev, inv_inv]; ring


theorem pi_le_beta_diagonal (b : ℝ) (hb : 0< b) (hb₁ : b≤ 1/2) :
    Real.pi ≤ realBetaIntegral b b := by
  have hbase : realBetaIntegral (1/2) (1/2) = Real.pi := by
    rw [realBetaIntegral_eq_gamma _ _ (by norm_num) (by norm_num),
      show (1/2:ℝ)+1/2=1 by norm_num, Real.Gamma_one, div_one,
      Real.Gamma_one_half_eq, ← sq, Real.sq_sqrt Real.pi_pos.le]
  rw [← hbase]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (realBetaIntegral_convergent _ _ (by norm_num) (by norm_num))
    (realBetaIntegral_convergent _ _ hb hb)
  intro u hu
  have hn : 0< 1-u := sub_pos.mpr hu.2
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hn (by linarith [hu.1]) (by linarith))
    (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hu.1.le _)

theorem mobius_energy_eq_beta (n : ℕ) (hn : 2≤ n) :
    mobiusUniversalBound n/(2*Real.pi)-1 =
      (n:ℝ)/realBetaIntegral ((1-(n:ℝ)⁻¹)/2) ((1-(n:ℝ)⁻¹)/2) := by
  rw [mobiusUniversalBound_beta n hn]
  field_simp [Real.pi_ne_zero]
  ring

theorem mobius_energy_bounds (n : ℕ) (hn : 2≤ n) :
    0 ≤ mobiusUniversalBound n/(2*Real.pi)-1 ∧
      mobiusUniversalBound n/(2*Real.pi)-1 ≤ (n:ℝ)/Real.pi := by
  have hnR : (1:ℝ)< n := by exact_mod_cast (show 1< n by omega)
  have hx := (inv_lt_one₀ (by linarith : 0< (n:ℝ))).mpr hnR
  have hx₀ := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)
  have hb := pi_le_beta_diagonal ((1-(n:ℝ)⁻¹)/2) (by linarith) (by linarith)
  rw [mobius_energy_eq_beta n hn]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Real.pi_pos.le.trans hb),
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) Real.pi_pos hb⟩

theorem mobiusUniversalBound_le_two_pi_add (n : ℕ) (hn : 2≤ n) :
    mobiusUniversalBound n ≤ 2*Real.pi + 2*n := by
  have he := (mobius_energy_bounds n hn).2
  have hu : mobiusUniversalBound n/(2*Real.pi) ≤ 1+(n:ℝ)/Real.pi := by linarith
  have h := (div_le_iff₀ Real.two_pi_pos).mp hu
  calc
    _ ≤ (1+(n:ℝ)/Real.pi)*(2*Real.pi) := h
    _ = _ := by field_simp [Real.pi_ne_zero] <;> ring


theorem mobiusUniversalBound_nonneg (n : ℕ) (hn : 2 ≤ n) :
     0 ≤ mobiusUniversalBound n := by
   have h := (mobius_energy_bounds n hn).1
   have hh := (le_div_iff₀ Real.two_pi_pos).mp (show 1 ≤ mobiusUniversalBound n/(2*Real.pi) by linarith)
   linarith [Real.pi_pos]

def seriesPerturbationFactor (q : ℝ) : ℝ :=
  q / Real.sqrt (1 - q ^ 2) + (q / Real.sqrt (1 - q ^ 2)) ^ 2

theorem seriesPerturbationFactor_nonneg (q : ℝ) (hq : 0 ≤ q) :
    0 ≤ seriesPerturbationFactor q := by unfold seriesPerturbationFactor; positivity


theorem large_reciprocal_degree_bounds (n : ℕ) (hn : 6≤ n) :
    0 < (n:ℝ)⁻¹ ∧ (n:ℝ)⁻¹ ≤ 1/6 := by
  have h : (6:ℝ)≤ n := by exact_mod_cast hn
  exact ⟨inv_pos.mpr (by linarith), by rw [←one_div]; gcongr⟩

theorem small_arc_perturbation_bound (τ : ℝ) (hτ : 0≤τ) (ht : τ≤ 1/1000) :
    seriesPerturbationFactor (τ*3) ≤ 4*τ := by
  have ht₂ : τ^2 ≤ τ*(1/1000) := by nlinarith [mul_nonneg hτ (sub_nonneg.mpr ht)]
  have ha : 0 ≤ 1-(τ*3)^2 := by nlinarith
  have hl : 9/10 ≤ Real.sqrt (1-(τ*3)^2) := by
    nlinarith [Real.sq_sqrt ha,Real.sqrt_nonneg (1-(τ*3)^2)]
  have he : τ*3/Real.sqrt (1-(τ*3)^2) ≤ (10/3)*τ := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hl)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hl hτ]
  have he₂ := pow_le_pow_left₀ (show 0≤τ*3/Real.sqrt (1-(τ*3)^2) by positivity) he 2
  unfold seriesPerturbationFactor
  nlinarith only [he,he₂,ht₂,hτ]

theorem large_bounded_interval_error (n : ℕ) (hn : 6≤ n) (τ : ℝ)
    (hτ : 0≤τ) (ht : τ≤ 1/1000) :
    seriesPerturbationFactor (τ*3)*
      (mobiusUniversalBound n*(3/2:ℝ)^(n:ℝ)⁻¹/(1-(n:ℝ)⁻¹)) +
      (1+(n:ℝ)⁻¹)*τ^2*(3:ℝ)^(2+(n:ℝ)⁻¹)/(2+(n:ℝ)⁻¹) ≤ 41*(n:ℝ)*τ := by
  let x : ℝ := (n:ℝ)⁻¹
  obtain ⟨hx₀,hx⟩ : 0< x ∧ x≤ 1/6 := large_reciprocal_degree_bounds n hn
  have hnR : (6:ℝ)≤ n := by exact_mod_cast hn
  have hU : mobiusUniversalBound n ≤ 4*(n:ℝ) := by
    linarith [mobiusUniversalBound_le_two_pi_add n (by omega),Real.pi_lt_four]
  have hpow : (3/2:ℝ)^x ≤ 3/2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤ 3/2) (show x≤ 1 by linarith)
  have hd : 0< 1-x := by linarith
  have hM : mobiusUniversalBound n*(3/2:ℝ)^x/(1-x) ≤ 8*(n:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    have hprod := mul_le_mul hU hpow (by positivity : (0:ℝ)≤ (3/2:ℝ)^x)
      (by positivity : 0≤ 4*(n:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) n)]
  have hM₀ : 0≤ mobiusUniversalBound n*(3/2:ℝ)^x/(1-x) :=
    div_nonneg (mul_nonneg (mobiusUniversalBound_nonneg n (by omega)) (by positivity)) hd.le
  have hfirst := mul_le_mul (small_arc_perturbation_bound τ hτ ht) hM hM₀ (by positivity)
  have hp : (3:ℝ)^(2+x) ≤ 27 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤ 3) (show 2+x≤ (3:ℝ) by linarith)
    norm_num at hh
    exact hh
  have hratio : (1+x)/(2+x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hr₀ : 0≤ (1+x)/(2+x) := by positivity
  have hsecond : (1+x)*τ^2*(3:ℝ)^(2+x)/(2+x) ≤ 27*τ^2 := by
    have hh := mul_le_mul hratio hp (by positivity : 0≤ (3:ℝ)^(2+x)) zero_le_one
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg τ)
    calc
      _ = ((1+x)/(2+x)*(3:ℝ)^(2+x))*τ^2 := by ring
      _ ≤ (1*27)*τ^2 := hh'
      _ = _ := by ring
  change _ + (1+x)*τ^2*(3:ℝ)^(2+x)/(2+x) ≤ _
  change seriesPerturbationFactor (τ*3)*(mobiusUniversalBound n*(3/2:ℝ)^x/(1-x)) + _ ≤ _
  nlinarith only [hfirst,hsecond,mul_le_mul_of_nonneg_right ht hτ,
    mul_le_mul_of_nonneg_right hnR hτ,hτ]


theorem short_arc_straight_error (n : ℕ) (hn : 6≤ n) (τ E : ℝ)
    (hτ : 0≤τ) (ht : τ≤ 1/1000) (hE₀ : 0≤ E) (hE : E≤ (n:ℝ)/3) :
    (4*(Real.sqrt E*(3:ℝ)^(n:ℝ)⁻¹*(1/2)^2 /
          ((2-(n:ℝ)⁻¹)*Real.sqrt (1-(1/2:ℝ)^4))) +
      2*(2*E*(3/2:ℝ)^(4*(n:ℝ)⁻¹)*(3:ℝ)^(-3*(n:ℝ)⁻¹) /
          (3*(n:ℝ)⁻¹*(1-(1/2:ℝ)^4))))*τ/(1/3-τ) ≤ (3*(n:ℝ)^2+4*(n:ℝ))*τ := by
  let N : ℝ := n
  let x : ℝ := (n:ℝ)⁻¹
  have hN : 6≤ N := by change (6:ℝ)≤ n; exact_mod_cast hn
  have hN₀ : 0< N := by linarith
  have hnx : N*x=1 := mul_inv_cancel₀ hN₀.ne'
  obtain ⟨hx₀,hx⟩ : 0< x ∧ x≤ 1/6 := large_reciprocal_degree_bounds n hn
  change E≤ N/3 at hE
  have hH : Real.sqrt E ≤ N/3 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤ N/3)).mp
    rw [Real.sq_sqrt hE₀]
    have hprod := mul_nonneg (show 0≤ N/3 by linarith) (show 0≤ N/3-1 by linarith)
    nlinarith only [hE,hprod]
  have h3 : (3:ℝ)^x ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤ 3) (show x≤ 1 by linarith)
  have hr : (3/4:ℝ)≤ Real.sqrt (1-(1/2:ℝ)^4) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤ 1-(1/2:ℝ)^4),
      Real.sqrt_nonneg (1-(1/2:ℝ)^4)]
  have hden : 1≤ (2-x)*Real.sqrt (1-(1/2:ℝ)^4) := by
    have h := mul_le_mul (show 3/2≤ 2-x by linarith) hr (by norm_num) (by linarith)
    linarith
  have hA : Real.sqrt E*(3:ℝ)^x*(1/2)^2/((2-x)*Real.sqrt (1-(1/2:ℝ)^4)) ≤ N/4 := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).mpr
    have h := mul_le_mul hH h3 (by positivity : 0≤ (3:ℝ)^x) (by positivity : 0≤ N/3)
    nlinarith only [h,mul_le_mul_of_nonneg_left hden (show 0≤ N/4 by positivity)]
  have hc : (3/2:ℝ)^(4*x) ≤ 3/2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤ 3/2) (show 4*x≤ 1 by linarith)
  have hneg : (3:ℝ)^(-3*x) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤ 3) (show -3*x≤ 0 by linarith)
  have hB : 2*E*(3/2:ℝ)^(4*x)*(3:ℝ)^(-3*x)/(3*x*(1-(1/2:ℝ)^4)) ≤ 16/45*N^2 := by
    apply (div_le_iff₀ (mul_pos (by positivity : 0< 3*x) (by norm_num))).mpr
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤ 2))
      hc (by positivity : 0≤ (3/2:ℝ)^(4*x)) (by positivity)) hneg
      (by positivity : 0≤ (3:ℝ)^(-3*x)) (by positivity)
    have hh : (16/45*N^2)*(3*x*(1-(1/2:ℝ)^4))=N := by
      calc
        _ = N*(N*x) := by ring
        _ = _ := by rw [hnx,mul_one]
    rw [hh]
    linarith
  change (4*_ + 2*_)*τ/(1/3-τ) ≤ (3*N^2+4*N)*τ
  apply (div_le_iff₀ (by linarith : 0 < 1/3-τ)).mpr
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤ 4))
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤ 2))
  have hs : 4*(N/4)+2*(16/45*N^2) ≤ (3*N^2+4*N)/4 := by nlinarith only [sq_nonneg N]
  have hfinal := mul_le_mul_of_nonneg_right (hsum.trans hs) hτ
  have hfac := mul_le_mul_of_nonneg_left (show 1/4≤ 1/3-τ by linarith)
    (show 0≤ (3*N^2+4*N)*τ by positivity)
  linarith only [hfinal,hfac]


end EHP

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro τ hτ ht
  have h := EHP.large_bounded_interval_error 9 (by decide) τ hτ.le (by linarith)
  norm_num [EHP.mobiusUniversalBound,EHP.seriesPerturbationFactor] at h ⊢
  linarith only [h,ht]
