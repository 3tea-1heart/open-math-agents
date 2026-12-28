import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Four arithmetic inputs for the odd-prime sieve

We isolate the prime powers in the second Mertens sum and bound their
tail by the convergent sum with one more logarithm. The ordinary prime
number theorem then passes from integers to reals. The third Mertens
product and the twin-prime correction are treated separately, including
the strict endpoint and a telescoping lower bound for the correction.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.lean#L6-L1317 (via LTS Wiki)
-- Reused under Apache 2.0 through the qualitative Mertens product estimate.
section

-- Port of the PrimeNumberTheoremAnd project contributors,
-- AlexKontorovich/PrimeNumberTheoremAnd at 55270df80721, Apache-2.0.
-- Mertens contributions include Terence Tao, A. J. Irving, Giuseppe Sorge,
-- Robby Sneiderman and Yan Yablonovskiy. The comparison uses the reciprocal product.
-- Credit: marcusbuffett

section
open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

end

section

namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

end Real

section Issue1584
open MeasureTheory Set Filter Topology

private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  ·
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  ·
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]

      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)

      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]

      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep

private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI

  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)

  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1

  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz

  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]

private theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def

  have hf1 : f 1 = 0 := by simp [hf_def]

  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith

  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop

  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt

  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp

  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn

  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2

  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by

    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt

    have hinj : InjOn f (Ici 1) := hmono.injOn

    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1

    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring

  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov

  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]

      rw [Real.log_mul hs1ne hlogne]

      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]

      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring

end Issue1584

namespace Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩

noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

private theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one

theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := log_riemannZeta_eq hs

section
open MeasureTheory Set

namespace LogZetaInteg

private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity

private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop

private lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log

private lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)

  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  ·
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  ·
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp

      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb

theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp

end LogZetaInteg
end

private theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs

private theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs

private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind

private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]

private theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  ·
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith

private theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ

private theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  ·
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2

private theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by

  rw [log_zeta_eq_integ s hs]

  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring

  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]

private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal

private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)

section
open MeasureTheory Set

private lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop

private lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp

private lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith

private lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)

private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo

private lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1

private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε

  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)

  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith

  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))

  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]

  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _

  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith

  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]

  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin

end

theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by

  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith

  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm

  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim

theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]

theorem sum_mangoldt_div_log_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) = log (log x) + eulerMascheroniConstant + E₂Λ x := by
    grind [γ.eq_eulerMascheroni]

lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0

lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind

lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr

noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant

theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp

noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0

lemma M_eq_summand_bound (n : ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity

lemma M_eq_summable : Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)

lemma M_eq_f.summable : Summable M_eq_f := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ log (n : ℝ) := (le_log_iff_exp_le (by linarith : 0 < (n : ℝ))).2
    (exp_one_lt_three.le.trans hn')
  by_cases hp : n.Prime
  · simp [M_eq_f, hp]
  · simp only [M_eq_f, hp, not_false_eq_true, if_true, if_false]
    have hΛ : vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
      simp [vonMangoldt.residueClass, Set.indicator, Subsingleton.elim (n : ZMod 1) 0]
    rw [hΛ, ← div_div, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hl

lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring

private lemma partial_zero_floor {f : ℕ → ℝ} (hf : Summable f) (h0 : f 0=0) :
    Tendsto (fun x : ℝ => ∑ n ∈ Ioc 0 ⌊x⌋₊, f n) atTop (𝓝 (∑' n, f n)) := by
  have h := hf.hasSum.tendsto_sum_nat.comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α:=ℝ)))
  apply h.congr
  intro x
  change ∑ n ∈ range (⌊x⌋₊+1), f n = _
  rw [Nat.range_succ_eq_Icc_zero, ←add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), h0, zero_add]

lemma qualitative_product_error (hf : Summable M_eq_f)
    (cancel : -(∑' n : ℕ, M_eq_f n)=∑' p : ℕ, M_eq_summand p) :
    Tendsto E₃ atTop (𝓝 0) := by
  have hs := partial_zero_floor M_eq_summable (by simp [M_eq_summand])
  have hn := partial_zero_floor hf (by simp [M_eq_f])
  have herr : Tendsto E₂Λ atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂Λ.bound'
  have both := (hs.add hn).sub herr
  rw [←cancel, neg_add_cancel, sub_zero] at both
  apply both.congr
  intro x
  have split (n : ℕ) : M_eq_summand n + M_eq_f n =
      (if n.Prime then log (1-1/(n:ℝ)) else 0) + Λ n / (n*log n) := by
    by_cases prime : n.Prime
    · simp only [M_eq_summand,M_eq_f,prime,not_true_eq_false,↓reduceIte,add_zero,
        vonMangoldt_apply_prime prime]
      have ne : log n ≠ 0 := by simp; grind [prime.two_le]
      field_simp
    · simp [M_eq_summand,M_eq_f,prime]
  change (∑ p ∈ Ioc 0 ⌊x⌋₊, M_eq_summand p) + (∑ p ∈ Ioc 0 ⌊x⌋₊, M_eq_f p) - E₂Λ x = _
  rw [←sum_add_distrib]
  simp_rw [split]
  rw [sum_add_distrib, sum_mangoldt_div_log_eq, E₃, sum_filter]
  ring

end Mertens
end
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/oeis-a342877.R1.H2.lean#L4-L469 (via LTS Wiki)
-- Reused under Apache 2.0 through PrimePosition.pnt, omitting the application to prime indices.
-- Credit: @Zihanbubu
-- Prime positions via a compact-frequency Tauberian argument.

/-
First construct a nonnegative integrable kernel with compact frequency
support as the Fourier transform of a convolution of smooth bumps.
The Laplace transform of exp(-t) psi(exp t) - 1 on the positive half-line
has a continuous extension to the imaginary axis, using Mathlib's
Dirichlet series for the residue class modulo one.

For every fixed width, damp the translated average, swap integrals,
and remove the damping by dominated convergence on both sides. The
Riemann-Lebesgue lemma now makes these averages tend to zero.
Monotonicity of psi rules out any fixed excursion above or below 1
for the normalized function, giving the prime number theorem.

Finally remove prime powers and the log weight.
-/
namespace PrimePosition
open MeasureTheory Filter Set FourierTransform
open scoped Topology Real Classical FourierTransform
noncomputable section

open scoped ComplexConjugate

lemma kernel :
    ∃ (φ : ℝ → ℂ) (K : ℝ → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
      Continuous K ∧ Integrable K ∧ (∀ y, 0 ≤ K y) ∧ 0 < ∫ y, K y ∧
      ∀ y : ℝ, 𝓕 φ y = (K y : ℂ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g : ℝ → ℂ := fun x => (b x:ℂ)
  have cs : HasCompactSupport g := b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)
  have cd : ContDiff ℝ (↑(⊤:ℕ∞)) g := by
    exact Complex.ofRealCLM.contDiff.comp b.contDiff
  let G := cs.toSchwartzMap cd
  let W : ℝ → ℂ := 𝓕 g
  have wi : Integrable W := (𝓕 G).integrable
  have wc : Continuous W := (𝓕 G).continuous
  have gi : Integrable g := G.integrable
  let φ := convolution g g (ContinuousLinearMap.mul ℂ ℂ) volume
  let K (x : ℝ) := ‖W x‖ ^ 2
  have kc : Continuous K := wc.norm.pow 2
  have r (x : ℝ) : conj (W x) = W x := by
    unfold W
    rw [Real.fourier_real_eq_integral_exp_smul,← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self _ volume]
    apply integral_congr_ae
    filter_upwards with t
    simp [g,b.neg,smul_eq_mul,← Complex.exp_conj]
    left
    congr 1
    norm_num
    ring
    left; left;rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  have e (y : ℝ) : 𝓕 φ y = (K y : ℂ) := by
    rw [show 𝓕 φ y = W y * W y from Real.fourier_mul_convolution_eq gi gi y]
    rw [show (K y:ℂ) = W y * conj (W y) by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq],r]
  have wz : W 0 = ↑(∫ t, b t) := by
    simp [W,Real.fourier_real_eq_integral_exp_smul,g,integral_complex_ofReal]
  have kz : 0 < K 0 := by
    have p := b.integral_pos (μ:=volume)
    unfold K
    rw [wz,Complex.norm_real,Real.norm_eq_abs]
    positivity
  have ki : Integrable K := by
    apply (wi.norm.const_mul (∫ x, ‖g x‖)).mono' kc.aestronglyMeasurable
    filter_upwards with y
    have l : ‖W y‖ ≤ ∫ x, ‖g x‖ := by
      unfold W
      rw [Real.fourier_real_eq_integral_exp_smul]
      apply (norm_integral_le_integral_norm _).trans
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards with t
      rw [norm_smul,Complex.norm_exp]
      simp
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖W y‖),sq]
    exact mul_le_mul_of_nonneg_right l (norm_nonneg _)
  refine ⟨φ,K,cs.continuous_convolution_right _ gi.locallyIntegrable cd.continuous,
    cs.convolution _ cs,kc,ki,(fun _ => sq_nonneg _),?_,e⟩
  exact integral_pos_of_integrable_nonneg_nonzero kc ki (fun _ => sq_nonneg _) kz.ne'

open ArithmeticFunction Chebyshev Asymptotics

def h (x : ℝ) : ℝ := psi (Real.exp x) / Real.exp x
def f (x : ℝ) : ℝ := if 0 < x then h x - 1 else 0

lemma hm : Measurable h :=
  (psi_mono.measurable.comp Real.measurable_exp).div Real.measurable_exp

lemma fm : Measurable f := by
  exact Measurable.ite measurableSet_Ioi (hm.sub measurable_const) measurable_const

lemma hb (x : ℝ) : 0 ≤ h x ∧ h x ≤ Real.log 4 + 4 := by
  exact ⟨div_nonneg (psi_nonneg _) (Real.exp_pos x).le,
    (div_le_iff₀ (Real.exp_pos _)).mpr (psi_le_const_mul_self (Real.exp_pos _).le)⟩

lemma fb (x : ℝ) : |f x| ≤ Real.log 4 + 5 := by
  have e := hb x
  unfold f
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma psi_icc (x : ℝ) : psi x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt k := by
  have e : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext; simp;omega
  rw [Chebyshev.psi,e]

lemma lap_psi (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (vonMangoldt n:ℂ)) s =
      s * ∫ x in Ioi (0:ℝ), (psi (Real.exp x):ℂ) * Complex.exp (-s*x) := by
  have a : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, vonMangoldt k)
      =O[atTop] (fun n : ℕ => (n:ℝ) ^ (1:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (Real.log 4 + 4)
    filter_upwards with n
    have e := psi_icc (n:ℝ)
    rw [Nat.floor_natCast] at e
    rw [← e,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (psi_nonneg _),abs_of_nonneg (Nat.cast_nonneg n)]
    exact psi_le_const_mul_self (Nat.cast_nonneg _)
  rw [LSeries_eq_mul_integral_of_nonneg _ (by norm_num) hs a (fun _ => vonMangoldt_nonneg)]
  congr 1
  have im : Real.exp '' Ioi 0 = Ioi 1 := by simp [Real.image_exp_Ioi]
  rw [← im,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_strictMono.injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [abs_of_pos (Real.exp_pos x),Complex.real_smul,psi_icc,Complex.ofReal_sum]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne' :
    (Real.exp x:ℂ) ≠ 0), ← Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp]
  rw [Complex.ofReal_exp,mul_left_comm,← Complex.exp_add]
  congr 2
  ring

def F (s : ℂ) := (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) (1+s) - 1) / (1+s)
def damp (s : ℂ) (x : ℝ) := Complex.exp (-s*x) * f x

lemma FC : ContinuousOn F {z : ℂ | 0 ≤ z.re} := by
  refine ContinuousOn.div ?_ (by fun_prop) ?_
  · apply ContinuousOn.sub _ continuousOn_const
    exact (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp
      (f:=fun z : ℂ => 1+z) (by fun_prop) (by intro z hz;simpa using hz)
  · intro s hs
    change 0 ≤ s.re at hs
    exact ne_of_apply_ne Complex.re (by simp;linarith)

lemma auxF (s : ℂ) (hs : 0 < s.re) :
    F s = LSeries (fun n => (vonMangoldt n:ℂ)) (1+s) / (1+s) - 1/s := by
  have z : s ≠ 0 := ne_of_apply_ne Complex.re hs.ne'
  have w : 1+s ≠ 0 := ne_of_apply_ne Complex.re (by simp;linarith)
  have e : vonMangoldt.residueClass (1:ZMod 1) = fun n => vonMangoldt n := by
    ext n
    exact indicator_of_mem (show n ∈ {m : ℕ | (m:ZMod 1) = 1} from Subsingleton.elim _ _) _
  have b := vonMangoldt.eqOn_LFunctionResidueClassAux (a:=(1:ZMod 1)) isUnit_one
    (show 1+s ∈ {s : ℂ | 1 < s.re} by simp [hs])
  unfold F
  rw [b,e]
  simp only [Nat.totient_one,Nat.cast_one,inv_one,add_sub_cancel_left]
  field_simp
  ring

lemma dn (s : ℂ) (hs : 0 ≤ s.re) (x : ℝ) : ‖damp s x‖ ≤ Real.log 4+5 := by
  by_cases h : 0 < x
  · rw [damp,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (fb x)
    rw [Real.exp_le_one_iff]
    simp [mul_nonneg hs h.le]
  simp [damp,f,h]
  positivity

lemma di (s : ℂ) (hs : 0 < s.re) : Integrable (damp s) := by
  have b := (integrableOn_exp_mul_complex_Ioi (a:=-s) (by simpa using hs) 0).integrable_indicator
    measurableSet_Ioi
  apply (b.norm.mul_const (Real.log 4+5)).mono' (by unfold damp;have := fm;fun_prop)
  filter_upwards with x
  rw [damp,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases e : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr e)]
    exact mul_le_mul_of_nonneg_left (fb x) (norm_nonneg _)
  simp [f,e]

lemma lap (s : ℂ) (hs : 0 < s.re) : (∫ x, damp s x) = F s := by
  have w : 1+s ≠ 0 := ne_of_apply_ne Complex.re (by simp;linarith)
  have a := integrableOn_exp_mul_complex_Ioi (a:=-s) (by simpa using hs) 0
  have z : (∫ x, damp s x) = ∫ x in Ioi (0:ℝ), damp s x := by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall (fun x => by
      by_cases e : 0 < x <;> simp [damp,f,e]))
  rw [z,auxF s hs,lap_psi _ (by simp [hs]),mul_div_cancel_left₀ _ w]
  apply eq_sub_iff_add_eq.mpr
  have va : (∫ x in Ioi (0:ℝ), Complex.exp (-s*x)) = 1/s := by
    rw [integral_exp_mul_complex_Ioi (by simpa using hs)]
    simp
  rw [← va,← integral_add (di s hs).integrableOn a]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have e : 0 < t := ht
  simp only [damp,f,if_pos e,h,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
    Complex.ofReal_exp]
  rw [show -(1+s)*(t:ℂ) = -s*t-t by ring,Complex.exp_sub]
  ring

def phase (x y : ℝ) := Complex.exp (((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I)
def line (d R t : ℝ) : ℂ := d + ((2*Real.pi*t*R:ℝ):ℂ)*Complex.I

lemma ph (x y : ℝ) : ‖phase x y‖ = 1 := by
  rw [phase,Complex.norm_exp];simp

lemma phC : Continuous (fun x : ℝ × ℝ => phase x.1 x.2) := by unfold phase;fun_prop

@[simp] lemma reline (d R t : ℝ) : (line d R t).re = d := by simp [line]

lemma ft (g : ℝ → ℂ) (w : ℝ) : 𝓕 g w = ∫ t, phase t w * g t :=
  Real.fourier_real_eq_integral_exp_smul _ _

lemma exchange {d r : ℝ} (hd : 0 < d) (_hr : 0 < r) (X : ℝ) {φ : ℝ → ℂ}
    (cp : Continuous φ) (ip : Integrable φ) :
    (∫ x : ℝ, damp d x * 𝓕 φ ((x-X)/r)) =
      𝓕 (fun t => φ t * F (line d r⁻¹ t)) (-r⁻¹ * X) := by
  let g (x t : ℝ) := damp d x * (phase t ((x-X)/r) * φ t)
  have idm := di (d:ℂ) (by simpa using hd)
  have ig : Integrable (Function.uncurry g) (volume.prod volume) := by
    apply (idm.norm.mul_prod ip.norm).mono'
    · have h := fm
      unfold Function.uncurry g damp phase
      fun_prop
    filter_upwards with p
    simp [Function.uncurry,g,ph]
  simp_rw [ft]
  have l : (∫ x, damp d x * ∫ t, phase t ((x-X)/r) * φ t) = ∫ x, ∫ t, g x t := by
    simp only [g,integral_const_mul]
  rw [l,integral_integral_swap ig]
  apply integral_congr_ae
  filter_upwards with t
  rw [← lap _ (by simpa using hd),← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [g,damp,phase,line]
  have e : Complex.exp (-↑d * (x:ℂ)) *
      Complex.exp (↑(-2*Real.pi*t*((x-X)/r)) * Complex.I) =
      Complex.exp (↑(-2*Real.pi*t*(-r⁻¹*X)) * Complex.I) *
      Complex.exp (-((d:ℂ) + ↑(2*Real.pi*t*r⁻¹)*Complex.I) * x) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (f x : ℂ) * φ t * e

lemma right_limit (r X : ℝ) {φ : ℝ → ℂ} (cp : Continuous φ) (sp : HasCompactSupport φ) :
    Tendsto (fun d : ℝ => 𝓕 (fun t => φ t * F (line d r⁻¹ t)) (-r⁻¹*X))
      (𝓝[>] 0) (𝓝 (𝓕 (fun t => φ t * F (line 0 r⁻¹ t)) (-r⁻¹*X))) := by
  let j (p : ℝ × ℝ) := line p.1 r⁻¹ p.2
  have c : ContinuousOn (F ∘ j) (Icc (0:ℝ) 1 ×ˢ tsupport φ) :=
    FC.comp (by unfold j line;fun_prop) (by
      intro p hp; change 0 ≤ (line p.1 r⁻¹ p.2).re;simpa using hp.1.1)
  obtain ⟨C,b⟩ := (isCompact_Icc.prod sp).exists_bound_of_continuousOn c
  simp_rw [ft]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖φ t‖*C) ?_ ?_
    ((cp.integrable_of_hasCompactSupport sp).norm.mul_const C) ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have a : Continuous (fun t => F (line d r⁻¹ t)) :=
      FC.comp_continuous (by unfold line;fun_prop) (by
        intro t;change 0 ≤ (line d r⁻¹ t).re;rw [reline];exact le_of_lt hd)
    exact (show Continuous (fun t => phase t (-r⁻¹*X) * (φ t * F (line d r⁻¹ t)))
      by unfold phase;fun_prop).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with d hd
    filter_upwards with t
    simp only [norm_mul,ph,one_mul]
    by_cases e : φ t = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (b (d,t) ⟨⟨hd.1.le,hd.2⟩,subset_tsupport _ e⟩)
      (norm_nonneg _)
  · filter_upwards with t
    apply tendsto_const_nhds.mul
    apply tendsto_const_nhds.mul
    apply (FC.continuousWithinAt (x:=line 0 r⁻¹ t) (by simp)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(show Continuous (fun d => line d r⁻¹ t) by unfold line;fun_prop).continuousWithinAt,
      Eventually.mono self_mem_nhdsWithin (fun d hd => by
        change 0 ≤ (line d r⁻¹ t).re;rw [reline];exact le_of_lt hd)⟩

lemma averaging {r : ℝ} (hr : 0 < r) {φ : ℝ → ℂ} {K : ℝ → ℝ}
    (cp : Continuous φ) (sp : HasCompactSupport φ) (ck : Continuous K) (ki : Integrable K)
    (ek : ∀ y : ℝ, 𝓕 φ y = (K y : ℂ)) :
    Tendsto (fun X : ℝ => ∫ y, f (X+r*y) * K y) atTop (𝓝 0) := by
  have e (X : ℝ) : (∫ x, (f x:ℂ) * K ((x-X)/r)) =
      𝓕 (fun t => φ t * F (line 0 r⁻¹ t)) (-r⁻¹ * X) := by
    have a : Tendsto (fun d : ℝ => ∫ x, damp d x * (K ((x-X)/r):ℂ)) (𝓝[>] 0)
        (𝓝 (∫ x, (f x:ℂ) * K ((x-X)/r))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (Real.log 4+5)*‖K ((x-X)/r)‖) ?_ ?_
        (((ki.comp_div hr.ne').comp_sub_right X).norm.const_mul _) ?_
      · filter_upwards with d
        have := fm
        unfold damp
        fun_prop
      · filter_upwards [self_mem_nhdsWithin] with d hd
        filter_upwards with x
        rw [norm_mul,Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (dn _ (by exact le_of_lt hd) x) (norm_nonneg _)
      · filter_upwards with x
        apply Tendsto.mul _ tendsto_const_nhds
        have u : Continuous (fun d : ℝ => damp d x) := by unfold damp;fun_prop
        simpa [damp] using u.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    refine tendsto_nhds_unique a ((right_limit r X cp sp).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with d hd
    simp_rw [← exchange (show 0 < d from hd) hr X cp (cp.integrable_of_hasCompactSupport sp),ek]
  let p (t : ℝ) := φ t * F (line 0 r⁻¹ t)
  have lim : Tendsto (𝓕 p) (cocompact ℝ) (𝓝 0) := by
    exact (Real.tendsto_integral_exp_smul_cocompact p).congr (fun w => (Real.fourier_real_eq p w).symm)
  have b : Tendsto (fun X : ℝ => -r⁻¹ * X) atTop (cocompact ℝ) :=
    (tendsto_id.const_mul_atTop_of_neg (by simp [hr] : -r⁻¹ < 0)).mono_right atBot_le_cocompact
  have c := (lim.comp b).const_mul ((|r⁻¹|:ℝ):ℂ)
  have t := Complex.continuous_re.continuousAt.tendsto.comp c
  rw [mul_zero,Complex.zero_re] at t
  apply t.congr'
  filter_upwards with X
  change (↑|r⁻¹| * 𝓕 p (-r⁻¹ * X)).re = _
  unfold p
  rw [← e,← Complex.real_smul,← integral_add_left_eq_self
    (fun x => (f x:ℂ) * K ((x-X)/r)) X,← Measure.integral_comp_mul_left]
  simp only [add_sub_cancel_left,mul_div_cancel_left₀ _ hr.ne']
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]

lemma no_block {K u : ℝ → ℝ} (ck : Continuous K) (ki : Integrable K)
    (kp : ∀ y, 0 ≤ K y) (km : 0 < ∫ y, K y)
    (me : Measurable u) {C : ℝ} (ub : ∀ t, |u t| ≤ C)
    (avg : ∀ r : ℝ, 0 < r → Tendsto (fun X : ℝ => ∫ y, u (X+r*y) * K y) atTop (𝓝 0))
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∃ t : ℝ, |t-X| < δ ∧ u t < ε := by
  have c := (abs_nonneg _).trans (ub 0)
  let w (r y : ℝ) := (if |r*y| < δ then ε else -C) * K y
  have wm (r : ℝ) : Measurable (w r) := by
    exact (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const).mul ck.measurable
  have b (r y : ℝ) : ‖w r y‖ ≤ (ε+C)*K y := by
    unfold w
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kp y)]
    apply mul_le_mul_of_nonneg_right _ (kp y)
    split <;> rw [abs_le] <;> constructor <;> linarith
  have a : Tendsto (fun r : ℝ => ∫ y, w r y) (𝓝[>] 0) (𝓝 (∫ y, ε*K y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => (ε+C)*K y)
      (Eventually.of_forall fun r => (wm r).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall (b r)) (ki.const_mul _) ?_
    filter_upwards with y
    have l : Tendsto (fun r : ℝ => |r*y|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const y).abs)
    apply tendsto_const_nhds.congr'
    filter_upwards [l.eventually_lt_const hd] with r hr
    simp only [w,if_pos hr]
  rw [integral_const_mul] at a
  obtain ⟨r,rb,rp⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (a.eventually_const_lt (mul_pos he km))).exists
  have wi : Integrable (w r) := (ki.const_mul (ε+C)).mono' (wm r).aestronglyMeasurable
    (Eventually.of_forall (b r))
  filter_upwards [(avg r rb).eventually_lt_const rp] with X hX
  by_contra! bad
  have i : Integrable (fun y => u (X+r*y)*K y) := by
    apply (ki.const_mul C).mono' (((me.comp (show Measurable (fun y => X+r*y)
      by fun_prop)).mul ck.measurable).aestronglyMeasurable)
    filter_upwards with y
    change ‖u (X+r*y)*K y‖ ≤ C * K y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kp _)]
    exact mul_le_mul_of_nonneg_right (ub _) (kp _)
  apply hX.not_ge
  apply integral_mono wi i
  intro y
  apply mul_le_mul_of_nonneg_right _ (kp y)
  split
  next a => exact bad _ (by simpa using a)
  next => exact (abs_le.mp (ub _)).1

lemma move (x t : ℝ) (l : x ≤ t) : h x ≤ h t * Real.exp (t-x) := by
  unfold h
  rw [Real.exp_sub,div_mul_div_comm,div_le_div_iff₀ (Real.exp_pos x)
    (mul_pos (Real.exp_pos t) (Real.exp_pos x))]
  have e := Chebyshev.psi_mono (Real.exp_le_exp.mpr l)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (Real.exp_pos t).le)
    (Real.exp_pos x).le

lemma htend : Tendsto h atTop (𝓝 1) := by
  obtain ⟨φ,K,cp,sp,ck,ki,kp,km,ek⟩ := kernel
  have a (r : ℝ) (hr : 0 < r) := averaging hr cp sp ck ki ek
  have b (r : ℝ) (hr : 0 < r) :
      Tendsto (fun X : ℝ => ∫ y, (-f (X+r*y)) * K y) atTop (𝓝 0) := by
    simpa only [neg_mul,integral_neg,neg_zero] using (a r hr).neg
  have ep : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have t : Tendsto (fun d : ℝ => (1-d)*Real.exp (-(2*d))) (𝓝[>] 0) (𝓝 1) := by
      simpa using (show Continuous (fun d : ℝ => (1-d)*Real.exp (-(2*d)))
        by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    obtain ⟨d,hd,v⟩ := (ep.and (t.eventually_const_lt hz)).exists
    have hit := no_block ck ki kp km fm.neg (C:=Real.log 4+5) (fun x => by
      simp only [Pi.neg_apply,abs_neg];exact fb x) b hd hd
    filter_upwards [(tendsto_atTop_add_const_right atTop (-d) tendsto_id).eventually hit,eventually_gt_atTop (2*d)]
      with x u big
    obtain ⟨y,dy,e⟩ := u
    simp only [abs_lt,id_eq] at dy
    rcases dy with ⟨dy₁,dy₂⟩
    simp only [Pi.neg_apply,f,if_pos (show 0 < y by linarith)] at e
    apply v.trans_le
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    apply le_trans _ (move y x (by linarith) |>.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show x-y ≤ 2*d by linarith)) (hb x).1))
    linarith
  · intro z hz
    have t : Tendsto (fun d : ℝ => (1+d)*Real.exp (2*d)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (show Continuous (fun d : ℝ => (1+d)*Real.exp (2*d))
        by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    obtain ⟨d,hd,v⟩ := (ep.and (t.eventually_lt_const hz)).exists
    have hit := no_block ck ki kp km fm fb a hd hd
    filter_upwards [(tendsto_atTop_add_const_right atTop d tendsto_id).eventually hit,
      eventually_gt_atTop 0] with x u big
    obtain ⟨y,dy,e⟩ := u
    simp only [abs_lt,id_eq] at dy
    rcases dy with ⟨dy₁,dy₂⟩
    simp only [f,if_pos (show 0 < y by linarith)] at e
    apply lt_of_le_of_lt (move x y (by linarith))
    apply lt_of_le_of_lt _ v
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by positivity)

open Chebyshev Asymptotics

-- Remove the logarithmic weight, as in our A166574.R1.H2 submission.
lemma unweight : Tendsto (fun n : ℕ =>
    ((Nat.primeCounting n:ℝ)*Real.log n - theta n) / n) atTop (𝓝 0) := by
  have h := integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have e := primeCounting_eq_theta_div_log_add_integral a
  rw [Nat.floor_natCast] at e
  dsimp only [Function.comp_apply]
  rw [e]
  have p : 0 < Real.log n := Real.log_pos (by linarith)
  have q : (0:ℝ) < n := by linarith
  field_simp
  ring

lemma pnt : Tendsto (fun n : ℕ =>
    (Nat.primeCounting n:ℝ)*Real.log n / n) atTop (𝓝 1) := by
  have ca := tendsto_natCast_atTop_atTop (R:=ℝ)
  have p : Tendsto (fun n : ℕ => psi n / n) atTop (𝓝 1) := by
    apply (htend.comp (Real.tendsto_log_atTop.comp ca)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,h,Real.exp_log (show 0 < (n:ℝ) by positivity)]
  obtain ⟨C,b⟩ := psi_sub_theta_le_mul_sqrt
  have u : Tendsto (fun n : ℕ => (psi n - theta n) / n) atTop (𝓝 0) := by
    have v := (tendsto_const_nhds (x:=C)).div_atTop (Real.tendsto_sqrt_atTop.comp ca)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) v
    · filter_upwards with n
      exact div_nonneg (sub_nonneg.mpr (theta_le_psi n)) (Nat.cast_nonneg _)
    filter_upwards [eventually_gt_atTop 0] with n hn
    change _ ≤ C / Real.sqrt n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul_of_nonneg_right (b n) (Real.sqrt_nonneg _)).trans
    rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  have t := (p.sub u).add unweight
  rw [sub_zero,add_zero] at t
  exact t.congr (fun n => by ring)

end
end PrimePosition

namespace TwinArithmetic
noncomputable section

open Real Finset Filter Mertens
open ArithmeticFunction hiding log
open scoped Classical Topology

/-- After removing the prime terms of the Mangoldt sum, even the sum
weighted by one extra logarithm converges. -/
private def remainder (m : ℕ) : ℝ := (if m.Prime then 0 else Λ m) / m

private lemma summable_remainder : Summable remainder := by
  convert vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1) using 1
  funext n
  simp [remainder, vonMangoldt.residueClass, Set.indicator, Subsingleton.elim (n : ZMod 1) 0]

private lemma tail_estimate (n : ℕ) (hn : 2 ≤ n) :
    |∑' j : ℕ, M_eq_f (j + (n + 1))| ≤ (∑' m, remainder m) / log n := by
  have pos : 0 < log n := log_pos (by exact_mod_cast (show 1 < n from hn))
  have hnon (m : ℕ) : 0 ≤ remainder m := by unfold remainder; positivity
  have hterm (m : ℕ) (hm : n ≤ m) : 0 ≤ M_eq_f m ∧ M_eq_f m ≤ remainder m / log n := by
    have hlog := log_le_log (show (0:ℝ) < n by positivity)
      (show (n:ℝ) ≤ m by exact_mod_cast hm)
    have h : M_eq_f m = remainder m / log m := by
      by_cases prime : m.Prime <;> simp [M_eq_f, remainder, prime, div_div]
    rw [h]
    exact ⟨div_nonneg (hnon _) (pos.le.trans hlog), div_le_div_of_nonneg_left (hnon _) pos hlog⟩
  rw [abs_of_nonneg (tsum_nonneg fun j => (hterm (j + (n + 1)) (by omega)).1)]
  have hs := (summable_nat_add_iff (n+1)).mpr summable_remainder
  calc
    _ ≤ ∑' j : ℕ, remainder (j + (n + 1)) / log n :=
      ((summable_nat_add_iff (n+1)).mpr M_eq_f.summable).tsum_le_tsum
        (fun j => (hterm _ (by omega)).2) (hs.div_const _)
    _ ≤ _ := by
      rw [tsum_div_const]
      apply div_le_div_of_nonneg_right _ pos.le
      exact le_of_le_of_eq (le_add_of_nonneg_left (sum_nonneg (s := range (n+1))
        (f := remainder) fun i _ => hnon i)) (summable_remainder.sum_add_tsum_nat_add (n+1))

private theorem reciprocal_estimate :
    ∃ B C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ (range (n+1)).filter Nat.Prime, (1:ℝ)/p) - (log (log n)+B)| ≤ C / log n := by
  refine ⟨eulerMascheroniConstant - ∑' m, M_eq_f m, log 4 + 6 + ∑' m, remainder m, ?_⟩
  intro n hn
  have split (p : ℕ) :
      Λ p / ((p:ℝ) * log p) = (if p.Prime then 1 / (p:ℝ) else 0) + M_eq_f p := by
    by_cases h : p.Prime
    · have hp : 0 < log p := log_pos (by exact_mod_cast h.one_lt)
      simp only [M_eq_f, h, not_true_eq_false, ↓reduceIte, add_zero, vonMangoldt_apply_prime h]
      field_simp
    · simp [M_eq_f, h]
  have h := sum_mangoldt_div_log_eq (n : ℝ)
  rw [Nat.floor_natCast] at h
  have hsum : (∑ p ∈ range (n+1), Λ p / ((p:ℝ) * log p)) =
      log (log n) + eulerMascheroniConstant + E₂Λ n := by
    rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), h]
    simp
  simp_rw [split] at hsum
  rw [sum_add_distrib, ← sum_filter] at hsum
  have ht := M_eq_f.summable.sum_add_tsum_nat_add (n+1)
  have heq :
      (∑ p ∈ (range (n+1)).filter Nat.Prime, (1:ℝ)/p) -
        (log (log n) + (eulerMascheroniConstant - ∑' m, M_eq_f m)) =
        E₂Λ n + ∑' j : ℕ, M_eq_f (j + (n+1)) := by linarith
  rw [heq, add_div]
  exact (abs_add_le _ _).trans (add_le_add (E₂Λ.abs_le (by exact_mod_cast hn)) (tail_estimate n hn))

private theorem real_prime_number_theorem :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊:ℝ) * log x / x) atTop (𝓝 1) := by
  have r : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ) / x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have l : Tendsto (fun x : ℝ => log (⌊x⌋₊:ℝ) / log x) atTop (𝓝 1) := by
    have a := ((r.log one_ne_zero).div_atTop tendsto_log_atTop).add
      (tendsto_const_nhds (x := (1:ℝ)))
    rw [zero_add] at a
    refine a.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have p : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx.le
    have q := log_pos hx
    rw [log_div p.ne' (by linarith : x ≠ 0)]
    field_simp
    ring
  have a := ((PrimePosition.pnt.comp (tendsto_nat_floor_atTop (α := ℝ))).mul r).div l one_ne_zero
  rw [one_mul,div_one] at a
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have p : (1:ℝ) < (⌊x⌋₊:ℝ) := by
    exact_mod_cast (show 1 < ⌊x⌋₊ from Nat.le_floor hx)
  have h := log_pos p
  have j := log_pos (show 1 < x by linarith)
  have u : 0 < (⌊x⌋₊:ℝ) := by linarith
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

private def factor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1

private lemma factor_bound (p : ℕ) : 0 ≤ factor p ∧ factor p ≤ 1 := by
  unfold factor
  split_ifs with h
  · have h' : (2:ℝ) < p := by exact_mod_cast h.2
    have hs : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith
    exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hs), sub_le_self _ (by positivity)⟩
  · norm_num

/-- Including the composite indices in the product would give the
telescoping product of n(n-2)/(n-1)^2 for all integers n ≥ 3. -/
private lemma partial_bound (n : ℕ) :
    ((n:ℝ)+2) / (2*((n:ℝ)+1)) ≤ ∏ p ∈ range (n+3), factor p := by
  induction n with
  | zero => norm_num [show range 3 = {0,1,2} by decide, factor]
  | succ n ih =>
    rw [show n.succ+3 = (n+3)+1 by omega, prod_range_succ, Nat.cast_succ]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hf : 1 - 1 / ((n:ℝ)+2)^2 ≤ factor (n+3) := by
      unfold factor
      split_ifs
      · push_cast
        exact le_of_eq (by ring)
      · exact sub_le_self _ (by positivity)
    calc
      _ = ((n:ℝ)+2) / (2*((n:ℝ)+1)) * (1 - 1 / ((n:ℝ)+2)^2) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih hf (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (by nlinarith))) (prod_nonneg fun _ _ => (factor_bound _).1)

-- The antitone-product argument is adapted from TwinH2.Iwaniec.tendsto_twinPartial.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/TwinPrimes.twin_primes.R2.H1.R4.H4.R1.H1.R1.H3.R1.H1.lean#L209-L229 (via LTS Wiki)
private lemma product_bounds : HasProd factor (∏' p : ℕ, factor p) ∧ (1:ℝ)/2 ≤ ∏' p, factor p := by
  let F (s : Finset ℕ) := ∏ p ∈ s, factor p
  have mono : Antitone F := fun _ _ h => prod_le_prod_of_subset_of_le_one h
    (fun p _ => (factor_bound p).1) (fun p _ _ => (factor_bound p).2)
  have lo (s : Finset ℕ) : (1:ℝ)/2 ≤ F s := by
    let n := s.sup id
    have incl : s ⊆ range (n+3) := by
      intro p hp
      have : p ≤ n := le_sup (f := id) hp
      exact mem_range.mpr (by omega)
    refine le_trans ?_ ((partial_bound n).trans (mono incl))
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hbd : BddBelow (Set.range F) := by
    refine ⟨1/2, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact lo s
  have h : HasProd factor (⨅ s, F s) := tendsto_atTop_ciInf mono hbd
  refine ⟨h.multipliable.hasProd, ?_⟩
  rw [h.tprod_eq]
  exact le_ciInf lo

private def closedPrimes (z : ℝ) : Finset ℕ := (Ioc 0 ⌊z⌋₊).filter Nat.Prime
private def below (z : ℝ) : Finset ℕ := (range (⌊z⌋₊+1)).filter fun p : ℕ => (p:ℝ) < z
private def strictPrimes (z : ℝ) : Finset ℕ := (below z).filter Nat.Prime

private lemma mem_below {p : ℕ} {z : ℝ} : p ∈ below z ↔ (p:ℝ) < z := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.le)), h⟩

private lemma tendsto_below : Tendsto below atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_gt_atTop ((s.sup id : ℕ) : ℝ)] with z hz
  intro p hp
  exact mem_below.mpr (lt_of_le_of_lt (by exact_mod_cast (show p ≤ s.sup id from le_sup (f := id) hp)) hz)

private def euler (s : Finset ℕ) := ∏ p ∈ s, (1 - 1 / (p:ℝ))

private theorem closed_limit :
    Tendsto (fun z : ℝ => euler (closedPrimes z) * log z) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  have t := (Mertens.qualitative_product_error M_eq_f.summable tsum_M_eq_f_eq_tsum).rexp
  have h := t.const_mul (exp (-eulerMascheroniConstant))
  rw [exp_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
  unfold euler closedPrimes
  rw [prod_one_minus_div_prime_eq hz, div_mul_cancel₀ _ (log_pos hz).ne']

private lemma euler_antitone {s t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) (h : s ⊆ t) :
    euler t ≤ euler s := by
  apply prod_le_prod_of_subset_of_le_one h
  · intro p hp
    have H : 1 < (p:ℝ) := by exact_mod_cast (ht p hp).one_lt
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr H.le)
  · intro p _ _
    exact sub_le_self _ (by positivity)

/-- The distinction between p ≤ z and p < z is handled by sandwiching
the strict product between the closed products at z and z/2. -/
private theorem strict_limit :
    Tendsto (fun z : ℝ => euler (strictPrimes z) * log z) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
  have half : Tendsto (fun z : ℝ => z/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
  have f : Tendsto (fun z : ℝ => log z / log (z/2)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := log 2)).div_atTop (tendsto_log_atTop.comp half))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
    have hp := log_pos (show 1 < z / 2 by linarith)
    change 1 + log 2 / log (z / 2) = log z / log (z / 2)
    apply (eq_div_iff hp.ne').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne', log_div (by linarith : z ≠ 0) (by norm_num)]
    ring
  have upper : Tendsto (fun z : ℝ => euler (closedPrimes (z/2)) * log z) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
    have h := (closed_limit.comp half).mul f
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
    have hlog := log_pos (show 1 < z / 2 by linarith)
    simp only [Function.comp_apply]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' closed_limit upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith : 1 ≤ z))
    apply euler_antitone (fun p hp => (mem_filter.mp hp).2)
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,Nat.le_floor (mem_below.mp h).le⟩,pr⟩
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith : 1 ≤ z))
    apply euler_antitone (fun p hp => (mem_filter.mp hp).2)
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    have hpz := (Nat.le_floor_iff (by linarith : 0 ≤ z/2)).mp (mem_Ioc.mp h).2
    exact mem_filter.mpr ⟨mem_below.mpr (by linarith),pr⟩

private def oddPrimes (z : ℝ) : Finset ℕ :=
  (range (⌊z⌋₊+1)).filter fun p : ℕ => p.Prime ∧ 2 < p ∧ (p:ℝ) < z

private theorem factorization (z : ℝ) (hz : 2 < z) :
    (∏ p ∈ oddPrimes z, (1 - 1 / ((p:ℝ)-1))) =
      2 * euler (strictPrimes z) * ∏ p ∈ below z, factor p := by
  let S := (strictPrimes z).erase 2
  have hu : oddPrimes z = S := by
    ext p
    simp only [oddPrimes, S, strictPrimes, mem_erase, mem_filter, mem_below, mem_range]
    constructor
    · rintro ⟨_,h,hp,lt⟩
      exact ⟨by omega, lt,h⟩
    · rintro ⟨h,lt,pr⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor lt.le), pr, lt_of_le_of_ne pr.two_le (Ne.symm h), lt⟩
  have hf : (below z).filter (fun p => p.Prime ∧ 2 < p) = S := by
    rw [← hu]
    ext p
    simp only [mem_filter, mem_below, oddPrimes, mem_range]
    constructor
    · rintro ⟨lt,pr,h⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor lt.le), pr,h,lt⟩
    · rintro ⟨_,pr,h,lt⟩
      exact ⟨lt,pr,h⟩
  have h₂ : 2 ∈ strictPrimes z := mem_filter.mpr
    ⟨mem_below.mpr (by simpa using hz), Nat.prime_two⟩
  have base : euler S = 2 * euler (strictPrimes z) := by
    have h := prod_erase_mul (strictPrimes z) (fun p => 1 - 1 / (p:ℝ)) h₂
    change euler S * (1 - 1 / (2:ℝ)) = euler (strictPrimes z) at h
    linarith
  rw [hu, ← base]
  unfold factor euler
  rw [← prod_filter, hf, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (2:ℝ) < p := by
    have hp' : p ∈ oddPrimes z := hu.symm ▸ hp
    exact_mod_cast (mem_filter.mp hp').2.2.1
  have h₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

private theorem odd_limit :
    Tendsto (fun z : ℝ => (∏ p ∈ oddPrimes z, (1 - 1 / ((p:ℝ)-1))) * log z) atTop
      (𝓝 (2 * (exp (-eulerMascheroniConstant) * ∏' p, factor p))) := by
  have t : Tendsto (fun z : ℝ => ∏ p ∈ below z, factor p) atTop (𝓝 (∏' p, factor p)) :=
    (show Tendsto (fun s : Finset ℕ => ∏ p ∈ s, factor p) atTop (𝓝 (∏' p, factor p)) from
      product_bounds.1).comp tendsto_below
  refine ((strict_limit.mul t).const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (2:ℝ)] with z hz
  rw [factorization z hz]
  ring

end
end TwinArithmetic

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  exact ⟨TwinArithmetic.reciprocal_estimate, TwinArithmetic.real_prime_number_theorem,
    TwinArithmetic.odd_limit, TwinArithmetic.product_bounds.2⟩
