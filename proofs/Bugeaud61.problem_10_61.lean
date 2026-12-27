import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_61
import Mathlib

/-! # A quadratic counterexample to Bugeaud 10.61 on Pisot orbits in a Cantor set -/
-- Credit: @EugeneDraitsev (port to LTS Lean 4.33.1 and integration)
-- Source: https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/54162174da76d7c8eb5545c8cae47d3e819a8598
-- Quadratic counterexample and original Lean proof by ltlittlekk, published 2026-12-27.
-- Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Modified for the pinned formal-conjectures statement. Combined modules,
-- replaced the Weyl development by the LTS proof below, adapted API and proofs.
-- Copyright 2026 The Formal Conjectures Authors (statement). Apache License 2.0.
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_61.lean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c13b8b950d6b8b0dba680124fbefd905347a2b0a/proofs/Equidistribution.isEquidistributedModuloOne_three_halves_pow.R2.H1.lean (via LTS Wiki)
-- Proof of Equidistribution.isEquidistributedModuloOne_three_halves_pow.R2.H1 (Weyl criterion)
-- Credit: @Cameron-Lyons

open scoped BigOperators Topology
open Filter MeasureTheory

namespace WeylEquidistributionCriterion

private def WeylCond (u:ℕ → ℝ): Prop :=
  ∀ h:ℤ, h ≠ 0 →
    Tendsto (fun N:ℕ =>
      ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N,
        Complex.exp (2*Real.pi*Complex.I*(h:ℂ)*(u n:ℂ))) atTop (nhds 0)

private lemma weylCond_shift {u:ℕ → ℝ} (hu: WeylCond u) (α:ℝ) :
    WeylCond (fun n => u n+α) := by
  intro h hh
  have hmul: (fun N:ℕ =>
      ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N,
        Complex.exp (2*Real.pi*Complex.I*(h:ℂ)*((u n+α:ℝ):ℂ))) =
      (fun N:ℕ =>
        Complex.exp (2*Real.pi*Complex.I*(h:ℂ)*(α:ℂ)) *
          (((N:ℂ)⁻¹)*∑ n ∈ Finset.range N,
            Complex.exp (2*Real.pi*Complex.I*(h:ℂ)*(u n:ℂ)))) := by
    ext N
    have hsum: ∑ n ∈ Finset.range N,
        Complex.exp (2*Real.pi*Complex.I*(h:ℂ)*((u n+α:ℝ):ℂ)) =
        Complex.exp (2*Real.pi*Complex.I*(h:ℂ)*(α:ℂ)) *
          ∑ n ∈ Finset.range N, Complex.exp (2*Real.pi*Complex.I*(h:ℂ)*(u n:ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_add, ← Complex.exp_add]
      congr 1; ring
    rw [hsum]; ring
  rw [hmul]
  simpa using (hu h hh).const_mul (Complex.exp (2*Real.pi*Complex.I*(h:ℂ)*(α:ℂ)))

private lemma coe_fract_addCircle (y:ℝ) :
    ((Int.fract y:ℝ): AddCircle (1:ℝ)) = (y: AddCircle (1:ℝ)) := by
  rw [QuotientAddGroup.eq]
  exact ⟨⌊y⌋, by simp [← Int.self_sub_floor]⟩

private lemma integral_fourier_eq_zero (h:ℤ) (hh: h ≠ 0) :
    ∫ x in (0:ℝ)..1, fourier (T:= (1:ℝ)) h (x: AddCircle (1:ℝ)) = 0:= by
  have: Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  have h1:= fourierCoeff_eq_intervalIntegral (T:= (1:ℝ)) (f:= fourier (T:= (1:ℝ)) h) 0 0
  simp only [neg_zero, fourier_zero, one_smul, zero_add, div_one] at h1
  rw [← h1]
  unfold fourierCoeff
  simp only [neg_zero, fourier_zero, one_smul]
  exact MeasureTheory.integral_eq_zero_of_add_right_eq_neg (μ:= AddCircle.haarAddCircle)
    (fourier_add_half_inv_index hh zero_lt_one)

private lemma weyl_trig_poly {u:ℕ → ℝ} (hu: WeylCond u)
    {P: C(AddCircle (1:ℝ), ℂ)}
    (hP: P ∈ Submodule.span ℂ (Set.range (@fourier (1:ℝ)))) :
    Tendsto (fun N:ℕ => ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, P (u n: AddCircle (1:ℝ)))
      atTop (nhds (∫ x in (0:ℝ)..1, P (x: AddCircle (1:ℝ)))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨h, rfl⟩
    by_cases hh: h = 0
    · subst hh
      simp only [fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        intervalIntegral.integral_const, sub_zero, one_smul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0: (N:ℂ) ≠ 0:= Nat.cast_ne_zero.mpr (by omega)
      exact (inv_mul_cancel₀ hN0).symm
    · rw [integral_fourier_eq_zero h hh]
      convert hu h hh using 1
      ext N
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  · simp
  · intro P Q _ _ hPt hQt
    have hPc: IntervalIntegrable (fun x:ℝ => P (x: AddCircle (1:ℝ))) volume 0 1 :=
      (P.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hQc: IntervalIntegrable (fun x:ℝ => Q (x: AddCircle (1:ℝ))) volume 0 1 :=
      (Q.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hfun: (fun N:ℕ => ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, (P+Q) (u n: AddCircle (1:ℝ))) =
        (fun N:ℕ => ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, P (u n: AddCircle (1:ℝ)) +
          ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, Q (u n: AddCircle (1:ℝ))) := by
      ext N
      simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
    rw [hfun]
    have hint: (∫ x in (0:ℝ)..1, (P+Q) (x: AddCircle (1:ℝ))) =
        (∫ x in (0:ℝ)..1, P (x: AddCircle (1:ℝ))) +
          ∫ x in (0:ℝ)..1, Q (x: AddCircle (1:ℝ)) :=
      intervalIntegral.integral_add hPc hQc
    rw [hint]
    exact hPt.add hQt
  · intro c P _ hPt
    have hfun: (fun N:ℕ => ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, (c • P) (u n: AddCircle (1:ℝ))) =
        (fun N:ℕ => c*(((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, P (u n: AddCircle (1:ℝ)))) := by
      ext N
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hfun]
    have hint: (∫ x in (0:ℝ)..1, (c • P) (x: AddCircle (1:ℝ))) =
        c*∫ x in (0:ℝ)..1, P (x: AddCircle (1:ℝ)) := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact intervalIntegral.integral_smul (a:= (0:ℝ)) (b:= (1:ℝ)) c
        (fun x:ℝ => P (x: AddCircle (1:ℝ)))
    rw [hint]
    exact hPt.const_mul c

private lemma weyl_continuous_complex {u:ℕ → ℝ} (hu: WeylCond u)
    (f: C(AddCircle (1:ℝ), ℂ)) :
    Tendsto (fun N:ℕ => ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, f (u n: AddCircle (1:ℝ)))
      atTop (nhds (∫ x in (0:ℝ)..1, f (x: AddCircle (1:ℝ)))) := by
  have: Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem: f ∈ closure (Submodule.span ℂ (Set.range (@fourier (1:ℝ))) :
      Set C(AddCircle (1:ℝ), ℂ)) := by
    have htop:= span_fourier_closure_eq_top (T:= (1:ℝ))
    have: f ∈ (Submodule.span ℂ (Set.range (@fourier (1:ℝ)))).topologicalClosure:= by
      rw [htop]; trivial
    exact this
  obtain ⟨P, hPmem, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε/3) (by positivity)
  have hpt: ∀ x: AddCircle (1:ℝ), ‖f x-P x‖ ≤ ε/3:= fun x => by
    have h1: ‖(f-P) x‖ ≤ ‖f-P‖ := ContinuousMap.norm_coe_le_norm (f-P) x
    rw [dist_eq_norm] at hdist
    exact h1.trans hdist.le
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (weyl_trig_poly hu hPmem) (ε/3) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1: 1 ≤ N:= le_trans (le_max_right _ _) hN
  have hNpos: (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have h1: dist (((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, f (u n: AddCircle (1:ℝ)))
      (((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, P (u n: AddCircle (1:ℝ))) ≤ ε/3:= by
    rw [dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum: ‖∑ n ∈ Finset.range N, (f (u n: AddCircle (1:ℝ))-P (u n: AddCircle (1:ℝ)))‖ ≤
        (N:ℝ)*(ε/3) := by
      calc
        ‖∑ n ∈ Finset.range N, (f (u n: AddCircle (1:ℝ))-P (u n: AddCircle (1:ℝ)))‖
          ≤ ∑ n ∈ Finset.range N, ‖f (u n: AddCircle (1:ℝ))-P (u n: AddCircle (1:ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range N, (ε/3) := Finset.sum_le_sum fun n _ => hpt _
        _ = (N:ℝ)*(ε/3) := by simp
    calc
      (N:ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (f (u n: AddCircle (1:ℝ))-P (u n: AddCircle (1:ℝ)))‖
        ≤ (N:ℝ)⁻¹*((N:ℝ)*(ε/3)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε/3:= inv_mul_cancel_left₀ hNpos.ne' (ε/3)
  have h2: dist (((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, P (u n: AddCircle (1:ℝ)))
      (∫ x in (0:ℝ)..1, P (x: AddCircle (1:ℝ))) < ε/3 :=
    hN₀ N (le_trans (le_max_left _ _) hN)
  have h3: dist (∫ x in (0:ℝ)..1, P (x: AddCircle (1:ℝ)))
      (∫ x in (0:ℝ)..1, f (x: AddCircle (1:ℝ))) ≤ ε/3:= by
    rw [dist_comm, dist_eq_norm]
    have hfc: IntervalIntegrable (fun x:ℝ => f (x: AddCircle (1:ℝ))) volume 0 1 :=
      (f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hPc: IntervalIntegrable (fun x:ℝ => P (x: AddCircle (1:ℝ))) volume 0 1 :=
      (P.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hfc hPc]
    have hle:= intervalIntegral.norm_integral_le_of_norm_le_const (a:= (0:ℝ)) (b:= (1:ℝ))
      (C:= ε/3) (f:= fun x:ℝ => f (x: AddCircle (1:ℝ))-P (x: AddCircle (1:ℝ)))
      (fun x _ => hpt (x: AddCircle (1:ℝ)))
    simpa using hle
  have htri:= dist_triangle4
    (((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, f (u n: AddCircle (1:ℝ)))
    (((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, P (u n: AddCircle (1:ℝ)))
    (∫ x in (0:ℝ)..1, P (x: AddCircle (1:ℝ)))
    (∫ x in (0:ℝ)..1, f (x: AddCircle (1:ℝ)))
  linarith

private lemma weyl_continuous_real {u:ℕ → ℝ} (hu: WeylCond u)
    (g: C(AddCircle (1:ℝ), ℝ)) :
    Tendsto (fun N:ℕ => ((N:ℝ)⁻¹)*∑ n ∈ Finset.range N, g (u n: AddCircle (1:ℝ)))
      atTop (nhds (∫ x in (0:ℝ)..1, g (x: AddCircle (1:ℝ)))) := by
  let f: C(AddCircle (1:ℝ), ℂ) :=
    ⟨fun x => (g x:ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hre:= (Complex.continuous_re.continuousAt.tendsto).comp (weyl_continuous_complex hu f)
  have hlhs: (fun N:ℕ =>
      ((((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, f (u n: AddCircle (1:ℝ))).re)) =
      (fun N:ℕ => ((N:ℝ)⁻¹)*∑ n ∈ Finset.range N, g (u n: AddCircle (1:ℝ))) := by
    ext N
    have hcast: ((N:ℂ)⁻¹)*∑ n ∈ Finset.range N, f (u n: AddCircle (1:ℝ)) =
        ((((N:ℝ)⁻¹)*∑ n ∈ Finset.range N, g (u n: AddCircle (1:ℝ)):ℝ):ℂ) := by
      simp [f]
    rw [hcast, Complex.ofReal_re]
  have hrhs: (∫ x in (0:ℝ)..1, f (x: AddCircle (1:ℝ))).re =
      ∫ x in (0:ℝ)..1, g (x: AddCircle (1:ℝ)) := by
    change (∫ x in (0:ℝ)..1, ((g (x: AddCircle (1:ℝ)):ℝ):ℂ)).re = _
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  simpa only [Function.comp_def, hlhs, hrhs] using hre

private lemma weyl_liftIco_real {u:ℕ → ℝ} (hu: WeylCond u)
    {f:ℝ → ℝ} (hfc: Continuous f) (hf01: f 0 = f 1) :
    Tendsto (fun N:ℕ => ((N:ℝ)⁻¹)*∑ n ∈ Finset.range N, f (Int.fract (u n)))
      atTop (nhds (∫ x in (0:ℝ)..1, f x)) := by
  have: Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  let g: C(AddCircle (1:ℝ), ℝ) :=
    ⟨AddCircle.liftIco (1:ℝ) 0 f, AddCircle.liftIco_zero_continuous hf01 hfc.continuousOn⟩
  have hg_eval: ∀ y:ℝ, g (y: AddCircle (1:ℝ)) = f (Int.fract y) := fun y => by
    change AddCircle.liftIco (1:ℝ) 0 f (y: AddCircle (1:ℝ)) = f (Int.fract y)
    rw [← coe_fract_addCircle y, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩]
  have hg_int: (∫ x in (0:ℝ)..1, g (x: AddCircle (1:ℝ))) = ∫ x in (0:ℝ)..1, f x:= by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    change AddCircle.liftIco (1:ℝ) 0 f (x: AddCircle (1:ℝ)) = f x
    exact AddCircle.liftIco_zero_coe_apply ⟨hx.1.le, hx.2⟩
  have hlim:= weyl_continuous_real hu g
  rw [hg_int] at hlim
  simpa only [hg_eval] using hlim

private noncomputable def trap (a b δ x:ℝ):ℝ :=
  max 0 (min 1 (min ((x-(a-δ))/δ) (((b+δ)-x)/δ)))

private lemma trap_continuous (a b δ:ℝ): Continuous (trap a b δ) := by
  unfold trap
  fun_prop

private lemma trap_nonneg (a b δ x:ℝ): 0 ≤ trap a b δ x :=
  le_max_left _ _

private lemma trap_le_one (a b δ x:ℝ): trap a b δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trap_eq_one_of_mem {a b δ x:ℝ} (hδ: 0 < δ) (hax: a ≤ x) (hxb: x ≤ b) :
    trap a b δ x = 1:= by
  unfold trap
  have h1: 1 ≤ (x-(a-δ))/δ:= by rw [one_le_div hδ]; linarith
  have h2: 1 ≤ ((b+δ)-x)/δ:= by rw [one_le_div hδ]; linarith
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private lemma trap_eq_zero_of_le {a b δ x:ℝ} (hδ: 0 < δ) (hx: x ≤ a-δ) :
    trap a b δ x = 0:= by
  unfold trap
  have h1: (x-(a-δ))/δ ≤ 0:= div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2: min 1 (min ((x-(a-δ))/δ) (((b+δ)-x)/δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans h1)
  exact max_eq_left h2

private lemma trap_eq_zero_of_ge {a b δ x:ℝ} (hδ: 0 < δ) (hx: b+δ ≤ x) :
    trap a b δ x = 0:= by
  unfold trap
  have h1: ((b+δ)-x)/δ ≤ 0:= div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2: min 1 (min ((x-(a-δ))/δ) (((b+δ)-x)/δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans h1)
  exact max_eq_left h2

private lemma integral_trap_le {a b δ:ℝ} (hδ: 0 < δ) (h0: 0 ≤ a-δ) (hab: a ≤ b)
    (h1: b+δ ≤ 1) :
    (∫ x in (0:ℝ)..1, trap a b δ x) ≤ (b-a)+2*δ:= by
  have hc:= trap_continuous a b δ
  have hsplit1:= (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:= volume) 0 (a-δ))
    (hc.intervalIntegrable (μ:= volume) (a-δ) (b+δ))).symm
  have hsplit2:= (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:= volume) 0 (b+δ))
    (hc.intervalIntegrable (μ:= volume) (b+δ) 1)).symm
  rw [hsplit2, hsplit1]
  have i1: (∫ x in (0:ℝ)..(a-δ), trap a b δ x) ≤ 0:= by
    have hle: (∫ x in (0:ℝ)..(a-δ), trap a b δ x) ≤ ∫ _x in (0:ℝ)..(a-δ), (0:ℝ) :=
      intervalIntegral.integral_mono_on h0 (hc.intervalIntegrable (μ:= volume) 0 (a-δ))
        intervalIntegrable_const (fun x hx => (trap_eq_zero_of_le hδ hx.2).le)
    simpa using hle
  have i2: (∫ x in (a-δ)..(b+δ), trap a b δ x) ≤ (b-a)+2*δ:= by
    have hle: (∫ x in (a-δ)..(b+δ), trap a b δ x) ≤ ∫ _x in (a-δ)..(b+δ), (1:ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hc.intervalIntegrable (μ:= volume) (a-δ) (b+δ))
        intervalIntegrable_const (fun x _ => trap_le_one a b δ x)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    linarith
  have i3: (∫ x in (b+δ)..1, trap a b δ x) ≤ 0:= by
    have hle: (∫ x in (b+δ)..1, trap a b δ x) ≤ ∫ _x in (b+δ)..1, (0:ℝ) :=
      intervalIntegral.integral_mono_on h1 (hc.intervalIntegrable (μ:= volume) (b+δ) 1)
        intervalIntegrable_const (fun x hx => (trap_eq_zero_of_ge hδ hx.1).le)
    simpa using hle
  linarith

private lemma integral_trap_ge {p q δ:ℝ} (hδ: 0 < δ) (h0: 0 ≤ p) (hpq: p ≤ q) (h1: q ≤ 1) :
    q-p ≤ ∫ x in (0:ℝ)..1, trap p q δ x:= by
  have hc:= trap_continuous p q δ
  have hsplit1:= (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:= volume) 0 p)
    (hc.intervalIntegrable (μ:= volume) p q)).symm
  have hsplit2:= (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:= volume) 0 q)
    (hc.intervalIntegrable (μ:= volume) q 1)).symm
  rw [hsplit2, hsplit1]
  have i1: 0 ≤ ∫ x in (0:ℝ)..p, trap p q δ x:= by
    have hge: (∫ _x in (0:ℝ)..p, (0:ℝ)) ≤ ∫ x in (0:ℝ)..p, trap p q δ x :=
      intervalIntegral.integral_mono_on h0 intervalIntegrable_const
        (hc.intervalIntegrable (μ:= volume) 0 p) (fun x _ => trap_nonneg p q δ x)
    simpa using hge
  have i2: q-p ≤ ∫ x in p..q, trap p q δ x:= by
    have hge: (∫ _x in p..q, (1:ℝ)) ≤ ∫ x in p..q, trap p q δ x :=
      intervalIntegral.integral_mono_on hpq intervalIntegrable_const
        (hc.intervalIntegrable (μ:= volume) p q) (fun x hx => (trap_eq_one_of_mem hδ hx.1 hx.2).ge)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hge
    exact hge
  have i3: 0 ≤ ∫ x in q..1, trap p q δ x:= by
    have hge: (∫ _x in q..1, (0:ℝ)) ≤ ∫ x in q..1, trap p q δ x :=
      intervalIntegral.integral_mono_on h1 intervalIntegrable_const
        (hc.intervalIntegrable (μ:= volume) q 1) (fun x _ => trap_nonneg p q δ x)
    simpa using hge
  linarith

private lemma weyl_interior_Icc {u:ℕ → ℝ} (hu: WeylCond u)
    {a b:ℝ} (ha: 0 < a) (hab: a ≤ b) (hb: b < 1) :
    Tendsto (fun N:ℕ =>
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)/(N:ℝ))
      atTop (nhds (b-a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound via `trap a b δ₁`
  set δ₁:ℝ:= min (ε/4) (min a (1-b))
  have hδ₁: 0 < δ₁:= lt_min (by positivity) (lt_min ha (by linarith))
  have haδ₁: 0 ≤ a-δ₁:= by
    have: δ₁ ≤ a:= (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hbδ₁: b+δ₁ ≤ 1:= by
    have: δ₁ ≤ 1-b:= (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hhi01: trap a b δ₁ 0 = trap a b δ₁ 1:= by
    rw [trap_eq_zero_of_le hδ₁ haδ₁, trap_eq_zero_of_ge hδ₁ hbδ₁]
  have hhi_lim:= weyl_liftIco_real hu (trap_continuous a b δ₁) hhi01
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhi_lim (ε/2) (by positivity)
  have hhi_int: (∫ x in (0:ℝ)..1, trap a b δ₁ x) ≤ (b-a)+ε/2:= by
    have hle:= integral_trap_le hδ₁ haδ₁ hab hbδ₁
    have hδle: δ₁ ≤ ε/4:= min_le_left _ _
    linarith
  have hupper: ∀ N ≥ max N₁ 1,
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)/(N:ℝ) <
        (b-a)+ε:= by
    intro N hN
    have hNpos: (0:ℝ) < (N:ℝ) := Nat.cast_pos.mpr (by have:= le_trans (le_max_right N₁ 1) hN; omega)
    have hcard_le: ((((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)) ≤
        ∑ m ∈ Finset.range N, trap a b δ₁ (Int.fract (u m)) := by
      have hrewrite: ((((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)) =
          ∑ m ∈ Finset.range N, if Int.fract (u m) ∈ Set.Icc a b then (1:ℝ) else 0:= by
        simp [Finset.sum_boole]
      rw [hrewrite]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with hm
      · exact (trap_eq_one_of_mem hδ₁ hm.1 hm.2).ge
      · exact trap_nonneg a b δ₁ _
    have havg_le: (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)/(N:ℝ) ≤
        ((N:ℝ)⁻¹)*∑ m ∈ Finset.range N, trap a b δ₁ (Int.fract (u m)) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
    have hd:= hN₁ N (le_trans (le_max_left N₁ 1) hN)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  -- Lower bound via `trap (a + δ₂) (b - δ₂) δ₂` when `a < b`, trivial when `a = b`
  have hlower_ex: ∃ N₂:ℕ, ∀ N ≥ N₂,
      (b-a)-ε <
        (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)/(N:ℝ) := by
    by_cases hlt: a < b
    · set δ₂:ℝ:= min (ε/4) ((b-a)/2)
      have hδ₂: 0 < δ₂:= lt_min (by positivity) (by linarith)
      have hpq: a+δ₂ ≤ b-δ₂:= by
        have: δ₂ ≤ (b-a)/2:= min_le_right _ _
        linarith
      have hlo01: trap (a+δ₂) (b-δ₂) δ₂ 0 = trap (a+δ₂) (b-δ₂) δ₂ 1:= by
        rw [trap_eq_zero_of_le hδ₂ (by linarith), trap_eq_zero_of_ge hδ₂ (by linarith)]
      have hlo_lim:= weyl_liftIco_real hu (trap_continuous (a+δ₂) (b-δ₂) δ₂) hlo01
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlo_lim (ε/2) (by positivity)
      have hlo_int: (b-a)-ε/2 ≤ ∫ x in (0:ℝ)..1, trap (a+δ₂) (b-δ₂) δ₂ x:= by
        have hge:= integral_trap_ge hδ₂ (by linarith) hpq (by linarith)
        have hδle: δ₂ ≤ ε/4:= min_le_left _ _
        linarith
      refine ⟨max N₂ 1, fun N hN => ?_⟩
      have hcard_ge: ∑ m ∈ Finset.range N, trap (a+δ₂) (b-δ₂) δ₂ (Int.fract (u m)) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ) := by
        have hrewrite: ((((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)) =
            ∑ m ∈ Finset.range N, if Int.fract (u m) ∈ Set.Icc a b then (1:ℝ) else 0:= by
          simp [Finset.sum_boole]
        rw [hrewrite]
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs with hm
        · exact trap_le_one _ _ _ _
        · rw [Set.mem_Icc, not_and_or] at hm
          rcases hm with hlt' | hgt'
          · exact (trap_eq_zero_of_le hδ₂ (by linarith)).le
          · exact (trap_eq_zero_of_ge hδ₂ (by linarith)).le
      have havg_ge: ((N:ℝ)⁻¹)*∑ m ∈ Finset.range N, trap (a+δ₂) (b-δ₂) δ₂ (Int.fract (u m)) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)/(N:ℝ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hcard_ge (by positivity)
      have hd:= hN₂ N (le_trans (le_max_left N₂ 1) hN)
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    · have heq: a = b:= le_antisymm hab (not_lt.mp hlt)
      refine ⟨0, fun N _ => ?_⟩
      have hnn: (0:ℝ) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card:ℝ)/(N:ℝ) := by
        positivity
      linarith
  obtain ⟨N₂, hN₂⟩ := hlower_ex
  refine ⟨max (max N₁ 1) N₂, fun N hN => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hu1:= hupper N (le_trans (le_max_left _ _) hN)
  have hl1:= hN₂ N (le_trans (le_max_right _ _) hN)
  constructor <;> linarith

private lemma fract_mem_Icc_zero_iff_shift {d:ℝ} (hd0: 0 ≤ d) (hd1: d < 1) (x:ℝ) :
    Int.fract x ∈ Set.Icc 0 d ↔
      Int.fract (x+(1-d)/2) ∈ Set.Icc ((1-d)/2) (d+(1-d)/2) := by
  set α:ℝ:= (1-d)/2 with hα
  set t:ℝ:= Int.fract x
  have ht0: 0 ≤ t:= Int.fract_nonneg x
  have ht1: t < 1:= Int.fract_lt_one x
  have hα0: 0 < α:= by linarith
  by_cases hlt: t+α < 1
  · have hfr: Int.fract (x+α) = t+α:= by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, hlt, ⌊x⌋, ?_⟩
      simp only [t, Int.fract]; ring
    rw [hfr, Set.mem_Icc, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  · push Not at hlt
    have hfr: Int.fract (x+α) = t+α-1:= by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋ + 1, ?_⟩
      simp only [t, Int.fract, Int.cast_add, Int.cast_one]; ring
    rw [hfr, Set.mem_Icc, Set.mem_Icc]
    constructor <;> intro h <;> linarith

private lemma weyl_zero_Icc {u:ℕ → ℝ} (hu: WeylCond u) {d:ℝ} (hd0: 0 ≤ d) (hd1: d < 1) :
    Tendsto (fun N:ℕ =>
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 d).card:ℝ)/(N:ℝ))
      atTop (nhds d) := by
  set α:ℝ:= (1-d)/2 with hα
  have hshift:= weyl_interior_Icc (weylCond_shift hu α) (a:= α) (b:= d+α)
    (by linarith) (by linarith) (by linarith)
  have heq: (fun N:ℕ =>
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 d).card:ℝ)/(N:ℝ)) =
      (fun N:ℕ =>
        (((Finset.range N).filter fun m =>
          Int.fract (u m+α) ∈ Set.Icc α (d+α)).card:ℝ)/(N:ℝ)) := by
    ext N
    congr 3
    refine Finset.filter_congr fun m _ => fract_mem_Icc_zero_iff_shift hd0 hd1 (u m)
  rw [heq]
  simpa [add_sub_cancel_right] using hshift

private lemma weyl_Icc_one {u:ℕ → ℝ} (hu: WeylCond u) {c:ℝ} (hc0: 0 < c) (hc1: c ≤ 1) :
    Tendsto (fun N:ℕ =>
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc c 1).card:ℝ)/(N:ℝ))
      atTop (nhds (1-c)) := by
  by_cases hceq: c = 1
  · subst hceq
    have hzero: (fun N:ℕ =>
        (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 1 1).card:ℝ)/(N:ℝ)) =
        fun _ => (0:ℝ) := by
      ext N
      have hempty: ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 1 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _ hm
        linarith [Int.fract_lt_one (u m), hm.1]
      rw [hempty]; simp
    rw [hzero, sub_self]
    exact tendsto_const_nhds
  · have hclt: c < 1:= lt_of_le_of_ne hc1 hceq
    have hlt_lim: Tendsto (fun N:ℕ =>
        (((Finset.range N).filter fun m => Int.fract (u m) < c).card:ℝ)/(N:ℝ))
        atTop (nhds c) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set c' : ℝ:= c-min (c/2) (ε/2) with hc'
      have hc'0: 0 ≤ c' := by have: min (c/2) (ε/2) ≤ c/2:= min_le_left _ _; linarith
      have hc'lt: c' < c:= by
        have: 0 < min (c/2) (ε/2) := lt_min (by linarith) (by linarith)
        linarith
      have hc'1: c' < 1:= lt_trans hc'lt hclt
      have hc'diff: c-c' ≤ ε/2:= by
        have: min (c/2) (ε/2) ≤ ε/2:= min_le_right _ _
        linarith
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (weyl_zero_Icc hu hc0.le hclt) (ε/2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (weyl_zero_Icc hu hc'0 hc'1) (ε/2) (by positivity)
      refine ⟨max N₁ N₂, fun N hN => ?_⟩
      have hsub1: ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 c') ⊆
          ((Finset.range N).filter fun m => Int.fract (u m) < c) := by
        intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, lt_of_le_of_lt hm.2.2 hc'lt⟩
      have hsub2: ((Finset.range N).filter fun m => Int.fract (u m) < c) ⊆
          ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 c) := by
        intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, Int.fract_nonneg _, hm.2.le⟩
      have hle1: (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 c').card:ℝ)/(N:ℝ) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) < c).card:ℝ)/(N:ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub1)) (Nat.cast_nonneg _)
      have hle2: (((Finset.range N).filter fun m => Int.fract (u m) < c).card:ℝ)/(N:ℝ) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 c).card:ℝ)/(N:ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub2)) (Nat.cast_nonneg _)
      have hd1:= hN₁ N (le_trans (le_max_left _ _) hN)
      have hd2:= hN₂ N (le_trans (le_max_right _ _) hN)
      rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢
      constructor <;> linarith
    have hcomp:= tendsto_const_nhds (x:= (1:ℝ)).sub hlt_lim
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos: (N:ℝ) ≠ 0:= Nat.cast_ne_zero.mpr (by omega)
    have hpart: ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc c 1).card +
        ((Finset.range N).filter fun m => Int.fract (u m) < c).card = N:= by
      rw [← Finset.card_union_of_disjoint]
      · have hunion: ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc c 1) ∪
            ((Finset.range N).filter fun m => Int.fract (u m) < c) = Finset.range N:= by
          ext m
          simp only [Finset.mem_union, Finset.mem_filter, Set.mem_Icc]
          constructor
          · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
          · intro hm
            rcases lt_or_ge (Int.fract (u m)) c with hlt | hge
            · exact Or.inr ⟨hm, hlt⟩
            · exact Or.inl ⟨hm, hge, (Int.fract_lt_one _).le⟩
        rw [hunion, Finset.card_range]
      · rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_filter] at hm1 hm2
        linarith [hm1.2.1, hm2.2]
    have hpartR: (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc c 1).card:ℝ) +
        (((Finset.range N).filter fun m => Int.fract (u m) < c).card:ℝ) = (N:ℝ) := by
      exact_mod_cast hpart
    field_simp [hNpos]
    linarith

end WeylEquidistributionCriterion

private lemma weyl_suffices (u:ℕ → ℝ)
    (hu: WeylEquidistributionCriterion.WeylCond u): IsEquidistributedModuloOne u:= by
  intro c d hcd hsub
  have hc0: 0 ≤ c:= (hsub ⟨le_rfl, hcd⟩).1
  have hd1: d ≤ 1:= (hsub ⟨hcd, le_rfl⟩).2
  simp only [sub_zero, div_one]
  by_cases hc: c = 0
  · subst hc
    by_cases hd: d = 1
    · subst hd
      simp only [sub_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hall: ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc (0:ℝ) 1) =
          Finset.range N:= by
        rw [Finset.filter_eq_self]
        intro m _
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hN0: (N:ℝ) ≠ 0:= Nat.cast_ne_zero.mpr (by omega)
      rw [hall, Finset.card_range, div_self hN0]
    · simp only [sub_zero]
      exact WeylEquidistributionCriterion.weyl_zero_Icc hu hcd (lt_of_le_of_ne hd1 hd)
  · have hcpos: 0 < c:= lt_of_le_of_ne hc0 (Ne.symm hc)
    by_cases hd: d = 1
    · subst hd
      exact WeylEquidistributionCriterion.weyl_Icc_one hu hcpos (by linarith)
    · exact WeylEquidistributionCriterion.weyl_interior_Icc hu hcpos hcd (lt_of_le_of_ne hd1 hd)

noncomputable section

-- Base
namespace P61

def IsPisot (θ:ℝ): Prop :=
  1 < θ ∧ IsIntegral ℤ θ ∧
    ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ:ℂ) → ‖z‖ < 1

structure Base where
  a:ℕ
  b:ℕ
  α:ℝ
  q:ℝ
  pell: a^2 = 2*b^2+1
  ha: 100 ≤ a
  hb: 1 < b
  hq₁: 0.70 ≤ q
  hq₂: q ≤ 0.72
  hα: α = (a:ℝ)+q
  hmul: α*q = (b:ℝ)

private lemma pell_large (N:ℕ) :
    ∃ a b:ℕ, N ≤ a ∧ 1 < b ∧ a^2 = 2*b^2+1:= by
  induction N with
  | zero => exact ⟨3, 2, by decide, by decide, by decide⟩
  | succ N ih =>
    obtain ⟨a, b, ha, hb, hp⟩ := ih
    refine ⟨3*a+4*b, 2*a+3*b, by omega, by omega, ?_⟩
    nlinarith

private lemma exists_q (a b:ℕ) (ha: 100 ≤ a)
    (hp: a^2 = 2*b^2+1) :
    ∃ q:ℝ, 0.70 ≤ q ∧ q ≤ 0.72 ∧ ((a:ℝ)+q)*q = b:= by
  have ha' : (100:ℝ) ≤ a:= by exact_mod_cast ha
  have hp' : (a:ℝ)^2 = 2*(b:ℝ)^2+1:= by exact_mod_cast hp
  have ha2: (100:ℝ)^2 ≤ (a:ℝ)^2:= by gcongr
  have h₀: ((a:ℝ)+0.70)*0.70 ≤ b:= by
    have h: 0.705*(a:ℝ) ≤ b:= by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith
    linarith
  have h₁: (b:ℝ) ≤ ((a:ℝ)+0.72)*0.72:= by
    have h: (b:ℝ) ≤ 0.71*(a:ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith
    linarith
  let f:= fun x:ℝ => ((a:ℝ)+x)*x
  have hf: Continuous f:= by unfold f; fun_prop
  obtain ⟨q, hq, h⟩ := intermediate_value_Icc
    (show (0.70:ℝ) ≤ 0.72 by norm_num) hf.continuousOn
    (show (b:ℝ) ∈ Set.Icc (f 0.70) (f 0.72) from ⟨h₀, h₁⟩)
  exact ⟨q, hq.1, hq.2, h⟩

lemma exists_base (N:ℕ): ∃ B: Base, N ≤ B.a:= by
  obtain ⟨a, b, ha, hb, hp⟩ := pell_large (max N 100)
  obtain ⟨hN, ha'⟩ := max_le_iff.mp ha
  obtain ⟨q, h₁, h₂, hq⟩ := exists_q a b ha' hp
  exact ⟨⟨a, b, a+q, q, hp, ha', hb, h₁, h₂, rfl, hq⟩, hN⟩

namespace Base

variable (B: Base)

lemma q_pos: 0 < B.q:= by linarith [B.hq₁]

lemma q_lt_one: B.q < 1:= by linarith [B.hq₂]

lemma alpha_ge: 100 ≤ B.α:= by
  have h: (100:ℝ) ≤ B.a:= by exact_mod_cast B.ha
  linarith [B.hα, B.q_pos]

lemma alpha_gt_two: 2 < B.α:= by linarith [B.alpha_ge]

lemma alpha_pos: 0 < B.α:= by linarith [B.alpha_ge]

lemma alpha_quad: B.α^2 = (B.a:ℝ)*B.α+B.b:= by
  linear_combination B.α*B.hα+B.hmul

lemma neg_q_quad: (-B.q)^2 = (B.a:ℝ) * -B.q+B.b:= by
  linear_combination -B.q*B.hα+B.hmul

lemma coprime: B.a.Coprime B.b:= by
  let g:= B.a.gcd B.b
  have h₁: g ∣ B.a^2:= dvd_pow (Nat.gcd_dvd_left _ _) (by decide)
  have h₂: g ∣ 2*B.b^2 :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right _ _) (by decide)) _
  rw [B.pell] at h₁
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h₂).mp h₁)

open Polynomial

lemma integral: IsIntegral ℤ B.α:= by
  refine ⟨X^2-(C (B.a:ℤ)*X+C (B.b:ℤ)), ?_, ?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [B.alpha_quad]

lemma other_root {z:ℂ} (hz: z ∈ (minpoly ℚ B.α).aroots ℂ)
    (hne: z ≠ (B.α:ℂ)): z = -(B.q:ℂ) := by
  let p:ℚ[X] := X^2-(C (B.a:ℚ)*X+C (B.b:ℚ))
  have hp: aeval B.α p = 0:= by simp [p, B.alpha_quad]
  obtain ⟨w, hw⟩ := minpoly.dvd ℚ B.α hp
  have hz' : aeval z p = 0:= by
    rw [hw, map_mul, (mem_aroots'.mp hz).2, zero_mul]
  have hαc: (B.α:ℂ) = (B.a:ℂ)+B.q:= by exact_mod_cast B.hα
  have hbc: (B.α:ℂ)*B.q = B.b:= by exact_mod_cast B.hmul
  have hpz: (z-B.α)*(z+B.q) = 0:= by
    simp [p] at hz'
    linear_combination hz' - z*hαc-hbc
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hpz).resolve_left (sub_ne_zero.mpr hne))

lemma isPisot: IsPisot B.α:= by
  refine ⟨by linarith [B.alpha_ge], B.integral, ?_⟩
  intro z hz hne
  rw [B.other_root hz hne, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos B.q_pos]
  exact B.q_lt_one

end Base

end P61

-- Join
section
open Finset Filter Topology

namespace P61

noncomputable def e (x:ℝ):ℂ :=
  Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

lemma norm_e (x:ℝ): ‖e x‖ = 1:= Complex.norm_exp_ofReal_mul_I _

def GoodWords (obs: (ℕ → Bool) → ℕ → ℝ): Prop :=
  ∀ N:ℕ, 0 < N → ∀ ε:ℝ, 0 < ε →
    ∃ (L:ℕ) (u:ℕ → Bool), 0 < L ∧
      ∀ (w:ℕ → Bool) (a:ℕ), (∀ i < L, w (a+i) = u i) →
        ∀ k:ℤ, k ≠ 0 → k.natAbs ≤ N →
          ‖∑ i ∈ range L, e (k*obs w (a+i))‖ ≤ ε*L

namespace Join

private def level (L:ℕ → ℕ) (a:ℕ) :=
  Nat.findGreatest (fun j => j*L j ≤ a) a

private lemma level_spec (L:ℕ → ℕ) (a:ℕ) :
    level L a*L (level L a) ≤ a :=
  Nat.findGreatest_spec (P:= fun j => j*L j ≤ a) (Nat.zero_le a) (by simp)

private lemma level_ge (L:ℕ → ℕ) (N:ℕ) {a:ℕ} (ha: max N (N*L N) ≤ a) :
    N ≤ level L a :=
  Nat.le_findGreatest (P:= fun j => j*L j ≤ a)
    (max_le_iff.mp ha).1 (max_le_iff.mp ha).2

private def cut (D:ℕ → ℕ):ℕ → ℕ
  | 0 => 0
  | i+1 => cut D i+D (cut D i)

private lemma cut_mono {D:ℕ → ℕ} (hD: ∀ a, 0 < D a): StrictMono (cut D) :=
  strictMono_nat_of_lt_succ fun i => Nat.lt_add_of_pos_right (hD (cut D i))

private def owner (D:ℕ → ℕ) (n:ℕ) :=
  Nat.findGreatest (fun i => cut D i ≤ n) n

private lemma owner_le (D:ℕ → ℕ) (n:ℕ): cut D (owner D n) ≤ n :=
  Nat.findGreatest_spec (P:= fun i => cut D i ≤ n) (Nat.zero_le n) (Nat.zero_le n)

private lemma owner_ge {D:ℕ → ℕ} (hD: ∀ a, 0 < D a) {i n:ℕ}
    (hi: cut D i ≤ n): i ≤ owner D n :=
  Nat.le_findGreatest (P:= fun t => cut D t ≤ n) (((cut_mono hD).id_le i).trans hi) hi

private lemma owner_lt {D:ℕ → ℕ} (hD: ∀ a, 0 < D a) (n:ℕ) :
    n < cut D (owner D n+1) := by
  by_contra! h
  exact (Nat.not_succ_le_self _) (owner_ge hD h)

private lemma concat {D:ℕ → ℕ} (hD: ∀ a, 0 < D a) (u:ℕ → ℕ → Bool) :
    ∃ w:ℕ → Bool, ∀ i, ∀ t < D (cut D i), w (cut D i+t) = u (cut D i) t:= by
  refine ⟨fun n => u (cut D (owner D n)) (n-cut D (owner D n)), ?_⟩
  intro i t ht
  have he: owner D (cut D i+t) = i:= by
    apply le_antisymm _ (owner_ge hD (Nat.le_add_right _ _))
    apply Nat.le_of_lt_succ
    apply (cut_mono hD).lt_iff_lt.mp
    exact (owner_le D _).trans_lt (Nat.add_lt_add_left ht _)
  simp only [he, Nat.add_sub_cancel_left]

private lemma sum_bound {z:ℕ → ℂ} (hz: ∀ n, ‖z n‖ = 1) (n:ℕ) :
    ‖∑ t ∈ range n, z t‖ ≤ n:= by
  simpa [hz] using norm_sum_le (range n) z

private lemma at_cut {D:ℕ → ℕ} (hD: ∀ a, 0 < D a) {z:ℕ → ℂ}
    (hz: ∀ n, ‖z n‖ = 1) {δ:ℝ} (hδ: 0 < δ) (C:ℕ)
    (h: ∀ i, C ≤ cut D i →
      ‖∑ t ∈ range (D (cut D i)), z (cut D i+t)‖ ≤ δ*D (cut D i)) (i:ℕ) :
    ‖∑ t ∈ range (cut D i), z t‖ ≤ (cut D C:ℝ)+δ*cut D i:= by
  induction i with
  | zero => simp [cut]
  | succ i ih =>
    by_cases hi: i < C
    · refine (sum_bound hz _).trans (le_add_of_le_of_nonneg ?_ (by positivity))
      exact_mod_cast (cut_mono hD).monotone hi
    have h' := h i (le_trans (le_of_not_gt hi) ((cut_mono hD).id_le i))
    rw [cut, sum_range_add, Nat.cast_add, mul_add, ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add ih h')

private lemma between_cuts {D:ℕ → ℕ} (hD: ∀ a, 0 < D a) {z:ℕ → ℂ}
    (hz: ∀ n, ‖z n‖ = 1) {δ:ℝ} (hδ: 0 < δ) (C:ℕ)
    (h: ∀ i, C ≤ cut D i →
      ‖∑ t ∈ range (D (cut D i)), z (cut D i+t)‖ ≤ δ*D (cut D i) ∧
      (D (cut D i):ℝ) ≤ δ*cut D i) (n:ℕ) (hn: cut D C ≤ n) :
    ‖∑ t ∈ range n, z t‖ ≤ (cut D C:ℝ)+δ*n+δ*n:= by
  let i:= owner D n
  let r:= n-cut D i
  have hi: cut D i ≤ n:= owner_le D n
  have ht: n < cut D i+D (cut D i) := owner_lt hD n
  have he: cut D i+r = n:= Nat.add_sub_of_le hi
  have hr: r ≤ D (cut D i) := by omega
  have hC: C ≤ cut D i:= le_trans (owner_ge hD hn) ((cut_mono hD).id_le i)
  have hbound:= at_cut hD hz hδ C (fun j hj => (h j hj).1) i
  have hmul: δ*(cut D i:ℝ) ≤ δ*n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hδ.le
  have hlast: ‖∑ t ∈ range r, z (cut D i+t)‖ ≤ δ*n:= by
    refine (sum_bound (z:= fun t => z (cut D i+t)) (fun _ => hz _) r).trans ?_
    exact le_trans (by exact_mod_cast hr: (r:ℝ) ≤ D (cut D i)) ((h i hC).2.trans hmul)
  calc
    _ = ‖(∑ t ∈ range (cut D i), z t)+∑ t ∈ range r, z (cut D i+t)‖ := by
      rw [← sum_range_add, he]
    _ ≤ _:= (norm_add_le _ _).trans (add_le_add
      (hbound.trans (add_le_add le_rfl hmul)) hlast)

private lemma avg_zero {D:ℕ → ℕ} (hD: ∀ a, 0 < D a) {z:ℕ → ℂ}
    (hz: ∀ n, ‖z n‖ = 1)
    (h: ∀ δ:ℝ, 0 < δ → ∃ C:ℕ, ∀ i, C ≤ cut D i →
      ‖∑ t ∈ range (D (cut D i)), z (cut D i+t)‖ ≤ δ*D (cut D i) ∧
      (D (cut D i):ℝ) ≤ δ*cut D i) :
    Tendsto (fun n:ℕ => (∑ t ∈ range n, z t)/(n:ℂ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ: 0 < ε/3:= by positivity
  obtain ⟨C, hC⟩ := h _ hδ
  have hsmall: ∀ᶠ n:ℕ in atTop, (cut D C:ℝ)/n < ε/3 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop (cut D C), eventually_gt_atTop 0, hsmall] with n hn hp hs
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hp']
  refine (between_cuts hD hz hδ C hC n hn).trans_lt ?_
  linarith [(div_lt_iff₀ hp').mp hs]

end Join

open Join in

lemma join_words {obs: (ℕ → Bool) → ℕ → ℝ} (h: GoodWords obs) :
    ∃ w:ℕ → Bool, ∀ k:ℤ, k ≠ 0 →
      Tendsto (fun n:ℕ => (∑ i ∈ range n, e (k*obs w i))/(n:ℂ)) atTop (𝓝 0) := by
  choose L u hL hu using fun j:ℕ =>
    h (j+1) (Nat.succ_pos _) (1/((j:ℝ)+1)) (by positivity)
  let D:= fun a => L (level L a)
  have hD: ∀ a, 0 < D a:= fun a => hL (level L a)
  obtain ⟨w, hw⟩ := concat hD (fun a => u (level L a))
  refine ⟨w, fun k hk => avg_zero hD (z:= fun i => e (k*obs w i)) (fun _ => norm_e _) ?_⟩
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let N:= max (m+1) k.natAbs
  refine ⟨max N (N*L N), fun i hi => ?_⟩
  let a:= cut D i
  let j:= level L a
  have hN: N ≤ j:= level_ge L N hi
  have hj: m+1 ≤ j:= (le_max_left _ _).trans hN
  have hj' : (m:ℝ)+1 ≤ j:= by exact_mod_cast hj
  have hsmall: 1/(j:ℝ) ≤ δ :=
    (one_div_le_one_div_of_le (by positivity) hj').trans hm.le
  constructor
  · have hk' : k.natAbs ≤ j+1:= le_trans ((le_max_right _ _).trans hN) (Nat.le_succ _)
    have hjp: 0 < (j:ℝ) := by linarith
    have he: 1/((j:ℝ)+1) ≤ δ :=
      (one_div_le_one_div_of_le hjp (by linarith)).trans hsmall
    exact (hu j w a (hw i) k hk hk').trans
      (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  · have he: (j:ℝ)*L j ≤ a:= by exact_mod_cast level_spec L a
    have hjp: 0 < (j:ℝ) := by linarith
    calc
      (D a:ℝ) = 1/(j:ℝ)*(j*(L j:ℝ)) := by
        rw [← mul_assoc, one_div, inv_mul_cancel₀ hjp.ne', one_mul]
      _ ≤ δ*a:= mul_le_mul hsmall he (by positivity) hδ.le

end P61
end

-- Frequency
section
open Finset

namespace P61.Base

variable (B: Base)

def Valid (i:ℕ × ℤ): Prop:= i.2 ≠ 0 ∧ ¬ (B.b:ℤ) ∣ i.2

noncomputable def lam (i:ℕ × ℤ):ℝ:= (-B.α)^i.1*i.2

noncomputable def mu (i:ℕ × ℤ):ℝ:= B.q^i.1*i.2

noncomputable def mass (i:ℕ × ℤ):ℝ:= |B.lam i|

noncomputable def slope (x y:ℝ):ℝ:= x*((1+B.q)/B.q)+y*(1-B.α⁻¹)

noncomputable def theta (i:ℕ × ℤ):ℝ:= B.slope (B.lam i) (B.mu i)

def depth (k:ℤ):ℕ :=
  Nat.findGreatest (fun j => (B.b:ℤ)^j ∣ k) k.natAbs

lemma depth_le (k:ℤ): B.depth k ≤ k.natAbs:= Nat.findGreatest_le _

def reduced (k:ℤ):ℕ × ℤ:= (B.depth k, k/(B.b:ℤ)^B.depth k)

lemma reduced_eq (k:ℤ): (B.b:ℤ)^B.depth k*(B.reduced k).2 = k :=
  Int.mul_ediv_cancel' (Nat.findGreatest_spec (P:= fun j => (B.b:ℤ)^j ∣ k)
    (Nat.zero_le k.natAbs) (by simp))

lemma reduced_valid {k:ℤ} (hk: k ≠ 0): B.Valid (B.reduced k) := by
  constructor
  · intro h
    apply hk
    rw [← B.reduced_eq k, h, mul_zero]
  · rintro ⟨m, hm⟩
    have hd: (B.b:ℤ)^(B.depth k+1) ∣ k:= by
      refine ⟨m, ?_⟩
      rw [pow_succ, mul_assoc, ← hm, B.reduced_eq]
    have hn:= Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natAbs_dvd_natAbs.mpr hd)
    rw [Int.natAbs_pow, Int.natAbs_natCast] at hn
    exact Nat.findGreatest_is_greatest (P:= fun j => (B.b:ℤ)^j ∣ k)
      (Nat.lt_succ_self (B.depth k)) ((Nat.lt_pow_self B.hb).trans_le hn).le hd

def freqSet (N:ℕ): Finset (ℕ × ℤ) :=
  (((Icc (-(N:ℤ)) N).erase 0).image B.reduced)

lemma reduced_mem {N:ℕ} {k:ℤ} (hk: k ≠ 0) (hkn: k.natAbs ≤ N) :
    B.reduced k ∈ B.freqSet N:= by
  have ha: |k| ≤ (N:ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hkn
  exact mem_image.mpr ⟨k, mem_erase.mpr ⟨hk, mem_Icc.mpr (abs_le.mp ha)⟩, rfl⟩

lemma freqSet_valid {N:ℕ} {i:ℕ × ℤ} (hi: i ∈ B.freqSet N): B.Valid i:= by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
  exact B.reduced_valid (mem_erase.mp hk).1

def freqTrace:ℕ → ℤ
  | 0 => 2
  | 1 => -(B.a:ℤ)
  | j+2 => -(B.a:ℤ)*freqTrace (j+1)+B.b*freqTrace j

lemma freqTrace_eq: ∀ j:ℕ, (B.freqTrace j:ℝ) = (-B.α)^j+B.q^j
  | 0 => by norm_num [freqTrace]
  | 1 => by simp [freqTrace, B.hα]
  | j+2 => by
    have hq: B.q^2 = -(B.a:ℝ)*B.q+B.b:= by nlinarith [B.neg_q_quad]
    have hα: (-B.α)^2 = -(B.a:ℝ) * -B.α+B.b:= by nlinarith [B.alpha_quad]
    rw [freqTrace, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_natCast, freqTrace_eq (j+1), freqTrace_eq j,
      pow_add _ j 2, pow_add _ j 2, hq, hα, pow_succ, pow_succ]
    ring

lemma freqTrace_mod (j:ℕ) :
    B.freqTrace (j+1) ≡ (-(B.a:ℤ))^(j+1) [ZMOD (B.b:ℤ)] := by
  induction j with
  | zero => simp [freqTrace]
  | succ j ih =>
    have hm: (B.b:ℤ)*B.freqTrace j ≡ 0 [ZMOD (B.b:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rw [freqTrace, pow_succ' _ (j+1)]
    simpa only [add_zero] using (ih.mul_left (-(B.a:ℤ))).add hm

def numerator (i:ℕ × ℤ):ℤ :=
  ((B.b:ℤ)*B.freqTrace i.1-B.freqTrace (i.1+1))*i.2

lemma theta_num (i:ℕ × ℤ): (B.b:ℝ)*B.theta i = B.numerator i:= by
  have hx: (B.b:ℝ)*((1+B.q)/B.q) = B.b+B.α:= by
    have hq:= B.q_pos
    field_simp
    nlinarith [B.hmul]
  have hy: (B.b:ℝ)*(1-B.α⁻¹) = B.b-B.q:= by
    have hα:= B.alpha_pos
    field_simp
    nlinarith [B.hmul]
  rw [theta, slope, mul_add, mul_left_comm, hx, mul_left_comm (B.b:ℝ), hy,
    lam, mu, numerator]
  push_cast
  rw [B.freqTrace_eq, B.freqTrace_eq, pow_succ, pow_succ]
  ring

lemma bpos_real: (0:ℝ) < B.b:= by exact_mod_cast Nat.zero_lt_of_lt B.hb

lemma theta_integer (i:ℕ × ℤ) (hi: (B.b:ℤ) ∣ i.2) :
    ∃ z:ℤ, B.theta i = z:= by
  obtain ⟨k, hk⟩ := hi
  refine ⟨((B.b:ℤ)*B.freqTrace i.1-B.freqTrace (i.1+1))*k, ?_⟩
  apply mul_left_cancel₀ B.bpos_real.ne'
  rw [B.theta_num, numerator, hk]
  push_cast
  ring

lemma theta_ne_int {i:ℕ × ℤ} (hi: B.Valid i) (z:ℤ): B.theta i ≠ z:= by
  intro he
  have h:= B.theta_num i
  rw [he] at h
  have hd: (B.b:ℤ) ∣ B.numerator i:= ⟨z, by exact_mod_cast h.symm⟩
  rw [numerator, sub_mul] at hd
  have hd' : (B.b:ℤ) ∣ B.freqTrace (i.1+1)*i.2 :=
    (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp hd
  have hr:= (B.freqTrace_mod i.1).mul_right i.2
  have hc: IsCoprime (B.b:ℤ) ((-(B.a:ℤ))^(i.1+1)) :=
    B.coprime.isCoprime.symm.neg_right.pow_right
  exact hi.2 (hc.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp
    (hr.symm.trans (Int.modEq_zero_iff_dvd.mpr hd'))))

def Shift (Φ:ℕ → ℝ → ℝ → ℂ) (Q:ℕ): Prop :=
  ∀ l < Q, ∀ x y, (∃ z:ℤ, B.slope x y = z) →
    ‖Φ (l+1) x y‖ = ‖Φ l (-x/B.q) (B.α⁻¹*y)‖

private lemma lam_step (j:ℕ) (k:ℤ) :
    -B.lam (j, (B.b:ℤ)*k)/B.q = B.lam (j+1, k) := by
  rw [div_eq_iff B.q_pos.ne']
  simp only [lam, Int.cast_mul, Int.cast_natCast, pow_succ, ← B.hmul]
  ring

private lemma mu_step (j:ℕ) (k:ℤ) :
    B.α⁻¹*B.mu (j, (B.b:ℤ)*k) = B.mu (j+1, k) := by
  rw [← div_eq_inv_mul, div_eq_iff B.alpha_pos.ne']
  simp only [mu, Int.cast_mul, Int.cast_natCast, pow_succ, ← B.hmul]
  ring

variable {Φ:ℕ → ℝ → ℝ → ℂ} {Q L N:ℕ} {δ:ℝ}

lemma shift_many (hs: B.Shift Φ Q) (j d:ℕ) (k:ℤ) (hQ: L+d ≤ Q) :
    ‖Φ (L+d) (B.lam (j, (B.b:ℤ)^d*k)) (B.mu (j, (B.b:ℤ)^d*k))‖ =
      ‖Φ L (B.lam (j+d, k)) (B.mu (j+d, k))‖ := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    let m:= (B.b:ℤ)^d*k
    have hint:= B.theta_integer (j, (B.b:ℤ)*m) (dvd_mul_right _ _)
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, hs (L+d) (by omega) _ _ hint,
      B.lam_step, B.mu_step, show j+(d+1) = j+1+d by omega]
    exact ih (j+1) (by omega)

lemma reduce_eq (hs: B.Shift Φ Q) (k:ℤ) (hQ: L+B.depth k ≤ Q) :
    ‖Φ (L+B.depth k) k k‖ = ‖Φ L (B.lam (B.reduced k)) (B.mu (B.reduced k))‖ := by
  have h:= B.shift_many hs 0 (B.depth k) (B.reduced k).2 hQ
  rw [B.reduced_eq k, Nat.zero_add] at h
  simpa only [lam, mu, reduced, pow_zero, one_mul] using h

lemma reduce_bound (hs: B.Shift Φ Q) (hQ: L+N ≤ Q)
    (h: ∀ i ∈ B.freqSet N, ‖Φ L (B.lam i) (B.mu i)‖ ≤ δ)
    (k:ℤ) (hk: k ≠ 0) (hkn: k.natAbs ≤ N) :
    ‖Φ (L+B.depth k) k k‖ ≤ δ:= by
  rw [B.reduce_eq hs k (by have:= B.depth_le k; omega)]
  exact h _ (B.reduced_mem hk hkn)

end P61.Base
end

-- Orbit
namespace P61

def bit (u: Bool):ℝ:= if u then 1 else 0

lemma bit_nonneg (u: Bool): 0 ≤ bit u:= by cases u <;> norm_num [bit]
lemma bit_le_one (u: Bool): bit u ≤ 1:= by cases u <;> norm_num [bit]

def point (α:ℝ) (ε:ℕ → Bool):ℝ :=
  (α-1)*∑' k:ℕ, bit (ε k)*α⁻¹^(k+1)

def prefixSum (x:ℝ) (ε:ℕ → Bool):ℕ → ℝ
  | 0 => 0
  | n+1 => prefixSum x ε n*x+bit (ε n)

def past (q:ℝ) (ε:ℕ → Bool) (t:ℕ):ℝ :=
  (1+q)*prefixSum (-q) ε t-1/2

def future (r:ℝ) (ε:ℕ → Bool) (t:ℕ):ℝ :=
  (1-r)*∑' j:ℕ, bit (ε (t+j))*r^j

def futureN (r:ℝ) (ε:ℕ → Bool) (t L:ℕ):ℝ :=
  (1-r)*∑ j ∈ Finset.range L, bit (ε (t+j))*r^j

variable {q r α:ℝ} (ε:ℕ → Bool)

lemma prefixSum_eq (x:ℝ) (t:ℕ) :
    prefixSum x ε t = ∑ j ∈ Finset.range t, bit (ε (t-1-j))*x^j:= by
  induction t with
  | zero => simp [prefixSum]
  | succ t ih =>
    rw [prefixSum, ih, Finset.sum_mul, Finset.sum_range_succ']
    simp [pow_succ, mul_assoc, Nat.sub_sub, Nat.add_comm]

@[simp] theorem past_zero: past q ε 0 = -(1/2:ℝ) := by simp [past, prefixSum]

lemma past_step (t:ℕ) :
    past q ε (t+1) = -q*past q ε t+(1+q)*(bit (ε t)-1/2) := by
  unfold past
  rw [prefixSum]
  ring

lemma future_summable (hr: 0 ≤ r) (hr' : r < 1) (t:ℕ) :
    Summable (fun j:ℕ => bit (ε (t+j))*r^j) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (bit_nonneg _) (pow_nonneg hr j))
    (fun j => ?_) (summable_geometric_of_lt_one hr hr')
  exact mul_le_of_le_one_left (pow_nonneg hr _) (bit_le_one _)

lemma future_mem (hr: 0 ≤ r) (hr' : r < 1) (t:ℕ) :
    future r ε t ∈ Set.Icc (0:ℝ) 1:= by
  have h:= sub_pos.mpr hr'
  refine ⟨mul_nonneg h.le (tsum_nonneg fun j =>
    mul_nonneg (bit_nonneg _) (pow_nonneg hr j)), ?_⟩
  have he:= (future_summable ε hr hr' t).tsum_le_tsum
    (fun j => mul_le_of_le_one_left (pow_nonneg hr j) (bit_le_one _))
    (summable_geometric_of_lt_one hr hr')
  rw [tsum_geometric_of_lt_one hr hr'] at he
  exact (mul_le_mul_of_nonneg_left he h.le).trans (mul_inv_cancel₀ h.ne').le

lemma future_split (hr: 0 ≤ r) (hr' : r < 1) (t L:ℕ) :
    future r ε t = futureN r ε t L+r^L*future r ε (t+L) := by
  unfold future futureN
  rw [← (future_summable ε hr hr' t).sum_add_tsum_nat_add L, mul_add]
  congr 1
  rw [mul_left_comm (r^L)]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Nat.add_comm j L, ← add_assoc, pow_add]
  ring

lemma future_tail (hr: 0 ≤ r) (hr' : r < 1) (t L:ℕ) :
    |future r ε t-futureN r ε t L| ≤ r^L:= by
  rw [future_split ε hr hr' t L, add_sub_cancel_left]
  have hf:= future_mem ε hr hr' (t+L)
  have hp:= pow_nonneg hr L
  rw [abs_of_nonneg (mul_nonneg hp hf.1)]
  exact mul_le_of_le_one_right hp hf.2

lemma future_step (hr: 0 ≤ r) (hr' : r < 1) (t:ℕ) :
    future r ε t = (1-r)*bit (ε t)+r*future r ε (t+1) := by
  simpa [futureN] using future_split ε hr hr' t 1

lemma point_eq_future (hα: 1 < α): point α ε = future α⁻¹ ε 0:= by
  have ha: α ≠ 0:= by linarith
  unfold point future
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Nat.zero_add, pow_succ]
  field_simp

lemma point_split (hα: 1 < α) (t:ℕ) :
    point α ε*α^t = (α-1)*prefixSum α ε t+future α⁻¹ ε t:= by
  have ha: 0 < α:= by linarith
  induction t with
  | zero => simp [point_eq_future ε hα, prefixSum]
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, ih, prefixSum,
      future_step ε (inv_pos.mpr ha).le (inv_lt_one_of_one_lt₀ hα)]
    field_simp
    ring

namespace Base

def tracePow (B: Base):ℕ → ℤ
  | 0 => 2
  | 1 => B.a
  | j+2 => (B.a:ℤ)*tracePow B (j+1)+B.b*tracePow B j

variable (B: Base)

lemma trace_eq: ∀ j:ℕ, (B.tracePow j:ℝ) = B.α^j+(-B.q)^j
  | 0 => by norm_num [tracePow]
  | 1 => by simp [tracePow, B.hα]
  | j+2 => by
    rw [tracePow, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, trace_eq (j+1), trace_eq j,
      pow_add _ j 2, pow_add _ j 2, B.alpha_quad, B.neg_q_quad,
      pow_succ, pow_succ]
    ring

lemma trace_step (j:ℕ) :
    (B.α-1)*B.α^j-(1+B.q)*(-B.q)^j =
      ((B.tracePow (j+1)-B.tracePow j:ℤ):ℝ) := by
  rw [Int.cast_sub, B.trace_eq, B.trace_eq, pow_succ, pow_succ]
  ring

lemma prefix_integral (t j:ℕ) :
    ∃ z:ℤ, (B.α-1)*B.α^j*prefixSum B.α ε t -
      (1+B.q)*(-B.q)^j*prefixSum (-B.q) ε t = (z:ℝ) := by
  induction t generalizing j with
  | zero => exact ⟨0, by simp [prefixSum]⟩
  | succ t ih =>
    obtain ⟨z, hz⟩ := ih (j+1)
    rw [pow_succ, pow_succ] at hz
    rw [prefixSum, prefixSum]
    cases h: ε t with
    | false =>
      refine ⟨z, ?_⟩
      rw [← hz]
      norm_num [bit]
      ring
    | true =>
      refine ⟨z+(B.tracePow (j+1)-B.tracePow j), ?_⟩
      rw [Int.cast_add, ← hz, ← B.trace_step]
      norm_num [bit]
      ring

lemma orbit (t:ℕ) :
    ∃ z:ℤ, point B.α ε*B.α^t =
      (z:ℝ)+(past B.q ε t+1/2+future B.α⁻¹ ε t) := by
  obtain ⟨z, hz⟩ := B.prefix_integral ε t 0
  refine ⟨z, ?_⟩
  simp only [pow_zero, mul_one] at hz
  rw [point_split ε (by linarith [B.alpha_ge]), ← hz, past]
  ring

lemma fract_orbit (t:ℕ) :
    Int.fract (point B.α ε*B.α^t) =
      Int.fract (past B.q ε t+1/2+future B.α⁻¹ ε t) := by
  obtain ⟨z, hz⟩ := B.orbit ε t
  rw [hz, Int.fract_intCast_add]

end Base

end P61

-- OrbitWindow
section
open Finset

namespace P61

def state (q:ℝ) (u:ℕ → Bool) (x:ℝ):ℕ → ℝ
  | 0 => x
  | t+1 => -q*state q u x t+(1+q)*(bit (u t)-1/2)

lemma state_sub (q:ℝ) (u:ℕ → Bool) (x y:ℝ) (t:ℕ) :
    state q u x t-state q u y t = (-q)^t*(x-y) := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [state, state, add_sub_add_right_eq_sub, ← mul_sub, ih, pow_succ]
    ring

lemma past_on_word (q:ℝ) (ε u:ℕ → Bool) (a Q t:ℕ)
    (hw: ∀ i < Q, ε (a+i) = u i) (ht: t ≤ Q) :
    past q ε (a+t) = state q u (past q ε a) t:= by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [← Nat.add_assoc, past_step, ih (by omega), hw t (by omega), state]

lemma past_error {q:ℝ} (hq: 0 ≤ q) (ε u:ℕ → Bool) (a Q t:ℕ) (x C:ℝ)
    (hw: ∀ i < Q, ε (a+i) = u i) (ht: t ≤ Q) (hc: |past q ε a-x| ≤ C) :
    |past q ε (a+t)-state q u x t| ≤ C*q^t:= by
  rw [past_on_word q ε u a Q t hw ht, state_sub, abs_mul, abs_pow,
    abs_neg, abs_of_nonneg hq, mul_comm]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)

lemma futureN_on_word (r:ℝ) (ε u:ℕ → Bool) (a Q t L:ℕ)
    (hw: ∀ i < Q, ε (a+i) = u i) (ht: t+L ≤ Q) :
    futureN r ε (a+t) L = futureN r u t L:= by
  unfold futureN
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_assoc, hw (t+i) (by have:= mem_range.mp hi; omega)]

lemma e_add (x y:ℝ): e (x+y) = e x*e y:= by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma e_int (z:ℤ): e (z:ℝ) = 1:= by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

lemma e_int_shift (k z:ℤ) (x:ℝ) :
    e (k*((z:ℝ)+x)) = e (k*x) := by
  rw [mul_add, e_add, ← Int.cast_mul, e_int, one_mul]

lemma e_lipschitz (x y:ℝ): ‖e x-e y‖ ≤ 2*Real.pi * |x-y| := by
  have h: e x-e y = (e (x-y)-1)*e y:= by
    rw [sub_mul, one_mul, ← e_add, sub_add_cancel]
  rw [h, norm_mul, norm_e, mul_one]
  have he:= Real.norm_exp_I_mul_ofReal_sub_one_le (x:= 2*Real.pi*(x-y))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity: 0 < 2*Real.pi),
    mul_comm Complex.I] at he
  exact he

lemma e_mul_lipschitz (k x y:ℝ) :
    ‖e (k*x)-e (k*y)‖ ≤ 2*Real.pi * |k| * |x-y| := by
  simpa only [← mul_sub, abs_mul, mul_assoc] using e_lipschitz (k*x) (k*y)

namespace Base

variable (B: Base)

lemma past_bound (ε:ℕ → Bool) (a:ℕ): |past B.q ε a| ≤ 7:= by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have hb: |bit (ε a)-1/2| ≤ 1/2:= by
      cases ε a <;> norm_num [bit]
    rw [past_step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos B.q_pos,
      abs_of_pos (by linarith [B.q_pos]: 0 < 1+B.q)]
    have hq:= B.q_pos
    nlinarith [B.hq₂]

lemma r_pos: 0 < B.α⁻¹:= inv_pos.mpr B.alpha_pos

lemma r_lt_one: B.α⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [B.alpha_ge])

lemma phase_error (ε u:ℕ → Bool) (a Q t L:ℕ) (k:ℤ) (x C:ℝ)
    (hw: ∀ i < Q, ε (a+i) = u i) (ht: t+L ≤ Q) (hc: |past B.q ε a-x| ≤ C) :
    ‖e (k*(point B.α ε*B.α^(a+t))) -
      e (k*(state B.q u x t+1/2+futureN B.α⁻¹ u t L))‖ ≤
        2*Real.pi * |(k:ℝ)| * (C*B.q^t+B.α⁻¹^L) := by
  obtain ⟨z, hz⟩ := B.orbit ε (a+t)
  rw [hz, e_int_shift]
  refine (e_mul_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_sub_add_comm, add_sub_add_right_eq_sub, ← futureN_on_word _ ε u a Q t L hw ht]
  exact (abs_add_le _ _).trans (add_le_add
    (past_error B.q_pos.le ε u a Q t x C hw (by omega) hc)
    (future_tail ε B.r_pos.le B.r_lt_one (a+t) L))

end Base

end P61
end

-- OrbitBlock
section
open Finset

namespace P61.Base

variable (B: Base)

def window (u:ℕ → Bool) (x:ℝ) (k:ℤ) (t L:ℕ):ℂ :=
  e (k*(state B.q u x t+futureN B.α⁻¹ u t L))

def prediction (u:ℕ → Bool) (k:ℤ) (Q L:ℕ):ℂ :=
  e ((k:ℝ)/2)*∑ i ∈ range (Q-L), B.window u 0 k (i+1) L

lemma window_error (u:ℕ → Bool) (x:ℝ) (k:ℤ) (t L:ℕ) (hx: |x| ≤ 7) :
    ‖B.window u 0 k t L-B.window u x k t L‖ ≤
      2*Real.pi * |(k:ℝ)| * (7*B.q^t) := by
  refine (e_mul_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_sub_add_right_eq_sub, state_sub, abs_mul, abs_pow, abs_neg, abs_of_pos B.q_pos,
    zero_sub, abs_neg, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (pow_nonneg B.q_pos.le _)

private lemma sum_initial (n:ℕ) :
    (∑ i ∈ range n, 7*B.q^(i+1)) ≤ 25:= by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ _ (Nat.succ _), ← mul_assoc, ← Finset.sum_mul]
    have h:= mul_le_mul_of_nonneg_right ih B.q_pos.le
    norm_num at *
    linarith [B.hq₂]

lemma sum_window_bound (z:ℕ → ℂ) (Q L:ℕ) (K η:ℝ) (hK: 0 ≤ K) (hη: 0 ≤ η)
    (hz: ∀ i < Q-L, ‖z i‖ ≤ K*(7*B.q^(i+1)+η)) :
    ‖∑ i ∈ range (Q-L), z i‖ ≤ K*(25+Q*η) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i hi => hz i (mem_range.mp hi))).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (B.sum_initial _)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le Q L) hη)) hK

lemma block_error (ε u:ℕ → Bool) (a Q L:ℕ) (k:ℤ) (K η:ℝ)
    (hw: ∀ i < Q, ε (a+i) = u i) (hL: L ≤ Q)
    (hK: 2*Real.pi * |(k:ℝ)| ≤ K) (hη: B.α⁻¹^L ≤ η) :
    ‖(∑ i ∈ range Q, e (k*(point B.α ε*B.α^(a+i+1)))) -
      B.prediction u k Q L‖ ≤ L+K*(25+Q*η) := by
  let f:= fun i:ℕ => e (k*(point B.α ε*B.α^(a+i+1)))
  let g:= fun i:ℕ => e ((k:ℝ)/2)*B.window u 0 k (i+1) L
  have hK' : 0 ≤ K:= le_trans (by positivity) hK
  have hη' : 0 ≤ η:= le_trans (pow_nonneg B.r_pos.le _) hη
  have hm: ‖∑ i ∈ range (Q-L), (f i-g i)‖ ≤ K*(25+Q*η) := by
    refine B.sum_window_bound _ _ _ _ _ hK' hη' ?_
    intro i hi
    have he: g i = e (k*(state B.q u 0 (i+1)+1/2 +
        futureN B.α⁻¹ u (i+1) L)) := by
      unfold g window
      rw [← e_add]
      congr 1
      ring
    rw [he]
    unfold f
    rw [Nat.add_assoc a i 1]
    refine (B.phase_error ε u a Q (i+1) L k 0 7 hw (by omega)
      (by simpa using B.past_bound ε a)).trans ?_
    have hq:= B.q_pos
    have hr:= B.r_pos
    exact mul_le_mul hK (add_le_add le_rfl hη) (by positivity) hK'
  have he: ‖∑ i ∈ range L, f (Q-L+i)‖ ≤ L:= by
    simpa [f, norm_e] using norm_sum_le (range L) (fun i => f (Q-L+i))
  have hs: (∑ i ∈ range Q, f i) =
      (∑ i ∈ range (Q-L), f i)+∑ i ∈ range L, f (Q-L+i) := by
    rw [← sum_range_add, Nat.sub_add_cancel hL]
  change ‖(∑ i ∈ range Q, f i)-B.prediction u k Q L‖ ≤ _
  have hp: B.prediction u k Q L = ∑ i ∈ range (Q-L), g i:= by
    rw [prediction, Finset.mul_sum]
  rw [hs, hp, add_comm, add_sub_assoc, ← sum_sub_distrib]
  exact (norm_add_le _ _).trans (add_le_add he hm)

end P61.Base
end

-- OrbitLaws
section
open MeasureTheory

namespace P61.Base

structure WindowLaw (B: Base) (N:ℕ) (η:ℝ) (L:ℤ → ℕ) (Q:ℕ)
    {I: Type} [Fintype I] (u: I → ℕ → Bool) (ρ: I → ℝ → ℝ): Prop where
  nonneg: ∀ i x, 0 ≤ ρ i x
  bounded: ∀ i x, ρ i x ≠ 0 → |x| ≤ 7
  integrable: ∀ i, Integrable (ρ i)
  mass: (∑ i, ∫ x, ρ i x) = 1
  small: ∀ k:ℤ, k ≠ 0 → k.natAbs ≤ N → ∀ t:ℕ, 0 < t → t+L k ≤ Q →
    ‖∑ i, ∫ x, ρ i x • B.window (u i) x k t (L k)‖ ≤ η

def FiniteLaws (B: Base): Prop :=
  ∀ N:ℕ, 0 < N → ∀ η:ℝ, 0 < η →
    ∃ (L:ℤ → ℕ) (M:ℕ),
      (∀ k:ℤ, k ≠ 0 → k.natAbs ≤ N → L k ≤ M ∧ B.α⁻¹^L k ≤ η) ∧
      ∀ Q:ℕ, M ≤ Q → ∃ (I: Type) (_: Fintype I) (u: I → ℕ → Bool)
        (ρ: I → ℝ → ℝ), B.WindowLaw N η L Q u ρ

end P61.Base
end

-- OrbitStationary
section
open MeasureTheory Finset

namespace P61

lemma futureN_step (r:ℝ) (u:ℕ → Bool) (t l:ℕ) :
    futureN r u t (l+1) = (1-r)*bit (u t)+r*futureN r u (t+1) l:= by
  unfold futureN
  rw [sum_range_succ']
  simp only [Nat.add_zero, pow_zero, mul_one, pow_succ, ← mul_assoc, ← sum_mul]
  have h (j:ℕ): t+(j+1) = t+1+j:= by omega
  simp only [← h]
  ring

namespace Base

variable (B: Base) {I: Type} [Fintype I]

def phase (w:ℕ → Bool) (z:ℝ) (t l:ℕ) (x y:ℝ):ℂ :=
  e (x*state B.q w z t+y*futureN B.α⁻¹ w t l)

def avg (u: I → ℕ → Bool) (ρ: I → ℝ → ℝ) (t l:ℕ) (x y:ℝ):ℂ :=
  ∑ i, ∫ z, ρ i z • B.phase (u i) z t l x y

def Stationary (u: I → ℕ → Bool) (ρ: I → ℝ → ℝ) (Q:ℕ): Prop :=
  ∀ t l:ℕ, t+l ≤ Q → ∀ x y:ℝ, B.avg u ρ t l x y = B.avg u ρ 0 l x y

lemma phase_step (w:ℕ → Bool) (z:ℝ) (t l:ℕ) (x y:ℝ)
    (hint: ∃ m:ℤ, B.slope x y = m) :
    B.phase w z t (l+1) x y = e (-x*((1+B.q)/B.q)/2) *
      B.phase w z (t+1) l (-x/B.q) (B.α⁻¹*y) := by
  have hi: e (B.slope x y*bit (w t)) = 1:= by
    obtain ⟨m, hm⟩ := hint
    rw [hm]
    cases w t with
    | false => simpa [bit] using e_int 0
    | true => simpa [bit] using e_int m
  unfold phase
  rw [futureN_step, state, ← e_add, ← one_mul (e (-x*((1+B.q)/B.q)/2+_)),
    ← hi, ← e_add, slope]
  congr 1
  have hq:= B.q_pos
  field_simp
  ring

lemma avg_step (u: I → ℕ → Bool) (ρ: I → ℝ → ℝ) (t l:ℕ) (x y:ℝ)
    (hint: ∃ m:ℤ, B.slope x y = m) :
    B.avg u ρ t (l+1) x y = e (-x*((1+B.q)/B.q)/2) *
      B.avg u ρ (t+1) l (-x/B.q) (B.α⁻¹*y) := by
  unfold avg
  simp only [B.phase_step _ _ _ _ _ _ hint, ← mul_smul_comm, integral_const_mul, mul_sum]

lemma avg_diag (u: I → ℕ → Bool) (ρ: I → ℝ → ℝ) (t l:ℕ) (k:ℤ) :
    B.avg u ρ t l k k = ∑ i, ∫ z, ρ i z • B.window (u i) z k t l:= by
  simp only [avg, phase, window, mul_add]

variable {B} {u: I → ℕ → Bool} {ρ: I → ℝ → ℝ} {Q N L:ℕ} {η:ℝ}

lemma Stationary.shift (h: B.Stationary u ρ Q): B.Shift (B.avg u ρ 0) Q:= by
  intro l hl x y hint
  rw [B.avg_step u ρ 0 l x y hint, h _ _ (by omega), norm_mul, norm_e, one_mul]

lemma Stationary.small (h: B.Stationary u ρ Q) (hQ: L+N ≤ Q)
    (hs: ∀ i ∈ B.freqSet N, ‖B.avg u ρ 0 L (B.lam i) (B.mu i)‖ ≤ η)
    (k:ℤ) (hk: k ≠ 0) (hkn: k.natAbs ≤ N) (t:ℕ) (ht: t+(L+B.depth k) ≤ Q) :
    ‖∑ i, ∫ z, ρ i z • B.window (u i) z k t (L+B.depth k)‖ ≤ η:= by
  rw [← B.avg_diag, h _ _ ht]
  exact B.reduce_bound h.shift hQ hs k hk hkn

def ReducedLaws (B: Base): Prop :=
  ∀ N:ℕ, 0 < N → ∀ η:ℝ, 0 < η →
    ∃ L:ℕ, B.α⁻¹^L ≤ η ∧
      ∀ Q:ℕ, L+N ≤ Q → ∃ (I: Type) (_: Fintype I) (u: I → ℕ → Bool)
        (ρ: I → ℝ → ℝ), (∀ i z, 0 ≤ ρ i z) ∧
          (∀ i z, ρ i z ≠ 0 → |z| ≤ 7) ∧ (∀ i, Integrable (ρ i)) ∧
          (∑ i, ∫ z, ρ i z) = 1 ∧ B.Stationary u ρ Q ∧
          ∀ i ∈ B.freqSet N, ‖B.avg u ρ 0 L (B.lam i) (B.mu i)‖ ≤ η

lemma ReducedLaws.finiteLaws (h: B.ReducedLaws): B.FiniteLaws:= by
  intro N hN η hη
  obtain ⟨L, hL, hw⟩ := h N hN η hη
  refine ⟨fun k => L+B.depth k, L+N, ?_, ?_⟩
  · intro k _ hkn
    exact ⟨Nat.add_le_add_left ((B.depth_le k).trans hkn) _,
      (pow_le_pow_of_le_one B.r_pos.le B.r_lt_one.le (Nat.le_add_right L _)).trans hL⟩
  · intro Q hQ
    obtain ⟨I, inst, u, ρ, hρ, hb, hi, hm, hst, hs⟩ := hw Q hQ
    exact ⟨I, inst, u, ρ, hρ, hb, hi, hm,
      fun k hk hkn t _ ht => hst.small hQ hs k hk hkn t ht⟩

end Base
end P61
end

-- OrbitStationaryWord
section
open MeasureTheory Finset

namespace P61

abbrev Word (n:ℕ) := Fin n → Bool

namespace Word

variable {n:ℕ}

def read (w: Word n) (j:ℕ): Bool:= if h: j < n then w ⟨j, h⟩ else false

def cons (a: Bool) (w: Word n): Word (n+1) := Fin.cons a w
def snoc (w: Word n) (a: Bool): Word (n+1) := Fin.snoc w a

@[simp] theorem read_cons_zero (a: Bool) (w: Word n): read (cons a w) 0 = a:= by
  rw [read, dif_pos (Nat.zero_lt_succ _)]
  exact Fin.cons_zero (α:= fun _ => Bool) a w

@[simp] theorem read_cons_succ (a: Bool) (w: Word n) (i:ℕ) :
    read (cons a w) (i+1) = read w i:= by
  unfold read
  by_cases h: i < n
  · rw [dif_pos (Nat.succ_lt_succ h), dif_pos h]
    exact Fin.cons_succ (α:= fun _ => Bool) a w ⟨i, h⟩
  · rw [dif_neg (by omega), dif_neg h]

lemma read_snoc (w: Word n) (a: Bool) (i:ℕ) (hi: i < n) :
    read (snoc w a) i = read w i:= by
  rw [read, read, dif_pos (by omega), dif_pos hi]
  exact Fin.snoc_castSucc (α:= fun _ => Bool) a w ⟨i, hi⟩

lemma sum_cons {E: Type*} [AddCommMonoid E] (f: Word (n+1) → E) :
    ∑ u, f u = ∑ w: Word n, ∑ a: Bool, f (cons a w) := by
  rw [← (Fin.consEquiv (n:= n) (fun _ => Bool)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

lemma sum_snoc {E: Type*} [AddCommMonoid E] (f: Word (n+1) → E) :
    ∑ u, f u = ∑ w: Word n, ∑ a: Bool, f (snoc w a) := by
  rw [← (Fin.snocEquiv (n:= n) (fun _ => Bool)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

end Word

namespace Base

variable (B: Base) {n:ℕ}

def advance (a: Bool) (z:ℝ):ℝ:= -B.q*z+(1+B.q)*(bit a-1/2)

def prestate (a: Bool) (y:ℝ):ℝ:= (y-(1+B.q)*(bit a-1/2))/(-B.q)

@[simp] theorem prestate_advance (a: Bool) (z:ℝ): B.prestate a (B.advance a z) = z:= by
  rw [prestate, advance, add_sub_cancel_right, mul_div_cancel_left₀ _ (neg_ne_zero.mpr B.q_pos.ne')]

@[simp] theorem advance_prestate (a: Bool) (y:ℝ): B.advance a (B.prestate a y) = y:= by
  rw [advance, prestate, mul_div_cancel₀ _ (neg_ne_zero.mpr B.q_pos.ne'), sub_add_cancel]

lemma state_cons (a: Bool) (w: Word n) (z:ℝ) (t:ℕ) :
    state B.q (Word.read (Word.cons a w)) z (t+1) =
      state B.q (Word.read w) (B.advance a z) t:= by
  induction t with
  | zero => simp [state, advance]
  | succ t ih =>
    rw [state, ih, Word.read_cons_succ]
    rfl

lemma phase_cons (a: Bool) (w: Word n) (z:ℝ) (t l:ℕ) (x y:ℝ) :
    B.phase (Word.read (Word.cons a w)) z (t+1) l x y =
      B.phase (Word.read w) (B.advance a z) t l x y:= by
  have hf: futureN B.α⁻¹ (Word.read (Word.cons a w)) (t+1) l =
      futureN B.α⁻¹ (Word.read w) t l:= by
    unfold futureN
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show t+1+j = t+j+1 by omega, Word.read_cons_succ]
  rw [phase, phase, hf, B.state_cons]

lemma phase_snoc (a: Bool) (w: Word n) (z:ℝ) {l:ℕ} (hl: l ≤ n) (x y:ℝ) :
    B.phase (Word.read (Word.snoc w a)) z 0 l x y =
      B.phase (Word.read w) z 0 l x y:= by
  have hf:= futureN_on_word B.α⁻¹ (Word.read (Word.snoc w a)) (Word.read w) 0 n 0 l
    (fun i hi => by rw [Nat.zero_add, Word.read_snoc w a i hi]) (by omega)
  simp only [phase, state, hf]

lemma continuous_phase (u:ℕ → Bool) (t l:ℕ) (x y:ℝ) :
    Continuous (fun z => B.phase u z t l x y) := by
  have hs: Continuous (fun z => state B.q u z t) := by
    induction t with
    | zero => exact continuous_id
    | succ t ih =>
      simp only [state]
      fun_prop
  unfold phase e
  fun_prop

lemma integrable_phase (u:ℕ → Bool) (t l:ℕ) (x y:ℝ)
    {f:ℝ → ℝ} (hf: Integrable f) :
    Integrable (fun z => f z • B.phase u z t l x y) :=
  hf.smul_bdd 1 (B.continuous_phase u t l x y).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_e _).le)

lemma integrable_prestate (a: Bool) {f:ℝ → ℝ} (hf: Integrable f) :
    Integrable (fun y => f (B.prestate a y)) :=
  (measurePreserving_sub_right volume ((1+B.q)*(bit a-1/2))).integrable_comp_of_integrable
    (g:= fun x => f (x / -B.q)) (hf.comp_div (neg_ne_zero.mpr B.q_pos.ne'))

lemma integral_advance (a: Bool) (f:ℝ → ℂ) :
    (∫ z, f (B.advance a z)) = B.q⁻¹ • ∫ y, f y:= by
  have eq:= Measure.integral_comp_mul_left
    (fun x:ℝ => f (x+(1+B.q)*(bit a-1/2))) (-B.q)
  rw [integral_add_right_eq_self, abs_inv, abs_neg, abs_of_pos B.q_pos] at eq
  exact eq

lemma integral_step (a: Bool) (f:ℝ → ℝ) (g:ℝ → ℂ) :
    (∫ z, f z • g (B.advance a z)) = B.q⁻¹ • ∫ y, f (B.prestate a y) • g y:= by
  simpa only [B.prestate_advance] using B.integral_advance a (fun y => f (B.prestate a y) • g y)

end Base
end P61
end

-- OrbitStationaryDensity
section
open MeasureTheory Finset

namespace P61

abbrev WordDensity:= (n:ℕ) → Word n → ℝ → ℝ

namespace Base

structure Consistent (B: Base) (ρ: WordDensity) (Q:ℕ): Prop where
  nonneg: ∀ n ≤ Q, ∀ w z, 0 ≤ ρ n w z
  integrable: ∀ n ≤ Q, ∀ w, Integrable (ρ n w)
  bounded: ∀ z, ρ 0 default z ≠ 0 → |z| ≤ 7
  mass: (∫ z, ρ 0 default z) = 1
  right: ∀ n < Q, ∀ (w: Word n) z, (∑ a: Bool, ρ (n+1) (w.snoc a) z) = ρ n w z
  left: ∀ n < Q, ∀ (w: Word n) y,
    (∑ a: Bool, ρ (n+1) (Word.cons a w) (B.prestate a y)) = B.q*ρ n w y

variable {B: Base} {ρ: WordDensity} {Q n l:ℕ}

namespace Consistent

lemma marginal (h: B.Consistent ρ Q) (hn: n ≤ Q) (z:ℝ) :
    (∑ w, ρ n w z) = ρ 0 default z:= by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    exact congrArg (fun w: Word 0 => ρ 0 w z) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Word.sum_snoc]
    simp only [h.right n hn, ih (by omega)]

lemma support (h: B.Consistent ρ Q) (hn: n ≤ Q) (w: Word n) (z:ℝ)
    (hz: ρ n w z ≠ 0): |z| ≤ 7:= by
  apply h.bounded
  rw [← h.marginal hn z]
  exact (sum_pos' (fun v _ => h.nonneg n hn v z)
    ⟨w, mem_univ w, (h.nonneg n hn w z).lt_of_ne (Ne.symm hz)⟩).ne'

lemma total (h: B.Consistent ρ Q) (hn: n ≤ Q) :
    (∑ w, ∫ z, ρ n w z) = 1:= by
  rw [← integral_finsetSum _ (fun w _ => h.integrable n hn w)]
  simp only [h.marginal hn, h.mass]

lemma avg_snoc (h: B.Consistent ρ Q) (hn: n < Q) (hl: l ≤ n) (x y:ℝ) :
    B.avg Word.read (ρ (n+1)) 0 l x y = B.avg Word.read (ρ n) 0 l x y:= by
  unfold avg
  rw [Word.sum_snoc]
  refine sum_congr rfl fun w _ => ?_
  simp only [B.phase_snoc _ _ _ hl]
  rw [← integral_finsetSum _ (fun a _ =>
    B.integrable_phase (Word.read w) 0 l x y (h.integrable _ hn (w.snoc a)))]
  simp only [← sum_smul, h.right n hn]

lemma avg_cons (h: B.Consistent ρ Q) (hn: n < Q) (t l:ℕ) (x y:ℝ) :
    B.avg Word.read (ρ (n+1)) (t+1) l x y = B.avg Word.read (ρ n) t l x y:= by
  unfold avg
  rw [Word.sum_cons]
  refine sum_congr rfl fun w _ => ?_
  let g:= fun z => B.phase (Word.read w) z t l x y
  have he (a: Bool) :
      (∫ z, ρ (n+1) (Word.cons a w) z • B.phase (Word.read (Word.cons a w)) z (t+1) l x y) =
        B.q⁻¹ • ∫ z, ρ (n+1) (Word.cons a w) (B.prestate a z) • g z:= by
    simp only [B.phase_cons]
    exact B.integral_step a _ g
  simp only [he]
  rw [← Finset.smul_sum, ← integral_finsetSum _ (fun a _ =>
    B.integrable_phase (Word.read w) t l x y
      (B.integrable_prestate a (h.integrable _ hn (Word.cons a w))))]
  simp only [← sum_smul, h.left n hn, mul_smul, integral_smul, inv_smul_smul₀ B.q_pos.ne']

lemma stationary (h: B.Consistent ρ Q) (hn: n ≤ Q) :
    B.Stationary Word.read (ρ n) n:= by
  intro t l ht x y
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [h.avg_cons hn, ih (by omega) (by omega), h.avg_snoc hn (by omega)]

lemma restrict_avg (h: B.Consistent ρ Q) (hn: n ≤ Q) (hl: l ≤ n) (x y:ℝ) :
    B.avg Word.read (ρ n) 0 l x y = B.avg Word.read (ρ l) 0 l x y:= by
  induction hl with
  | refl => rfl
  | step hi ih =>
    rw [h.avg_snoc hn hi, ih (by omega)]

end Consistent

def DensityLaws (B: Base): Prop :=
  ∀ N:ℕ, 0 < N → ∀ η:ℝ, 0 < η → ∀ L₀:ℕ,
    ∃ L ≥ L₀, ∀ Q ≥ L+N, ∃ ρ: WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ B.freqSet N, ‖B.avg Word.read (ρ L) 0 L (B.lam i) (B.mu i)‖ ≤ η

lemma DensityLaws.reducedLaws (h: B.DensityLaws): B.ReducedLaws:= by
  intro N hN η hη
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one hη B.r_lt_one
  obtain ⟨L, hL, hw⟩ := h N hN η hη L₀
  refine ⟨L, (pow_le_pow_of_le_one B.r_pos.le B.r_lt_one.le hL).trans hL₀.le, ?_⟩
  intro Q hQ
  obtain ⟨ρ, hc, hs⟩ := hw Q hQ
  refine ⟨Word Q, inferInstance, Word.read, ρ Q, hc.nonneg Q le_rfl, hc.support le_rfl,
    hc.integrable Q le_rfl, hc.total le_rfl, hc.stationary le_rfl, ?_⟩
  intro i hi
  rw [hc.restrict_avg le_rfl (by omega: L ≤ Q)]
  exact hs i hi

lemma DensityLaws.finiteLaws (h: B.DensityLaws): B.FiniteLaws :=
  h.reducedLaws.finiteLaws

end Base
end P61
end

-- JoinMix
section
open Finset

namespace P61

def GoodMixtures (obs: (ℕ → Bool) → ℕ → ℝ): Prop :=
  ∀ N:ℕ, 0 < N → ∀ δ:ℝ, 0 < δ →
    ∃ (Q:ℕ) (I: Type) (_: Fintype I) (u: I → ℕ → Bool) (p: I → ℝ) (z: I → ℤ → ℂ),
      0 < Q ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ k:ℤ, k ≠ 0 → k.natAbs ≤ N → ‖∑ i, p i • z i k‖ ≤ δ*Q) ∧
      ∀ i, 0 < p i → ∀ (w:ℕ → Bool) (a:ℕ), (∀ t < Q, w (a+t) = u i t) →
        ∀ k:ℤ, k ≠ 0 → k.natAbs ≤ N →
          ‖(∑ t ∈ range Q, e (k*obs w (a+t)))-z i k‖ ≤ δ*Q

namespace Join

private lemma round_weights {I: Type} [Fintype I] {p: I → ℝ}
    (hp: ∀ i, 0 ≤ p i) (hs: ∑ i, p i = 1) {δ:ℝ} (hδ: 0 < δ) :
    ∃ f: I → ℕ, 0 < ∑ i, f i ∧ (∀ i, 0 < f i → 0 < p i) ∧
      ∑ i, |(f i:ℝ)-((∑ t, f t:ℕ):ℝ)*p i| ≤ δ*((∑ t, f t:ℕ):ℝ) := by
  let A:= (Fintype.card I:ℝ)
  have hA: 0 ≤ A:= Nat.cast_nonneg _
  obtain ⟨M, hM⟩ := exists_nat_gt (A+2*A/δ)
  let f:= fun i => ⌊(M:ℝ)*p i⌋₊
  let T:= ((∑ t, f t:ℕ):ℝ)
  have hT: T = ∑ i, (f i:ℝ) := Nat.cast_sum _ _
  have h₁ (i: I): (f i:ℝ) ≤ (M:ℝ)*p i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hp i))
  have h₂ (i: I): (M:ℝ)*p i ≤ (f i:ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have hlow: T ≤ M:= by
    rw [hT]
    simpa [← mul_sum, hs] using (sum_le_sum (s:= univ) fun i _ => h₁ i)
  have hhigh: (M:ℝ) ≤ T+A:= by
    rw [hT]
    simpa [← mul_sum, hs, sum_add_distrib, A] using (sum_le_sum (s:= univ) fun i _ => h₂ i)
  have hbig: 2*A/δ < T:= by linarith
  have hpos: 0 < T:= lt_of_le_of_lt (by positivity) hbig
  refine ⟨f, (Nat.cast_pos (α:= ℝ)).mp hpos, ?_, ?_⟩
  · intro i hi
    have hfi: 0 < (f i:ℝ) := by exact_mod_cast hi
    exact pos_of_mul_pos_right (hfi.trans_le (h₁ i)) (Nat.cast_nonneg M)
  · calc
      _ ≤ ∑ i, (((M:ℝ)*p i-f i)+((M:ℝ)*p i-T*p i)) := by
        apply sum_le_sum
        intro i _
        have h:= mul_le_mul_of_nonneg_right hlow (hp i)
        exact abs_sub_le_iff.mpr ⟨by linarith [h₁ i], by linarith [h₁ i]⟩
      _ = 2*((M:ℝ)-T) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs, ← hT]
        ring
      _ ≤ δ*T:= by linarith [(div_lt_iff₀ hδ).mp hbig]

variable {obs: (ℕ → Bool) → ℕ → ℝ} {N Q R:ℕ} {δ:ℝ} {x y:ℤ → ℂ}

private def Realize (obs: (ℕ → Bool) → ℕ → ℝ) (N:ℕ) (δ:ℝ) (Q:ℕ) (x:ℤ → ℂ): Prop :=
  ∃ u:ℕ → Bool, ∀ (w:ℕ → Bool) (a:ℕ), (∀ t < Q, w (a+t) = u t) →
    ∀ k:ℤ, k ≠ 0 → k.natAbs ≤ N →
      ‖(∑ t ∈ range Q, e (k*obs w (a+t)))-x k‖ ≤ δ*Q

private lemma realize_zero: Realize obs N δ 0 (fun _ => 0) := by
  exact ⟨fun _ => false, by simp⟩

private lemma realize_add (hx: Realize obs N δ Q x) (hy: Realize obs N δ R y) :
    Realize obs N δ (Q+R) (fun k => x k+y k) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨fun t => if t < Q then u t else v (t-Q), ?_⟩
  intro w a hw k hk hkn
  have h₁: ∀ t < Q, w (a+t) = u t:= by
    intro t ht
    simpa [ht] using hw t (by omega)
  have h₂: ∀ t < R, w (a+Q+t) = v t:= by
    intro t ht
    simpa [Nat.add_assoc] using hw (Q+t) (by omega)
  rw [sum_range_add, ← sub_add_sub_comm, Nat.cast_add, mul_add]
  simp_rw [← Nat.add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (hu w a h₁ k hk hkn) (hv w (a+Q) h₂ k hk hkn))

private lemma realize_copies (m:ℕ) (hx: 0 < m → Realize obs N δ Q x) :
    Realize obs N δ (m*Q) (fun k => m • x k) := by
  induction m with
  | zero => simpa using (realize_zero (obs:= obs) (N:= N) (δ:= δ))
  | succ m ih =>
    have h:= hx (Nat.succ_pos _)
    simp only [Nat.succ_mul, succ_nsmul]
    exact realize_add (ih (fun _ => h)) h

private lemma realize_sum {I: Type} (s: Finset I) (f: I → ℕ) (z: I → ℤ → ℂ)
    (h: ∀ i, 0 < f i → Realize obs N δ Q (z i)) :
    Realize obs N δ ((∑ i ∈ s, f i)*Q) (fun k => ∑ i ∈ s, f i • z i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (realize_zero (obs:= obs) (N:= N) (δ:= δ))
  | @insert i s hi ih =>
    simp only [sum_insert hi, add_mul]
    exact realize_add (realize_copies (f i) (h i)) ih

private lemma round_error {I: Type} [Fintype I] {p: I → ℝ} {f: I → ℕ} {T:ℝ}
    (hp: ∀ i, 0 ≤ p i) (hf: ∀ i, 0 < f i → 0 < p i)
    (hr: ∑ i, |(f i:ℝ)-T*p i| ≤ δ*T)
    (z: I → ℂ) (hz: ∀ i, 0 < p i → ‖z i‖ ≤ 2*Q) :
    ‖(∑ i, f i • z i)-T • ∑ i, p i • z i‖ ≤ δ*T*(2*Q) := by
  have he: (∑ i, f i • z i)-T • ∑ i, p i • z i =
      ∑ i, ((f i:ℝ)-T*p i) • z i:= by
    simp only [sub_smul, mul_smul, smul_sum, sum_sub_distrib, Nat.cast_smul_eq_nsmul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity: (0:ℝ) ≤ 2*Q))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  by_cases h: 0 < p i
  · exact mul_le_mul_of_nonneg_left (hz i h) (abs_nonneg _)
  · have h₀: p i = 0:= le_antisymm (le_of_not_gt h) (hp i)
    have h₁: f i = 0:= Nat.eq_zero_of_not_pos (mt (hf i) h)
    simp [h₀, h₁]

private lemma realize_bound (hx: Realize obs N δ Q x) (hδ: δ ≤ 1)
    {k:ℤ} (hk: k ≠ 0) (hkn: k.natAbs ≤ N): ‖x k‖ ≤ 2*Q:= by
  obtain ⟨u, hu⟩ := hx
  have h:= hu u 0 (by simp) k hk hkn
  have hb: ‖∑ t ∈ range Q, e (k*obs u (0+t))‖ ≤ Q:= by
    simpa [norm_e] using norm_sum_le (range Q) (fun t => e (k*obs u (0+t)))
  refine (norm_le_norm_add_norm_sub _ _).trans ((add_le_add hb h).trans ?_)
  linarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:= ℝ) Q)]

end Join

open Join in

lemma GoodMixtures.goodWords {obs: (ℕ → Bool) → ℕ → ℝ} (h: GoodMixtures obs) :
    GoodWords obs:= by
  intro N hN ε hε
  let δ:= min 1 (ε/4)
  have hδ: 0 < δ:= by unfold δ; positivity
  have hd: δ ≤ 1:= min_le_left _ _
  have hε' : 4*δ ≤ ε:= by linarith [show δ ≤ ε/4 from min_le_right _ _]
  obtain ⟨Q, I, inst, u, p, z, hQ, hp, hs, hz, hu⟩ := h N hN δ hδ
  obtain ⟨f, hT, hf, hr⟩ := round_weights hp hs hδ
  let T:= ∑ i, f i
  have hreal (i: I) (hi: 0 < p i): Realize obs N δ Q (z i) := ⟨u i, hu i hi⟩
  obtain ⟨v, hv⟩ := realize_sum univ f z (fun i hi => hreal i (hf i hi))
  refine ⟨T*Q, v, Nat.mul_pos hT hQ, ?_⟩
  intro w a hw k hk hkn
  have h₁:= hv w a hw k hk hkn
  have h₂:= round_error hp hf hr (fun i => z i k)
    (fun i hi => realize_bound (hreal i hi) hd hk hkn)
  have h₃: ‖(T:ℝ) • ∑ i, p i • z i k‖ ≤ T*(δ*Q) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hz k hk hkn) (Nat.cast_nonneg _)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁
    ((norm_le_norm_sub_add _ _).trans (add_le_add h₂ h₃))).trans ?_)
  rw [Nat.cast_mul]
  exact le_trans (by unfold T; ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_right hε' (by positivity: (0:ℝ) ≤ T*(Q:ℝ)))

end P61
end

-- OrbitMix
section
open MeasureTheory Finset

namespace P61.Base

variable {B: Base} {I: Type} [Fintype I] {u: I → ℕ → Bool} {ρ: I → ℝ → ℝ}
  {N Q:ℕ} {L:ℤ → ℕ} {η:ℝ}

lemma continuous_window (B: Base) (u:ℕ → Bool) (k:ℤ) (t l:ℕ) :
    Continuous (fun x => B.window u x k t l) := by
  have hs: Continuous (fun x => state B.q u x t) := by
    induction t with
    | zero => exact continuous_id
    | succ t ih =>
      simp only [state]
      fun_prop
  unfold window e
  fun_prop

lemma integrable_window (B: Base) (u:ℕ → Bool) (k:ℤ) (t l:ℕ)
    {f:ℝ → ℝ} (hf: Integrable f) :
    Integrable (fun x => f x • B.window u x k t l) :=
  hf.smul_bdd 1 (B.continuous_window u k t l).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_e _).le)

private lemma WindowLaw.integral_error (h: B.WindowLaw N η L Q u ρ)
    (i: I) (k:ℤ) (t:ℕ) :
    ‖(∫ x, ρ i x) • B.window (u i) 0 k t (L k) -
        ∫ x, ρ i x • B.window (u i) x k t (L k)‖ ≤
      (∫ x, ρ i x)*(2*Real.pi * |(k:ℝ)| * (7*B.q^t)) := by
  rw [← integral_smul_const, ← integral_sub ((h.integrable i).smul_const _)
    (B.integrable_window _ _ _ _ (h.integrable i)), ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.integrable i).mul_const _) (ae_of_all _ fun x => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.nonneg i x)]
  by_cases hx: ρ i x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left
    (B.window_error (u i) x k t (L k) (h.bounded i x hx)) (h.nonneg i x)

private lemma WindowLaw.window_mean (h: B.WindowLaw N η L Q u ρ)
    (k:ℤ) (hk: k ≠ 0) (hkn: k.natAbs ≤ N)
    (t:ℕ) (ht: 0 < t) (ht' : t+L k ≤ Q) :
    ‖∑ i, (∫ x, ρ i x) • B.window (u i) 0 k t (L k)‖ ≤
      2*Real.pi * |(k:ℝ)| * (7*B.q^t)+η:= by
  let Y:= ∑ i, ∫ x, ρ i x • B.window (u i) x k t (L k)
  refine (norm_le_norm_sub_add _ Y).trans (add_le_add ?_ (h.small k hk hkn t ht ht'))
  unfold Y
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h.integral_error i k t).trans ?_)
  rw [← sum_mul, h.mass, one_mul]

lemma WindowLaw.prediction_mean (h: B.WindowLaw N η L Q u ρ)
    (k:ℤ) (hk: k ≠ 0) (hkn: k.natAbs ≤ N)
    (K:ℝ) (hK: 1 ≤ K) (hK' : 2*Real.pi * |(k:ℝ)| ≤ K) (hη: 0 ≤ η) :
    ‖∑ i, (∫ x, ρ i x) • B.prediction (u i) k Q (L k)‖ ≤ K*(25+Q*η) := by
  simp only [prediction, ← mul_smul_comm, Finset.smul_sum, ← Finset.mul_sum,
    norm_mul, norm_e, one_mul]
  rw [sum_comm]
  refine B.sum_window_bound _ _ _ _ _ (by linarith) hη ?_
  intro j hj
  have hq:= B.q_pos
  refine (h.window_mean k hk hkn (j+1) (by omega) (by omega)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hK' (by positivity))
    (le_mul_of_one_le_left hη hK)

lemma FiniteLaws.goodMixtures (h: B.FiniteLaws) :
    GoodMixtures (fun ε i => point B.α ε*B.α^(i+1)) := by
  intro N hN δ hδ
  let K:= 1+2*Real.pi*N
  have hK: 1 ≤ K:= le_add_of_nonneg_right (by positivity)
  have hKp: 0 < K:= by linarith
  have hbound (k:ℤ) (hk: k.natAbs ≤ N): 2*Real.pi * |(k:ℝ)| ≤ K:= by
    have hk' : |(k:ℝ)| ≤ N:= by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_left hk' (by positivity: 0 ≤ 2*Real.pi)).trans
      (le_add_of_nonneg_left (by norm_num))
  let d:= δ/(2*K)
  have hd: 0 < d:= by unfold d; positivity
  obtain ⟨L, M, hL, laws⟩ := h N hN d hd
  obtain ⟨m, hm⟩ := exists_nat_gt (((M:ℝ)+25*K)/(δ/2))
  let Q:= M+m+1
  have hMQ: M ≤ Q:= by unfold Q; omega
  have hsize: (M:ℝ)+25*K ≤ Q*(δ/2) :=
    (div_le_iff₀ (by positivity: 0 < δ/2)).mp
      (hm.le.trans (by exact_mod_cast (by unfold Q; omega: m ≤ Q)))
  have hbudget: (M:ℝ)+K*(25+Q*d) ≤ δ*Q:= by
    have hd' : K*(Q*d) = Q*(δ/2) := by unfold d; field_simp
    linarith
  obtain ⟨I, inst, u, ρ, hw⟩ := laws Q hMQ
  refine ⟨Q, I, inst, u, (fun i => ∫ x, ρ i x),
    (fun i k => B.prediction (u i) k Q (L k)), by unfold Q; omega,
    fun i => integral_nonneg (hw.nonneg i), hw.mass, ?_, ?_⟩
  · intro k hk hkn
    exact (hw.prediction_mean k hk hkn K hK (hbound k hkn) hd.le).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg M)).trans hbudget)
  · intro i _ w a he k hk hkn
    obtain ⟨hl, hr⟩ := hL k hk hkn
    exact (B.block_error w (u i) a Q (L k) k K d he (hl.trans hMQ) (hbound k hkn) hr).trans
      ((add_le_add (by exact_mod_cast hl: (L k:ℝ) ≤ M) le_rfl).trans hbudget)

end P61.Base
end

-- BlockKernel
section
open MeasureTheory Finset

namespace P61.Base

def after (B: Base): List Bool → ℝ → ℝ
  | [], x => x
  | a :: w, x => B.after w (B.advance a x)

structure BlockKernel (B: Base) where
  v:ℝ → ℝ
  p: Bool → ℝ → ℝ
  K: Bool → List Bool → ℝ → ℝ

namespace BlockKernel

variable {B: Base} (D: B.BlockKernel)

def path: List Bool → ℝ → ℝ
  | [], _ => 1
  | a :: w, x => D.p a x*path w (B.advance a x)

def F: List Bool → ℝ → ℝ
  | [], _ => 1
  | a :: w, x =>
    D.p a x*F w (B.advance a x) +
      ∑ j ∈ range w.length, D.K a (w.take (j+1)) x *
        F (w.drop (j+1)) (B.after (w.take (j+1)) (B.advance a x))
termination_by w _ => w.length
decreasing_by all_goals simp

def density: WordDensity:= fun _ w x => D.v x*D.F (List.ofFn w) x

structure Deletes: Prop where
  prob: ∀ x, (∑ a, D.p a x) = 1
  initial: ∀ y, (∑ a, D.v (B.prestate a y)*D.p a (B.prestate a y)) = B.q*D.v y
  final: ∀ a u x, (∑ b: Bool, D.K a (u ++ [b]) x) = 0
  first: ∀ u: List Bool, u ≠ [] → ∀ y,
    (∑ a: Bool, D.v (B.prestate a y)*D.K a u (B.prestate a y)) = 0

def term (a: Bool) (w: List Bool) (x:ℝ) (j:ℕ):ℝ :=
  D.K a (w.take (j+1)) x*D.F (w.drop (j+1)) (B.after (w.take (j+1)) (B.advance a x))

lemma F_cons (a: Bool) (w: List Bool) (x:ℝ) :
    D.F (a :: w) x = D.p a x*D.F w (B.advance a x)+∑ j ∈ range w.length, D.term a w x j:= by
  rw [F]
  rfl

lemma listInduction {motive: List Bool → Prop} (w: List Bool)
    (step: ∀ w, (∀ t: List Bool, t.length < w.length → motive t) → motive w) :
    motive w :=
  (measure List.length).wf.induction w step

variable {D}

lemma Deletes.left (h: D.Deletes) (w: List Bool) (y:ℝ) :
    (∑ a: Bool, D.v (B.prestate a y)*D.F (a :: w) (B.prestate a y)) =
      B.q*(D.v y*D.F w y) := by
  simp only [F_cons, mul_add, Finset.mul_sum, term, B.advance_prestate, ← mul_assoc]
  rw [sum_add_distrib, ← sum_mul, h.initial, sum_comm]
  have hz: ∀ j ∈ range w.length, w.take (j+1) ≠ [] := by
    intro j hj he
    have he' := congrArg List.length he
    rw [List.length_take, List.length_nil] at he'
    have:= mem_range.mp hj
    omega
  simp only [← sum_mul]
  rw [sum_eq_zero (fun j hj => by rw [h.first _ (hz j hj), zero_mul]), add_zero]

lemma Deletes.right (h: D.Deletes) (w: List Bool) (x:ℝ) :
    (∑ b: Bool, D.F (w ++ [b]) x) = D.F w x:= by
  induction w using listInduction generalizing x with
  | _ w ih =>
    cases w with
    | nil =>
      simp only [List.nil_append, F_cons, List.length_nil, range_zero, sum_empty, add_zero]
      simp only [F, mul_one, h.prob]
    | cons a w =>
      simp only [List.cons_append, F_cons, List.length_append, List.length_singleton, sum_range_succ]
      rw [sum_add_distrib, ← mul_sum, ih w (by simp), sum_add_distrib, sum_comm]
      have hend: (∑ b: Bool, D.term a (w ++ [b]) x w.length) = 0:= by
        have he (b: Bool): D.term a (w ++ [b]) x w.length = D.K a (w ++ [b]) x:= by
          have hlen: w.length+1 = (w ++ [b]).length:= by simp
          rw [term, hlen, List.take_length, List.drop_length, F, mul_one]
        simp only [he, h.final]
      rw [hend, add_zero]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj' : j+1 ≤ w.length:= mem_range.mp hj
      simp only [term, List.take_append_of_le_length hj', List.drop_append_of_le_length hj']
      rw [← mul_sum, ih (w.drop (j+1)) (by simp)]

lemma Deletes.density_left (h: D.Deletes) {n:ℕ} (w: Word n) (y:ℝ) :
    (∑ a: Bool, D.density (n+1) (Word.cons a w) (B.prestate a y)) = B.q*D.density n w y:= by
  simpa only [density, Word.cons, List.ofFn_cons] using h.left (List.ofFn w) y

lemma Deletes.density_right (h: D.Deletes) {n:ℕ} (w: Word n) (x:ℝ) :
    (∑ b: Bool, D.density (n+1) (w.snoc b) x) = D.density n w x:= by
  have he (b: Bool): List.ofFn (w.snoc b) = List.ofFn w ++ [b] := by
    rw [Word.snoc, List.ofFn_succ', List.concat_eq_append]
    simp
  simp only [density, he, ← mul_sum, h.right]

end BlockKernel
end P61.Base
end

-- BlockPositive
section
open Finset

namespace P61.Base.BlockKernel

variable {B: Base} (D: B.BlockKernel)

structure Controlled (ω:ℕ → ℝ): Prop where
  prob: ∀ a x, 0 ≤ D.p a x
  nonneg: ∀ n:ℕ, 0 ≤ ω n
  budget: ∀ n:ℕ, (∑ j ∈ range n, ω (j+1)*2^(j+1)) ≤ 1/2
  relative: ∀ a (u: List Bool), u ≠ [] → ∀ x,
    |D.K a u x| ≤ ω u.length*(D.p a x*D.path u (B.advance a x))

private def Good (w: List Bool): Prop :=
  (∀ x, 0 ≤ D.F w x) ∧ ∀ a t, w = a :: t → ∀ x,
    D.p a x*D.F t (B.advance a x) ≤ 2*D.F w x

variable {D} {ω:ℕ → ℝ}

namespace Controlled

private lemma path_bound (h: D.Controlled ω) {d:ℕ}
    (ih: ∀ v: List Bool, v.length < d → D.Good v)
    (u v: List Bool) (z:ℝ) (hl: (u ++ v).length < d) :
    D.path u z*D.F v (B.after u z) ≤ 2^u.length*D.F (u ++ v) z:= by
  induction u generalizing z with
  | nil => simp [path, after]
  | cons a u hu =>
    rw [List.cons_append, List.length_cons, pow_succ, path, after, mul_assoc]
    calc
      _ ≤ D.p a z*(2^u.length*D.F (u ++ v) (B.advance a z)) :=
        mul_le_mul_of_nonneg_left (hu _ (by simp at hl ⊢; omega)) (h.prob a z)
      _ = 2^u.length*(D.p a z*D.F (u ++ v) (B.advance a z)) := by ring
      _ ≤ 2^u.length*(2*D.F (a :: (u ++ v)) z) :=
        mul_le_mul_of_nonneg_left ((ih _ hl).2 a (u ++ v) rfl z) (by positivity)
      _ = _:= by ring

private lemma term_bound (h: D.Controlled ω) (a: Bool) (w: List Bool)
    (ih: ∀ v: List Bool, v.length < (a :: w).length → D.Good v)
    (x:ℝ) (j:ℕ) (hj: j ∈ range w.length) :
    |D.term a w x j| ≤ ω (j+1)*2^(j+1)*(D.p a x*D.F w (B.advance a x)) := by
  let u:= w.take (j+1)
  let v:= w.drop (j+1)
  let z:= B.advance a x
  have hu: u.length = j+1:= by
    rw [show u = w.take (j+1) from rfl, List.length_take, min_eq_left (mem_range.mp hj)]
  have hne: u ≠ [] := by intro he; rw [he, List.length_nil] at hu; omega
  have he: u ++ v = w:= List.take_append_drop _ _
  have hf:= (ih v (by simp [v])).1 (B.after u z)
  have hb:= h.path_bound ih u v z (by rw [he]; simp)
  rw [hu, he] at hb
  have hK:= h.relative a u hne x
  rw [hu] at hK
  change |D.K a u x*D.F v (B.after u z)| ≤ _
  rw [abs_mul, abs_of_nonneg hf]
  calc
    _ ≤ (ω (j+1)*(D.p a x*D.path u z))*D.F v (B.after u z) :=
      mul_le_mul_of_nonneg_right hK hf
    _ = ω (j+1)*D.p a x*(D.path u z*D.F v (B.after u z)) := by ring
    _ ≤ ω (j+1)*D.p a x*(2^(j+1)*D.F w z) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (h.nonneg _) (h.prob _ _))
    _ = _:= by unfold z; ring

private lemma good (h: D.Controlled ω) (w: List Bool): D.Good w:= by
  induction w using listInduction with
  | step w ih =>
    cases w with
    | nil => simp [Good, F]
    | cons a w =>
      have he (x:ℝ): D.p a x*D.F w (B.advance a x) ≤ 2*D.F (a :: w) x:= by
        have hp:= mul_nonneg (h.prob a x) ((ih w (by simp)).1 (B.advance a x))
        have hs:= (Finset.abs_sum_le_sum_abs (fun j => D.term a w x j) (range w.length)).trans
          (sum_le_sum (h.term_bound a w ih x))
        rw [← sum_mul] at hs
        have hb:= hs.trans (mul_le_mul_of_nonneg_right (h.budget w.length) hp)
        rw [F_cons]
        linarith [(abs_le.mp hb).1]
      constructor
      · intro x
        have hp:= mul_nonneg (h.prob a x) ((ih w (by simp)).1 (B.advance a x))
        linarith [he x]
      · intro b t heq
        cases heq
        exact he

lemma nonneg_F (h: D.Controlled ω) (w: List Bool) (x:ℝ): 0 ≤ D.F w x :=
  (h.good w).1 x

lemma lower (h: D.Controlled ω) (a: Bool) (w: List Bool) (x:ℝ) :
    D.p a x*D.F w (B.advance a x) ≤ 2*D.F (a :: w) x :=
  (h.good _).2 a w rfl x

lemma path_le (h: D.Controlled ω) (w: List Bool) (x:ℝ) :
    D.path w x ≤ 2^w.length*D.F w x:= by
  simpa only [List.append_nil, F, mul_one] using
    h.path_bound (d:= w.length+1) (fun v _ => h.good v) w [] x (by simp)

end Controlled

end P61.Base.BlockKernel
end

-- BlockLaws
section
open MeasureTheory Finset

namespace P61.Base

lemma measurable_advance (B: Base) (a: Bool): Measurable (B.advance a) := by
  unfold advance
  fun_prop

lemma measurable_after (B: Base) (u: List Bool): Measurable (B.after u) := by
  induction u with
  | nil => exact measurable_id
  | cons a u ih => exact ih.comp (B.measurable_advance a)

namespace BlockKernel

variable {B: Base} (D: B.BlockKernel)

structure Regular: Prop where
  nonneg: ∀ x, 0 ≤ D.v x
  bounded: ∀ x, D.v x ≠ 0 → |x| ≤ 7
  integrable: Integrable D.v
  mass: (∫ x, D.v x) = 1
  meas_p: ∀ a, Measurable (D.p a)
  meas_K: ∀ a u, Measurable (D.K a u)

variable {D} {ω:ℕ → ℝ}

lemma Regular.measurable_F (r: D.Regular) (w: List Bool): Measurable (D.F w) := by
  induction w using listInduction with
  | step w ih =>
    cases w with
    | nil =>
      change Measurable (fun x => D.F [] x)
      simp only [F]
      exact measurable_const
    | cons a w =>
      change Measurable (fun x => D.F (a :: w) x)
      simp only [F_cons, term]
      apply Measurable.add
      · exact (r.meas_p a).mul ((ih w (by simp)).comp (B.measurable_advance a))
      refine Finset.measurable_fun_sum (f:= fun j x => D.term a w x j) (range w.length)
        fun j _ => ?_
      exact (r.meas_K a _).mul ((ih (w.drop (j+1)) (by simp)).comp
        ((B.measurable_after (w.take (j+1))).comp (B.measurable_advance a)))

lemma Deletes.sum_F (h: D.Deletes) (n:ℕ) (x:ℝ) :
    (∑ w: Word n, D.F (List.ofFn w) x) = 1:= by
  induction n with
  | zero => rw [Fintype.sum_unique, List.ofFn_zero, F]
  | succ n ih =>
    rw [Word.sum_snoc]
    have he (w: Word n) (b: Bool): List.ofFn (w.snoc b) = List.ofFn w ++ [b] := by
      rw [Word.snoc, List.ofFn_succ', List.concat_eq_append]
      simp
    simp only [he, h.right, ih]

lemma F_le_one (h: D.Deletes) (c: D.Controlled ω) {n:ℕ} (w: Word n) (x:ℝ) :
    D.F (List.ofFn w) x ≤ 1:= by
  rw [← h.sum_F n x]
  exact single_le_sum (fun _ _ => c.nonneg_F _ x) (mem_univ w)

lemma integrable_density (r: D.Regular) (h: D.Deletes) (c: D.Controlled ω)
    {n:ℕ} (w: Word n): Integrable (D.density n w) := by
  refine r.integrable.smul_bdd 1 (r.measurable_F (List.ofFn w)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (c.nonneg_F _ x)]
  exact F_le_one h c w x

lemma consistent (r: D.Regular) (h: D.Deletes) (c: D.Controlled ω) (Q:ℕ) :
    B.Consistent D.density Q where
  nonneg _ _ _ z:= mul_nonneg (r.nonneg z) (c.nonneg_F _ z)
  integrable _ _ w:= integrable_density r h c w
  bounded z hz:= r.bounded z (fun he => hz (by rw [density, he, zero_mul]))
  mass:= by simp only [density, List.ofFn_zero, F, mul_one, r.mass]
  right _ _ w z:= h.density_right w z
  left _ _ w z:= h.density_left w z

end BlockKernel
end P61.Base
end

-- BlockSigned
section
open MeasureTheory Finset

namespace P61.Base

namespace Blocks

def sign (a: Bool):ℝ:= if a then -1 else 1

@[simp] theorem abs_sign (a: Bool): |sign a| = 1:= by cases a <;> simp [sign]

def mask: List Bool → ℝ
  | [] => 0
  | [b] => sign b
  | a :: b :: u => if a then mask (b :: u) else 0

lemma mask_cons (a: Bool) {u: List Bool} (hu: u ≠ []) :
    mask (a :: u) = if a then mask u else 0:= by
  cases u with
  | nil => contradiction
  | cons b v => rw [mask]

lemma mask_append (u: List Bool) (b: Bool) :
    mask (u ++ [b]) = if ∀ a ∈ u, a = true then sign b else 0:= by
  induction u with
  | nil => simp [mask]
  | cons a u ih =>
    rw [List.cons_append, mask_cons a (by simp), ih]
    cases a <;> simp

lemma abs_mask {u: List Bool} (hu: mask u ≠ 0): |mask u| = 1:= by
  induction u with
  | nil => simp [mask] at hu
  | cons a u ih =>
    by_cases hz: u = []
    · subst u; simp [mask]
    rw [mask_cons a hz] at hu ⊢
    cases a with
    | false => simp at hu
    | true => exact ih hu

end Blocks

open Blocks

def alternating (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (H:ℕ → ℝ → ℝ) :
    B.BlockKernel where
  v:= v
  p:= p
  K a u x:= Blocks.sign a*mask u*(B.q*H u.length (B.advance a x)/v x)

structure Initial (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ): Prop where
  density: ∀ x, 0 ≤ v x
  support: ∀ x, v x ≠ 0 → |x| ≤ 7
  integrable: Integrable v
  meas_v: Measurable v
  mass: (∫ x, v x) = 1
  meas_p: ∀ a, Measurable (p a)
  nonneg: ∀ a x, 0 ≤ p a x
  total: ∀ x, (∑ a, p a x) = 1
  stationary: ∀ y, (∑ a, v (B.prestate a y)*p a (B.prestate a y)) = B.q*v y
  δpos: 0 < δ
  κpos: 0 < κ
  v_lower: ∀ x, |x| ≤ 2 → δ ≤ v x
  enter: ∀ a x, |B.advance a x| ≤ 1/2 → κ ≤ p a x
  inside: ∀ a x, x ∈ Set.Icc (-(1/2:ℝ)) (5/4) → κ ≤ p a x

structure Correction (B: Base) (H:ℕ → ℝ → ℝ) (δ κ:ℝ) (ω:ℕ → ℝ): Prop where
  meas: ∀ n, Measurable (H n)
  support: ∀ n y, H n y ≠ 0 → |y| ≤ 1/2
  nonneg: ∀ n, 0 ≤ ω n
  budget: ∀ n, (∑ j ∈ range n, ω (j+1)*2^(j+1)) ≤ 1/2
  size: ∀ n y, B.q * |H n y| ≤ ω n*κ^(n+1)*δ

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {H:ℕ → ℝ → ℝ}
  {δ κ:ℝ} {ω:ℕ → ℝ}

lemma enter_bound (B: Base) (a: Bool) (x:ℝ) (h: |B.advance a x| ≤ 1/2) :
    |x| ≤ 2:= by
  have he: B.q*x = (1+B.q)*(bit a-1/2)-B.advance a x:= by
    unfold advance
    ring
  have ha: |bit a-1/2| = 1/2:= by cases a <;> norm_num [bit]
  apply le_of_mul_le_mul_left _ B.q_pos
  rw [← abs_of_pos B.q_pos, ← abs_mul, he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, ha, abs_of_pos (by linarith [B.q_pos]: 0 < 1+B.q), abs_of_pos B.q_pos]
  linarith [B.hq₁]

lemma advance_one_mem (B: Base) {x:ℝ} (hx: x ∈ Set.Icc (-(1/2:ℝ)) (5/4)) :
    B.advance true x ∈ Set.Icc (-(1/2:ℝ)) (5/4) := by
  simp only [advance, bit, ite_true, Set.mem_Icc]
  constructor <;> nlinarith [hx.1, hx.2, B.q_pos, B.hq₂]

namespace Initial

lemma regular (h: B.Initial v p δ κ) (c: B.Correction H δ κ ω) :
    (B.alternating v p H).Regular where
  nonneg:= h.density
  bounded:= h.support
  integrable:= h.integrable
  mass:= h.mass
  meas_p:= h.meas_p
  meas_K a u:= measurable_const.mul ((measurable_const.mul
    ((c.meas u.length).comp (B.measurable_advance a))).div h.meas_v)

lemma deletes (h: B.Initial v p δ κ) (c: B.Correction H δ κ ω) :
    (B.alternating v p H).Deletes where
  prob:= h.total
  initial:= h.stationary
  final a u x:= by
    simp only [alternating, Fintype.sum_bool, mask_append, List.length_append,
      List.length_singleton, Blocks.sign]
    split_ifs <;> first | contradiction | ring
  first u _ y:= by
    have he (a: Bool) :
        v (B.prestate a y)*(B.alternating v p H).K a u (B.prestate a y) =
          Blocks.sign a*mask u*(B.q*H u.length y) := by
      simp only [alternating, B.advance_prestate]
      by_cases hz: H u.length y = 0
      · simp [hz]
      have hb:= B.enter_bound a (B.prestate a y) (by rw [B.advance_prestate]; exact c.support _ _ hz)
      have hv:= h.δpos.trans_le (h.v_lower _ hb)
      field_simp
    change (∑ a, v (B.prestate a y)*(B.alternating v p H).K a u (B.prestate a y)) = 0
    simp only [he, Fintype.sum_bool, Blocks.sign]
    norm_num

lemma path_nonneg (h: B.Initial v p δ κ) (H:ℕ → ℝ → ℝ) (u: List Bool) (y:ℝ) :
    0 ≤ (B.alternating v p H).path u y:= by
  induction u generalizing y with
  | nil => rw [BlockKernel.path]; norm_num
  | cons a u ih => rw [BlockKernel.path]; exact mul_nonneg (h.nonneg _ _) (ih _)

lemma path_lower (h: B.Initial v p δ κ) (H:ℕ → ℝ → ℝ) {u: List Bool}
    (hu: mask u ≠ 0) {y:ℝ} (hy: y ∈ Set.Icc (-(1/2:ℝ)) (5/4)) :
    κ^u.length ≤ (B.alternating v p H).path u y:= by
  induction u generalizing y with
  | nil => simp [mask] at hu
  | cons a u ih =>
    rw [List.length_cons, pow_succ', BlockKernel.path]
    refine mul_le_mul (h.inside a y hy) ?_ (pow_nonneg h.κpos.le _) (h.nonneg _ _)
    by_cases hz: u = []
    · subst u; simp [BlockKernel.path]
    rw [mask_cons a hz] at hu
    cases a with
    | false => simp at hu
    | true => exact ih hu (B.advance_one_mem hy)

lemma controlled (h: B.Initial v p δ κ) (c: B.Correction H δ κ ω) :
    (B.alternating v p H).Controlled ω where
  prob:= h.nonneg
  nonneg:= c.nonneg
  budget:= c.budget
  relative a u _ x:= by
    let D:= B.alternating v p H
    let y:= B.advance a x
    have hr: 0 ≤ ω u.length*(p a x*D.path u y) :=
      mul_nonneg (c.nonneg _) (mul_nonneg (h.nonneg a x) (h.path_nonneg H u y))
    change |Blocks.sign a*mask u*(B.q*H u.length y/v x)| ≤
      ω u.length*(p a x*D.path u y)
    by_cases hm: mask u = 0
    · simpa only [hm, mul_zero, zero_mul, abs_zero] using hr
    by_cases hz: H u.length y = 0
    · simpa only [hz, mul_zero, zero_div, abs_zero] using hr
    have hy:= c.support _ _ hz
    have hx:= B.enter_bound a x hy
    have hv:= h.v_lower x hx
    have hp:= h.δpos.trans_le hv
    have hmem: y ∈ Set.Icc (-(1/2:ℝ)) (5/4) :=
      ⟨(abs_le.mp hy).1, (abs_le.mp hy).2.trans (by norm_num)⟩
    rw [abs_mul, abs_mul, abs_sign, abs_mask hm, one_mul, one_mul, abs_div, abs_mul,
      abs_of_pos B.q_pos, abs_of_pos hp, div_le_iff₀ hp]
    apply (c.size _ _).trans
    rw [pow_succ']
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul (h.enter _ _ hy) (h.path_lower H hm hmem) (pow_nonneg h.κpos.le _) (h.nonneg _ _))
      (c.nonneg _)) hv h.δpos.le hr

lemma consistent (h: B.Initial v p δ κ) (c: B.Correction H δ κ ω) (Q:ℕ) :
    B.Consistent (B.alternating v p H).density Q :=
  BlockKernel.consistent (h.regular c) (h.deletes c) (h.controlled c) Q

end Initial
end P61.Base
end

-- MixDensity
section
open MeasureTheory Finset ComplexConjugate

namespace P61

def barFreq (i:ℕ × ℤ):ℕ × ℤ:= (i.1, -i.2)

@[simp] theorem barFreq_barFreq (i:ℕ × ℤ): barFreq (barFreq i) = i:= by
  simp [barFreq]

def mixDensity (a b:ℝ) (ρ σ: WordDensity): WordDensity :=
  fun n w x => a*ρ n w x+b*σ n w x

namespace Base

variable {B: Base} {ρ σ: WordDensity} {Q L:ℕ} {a b:ℝ}

lemma Consistent.mix (h: B.Consistent ρ Q) (g: B.Consistent σ Q)
    (ha: 0 ≤ a) (hb: 0 ≤ b) (hab: a+b = 1) :
    B.Consistent (mixDensity a b ρ σ) Q where
  nonneg n hn w z:= add_nonneg (mul_nonneg ha (h.nonneg n hn w z))
    (mul_nonneg hb (g.nonneg n hn w z))
  integrable n hn w:= ((h.integrable n hn w).const_mul a).add ((g.integrable n hn w).const_mul b)
  bounded z hz:= by
    by_contra hf
    have h₀:= not_imp_comm.mp (h.bounded z) hf
    have h₁:= not_imp_comm.mp (g.bounded z) hf
    exact hz (by rw [mixDensity, h₀, h₁, mul_zero, mul_zero, add_zero])
  mass:= by
    unfold mixDensity
    rw [integral_add ((h.integrable 0 (Nat.zero_le Q) default).const_mul a)
      ((g.integrable 0 (Nat.zero_le Q) default).const_mul b), integral_const_mul,
      integral_const_mul, h.mass, g.mass, mul_one, mul_one, hab]
  right n hn w z:= by
    simp only [mixDensity, sum_add_distrib, ← mul_sum, h.right n hn, g.right n hn]
  left n hn w z:= by
    simp only [mixDensity, sum_add_distrib, ← mul_sum, h.left n hn, g.left n hn]
    ring

def coeff (B: Base) (ρ: WordDensity) (L:ℕ) (i:ℕ × ℤ):ℂ :=
  B.avg Word.read (ρ L) 0 L (B.lam i) (B.mu i)

lemma coeff_mix (h: B.Consistent ρ Q) (g: B.Consistent σ Q)
    (hL: L ≤ Q) (a b:ℝ) (i:ℕ × ℤ) :
    B.coeff (mixDensity a b ρ σ) L i = a • B.coeff ρ L i+b • B.coeff σ L i:= by
  unfold coeff avg
  rw [Finset.smul_sum, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  let f:= fun z => B.phase (Word.read w) z 0 L (B.lam i) (B.mu i)
  have h₀:= B.integrable_phase (Word.read w) 0 L (B.lam i) (B.mu i) (h.integrable L hL w)
  have h₁:= B.integrable_phase (Word.read w) 0 L (B.lam i) (B.mu i) (g.integrable L hL w)
  simp only [mixDensity, add_smul, mul_smul]
  rw [← integral_smul, ← integral_smul]
  exact integral_add (f:= fun z => a • ρ L w z • f z) (g:= fun z => b • σ L w z • f z)
    (h₀.smul a) (h₁.smul b)

lemma coeff_bar (B: Base) (ρ: WordDensity) (L:ℕ) (i:ℕ × ℤ) :
    B.coeff ρ L (barFreq i) = conj (B.coeff ρ L i) := by
  have he (x:ℝ): e (-x) = conj (e x) := by
    rw [e, e, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
  have hp (w:ℕ → Bool) (z:ℝ) :
      B.phase w z 0 L (B.lam (barFreq i)) (B.mu (barFreq i)) =
        conj (B.phase w z 0 L (B.lam i) (B.mu i)) := by
    simp only [phase, lam, mu, barFreq, Int.cast_neg, mul_neg, neg_mul, ← neg_add, he]
  simp only [coeff, avg, hp, map_sum, ← integral_conj, RCLike.conj_smul]

end Base
end P61
end

-- MixTargets
section
open Finset ComplexConjugate

namespace P61.Base

def InBall (E: Finset (ℕ × ℤ)) (W:ℕ × ℤ → ℝ) (R:ℝ) (a:ℕ × ℤ → ℂ): Prop :=
  (∀ i ∈ E, a (barFreq i) = conj (a i)) ∧ ∀ i ∈ E, ‖a i‖ * W i ≤ R

structure Realizes (B: Base) (E: Finset (ℕ × ℤ)) (W:ℕ × ℤ → ℝ)
    (R:ℝ) (L Q:ℕ): Prop where
  radius: 0 < R
  weight: ∀ i ∈ E, 1 ≤ W i
  length: L ≤ Q
  approx: ∀ a, InBall E W R a → ∃ ρ: WordDensity, B.Consistent ρ Q ∧
    ∀ i ∈ E, ‖B.coeff ρ L i-a i‖ * W i ≤ 2/3*R

variable {B: Base} {E: Finset (ℕ × ℤ)} {W:ℕ × ℤ → ℝ} {R:ℝ} {L Q:ℕ}

namespace Realizes

lemma of_remainder (hR: 0 < R) (hw: ∀ i ∈ E, 1 ≤ W i) (hL: L ≤ Q)
    (z:ℕ × ℤ → ℂ) (hz: ∀ i ∈ E, ‖z i‖ * W i ≤ R/3)
    (h: ∀ a, InBall E W R a → ∃ ρ: WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ‖B.coeff ρ L i-z i-a i‖ * W i ≤ R/3) :
    B.Realizes E W R L Q:= by
  refine ⟨hR, hw, hL, ?_⟩
  intro a ha
  obtain ⟨ρ, hρ, he⟩ := h a ha
  refine ⟨ρ, hρ, ?_⟩
  intro i hi
  rw [show B.coeff ρ L i-a i = (B.coeff ρ L i-z i-a i)+z i by abel]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by linarith [hw i hi])).trans ?_
  rw [add_mul]
  linarith [he i hi, hz i hi]

lemma step (h: B.Realizes E W R L Q) {t:ℝ} (ht: 0 < t)
    {ρ: WordDensity} (hρ: B.Consistent ρ Q)
    (hu: ∀ i ∈ E, ‖B.coeff ρ L i‖ * W i ≤ t*R) :
    ∃ ρ' : WordDensity, B.Consistent ρ' Q ∧
      ∀ i ∈ E, ‖B.coeff ρ' L i‖ * W i ≤ (t*(2/3))*R:= by
  let a:= fun i => -(t⁻¹ • B.coeff ρ L i)
  have ha: InBall E W R a:= by
    constructor
    · intro i _
      simp only [a, B.coeff_bar, map_neg, RCLike.conj_smul]
    · intro i hi
      rw [show a i = -(t⁻¹ • B.coeff ρ L i) from rfl, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_assoc, inv_mul_le_iff₀ ht]
      exact hu i hi
  obtain ⟨σ, hσ, hs⟩ := h.approx a ha
  let p:= 1/(1+t)
  let q:= t/(1+t)
  have hp: 0 ≤ p:= by unfold p; positivity
  have hq: 0 ≤ q:= by unfold q; positivity
  have hsum: p+q = 1:= by
    unfold p q
    rw [← add_div, div_self (by positivity)]
  have hqp: q*t⁻¹ = p:= by unfold p q; field_simp
  have hqt: q ≤ t:= div_le_self ht.le (le_add_of_nonneg_right ht.le)
  refine ⟨mixDensity p q ρ σ, hρ.mix hσ hp hq hsum, ?_⟩
  intro i hi
  have he: B.coeff (mixDensity p q ρ σ) L i = q • (B.coeff σ L i-a i) := by
    unfold a
    rw [coeff_mix hρ hσ h.length, sub_neg_eq_add, smul_add, smul_smul, hqp, add_comm]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, mul_assoc, mul_assoc t]
  exact (mul_le_mul_of_nonneg_left (hs i hi) hq).trans
    (mul_le_mul_of_nonneg_right hqt (by have:= h.radius; positivity))

lemma iterate (h: B.Realizes E W R L Q) (n:ℕ) :
    ∃ ρ: WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ‖B.coeff ρ L i‖ * W i ≤ (2/3)^n*R:= by
  induction n with
  | zero =>
    have ha: InBall E W R (fun _ => 0) := by
      exact ⟨by simp, fun _ _ => by simpa using h.radius.le⟩
    obtain ⟨ρ, hρ, hs⟩ := h.approx _ ha
    refine ⟨ρ, hρ, fun i hi => ?_⟩
    have hi' := hs i hi
    rw [sub_zero] at hi'
    rw [pow_zero]
    linarith [h.radius]
  | succ n ih =>
    obtain ⟨ρ, hρ, hs⟩ := ih
    rw [pow_succ]
    exact h.step (by positivity) hρ hs

lemma small (h: B.Realizes E W R L Q) {η:ℝ} (hη: 0 < η) :
    ∃ ρ: WordDensity, B.Consistent ρ Q ∧ ∀ i ∈ E, ‖B.coeff ρ L i‖ ≤ η:= by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη h.radius) (by norm_num: (2/3:ℝ) < 1)
  obtain ⟨ρ, hρ, hs⟩ := h.iterate n
  refine ⟨ρ, hρ, fun i hi => ?_⟩
  exact (le_mul_of_one_le_right (norm_nonneg _) (h.weight i hi)).trans
    ((hs i hi).trans ((lt_div_iff₀ h.radius).mp hn).le)

end Realizes

def TargetLaws (B: Base): Prop :=
  ∀ E: Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀:ℕ, ∃ L ≥ L₀, ∀ Q ≥ L, ∃ W R, B.Realizes E W R L Q

lemma TargetLaws.densityLaws (h: B.TargetLaws): B.DensityLaws:= by
  intro N hN η hη L₀
  let E:= B.freqSet N ∪ (B.freqSet N).image barFreq
  have he: E.Nonempty:= by
    refine ⟨B.reduced 1, mem_union_left _ (B.reduced_mem (by decide) ?_)⟩
    exact Nat.succ_le_of_lt hN
  have hv: ∀ i ∈ E, B.Valid i:= by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact B.freqSet_valid hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simpa only [Valid, barFreq, neg_ne_zero, dvd_neg] using B.freqSet_valid hj
  have hb: ∀ i ∈ E, barFreq i ∈ E:= by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [barFreq_barFreq]
    exact mem_union_left _ hj
  obtain ⟨L, hL, hw⟩ := h E he hv hb L₀
  refine ⟨L, hL, fun Q hQ => ?_⟩
  obtain ⟨W, R, hr⟩ := hw Q (by omega)
  obtain ⟨ρ, hρ, hs⟩ := hr.small hη
  exact ⟨ρ, hρ, fun i hi => hs i (mem_union_left _ hi)⟩

end P61.Base
end

-- BlockTargets
section
open MeasureTheory Finset

namespace P61.Base

structure SmallBlocks (H:ℕ → ℝ → ℝ) (δ κ:ℝ) (A:ℕ → ℝ): Prop where
  meas: ∀ n, Measurable (H n)
  support: ∀ n y, H n y ≠ 0 → |y| ≤ 1/2
  majorant: ∀ n y, |H n y| ≤ A n
  budget: ∀ n:ℕ, (∑ j ∈ range n, (2/κ)^(j+1)*A (j+1)) ≤ κ*δ/2

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {H:ℕ → ℝ → ℝ}
  {δ κ:ℝ} {A:ℕ → ℝ}

lemma SmallBlocks.correction (s: SmallBlocks H δ κ A) (B: Base)
    (hδ: 0 < δ) (hκ: 0 < κ) :
    B.Correction H δ κ (fun n => A n/(κ^(n+1)*δ)) where
  meas:= s.meas
  support:= s.support
  nonneg n:= div_nonneg ((abs_nonneg _).trans (s.majorant n 0)) (by positivity)
  budget n:= by
    have he (j:ℕ): A j/(κ^(j+1)*δ)*2^j = ((2/κ)^j*A j)/(κ*δ) := by
      rw [div_pow, pow_succ]
      field_simp
    simp only [he, ← sum_div]
    rw [div_le_iff₀ (by positivity: 0 < κ*δ)]
    linarith [s.budget n]
  size n y:= by
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity: κ^(n+1)*δ ≠ 0)]
    exact (mul_le_of_le_one_left (abs_nonneg _) B.q_lt_one.le).trans (s.majorant n y)

lemma Initial.consistent_of_small (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (Q:ℕ): B.Consistent (B.alternating v p H).density Q :=
  h.consistent (s.correction B h.δpos h.κpos) Q

def blockCoeff (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (H:ℕ → ℝ → ℝ)
    (L:ℕ) (i:ℕ × ℤ):ℂ :=
  B.coeff (B.alternating v p H).density L i

structure BlockEstimate (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ)
    (E: Finset (ℕ × ℤ)) (W:ℕ × ℤ → ℝ) (R:ℝ) (L:ℕ): Prop where
  radius: 0 < R
  weight: ∀ i ∈ E, 1 ≤ W i
  initial: ∀ i ∈ E, ‖B.blockCoeff v p 0 L i‖ * W i ≤ R/3
  remainder: ∀ a, InBall E W R a → ∃ H A, SmallBlocks H δ κ A ∧
    ∀ i ∈ E, ‖B.blockCoeff v p H L i-B.blockCoeff v p 0 L i-a i‖ * W i ≤ R/3

lemma BlockEstimate.realizes {E W R L Q} (h: B.BlockEstimate v p δ κ E W R L)
    (h₀: B.Initial v p δ κ) (hL: L ≤ Q): B.Realizes E W R L Q:= by
  apply Realizes.of_remainder h.radius h.weight hL _ h.initial
  intro a ha
  obtain ⟨H, A, hs, he⟩ := h.remainder a ha
  exact ⟨_, h₀.consistent_of_small hs Q, he⟩

def BlockEstimates (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ): Prop :=
  ∀ E: Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀:ℕ, ∃ L ≥ L₀, ∃ W R, B.BlockEstimate v p δ κ E W R L

lemma BlockEstimates.targetLaws (h: B.BlockEstimates v p δ κ) (h₀: B.Initial v p δ κ) :
    B.TargetLaws:= by
  intro E hE hv hb L₀
  obtain ⟨L, hL, W, R, hw⟩ := h E hE hv hb L₀
  exact ⟨L, hL, fun _ hQ => ⟨W, R, hw.realizes h₀ hQ⟩⟩

lemma BlockEstimates.densityLaws (h: B.BlockEstimates v p δ κ) (h₀: B.Initial v p δ κ) :
    B.DensityLaws :=
  (h.targetLaws h₀).densityLaws

end P61.Base
end

-- BlockExpansion
section
open Finset

namespace P61.Base

namespace BlockKernel

variable {B: Base} (D: B.BlockKernel)

def firstLong: List Bool → ℕ → ℕ → ℝ → ℝ
  | [], _, _, _ => 0
  | a :: w, 0, j, x => D.term a w x j
  | a :: w, p+1, j, x => D.p a x*firstLong w p j (B.advance a x)

lemma firstLong_append (u: List Bool) (a: Bool) (w: List Bool) (j:ℕ) (x:ℝ) :
    D.firstLong (u ++ a :: w) u.length j x =
      D.path u x*D.term a w (B.after u x) j:= by
  induction u generalizing x with
  | nil => simp [firstLong, path, after]
  | cons b u ih =>
    rw [List.cons_append, List.length_cons, firstLong, ih, path, after, mul_assoc]

lemma firstLong_split (u: List Bool) (a: Bool) (v: List Bool) (b: Bool)
    (w: List Bool) (x:ℝ) :
    D.firstLong (u ++ a :: (v ++ b :: w)) u.length v.length x =
      D.path u x*(D.K a (v ++ [b]) (B.after u x) *
        D.F w (B.after (v ++ [b]) (B.advance a (B.after u x)))) := by
  rw [D.firstLong_append, term, List.take_append, List.drop_append]
  have h:= Nat.le_succ v.length
  simp [List.take_of_length_le h, List.drop_eq_nil_of_le h]

lemma expansion (w: List Bool) (x:ℝ) :
    D.F w x-D.path w x =
      ∑ p ∈ range w.length, ∑ j ∈ range (w.length-(p+1)), D.firstLong w p j x:= by
  induction w generalizing x with
  | nil => simp [F, path]
  | cons a w ih =>
    rw [D.F_cons, path, List.length_cons, sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, firstLong, ← mul_sum, ← ih]
    ring

variable {D} {ω:ℕ → ℝ}

private lemma product_le {x y:ℝ} (hx: x ≤ 1) (hy: 0 ≤ y) (hy' : y ≤ 1): x*y ≤ 1 :=
  (mul_le_of_le_one_left hy hx).trans hy'

lemma Deletes.p_le_one (h: D.Deletes) (c: D.Controlled ω) (a: Bool) (x:ℝ) :
    D.p a x ≤ 1:= by
  rw [← h.prob x]
  exact single_le_sum (f:= fun b => D.p b x) (fun _ _ => c.prob _ _) (mem_univ a)

lemma Deletes.path_mem (h: D.Deletes) (c: D.Controlled ω) (w: List Bool) (x:ℝ) :
    D.path w x ∈ Set.Icc (0:ℝ) 1:= by
  induction w generalizing x with
  | nil => simp [path]
  | cons a w ih =>
    rw [path]
    exact ⟨mul_nonneg (c.prob _ _) (ih _).1,
      product_le (h.p_le_one c _ _) (ih _).1 (ih _).2⟩

lemma Deletes.F_le (h: D.Deletes) (c: D.Controlled ω) (w: List Bool) (x:ℝ) :
    D.F w x ≤ 1:= by
  induction w using List.reverseRecOn with
  | nil => rw [F]
  | append_singleton w a ih =>
    refine le_trans ?_ ih
    rw [← h.right w x]
    exact single_le_sum (f:= fun b => D.F (w ++ [b]) x) (fun _ _ => c.nonneg_F _ _) (mem_univ a)

lemma Controlled.weight_le (c: D.Controlled ω) (n:ℕ): ω (n+1) ≤ 1:= by
  have hs:= c.budget (n+1)
  have hb:= single_le_sum (f:= fun j => ω (j+1)*2^(j+1))
    (fun i _ => mul_nonneg (c.nonneg _) (by positivity)) (mem_range.mpr (Nat.lt_succ_self n))
  exact (le_mul_of_one_le_right (c.nonneg _) (one_le_pow₀ (by norm_num: (1:ℝ) ≤ 2))).trans
    (hb.trans (hs.trans (by norm_num)))

lemma Deletes.term_le (h: D.Deletes) (c: D.Controlled ω) (a: Bool) (w: List Bool)
    (x:ℝ) (j:ℕ) (hj: j < w.length): |D.term a w x j| ≤ 1:= by
  have hu: (w.take (j+1)).length = j+1:= List.length_take.trans (min_eq_left hj)
  have hne: w.take (j+1) ≠ [] := by intro he; rw [he, List.length_nil] at hu; omega
  have hk:= c.relative a _ hne x
  rw [hu] at hk
  have hp:= h.path_mem c (w.take (j+1)) (B.advance a x)
  rw [term, abs_mul, abs_of_nonneg (c.nonneg_F _ _)]
  refine product_le (hk.trans ?_) (c.nonneg_F _ _) (h.F_le c _ _)
  exact product_le (c.weight_le _) (mul_nonneg (c.prob _ _) hp.1)
    (product_le (h.p_le_one c _ _) hp.1 hp.2)

lemma Deletes.firstLong_le (h: D.Deletes) (c: D.Controlled ω) (w: List Bool)
    (p j:ℕ) (x:ℝ) (hj: j < w.length-(p+1)) :
    |D.firstLong w p j x| ≤ 1:= by
  induction w generalizing p x with
  | nil => simp at hj
  | cons a w ih =>
    cases p with
    | zero =>
      rw [firstLong]
      exact h.term_le c a w x j (by simpa using hj)
    | succ p =>
      rw [firstLong, abs_mul, abs_of_nonneg (c.prob _ _)]
      exact product_le (h.p_le_one c _ _) (abs_nonneg _) (ih _ _ (by simpa using hj))

end BlockKernel

lemma F_zero_correction (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ)
    (H:ℕ → ℝ → ℝ) (w: List Bool) (x:ℝ) :
    (B.alternating v p 0).F w x = (B.alternating v p H).path w x:= by
  induction w generalizing x with
  | nil => rw [BlockKernel.F, BlockKernel.path]
  | cons a w ih =>
    rw [BlockKernel.F_cons, ih, BlockKernel.path]
    simp [BlockKernel.term, alternating]

end P61.Base
end

-- BlockCoefficients
section
open MeasureTheory Finset

namespace P61.Base

namespace BlockKernel

variable {B: Base} {D: B.BlockKernel} {ω:ℕ → ℝ}

lemma Regular.measurable_firstLong (r: D.Regular) (w: List Bool) (p j:ℕ) :
    Measurable (D.firstLong w p j) := by
  induction w generalizing p with
  | nil => exact measurable_const
  | cons a w ih =>
    cases p with
    | zero =>
      exact (r.meas_K a (w.take (j+1))).mul ((r.measurable_F (w.drop (j+1))).comp
        ((B.measurable_after (w.take (j+1))).comp (B.measurable_advance a)))
    | succ p => exact (r.meas_p a).mul ((ih p).comp (B.measurable_advance a))

lemma integrable_firstLong (r: D.Regular) (h: D.Deletes) (c: D.Controlled ω)
    (w: List Bool) (p j:ℕ) (hj: j < w.length-(p+1)) :
    Integrable (fun x => D.v x*D.firstLong w p j x) := by
  refine r.integrable.smul_bdd 1 (r.measurable_firstLong w p j).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact h.firstLong_le c w p j x hj

def contribution (D: B.BlockKernel) {l:ℕ} (w: Word l) (p j:ℕ)
    (i:ℕ × ℤ) (x:ℝ):ℂ :=
  (D.v x*D.firstLong (List.ofFn w) p j x) •
    B.phase w.read x 0 l (B.lam i) (B.mu i)

lemma integrable_contribution (r: D.Regular) (h: D.Deletes) (c: D.Controlled ω)
    {l:ℕ} (w: Word l) (p j:ℕ) (i:ℕ × ℤ) (hj: j ∈ range (l-(p+1))) :
    Integrable (D.contribution w p j i) :=
  B.integrable_phase w.read 0 l (B.lam i) (B.mu i)
    (integrable_firstLong r h c (List.ofFn w) p j (by rw [List.length_ofFn]; exact mem_range.mp hj))

def group (D: B.BlockKernel) (l p j:ℕ) (i:ℕ × ℤ):ℂ :=
  ∑ w: Word l, ∫ x, D.contribution w p j i x

end BlockKernel

lemma SmallBlocks.zero {δ κ:ℝ} (hδ: 0 < δ) (hκ: 0 < κ) :
    SmallBlocks 0 δ κ 0 where
  meas _:= measurable_const
  support _ _ hn:= False.elim (hn rfl)
  majorant _ _:= by simp
  budget _:= by simp; positivity

namespace Initial

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {H:ℕ → ℝ → ℝ}
  {δ κ:ℝ} {A:ℕ → ℝ}

lemma expansion_word (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    {l:ℕ} (w: Word l) (i:ℕ × ℤ) :
    (∫ x, (B.alternating v p H).density l w x • B.phase w.read x 0 l (B.lam i) (B.mu i)) -
      (∫ x, (B.alternating v p 0).density l w x • B.phase w.read x 0 l (B.lam i) (B.mu i)) =
      ∑ k ∈ range l, ∑ j ∈ range (l-(k+1)), ∫ x, (B.alternating v p H).contribution w k j i x:= by
  let D:= B.alternating v p H
  have hi:= h.consistent_of_small s l
  have hi₀:= h.consistent_of_small (SmallBlocks.zero h.δpos h.κpos) l
  rw [← integral_sub (B.integrable_phase _ _ _ _ _ (hi.integrable _ le_rfl w))
    (B.integrable_phase _ _ _ _ _ (hi₀.integrable _ le_rfl w))]
  have c:= s.correction B h.δpos h.κpos
  have hint (k j:ℕ) (hj: j ∈ range (l-(k+1))): Integrable (D.contribution w k j i) :=
    BlockKernel.integrable_contribution (h.regular c) (h.deletes c) (h.controlled c) w k j i hj
  have he (x:ℝ) :
      D.density l w x • B.phase w.read x 0 l (B.lam i) (B.mu i) -
        (B.alternating v p 0).density l w x • B.phase w.read x 0 l (B.lam i) (B.mu i) =
        ∑ k ∈ range l, ∑ j ∈ range (l-(k+1)), D.contribution w k j i x:= by
    rw [← sub_smul, BlockKernel.density, BlockKernel.density, B.F_zero_correction v p H]
    change (v x*D.F (List.ofFn w) x-v x*D.path (List.ofFn w) x) • _ = _
    rw [← mul_sub, D.expansion, List.length_ofFn]
    simp only [Finset.mul_sum, Finset.sum_smul, BlockKernel.contribution]
    rfl
  rw [funext he]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (hint k))]
  exact sum_congr rfl fun k _ => integral_finsetSum _ (hint k)

lemma expansion (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (l:ℕ) (i:ℕ × ℤ) :
    B.blockCoeff v p H l i-B.blockCoeff v p 0 l i =
      ∑ k ∈ range l, ∑ j ∈ range (l-(k+1)), (B.alternating v p H).group l k j i:= by
  unfold blockCoeff coeff avg BlockKernel.group
  rw [← sum_sub_distrib]
  simp only [h.expansion_word s]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma realize_one (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    {E: Finset (ℕ × ℤ)} {W:ℕ × ℤ → ℝ} {R:ℝ} {l:ℕ} {a:ℕ × ℤ → ℂ}
    (hw: ∀ i ∈ E, 0 ≤ W i)
    (hz: ∀ i ∈ E, ‖B.blockCoeff v p 0 l i‖ * W i ≤ R/3)
    (hr: ∀ i ∈ E, ‖B.blockCoeff v p H l i-B.blockCoeff v p 0 l i-a i‖ * W i ≤ R/3) :
    ∃ ρ: WordDensity, (∀ Q, B.Consistent ρ Q) ∧
      ∀ i ∈ E, ‖B.coeff ρ l i-a i‖ * W i ≤ 2/3*R:= by
  refine ⟨_, h.consistent_of_small s, fun i hi => ?_⟩
  change ‖B.blockCoeff v p H l i-a i‖ * W i ≤ _
  have he: B.blockCoeff v p H l i-a i =
      (B.blockCoeff v p H l i-B.blockCoeff v p 0 l i-a i)+B.blockCoeff v p 0 l i:= by
    abel
  rw [he]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw i hi)).trans ?_
  rw [add_mul]
  linarith [hr i hi, hz i hi]

end Initial
end P61.Base
end

-- BlockTail
section
open MeasureTheory Finset

namespace P61

lemma Word.read_snoc_last {n:ℕ} (w: Word n) (a: Bool) :
    (w.snoc a).read n = a:= by
  rw [Word.read, dif_pos (Nat.lt_succ_self n)]
  exact Fin.snoc_last (α:= fun _ => Bool) a w

lemma Word.futureN_snoc {n:ℕ} (w: Word n) (a: Bool) (r:ℝ) :
    futureN r (w.snoc a).read 0 (n+1) = futureN r w.read 0 n+(1-r)*bit a*r^n:= by
  have hf:= futureN_on_word r (w.snoc a).read w.read 0 n 0 n
    (fun i hi => by rw [Nat.zero_add, Word.read_snoc w a i hi]) (by omega)
  unfold futureN at hf ⊢
  rw [sum_range_succ, Nat.zero_add, Word.read_snoc_last, mul_add, ← mul_assoc, hf]

namespace Base

lemma futureN_mem (B: Base) (u:ℕ → Bool) (t l:ℕ) :
    futureN B.α⁻¹ u t l ∈ Set.Icc (0:ℝ) 1:= by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr B.r_lt_one.le) (sum_nonneg fun _ _ =>
      mul_nonneg (bit_nonneg _) (pow_nonneg B.r_pos.le _))
  · refine le_trans ?_ (future_mem u B.r_pos.le B.r_lt_one t).2
    rw [future_split u B.r_pos.le B.r_lt_one t l]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg B.r_pos.le _)
      (future_mem u B.r_pos.le B.r_lt_one _).1)

namespace BlockKernel

variable {B: Base} (D: B.BlockKernel)

def tail (l:ℕ) (x μ:ℝ):ℂ :=
  ∑ w: Word l, D.F (List.ofFn w) x • e (μ*futureN B.α⁻¹ w.read 0 l)

variable {D} {ω:ℕ → ℝ}

lemma coeff_eq_integral_tail (r: D.Regular) (h: D.Deletes) (c: D.Controlled ω)
    (l:ℕ) (i:ℕ × ℤ) :
    B.coeff D.density l i =
      ∫ x, D.v x • (e (B.lam i*x)*D.tail l x (B.mu i)) := by
  unfold coeff avg
  rw [← integral_finsetSum _ (fun w _ => B.integrable_phase w.read 0 l (B.lam i) (B.mu i)
    (integrable_density r h c w))]
  simp only [tail, Finset.mul_sum, Finset.smul_sum, phase, state, e_add, density, mul_smul,
    mul_smul_comm]

lemma tail_zero (D: B.BlockKernel) (x μ:ℝ): D.tail 0 x μ = 1:= by
  rw [tail, Fintype.sum_unique, List.ofFn_zero, F]
  simp [futureN, e]

lemma Deletes.tail_step (h: D.Deletes) (l:ℕ) (x μ:ℝ) :
    D.tail (l+1) x μ-D.tail l x μ =
      ∑ w: Word l, D.F (List.ofFn w ++ [true]) x •
        (e (μ*futureN B.α⁻¹ w.read 0 l)*(e (μ*((1-B.α⁻¹)*B.α⁻¹^l))-1)) := by
  unfold tail
  rw [Word.sum_snoc, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  have he (a: Bool): List.ofFn (w.snoc a) = List.ofFn w ++ [a] := by
    rw [Word.snoc, List.ofFn_succ', List.concat_eq_append]
    simp
  rw [← h.right (List.ofFn w) x]
  simp only [Fintype.sum_bool, he, Word.futureN_snoc, bit, ite_true, Bool.false_eq_true, ite_false,
    mul_one, mul_zero, zero_mul, mul_add, e_add, add_smul, mul_sub, smul_sub,
    show e 0 = 1 by simp [e]]
  abel

lemma norm_tail (h: D.Deletes) (c: D.Controlled ω) (l:ℕ) (x μ:ℝ) :
    ‖D.tail l x μ‖ ≤ 1:= by
  unfold tail
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_nonneg (c.nonneg_F _ _), h.sum_F]
  exact le_rfl

lemma norm_tail_sub_one (h: D.Deletes) (c: D.Controlled ω) (l:ℕ) (x μ:ℝ) :
    ‖D.tail l x μ-1‖ ≤ 2*Real.pi * |μ| := by
  have he: (1:ℂ) = ∑ w: Word l, D.F (List.ofFn w) x • e (μ*0) := by
    rw [← sum_smul, h.sum_F, one_smul, mul_zero]
    simp [e]
  unfold tail
  rw [he, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b:= ∑ w: Word l, D.F (List.ofFn w) x*(2*Real.pi * |μ|)) (sum_le_sum ?_) ?_)
  · intro w _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (c.nonneg_F _ _)]
    apply mul_le_mul_of_nonneg_left _ (c.nonneg_F _ _)
    refine (e_mul_lipschitz _ _ _).trans ?_
    have hf:= B.futureN_mem w.read 0 l
    rw [sub_zero, abs_of_nonneg hf.1]
    exact mul_le_of_le_one_right (by positivity) hf.2
  · rw [← sum_mul, h.sum_F, one_mul]

end BlockKernel
end Base
end P61
end

-- BlockSplit
section
open MeasureTheory Finset

namespace P61

def futureList (r:ℝ): List Bool → ℝ
  | [] => 0
  | a :: w => (1-r)*bit a+r*futureList r w

lemma futureList_append (r:ℝ) (u w: List Bool) :
    futureList r (u ++ w) = futureList r u+r^u.length*futureList r w:= by
  induction u with
  | nil => simp [futureList]
  | cons a u ih =>
    rw [List.cons_append, futureList, ih, futureList, List.length_cons, pow_succ]
    ring

lemma futureList_ofFn (r:ℝ) {l:ℕ} (w: Word l) :
    futureList r (List.ofFn w) = futureN r w.read 0 l:= by
  induction l with
  | zero => simp [futureList, futureN]
  | succ l ih =>
    have hc (a: Bool) (u: Word l) :
        futureList r (List.ofFn (Word.cons a u)) = futureN r (Word.cons a u).read 0 (l+1) := by
      have he: List.ofFn (Word.cons a u) = a :: List.ofFn u:= List.ofFn_cons a u
      rw [he, futureList, ih, futureN_step, Word.read_cons_zero]
      have hf: futureN r (Word.cons a u).read (0+1) l = futureN r u.read 0 l:= by
        unfold futureN
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [show 0+1+j = 0+j+1 by omega, Word.read_cons_succ]
      rw [hf]
    simpa only [Word.cons, Fin.cons_self_tail] using hc (w 0) (Fin.tail w)

namespace Word

lemma sum_append_list {E: Type*} [AddCommMonoid E] (m n:ℕ) (f: List Bool → E) :
    (∑ w: Word (m+n), f (List.ofFn w)) =
      ∑ u: Word m, ∑ v: Word n, f (List.ofFn u ++ List.ofFn v) := by
  rw [← (Fin.appendEquiv (α:= Bool) m n).sum_comp (fun w => f (List.ofFn w)),
    Fintype.sum_prod_type]
  simp [Fin.appendEquiv]

lemma sum_cons_list {E: Type*} [AddCommMonoid E] (n:ℕ) (f: List Bool → E) :
    (∑ w: Word (n+1), f (List.ofFn w)) = ∑ a: Bool, ∑ v: Word n, f (a :: List.ofFn v) := by
  rw [Word.sum_cons, sum_comm]
  simp only [Word.cons, List.ofFn_cons]

lemma sum_split_list {E: Type*} [AddCommMonoid E] (k j d:ℕ) (f: List Bool → E) :
    (∑ w: Word (k+(j+(d+1)+1)), f (List.ofFn w)) =
      ∑ u: Word k, ∑ a: Bool, ∑ v: Word j, ∑ b: Bool, ∑ t: Word d,
        f (List.ofFn u ++ a :: (List.ofFn v ++ b :: List.ofFn t)) := by
  rw [Word.sum_append_list]
  refine sum_congr rfl fun u _ => ?_
  rw [Word.sum_cons_list _ (fun w => f (List.ofFn u ++ w))]
  refine sum_congr rfl fun a _ => ?_
  rw [Word.sum_append_list _ _ (fun w => f (List.ofFn u ++ a :: w))]
  exact sum_congr rfl fun v _ =>
    Word.sum_cons_list _ (fun w => f (List.ofFn u ++ a :: (List.ofFn v ++ w)))

end Word

namespace Base.BlockKernel

variable {B: Base} (D: B.BlockKernel)

def piece (k j:ℕ) (i:ℕ × ℤ) (w: List Bool) (x:ℝ):ℂ :=
  (D.v x*D.firstLong w k j x) • e (B.lam i*x+B.mu i*futureList B.α⁻¹ w)

lemma piece_ofFn {l:ℕ} (w: Word l) (k j:ℕ) (i:ℕ × ℤ) :
    D.piece k j i (List.ofFn w) = D.contribution w k j i:= by
  funext x
  rw [piece, contribution, phase, state, futureList_ofFn]

lemma group_split (k j d:ℕ) (i:ℕ × ℤ) :
    D.group (k+j+2+d) k j i =
      ∑ u: Word k, ∑ a: Bool, ∑ v: Word j, ∑ b: Bool, ∑ t: Word d, ∫ x,
        D.piece k j i (List.ofFn u ++ a :: (List.ofFn v ++ b :: List.ofFn t)) x:= by
  rw [show k+j+2+d = k+(j+(d+1)+1) by omega]
  simp only [group, ← D.piece_ofFn]
  exact Word.sum_split_list k j d (fun w => ∫ x, D.piece k j i w x)

variable {D} {ω:ℕ → ℝ}

lemma integrable_piece (r: D.Regular) (h: D.Deletes) (c: D.Controlled ω)
    (k j:ℕ) (i:ℕ × ℤ) (w: List Bool) (hl: k+j+2 ≤ w.length) :
    Integrable (D.piece k j i w) := by
  have hm:= integrable_contribution r h c w.get k j i (mem_range.mpr (by omega))
  rw [← D.piece_ofFn, List.ofFn_get] at hm
  exact hm

end Base.BlockKernel

namespace Base

open Blocks

lemma group_ones (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (H:ℕ → ℝ → ℝ)
    (k j d:ℕ) (i:ℕ × ℤ) :
    (B.alternating v p H).group (k+j+2+d) k j i =
      ∑ u: Word k, ∑ a: Bool, ∑ b: Bool, ∑ t: Word d, ∫ x,
        (B.alternating v p H).piece k j i
          (List.ofFn u ++ a :: (List.replicate j true ++ b :: List.ofFn t)) x:= by
  let D:= B.alternating v p H
  rw [D.group_split]
  refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (fun _: Fin j => true)]
  · rw [List.ofFn_const]
  · intro w _ hw
    have hz: ¬ ∀ c ∈ List.ofFn w, c = true:= by
      intro he
      exact hw (funext (List.forall_mem_ofFn_iff.mp he))
    refine sum_eq_zero fun b _ => sum_eq_zero fun t _ => ?_
    have he (x:ℝ) :
        D.firstLong (List.ofFn u ++ a :: (List.ofFn w ++ b :: List.ofFn t)) k j x = 0:= by
      have hs:= D.firstLong_split (List.ofFn u) a (List.ofFn w) b (List.ofFn t) x
      simp only [List.length_ofFn] at hs
      rw [hs]
      simp only [D, alternating, mask_append, if_neg hz, mul_zero, zero_mul]
    simp only [BlockKernel.piece, he, mul_zero, zero_smul, integral_zero]
  · simp

end Base
end P61
end

-- BlockAffine
section
open MeasureTheory Finset

namespace P61.Base

variable (B: Base)

def before: List Bool → ℝ → ℝ
  | [], y => y
  | a :: u, y => B.prestate a (before u y)

lemma after_before (u: List Bool) (y:ℝ): B.after u (B.before u y) = y:= by
  induction u with
  | nil => rfl
  | cons a u ih => rw [before, after, advance_prestate, ih]

lemma before_after (u: List Bool) (x:ℝ): B.before u (B.after u x) = x:= by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => rw [after, before, ih, prestate_advance]

lemma before_sub (u: List Bool) (y z:ℝ) :
    B.before u y-B.before u z = ((-B.q)^u.length)⁻¹*(y-z) := by
  induction u with
  | nil => simp [before]
  | cons a u ih =>
    rw [before, before, prestate, prestate, ← sub_div, sub_sub_sub_cancel_right,
      ih, List.length_cons, pow_succ, mul_inv, div_eq_mul_inv]
    ring

lemma integral_before (u: List Bool) (f:ℝ → ℂ) :
    (∫ x, f x) = (B.q^u.length)⁻¹ • ∫ y, f (B.before u y) := by
  induction u generalizing f with
  | nil => simp [before]
  | cons a u ih =>
    have h:= B.integral_advance a (fun y => f (B.prestate a y))
    simp only [B.prestate_advance] at h
    rw [h, ih (fun y => f (B.prestate a y)), smul_smul, List.length_cons,
      pow_succ', mul_inv]
    simp only [before]

def start (u: List Bool) (a: Bool) (y:ℝ):ℝ:= B.before u (B.prestate a y)

lemma start_eq (u: List Bool) (a: Bool) (y:ℝ) :
    B.start u a y = B.start u a 0+((-B.q)^(u.length+1))⁻¹*y:= by
  have h:= B.before_sub u (B.prestate a y) (B.prestate a 0)
  rw [prestate, prestate, ← sub_div, sub_sub_sub_cancel_right, sub_zero, div_eq_mul_inv y] at h
  unfold start prestate
  rw [pow_succ, mul_inv]
  linarith

lemma integral_start (u: List Bool) (a: Bool) (f:ℝ → ℂ) :
    (∫ x, f x) = (B.q^(u.length+1))⁻¹ • ∫ y, f (B.start u a y) := by
  have h:= B.integral_advance a (fun y => f (B.start u a y))
  simp only [start, B.prestate_advance] at h
  rw [B.integral_before u f, h, smul_smul, pow_succ, mul_inv]
  rfl

def lastState (j:ℕ) (b: Bool) (y:ℝ):ℝ :=
  B.after (List.replicate j true ++ [b]) y

lemma after_sub (u: List Bool) (y z:ℝ) :
    B.after u y-B.after u z = (-B.q)^u.length*(y-z) := by
  induction u generalizing y z with
  | nil => simp [after]
  | cons a u ih =>
    rw [after, after, ih, advance, advance, List.length_cons, pow_succ]
    ring

lemma lastState_sub (j:ℕ) (b: Bool) (y z:ℝ) :
    B.lastState j b y-B.lastState j b z = (-B.q)^(j+1)*(y-z) := by
  simp only [lastState, B.after_sub, List.length_append, List.length_replicate, List.length_singleton]

def prefixPhase (u: List Bool) (a: Bool) (j:ℕ) (i:ℕ × ℤ):ℂ :=
  e (B.lam i*B.start u a 0+B.mu i*futureList B.α⁻¹ (u ++ a :: List.replicate j true))

def lastPhase (k j:ℕ) (b: Bool) (i:ℕ × ℤ):ℂ :=
  e (B.mu i*(1-B.α⁻¹)*B.α⁻¹^(k+j+1)*bit b)

def osc (k:ℕ) (i:ℕ × ℤ) (y:ℝ):ℂ :=
  e (B.lam i*((-B.q)^(k+1))⁻¹*y)

lemma split_phase (u: List Bool) (a: Bool) (j:ℕ) (b: Bool) (t: List Bool)
    (i:ℕ × ℤ) (y:ℝ) :
    e (B.lam i*B.start u a y+B.mu i*futureList B.α⁻¹
      (u ++ a :: (List.replicate j true ++ b :: t))) =
      B.prefixPhase u a j i *
        ((B.lastPhase u.length j b i *
          e ((B.mu i*B.α⁻¹^(u.length+j+2))*futureList B.α⁻¹ t)) *
          B.osc u.length i y) := by
  let v:= u ++ a :: List.replicate j true
  have hv: v.length = u.length+j+1:= by simp [v, Nat.add_assoc]
  have he: (u ++ a :: (List.replicate j true ++ b :: t)) = v ++ b :: t:= by simp [v]
  rw [he, futureList_append, hv, futureList, start_eq, prefixPhase, lastPhase,
    osc, ← e_add, ← e_add, ← e_add, show u.length+j+2 = (u.length+j+1)+1 by omega,
    pow_succ _ (u.length+j+1)]
  unfold v
  congr 1
  ring

end P61.Base
end

-- BlockResum
section
open MeasureTheory Finset

namespace P61.Base

open Blocks

namespace BlockKernel

variable {B: Base} (D: B.BlockKernel)

def prefixWeight (u: List Bool) (a: Bool) (y:ℝ):ℝ :=
  (B.q^u.length)⁻¹*(D.v (B.start u a y)/D.v (B.prestate a y)) *
    D.path u (B.start u a y)

def response (k j d:ℕ) (i:ℕ × ℤ) (y:ℝ):ℂ :=
  ∑ b: Bool, Blocks.sign b • (B.lastPhase k j b i *
    D.tail d (B.lastState j b y) (B.mu i*B.α⁻¹^(k+j+2)))

end BlockKernel

def blockWord (u: List Bool) (a: Bool) (j:ℕ) (b: Bool) (t: List Bool): List Bool :=
  u ++ a :: (List.replicate j true ++ b :: t)

lemma blockWord_length (u: List Bool) (a: Bool) (j:ℕ) (b: Bool) (t: List Bool) :
    (blockWord u a j b t).length = u.length+j+2+t.length:= by
  simp only [blockWord, List.length_append, List.length_cons, List.length_replicate]
  omega

variable (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (H:ℕ → ℝ → ℝ)

lemma transform_weight (u: List Bool) (a: Bool) (j:ℕ) (b: Bool) (t: List Bool) (y:ℝ) :
    let D:= B.alternating v p H
    (B.q^(u.length+1))⁻¹ *
      (D.v (B.start u a y)*D.firstLong (blockWord u a j b t) u.length j (B.start u a y)) =
      Blocks.sign a*((H (j+1) y*D.prefixWeight u a y) *
        (Blocks.sign b*D.F t (B.lastState j b y))) := by
  intro D
  have hs:= D.firstLong_split u a (List.replicate j true) b t (B.start u a y)
  rw [List.length_replicate] at hs
  have hx: B.after u (B.start u a y) = B.prestate a y:= B.after_before _ _
  have hm: mask (List.replicate j true ++ [b]) = Blocks.sign b:= by
    rw [mask_append, if_pos]
    intro z hz
    exact (List.mem_replicate.mp hz).2
  rw [blockWord, hs, hx, advance_prestate, BlockKernel.prefixWeight, lastState]
  simp only [D, alternating, hm, List.length_append, List.length_replicate,
    List.length_singleton, advance_prestate, pow_succ, mul_inv, div_eq_mul_inv]
  have hq:= B.q_pos
  field_simp

lemma transform_piece (u: List Bool) (a: Bool) (j:ℕ) (b: Bool) {d:ℕ} (t: Word d)
    (i:ℕ × ℤ) (y:ℝ) :
    let D:= B.alternating v p H
    (B.q^(u.length+1))⁻¹ • D.piece u.length j i (blockWord u a j b (List.ofFn t))
      (B.start u a y) =
    Blocks.sign a • (B.prefixPhase u a j i *
      ((H (j+1) y*D.prefixWeight u a y) •
        ((Blocks.sign b • (B.lastPhase u.length j b i *
          (D.F (List.ofFn t) (B.lastState j b y) •
            e (B.mu i*B.α⁻¹^(u.length+j+2)*futureN B.α⁻¹ t.read 0 d)))) *
          B.osc u.length i y))) := by
  intro D
  have hs:= B.transform_weight v p H u a j b (List.ofFn t) y
  dsimp only at hs
  rw [BlockKernel.piece, smul_smul, hs, blockWord, B.split_phase, futureList_ofFn]
  simp only [D, mul_smul, smul_mul_assoc, mul_smul_comm]

lemma sum_transform_piece (u: List Bool) (a: Bool) (j d:ℕ) (i:ℕ × ℤ) (y:ℝ) :
    let D:= B.alternating v p H
    (B.q^(u.length+1))⁻¹ • (∑ b: Bool, ∑ t: Word d,
      D.piece u.length j i (blockWord u a j b (List.ofFn t)) (B.start u a y)) =
      Blocks.sign a • (B.prefixPhase u a j i *
        ((H (j+1) y*D.prefixWeight u a y) •
          (D.response u.length j d i y*B.osc u.length i y))) := by
  intro D
  rw [Finset.smul_sum]
  simp only [D, BlockKernel.response, BlockKernel.tail, Finset.smul_sum, Finset.mul_sum,
    Finset.sum_mul, B.transform_piece]

end P61.Base
end

-- GroupIntegral
section
open MeasureTheory Finset

namespace P61.Base

variable (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (H:ℕ → ℝ → ℝ)

def groupIntegrand {k:ℕ} (u: Word k) (a: Bool) (j d:ℕ)
    (i:ℕ × ℤ) (y:ℝ):ℂ :=
  let D:= B.alternating v p H
  (H (j+1) y*D.prefixWeight (List.ofFn u) a y) •
    (D.response k j d i y*B.osc k i y)

def groupIntegral (k j d:ℕ) (i:ℕ × ℤ):ℂ :=
  ∑ u: Word k, ∑ a: Bool, Blocks.sign a •
    (B.prefixPhase (List.ofFn u) a j i *
      ∫ y in Set.Icc (-(1/2:ℝ)) (1/2), B.groupIntegrand v p H u a j d i y)

private def groupSource {k:ℕ} (u: Word k) (a: Bool) (j d:ℕ)
    (i:ℕ × ℤ) (x:ℝ):ℂ :=
  ∑ b: Bool, ∑ t: Word d, (B.alternating v p H).piece k j i
    (blockWord (List.ofFn u) a j b (List.ofFn t)) x

private lemma groupSource_start {k:ℕ} (u: Word k) (a: Bool) (j d:ℕ)
    (i:ℕ × ℤ) (y:ℝ) :
    (B.q^(k+1))⁻¹ • B.groupSource v p H u a j d i (B.start (List.ofFn u) a y) =
      Blocks.sign a • (B.prefixPhase (List.ofFn u) a j i *
        B.groupIntegrand v p H u a j d i y) := by
  simpa only [List.length_ofFn, groupSource, groupIntegrand] using
    B.sum_transform_piece v p H (List.ofFn u) a j d i y

private lemma integrable_prestate_complex (a: Bool) {f:ℝ → ℂ} (hf: Integrable f) :
    Integrable (fun y => f (B.prestate a y)) :=
  (measurePreserving_sub_right volume ((1+B.q)*(bit a-1/2))).integrable_comp_of_integrable
    (g:= fun x => f (x / -B.q)) (hf.comp_div (neg_ne_zero.mpr B.q_pos.ne'))

lemma integrable_before (u: List Bool) {f:ℝ → ℂ} (hf: Integrable f) :
    Integrable (fun y => f (B.before u y)) := by
  induction u generalizing f with
  | nil => simpa only [before] using hf
  | cons a u ih =>
    simpa only [before] using ih (f:= fun x => f (B.prestate a x))
      (B.integrable_prestate_complex a hf)

lemma integrable_start (u: List Bool) (a: Bool) {f:ℝ → ℂ} (hf: Integrable f) :
    Integrable (fun y => f (B.start u a y)) :=
  B.integrable_prestate_complex a (f:= fun y => f (B.before u y)) (B.integrable_before u hf)

namespace Initial

variable {B v p H} {δ κ:ℝ} {A:ℕ → ℝ} {k:ℕ}

private lemma integrable_blockWord (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (u: Word k) (a: Bool) (j:ℕ) (i:ℕ × ℤ) (b: Bool) {d:ℕ} (t: Word d) :
    Integrable ((B.alternating v p H).piece k j i
      (blockWord (List.ofFn u) a j b (List.ofFn t))) := by
  have c:= s.correction B h.δpos h.κpos
  refine BlockKernel.integrable_piece (h.regular c) (h.deletes c) (h.controlled c) k j i _ ?_
  rw [blockWord_length, List.length_ofFn, List.length_ofFn]
  omega

lemma integrable_groupIntegrand (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (u: Word k) (a: Bool) (j d:ℕ) (i:ℕ × ℤ) :
    Integrable (B.groupIntegrand v p H u a j d i) := by
  have hi: Integrable (B.groupSource v p H u a j d i) :=
    integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun t _ =>
      h.integrable_blockWord s u a j i b t
  have ht:= (B.integrable_start (List.ofFn u) a hi).fun_smul ((B.q^(k+1))⁻¹)
  have ha: Blocks.sign a ≠ 0:= by cases a <;> simp [Blocks.sign]
  have hp: IsUnit (B.prefixPhase (List.ofFn u) a j i) :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [prefixPhase, norm_e]; exact one_ne_zero))
  simp only [B.groupSource_start, integrable_fun_smul_iff ha, integrable_const_mul_iff hp] at ht
  exact ht

lemma group_integral (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (k j d:ℕ) (i:ℕ × ℤ) :
    (B.alternating v p H).group (k+j+2+d) k j i = B.groupIntegral v p H k j d i:= by
  rw [B.group_ones, groupIntegral]
  refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => ?_
  have hs (y:ℝ) (hy: y ∉ Set.Icc (-(1/2:ℝ)) (1/2)) :
      B.groupIntegrand v p H u a j d i y = 0:= by
    have hz: H (j+1) y = 0:= by
      by_contra hn
      exact hy (abs_le.mp (s.support _ _ hn))
    simp only [groupIntegrand, hz, zero_mul, zero_smul]
  have hi (b: Bool) (t: Word d) (_: t ∈ univ) := h.integrable_blockWord s u a j i b t
  calc
    _ = ∫ x, B.groupSource v p H u a j d i x:= by
      unfold groupSource
      rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (hi b))]
      exact sum_congr rfl fun b _ => (integral_finsetSum _ (hi b)).symm
    _ = _:= by
      rw [B.integral_start (List.ofFn u) a (B.groupSource v p H u a j d i),
        List.length_ofFn, ← integral_smul]
      simp_rw [B.groupSource_start]
      rw [integral_smul, integral_const_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero hs]

lemma expansion_integral (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (L:ℕ) (i:ℕ × ℤ) :
    B.blockCoeff v p H L i-B.blockCoeff v p 0 L i =
      ∑ k ∈ range L, ∑ j ∈ range (L-(k+1)), B.groupIntegral v p H k j (L-(k+j+2)) i:= by
  rw [h.expansion s]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j hj => ?_
  have hl: k+j+2 ≤ L:= by
    have:= mem_range.mp hj
    omega
  rw [← h.group_integral s, Nat.add_sub_of_le hl]

end Initial
end P61.Base
end

-- FrequencyBounds
namespace P61.Base

variable (B: Base) {i:ℕ × ℤ}

lemma theta_integer_iff (i:ℕ × ℤ) :
    (∃ z:ℤ, B.theta i = z) ↔ (B.b:ℤ) ∣ i.2:= by
  refine ⟨?_, B.theta_integer i⟩
  rintro ⟨z, hz⟩
  by_contra h
  exact B.theta_ne_int (i:= i) ⟨fun he => h (by rw [he]; exact dvd_zero _), h⟩ z hz

private lemma one_le_abs_cast {k:ℤ} (hk: k ≠ 0): 1 ≤ |(k:ℝ)| := by
  have h: (1:ℤ) ≤ |k| := Int.add_one_le_of_lt (abs_pos.mpr hk)
  exact_mod_cast h

lemma mass_eq (i:ℕ × ℤ): B.mass i = B.α^i.1 * |(i.2:ℝ)| := by
  rw [mass, lam, abs_mul, abs_pow, abs_neg, abs_of_pos B.alpha_pos]

lemma abs_mu (i:ℕ × ℤ): |B.mu i| = B.q^i.1 * |(i.2:ℝ)| := by
  rw [mu, abs_mul, abs_pow, abs_of_pos B.q_pos]

lemma abs_mu_le_mass (i:ℕ × ℤ): |B.mu i| ≤ B.mass i:= by
  rw [B.mass_eq, B.abs_mu]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ B.q_pos.le (by linarith [B.hq₂, B.alpha_ge]) _) (abs_nonneg _)

lemma one_le_mass (hi: B.Valid i): 1 ≤ B.mass i:= by
  rw [B.mass_eq]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [B.alpha_ge]))
    (one_le_abs_cast hi.1)

lemma mass_mul_abs_mu (i:ℕ × ℤ) :
    B.mass i * |B.mu i| = (B.b:ℝ)^i.1 * |(i.2:ℝ)| ^ 2:= by
  rw [B.mass_eq, B.abs_mu, ← B.hmul, mul_pow]
  ring

lemma inv_mass_le_abs_mu (hi: B.Valid i): (B.mass i)⁻¹ ≤ |B.mu i| := by
  rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le zero_lt_one (B.one_le_mass hi)), mul_comm,
    B.mass_mul_abs_mu]
  have hb: (1:ℝ) ≤ B.b:= by exact_mod_cast B.hb.le
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ (one_le_abs_cast hi.1))

lemma theta_denom_bound (hi: B.Valid i) (z:ℤ) :
    1 ≤ (B.b:ℝ) * |B.theta i-z| := by
  have he: (B.b:ℝ)*(B.theta i-z) = ((B.numerator i-B.b*z:ℤ):ℝ) := by
    rw [mul_sub, B.theta_num, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have hd: B.numerator i-(B.b:ℤ)*z ≠ 0:= by
    intro hz
    rw [hz, Int.cast_zero] at he
    exact B.theta_ne_int hi z (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left B.bpos_real.ne'))
  rw [← abs_of_pos B.bpos_real, ← abs_mul, he]
  exact one_le_abs_cast hd

lemma theta_zero (k:ℤ): B.theta (0, k) = (2+(B.a:ℝ)/B.b)*k:= by
  apply mul_left_cancel₀ B.bpos_real.ne'
  rw [B.theta_num]
  simp only [numerator, freqTrace, Int.cast_mul, Int.cast_sub, Int.cast_neg,
    Int.cast_natCast, Int.cast_ofNat]
  have hb:= B.bpos_real
  field_simp
  ring

private lemma norm_two_ne_zero {k:ℤ} (hk: k ≠ 0) (z:ℤ) :
    z^2-2*k^2 ≠ 0:= by
  intro he
  have h: (z:ℝ)^2 = 2*(k:ℝ)^2:= by exact_mod_cast sub_eq_zero.mp he
  apply irrational_sqrt_two.ne_rational |z| |k|
  rw [Int.cast_abs, Int.cast_abs, ← abs_div, ← Real.sqrt_sq_eq_abs, div_pow, h]
  have hne: (k:ℝ) ≠ 0:= by exact_mod_cast hk
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]

lemma pell_cast: (B.a:ℝ)^2 = 2*(B.b:ℝ)^2+1:= by
  exact_mod_cast B.pell

private lemma ratio_bound: (B.a:ℝ)/B.b ≤ 2:= by
  have hb: (1:ℝ) ≤ B.b:= by exact_mod_cast B.hb.le
  rw [div_le_iff₀ B.bpos_real]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [B.pell_cast]

private lemma pell_distance {k:ℤ} (hk: k ≠ 0) (hsmall: 2 * |(k:ℝ)| ≤ B.b) (z:ℤ) :
    1 ≤ 8 * |(k:ℝ)| * |(B.a:ℝ)/B.b*k-z| := by
  let v:= (B.a:ℝ)/B.b*k
  have hk1:= one_le_abs_cast hk
  change 1 ≤ 8 * |(k:ℝ)| * |v-z|
  by_cases hlarge: 1 ≤ |v-z|
  · nlinarith
  have hv: |v| ≤ 2 * |(k:ℝ)| := by
    unfold v
    rw [abs_mul, abs_of_nonneg (by positivity: 0 ≤ (B.a:ℝ)/B.b)]
    exact mul_le_mul_of_nonneg_right B.ratio_bound (abs_nonneg _)
  have hz: |(z:ℝ)+v| ≤ 5 * |(k:ℝ)| := by
    rw [show (z:ℝ)+v = 2*v-(v-z) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num: (0:ℝ) < 2)]
    linarith
  have he: (z:ℝ)^2-2*(k:ℝ)^2 =
      (z-v)*(z+v)+((k:ℝ)/B.b)^2:= by
    suffices hv2: v^2 = 2*(k:ℝ)^2+((k:ℝ)/B.b)^2 by
      linarith
    unfold v
    rw [mul_pow, div_pow, B.pell_cast]
    have hb:= B.bpos_real
    field_simp
  have hr: |(k:ℝ)/B.b| ≤ 1/2:= by
    rw [abs_div, abs_of_pos B.bpos_real, div_le_iff₀ B.bpos_real]
    linarith
  have hs: |((k:ℝ)/B.b)^2| ≤ 1/4:= by
    rw [abs_pow]
    nlinarith [abs_nonneg ((k:ℝ)/B.b)]
  have hn:= one_le_abs_cast (norm_two_ne_zero hk z)
  push_cast at hn
  rw [he] at hn
  have hb:= hn.trans (abs_add_le _ _)
  rw [abs_mul, abs_sub_comm (z:ℝ) v] at hb
  nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg (v-z))]

lemma theta_distance (hi: B.Valid i) (z:ℤ) :
    1 ≤ 8*B.mass i * |B.theta i-z| := by
  by_cases h: (B.b:ℝ) ≤ 2*B.mass i
  · exact (B.theta_denom_bound hi z).trans (mul_le_mul_of_nonneg_right
      (by linarith [B.one_le_mass hi]) (abs_nonneg _))
  obtain ⟨j, k⟩ := i
  cases j with
  | zero =>
    simp only [B.mass_eq, pow_zero, one_mul] at h ⊢
    rw [B.theta_zero, show (2+(B.a:ℝ)/B.b)*k-z =
      (B.a:ℝ)/B.b*k-((z-2*k:ℤ):ℝ) by push_cast; ring]
    exact B.pell_distance hi.1 (le_of_not_ge h) _
  | succ j =>
    exfalso
    apply h
    have hq:= B.q_lt_one
    have ha:= B.alpha_pos
    rw [B.mass_eq, ← B.hmul]
    have hp: (1:ℝ) ≤ B.α^j:= one_le_pow₀ (by linarith [B.alpha_ge])
    have hm:= one_le_mul_of_one_le_of_one_le hp (one_le_abs_cast hi.1)
    simp only [pow_succ] at hm ⊢
    nlinarith [mul_le_mul_of_nonneg_left hm ha.le]

private lemma chord (x:ℝ) (hx: |x| ≤ 1/2): 4 * |x| ≤ ‖1-e x‖ := by
  rw [norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num: (0:ℝ) < 2),
    show 2*Real.pi*x/2 = Real.pi*x by ring]
  have hp:= Real.pi_pos
  have hb: |Real.pi*x| ≤ Real.pi/2:= by
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  have hs:= Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hs
  linarith

lemma theta_chord (hi: B.Valid i): 1 ≤ 2*B.mass i * ‖1-e (B.theta i)‖ := by
  let z:= round (B.theta i)
  have he: e (B.theta i-z) = e (B.theta i) := by
    calc
      _ = e (B.theta i-z)*e z:= by rw [e_int, mul_one]
      _ = _:= by rw [← e_add, sub_add_cancel]
  have hc:= chord _ (abs_sub_round (B.theta i))
  rw [he] at hc
  have hp:= B.one_le_mass hi
  nlinarith [B.theta_distance hi z, mul_le_mul_of_nonneg_left hc (by linarith: 0 ≤ B.mass i)]

lemma inv_chord_le (hi: B.Valid i): ‖1-e (B.theta i)‖⁻¹ ≤ 2*B.mass i:= by
  have hc:= B.theta_chord hi
  have hp: 0 < ‖1-e (B.theta i)‖ := by
    by_contra! h
    have:= le_antisymm h (norm_nonneg _)
    rw [this, mul_zero] at hc
    norm_num at hc
  rwa [inv_le_iff_one_le_mul₀ hp]

lemma irrational_neg_alpha_pow {j:ℕ} (hj: 0 < j): Irrational ((-B.α)^j) := by
  intro h
  obtain ⟨r, hr⟩ := h
  have hint: IsIntegral ℤ r:= by
    apply (isIntegral_algebraMap_iff (B:= ℝ) (algebraMap ℚ ℝ).injective).mp
    rw [eq_ratCast, hr]
    exact B.integral.neg.pow j
  obtain ⟨k, hk'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  change (k:ℚ) = r at hk'
  have hk: (k:ℝ) = (-B.α)^j:= by rw [← hr, ← hk', Rat.cast_intCast]
  have ht: ((B.freqTrace j-k:ℤ):ℝ) = B.q^j:= by
    rw [Int.cast_sub, hk, B.freqTrace_eq, add_sub_cancel_left]
  have hp: (0:ℤ) < B.freqTrace j-k:= by
    have: (0:ℝ) < ((B.freqTrace j-k:ℤ):ℝ) := by rw [ht]; exact pow_pos B.q_pos j
    exact_mod_cast this
  have hl: B.freqTrace j-k < 1:= by
    have: ((B.freqTrace j-k:ℤ):ℝ) < 1:= by
      rw [ht]
      exact pow_lt_one₀ B.q_pos.le B.q_lt_one hj.ne'
    exact_mod_cast this
  omega

private lemma lam_ne_of_lt {i' : ℕ × ℤ} (hj: B.Valid i') (hlt: i.1 < i'.1) :
    B.lam i ≠ B.lam i' := by
  intro he
  unfold lam at he
  rw [← Nat.add_sub_of_le hlt.le, pow_add, mul_assoc] at he
  have hk:= mul_left_cancel₀ (pow_ne_zero i.1 (neg_ne_zero.mpr B.alpha_pos.ne')) he
  apply (B.irrational_neg_alpha_pow (Nat.sub_pos_of_lt hlt)).ne_rational i.2 i'.2
  exact (eq_div_iff (by exact_mod_cast hj.1: (i'.2:ℝ) ≠ 0)).mpr hk.symm

lemma lam_injective {i' : ℕ × ℤ} (hi: B.Valid i) (hj: B.Valid i')
    (he: B.lam i = B.lam i'): i = i' := by
  have h: i.1 = i'.1:= le_antisymm
    (le_of_not_gt (fun h => B.lam_ne_of_lt hi h he.symm))
    (le_of_not_gt (fun h => B.lam_ne_of_lt hj h he))
  refine Prod.ext h ?_
  unfold lam at he
  rw [h] at he
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero i'.1 (neg_ne_zero.mpr B.alpha_pos.ne')) he

end P61.Base

-- GroupIntegralZero
section
open MeasureTheory Finset

namespace P61.Base

variable (B: Base)

def firstAmplitude (j:ℕ) (i:ℕ × ℤ):ℂ :=
  e (-B.lam i*((1+B.q)/B.q)/2 +
      B.mu i*(1-B.α⁻¹)*∑ l ∈ range j, B.α⁻¹^(l+1)) *
    (1-e (B.theta i))

def firstFactor (j:ℕ) (i:ℕ × ℤ):ℂ :=
  B.firstAmplitude j i*(1-e (B.mu i*(1-B.α⁻¹)*B.α⁻¹^(j+1)))

lemma norm_firstAmplitude (j:ℕ) (i:ℕ × ℤ) :
    ‖B.firstAmplitude j i‖ = ‖1-e (B.theta i)‖ := by
  rw [firstAmplitude, norm_mul, norm_e, one_mul]

lemma firstAmplitude_chord (j:ℕ) {i:ℕ × ℤ} (hi: B.Valid i) :
    1 ≤ 2*B.mass i * ‖B.firstAmplitude j i‖ := by
  rw [B.norm_firstAmplitude]
  exact B.theta_chord hi

private lemma futureList_ones (r:ℝ) (j:ℕ) :
    futureList r (List.replicate j true) = (1-r)*∑ l ∈ range j, r^l:= by
  induction j with
  | zero => simp [futureList]
  | succ j ih =>
    rw [List.replicate_succ', futureList_append, List.length_replicate, ih, sum_range_succ]
    simp only [futureList, bit, ite_true]
    ring

lemma sum_prefixPhase_nil (j:ℕ) (i:ℕ × ℤ) :
    (∑ a: Bool, Blocks.sign a • B.prefixPhase [] a j i) = B.firstAmplitude j i:= by
  let C:= -B.lam i*((1+B.q)/B.q)/2 +
    B.mu i*(1-B.α⁻¹)*∑ l ∈ range j, B.α⁻¹^(l+1)
  have hm (a: Bool) :
      B.prefixPhase [] a j i = e (C+B.theta i*bit a) := by
    rw [prefixPhase, List.nil_append, futureList, futureList_ones, start, before,
      prestate, theta, slope]
    unfold C
    simp only [pow_succ, ← Finset.sum_mul]
    congr 1
    have hq:= B.q_pos
    field_simp
    ring
  simp only [Fintype.sum_bool, hm, Blocks.sign, bit, Bool.false_eq_true, ite_true, ite_false,
    neg_smul, one_smul, mul_zero, add_zero, mul_one]
  rw [e_add C, show B.firstAmplitude j i = e C*(1-e (B.theta i)) by rfl]
  ring

def firstIntegral (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (H:ℕ → ℝ → ℝ)
    (j d:ℕ) (i:ℕ × ℤ):ℂ :=
  ∫ y in Set.Icc (-(1/2:ℝ)) (1/2), H (j+1) y •
    (e (-(B.lam i/B.q)*y)*(B.alternating v p H).response 0 j d i y)

lemma BlockKernel.response_error {B: Base} {D: B.BlockKernel} {ω:ℕ → ℝ}
    (h: D.Deletes) (c: D.Controlled ω) (k j d:ℕ) (i:ℕ × ℤ) (y:ℝ) :
    ‖D.response k j d i y -
      (1-e (B.mu i*(1-B.α⁻¹)*B.α⁻¹^(k+j+1)))‖ ≤
      4*Real.pi * |B.mu i| * B.α⁻¹^(k+j+2) := by
  let z:= e (B.mu i*(1-B.α⁻¹)*B.α⁻¹^(k+j+1))
  let ν:= B.mu i*B.α⁻¹^(k+j+2)
  let T:= fun b => D.tail d (B.lastState j b y) ν
  have hr: D.response k j d i y = T false-z*T true:= by
    simp only [BlockKernel.response, Fintype.sum_bool, Blocks.sign, bit, lastPhase,
      Bool.false_eq_true, ite_true, ite_false, neg_smul, one_smul, mul_zero, mul_one,
      show e 0 = 1 by simp [e], one_mul, T, ν, z]
    abel
  rw [hr, show T false-z*T true-(1-z) = (T false-1)-z*(T true-1) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, show ‖z‖ = 1 from norm_e _, one_mul]
  have ht (b: Bool): ‖T b-1‖ ≤ 2*Real.pi * |ν| :=
    BlockKernel.norm_tail_sub_one h c d _ ν
  refine (add_le_add (ht false) (ht true)).trans ?_
  rw [show |ν| = |B.mu i| * B.α⁻¹^(k+j+2) by
    unfold ν
    rw [abs_mul, abs_of_pos (pow_pos B.r_pos _)]]
  exact le_of_eq (by ring)

namespace Initial

variable {B} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {H:ℕ → ℝ → ℝ}
  {δ κ:ℝ} {A:ℕ → ℝ}

lemma prefixWeight_nil (h: B.Initial v p δ κ) (H:ℕ → ℝ → ℝ) (a: Bool)
    {y:ℝ} (hy: |y| ≤ 1/2) :
    (B.alternating v p H).prefixWeight [] a y = 1:= by
  have hb:= B.enter_bound a (B.prestate a y) (by rw [B.advance_prestate]; exact hy)
  have hv:= h.δpos.trans_le (h.v_lower _ hb)
  simp only [BlockKernel.prefixWeight, start, before, BlockKernel.path, alternating,
    List.length_nil, pow_zero, inv_one, mul_one, div_self hv.ne']

lemma groupIntegral_zero (h: B.Initial v p δ κ) (H:ℕ → ℝ → ℝ)
    (j d:ℕ) (i:ℕ × ℤ) :
    B.groupIntegral v p H 0 j d i = B.firstAmplitude j i*B.firstIntegral v p H j d i:= by
  have he (u: Word 0) (a: Bool) :
      (∫ y in Set.Icc (-(1/2:ℝ)) (1/2),
        B.groupIntegrand v p H u a j d i y) = B.firstIntegral v p H j d i:= by
    unfold firstIntegral
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have ho: B.osc 0 i y = e (-(B.lam i/B.q)*y) := by
      simp only [osc, zero_add, pow_one, inv_neg, div_eq_mul_inv, mul_neg]
    simp only [groupIntegrand, List.ofFn_zero, h.prefixWeight_nil H a (abs_le.mpr hy), mul_one, ho]
    rw [mul_comm]
  rw [groupIntegral, Fintype.sum_unique, ← B.sum_prefixPhase_nil, Finset.sum_mul]
  exact sum_congr rfl fun a _ => by rw [he, List.ofFn_zero, smul_mul_assoc]

lemma expansion_zero (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (L:ℕ) (i:ℕ × ℤ) :
    B.blockCoeff v p H L i-B.blockCoeff v p 0 L i =
      (∑ j ∈ range (L-1), B.firstAmplitude j i*B.firstIntegral v p H j (L-(j+2)) i) +
      ∑ k ∈ range (L-1), ∑ j ∈ range (L-(k+2)),
        B.groupIntegral v p H (k+1) j (L-(k+1+j+2)) i:= by
  rw [h.expansion_integral s]
  cases L with
  | zero => simp
  | succ L =>
    rw [sum_range_succ', add_comm]
    simp only [Nat.zero_add, Nat.add_sub_cancel, h.groupIntegral_zero]

lemma firstFactor_error (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (j d:ℕ) (i:ℕ × ℤ) (y:ℝ) :
    ‖B.firstAmplitude j i*(B.alternating v p H).response 0 j d i y -
      B.firstFactor j i‖ ≤
      ‖B.firstAmplitude j i‖ * (4*Real.pi * |B.mu i| * B.α⁻¹^(j+2)) := by
  rw [firstFactor, ← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have c:= s.correction B h.δpos h.κpos
  simpa only [Nat.zero_add] using
    BlockKernel.response_error (h.deletes c) (h.controlled c) 0 j d i y

end Initial
end P61.Base
end

-- GroupIntegralRelative
namespace P61.Base

variable (B: Base) {i:ℕ × ℤ} {j:ℕ}

lemma small_chord_lower {x:ℝ} (hx: |x| ≤ 1/2): 4 * |x| ≤ ‖1-e x‖ := by
  have hp:= Real.pi_pos
  have h: |Real.pi*x| ≤ Real.pi/2:= by
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  have hs:= Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hs
  rw [norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num: (0:ℝ) < 2),
    show 2*Real.pi*x/2 = Real.pi*x by ring]
  linarith

lemma firstFactor_lower (hs: |B.mu i| * B.α⁻¹^(j+1) ≤ 1/4) :
    ‖B.firstAmplitude j i‖ * (2 * |B.mu i| * B.α⁻¹^(j+1)) ≤ ‖B.firstFactor j i‖ := by
  rw [firstFactor, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hr: B.α⁻¹ ≤ 1/2:= by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) B.alpha_gt_two.le
  have hpos:= B.r_pos
  have ha: |B.mu i*(1-B.α⁻¹)*B.α⁻¹^(j+1)| =
      (1-B.α⁻¹)*(|B.mu i| * B.α⁻¹^(j+1)) := by
    rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr B.r_lt_one),
      abs_of_pos (pow_pos hpos _)]
    ring
  have h₀:= mul_nonneg (abs_nonneg (B.mu i)) (pow_nonneg hpos.le (j+1))
  have ht: |B.mu i*(1-B.α⁻¹)*B.α⁻¹^(j+1)| ≤ 1/2:= by
    rw [ha]
    exact (mul_le_of_le_one_left h₀ (by linarith)).trans (hs.trans (by norm_num))
  apply le_trans _ (small_chord_lower ht)
  rw [ha, mul_assoc 2]
  nlinarith only [mul_le_mul_of_nonneg_right hr h₀]

lemma firstFactor_mass (hi: B.Valid i) (hs: |B.mu i| * B.α⁻¹^(j+1) ≤ 1/4) :
    B.α⁻¹^(j+1) ≤ B.mass i^2 * ‖B.firstFactor j i‖ := by
  have hm: 1 ≤ B.mass i * |B.mu i| :=
    (inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le (B.one_le_mass hi))).mp
      (B.inv_mass_le_abs_mu hi)
  have ha:= one_le_mul_of_one_le_of_one_le (B.firstAmplitude_chord j hi) hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.firstFactor_lower hs) (sq_nonneg _))
  calc
    _ ≤ (2*B.mass i * ‖B.firstAmplitude j i‖ * (B.mass i * |B.mu i|))*B.α⁻¹^(j+1) :=
      le_mul_of_one_le_left (pow_nonneg B.r_pos.le _) ha
    _ = _:= by ring

lemma firstFactor_pos (hi: B.Valid i) (hs: |B.mu i| * B.α⁻¹^(j+1) ≤ 1/4) :
    0 < ‖B.firstFactor j i‖ := by
  have hp:= (pow_pos B.r_pos _).trans_le (B.firstFactor_mass hi hs)
  exact pos_of_mul_pos_right hp (sq_nonneg _)

lemma firstFactor_inv (hi: B.Valid i) (hs: |B.mu i| * B.α⁻¹^(j+1) ≤ 1/4) :
    ‖B.firstFactor j i‖⁻¹ ≤ B.mass i^2*B.α^(j+1) := by
  have hm:= B.firstFactor_mass hi hs
  rw [inv_pow] at hm
  rw [inv_le_iff_one_le_mul₀ (B.firstFactor_pos hi hs), mul_right_comm]
  exact (inv_le_iff_one_le_mul₀ (pow_pos B.alpha_pos _)).mp hm

namespace Initial

variable {B} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {H:ℕ → ℝ → ℝ}
  {δ κ:ℝ} {A:ℕ → ℝ}

lemma firstFactor_relative (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (hi: B.Valid i) (hs: |B.mu i| * B.α⁻¹^(j+1) ≤ 1/4) (d:ℕ) (y:ℝ) :
    ‖B.firstAmplitude j i*(B.alternating v p H).response 0 j d i y /
      B.firstFactor j i-1‖ ≤ 2*Real.pi*B.α⁻¹:= by
  have hp:= B.firstFactor_pos hi hs
  rw [div_sub_one (norm_pos_iff.mp hp), norm_div, div_le_iff₀ hp]
  refine (h.firstFactor_error s j d i y).trans ?_
  have hr:= B.r_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.firstFactor_lower hs)
    (by positivity: 0 ≤ 2*Real.pi*B.α⁻¹))
  rw [show j+2 = (j+1)+1 by omega, pow_succ _ (j+1)]
  exact le_of_eq (by ring)

lemma firstFactor_weighted (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (hi: B.Valid i) (hs: |B.mu i| * B.α⁻¹^(j+1) ≤ 1/4) (d:ℕ) (y:ℝ)
    {a:ℂ} {w R:ℝ} (hw: 0 ≤ w) (ha: ‖a‖ * w ≤ R) :
    ‖a*(B.firstAmplitude j i*(B.alternating v p H).response 0 j d i y /
      B.firstFactor j i-1)‖ * w ≤ R*(2*Real.pi*B.α⁻¹) := by
  rw [norm_mul, mul_right_comm]
  exact mul_le_mul ha (h.firstFactor_relative s hi hs d y) (norm_nonneg _)
    ((mul_nonneg (norm_nonneg _) hw).trans ha)

end Initial
end P61.Base

-- GroupPrefix27
section
open MeasureTheory Finset

namespace P61.Base

namespace Packet

private lemma geometric {x:ℝ} (hx: 0 ≤ x) (hx' : x ≤ 1/2) (N:ℕ) :
    (∑ k ∈ range N, x^k) ≤ 2:= by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    simp only [pow_succ, pow_zero, ← sum_mul]
    linarith [mul_le_mul_of_nonneg_right ih hx]

private lemma inv_sq (N:ℕ) :
    (∑ k ∈ range N, ((k:ℝ)+1)⁻¹^2) ≤ 2:= by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    have h (k:ℕ): ((↑(k+1:ℕ):ℝ)+1)⁻¹^2 ≤
        ((k:ℝ)+1)⁻¹-((↑(k+1:ℕ):ℝ)+1)⁻¹:= by
      push_cast
      field_simp
      linarith
    refine (add_le_add (sum_le_sum (fun k _ => h k)) (le_refl _)).trans ?_
    rw [sum_range_sub' (fun k:ℕ => ((k:ℝ)+1)⁻¹)]
    norm_num
    linarith [show 0 ≤ ((N:ℝ)+1)⁻¹ by positivity]

private def index (i:ℕ × ℤ):ℕ × ℕ × Bool :=
  (i.1, i.2.natAbs-1, decide (0 < i.2))

end Packet

lemma sum_inv_mass_sq (B: Base) {E: Finset (ℕ × ℤ)}
    (hv: ∀ i ∈ E, B.Valid i): (∑ i ∈ E, (B.mass i)⁻¹^2) ≤ 8:= by
  let f:= Packet.index
  let M:= E.sup (fun i => (f i).1)+1
  let N:= E.sup (fun i => (f i).2.1)+1
  let g:= fun z:ℕ × ℕ × Bool => (B.α⁻¹^2)^z.1*((z.2.1:ℝ)+1)⁻¹^2
  have hinj: Set.InjOn f E:= by
    intro i hi j hj he
    have hi' := (hv i hi).1
    have hj' := (hv j hj).1
    simp only [f, Packet.index, Prod.mk.injEq, decide_eq_decide] at he
    exact Prod.ext he.1 (by omega)
  have hsub: E.image f ⊆ range M ×ˢ (range N ×ˢ (univ: Finset Bool)) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup
      (f:= fun i => (f i).1) hi)), mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (le_sup (f:= fun i => (f i).2.1) hi)), mem_univ _⟩⟩
  have hr: B.α⁻¹ ≤ 1/2:= by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) B.alpha_gt_two.le
  calc
    _ = ∑ z ∈ E.image f, g z:= by
      rw [sum_image hinj]
      refine sum_congr rfl fun i hi => ?_
      have hki:= (hv i hi).1
      have hk: (((i.2.natAbs-1:ℕ):ℝ)+1) = |(i.2:ℝ)| := by
        rw [← Nat.cast_add_one, show i.2.natAbs-1+1 = i.2.natAbs by omega]
        simp
      simp only [g, f, Packet.index, hk, B.mass_eq, mul_inv, mul_pow, inv_pow,
        ← pow_mul, Nat.mul_comm i.1 2]
    _ ≤ ∑ z ∈ range M ×ˢ (range N ×ˢ (univ: Finset Bool)), g z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold g; positivity)
    _ = (∑ j ∈ range M, (B.α⁻¹^2)^j) *
          (∑ k ∈ range N, ((k:ℝ)+1)⁻¹^2)*2:= by
      simp only [sum_product, g, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
        Nat.cast_ofNat, ← mul_sum]
      rw [← sum_mul]
      ring
    _ ≤ 8:= by
      have h:= Packet.geometric (sq_nonneg B.α⁻¹) (by nlinarith [B.r_pos]) M
      have h' := Packet.inv_sq N
      nlinarith [mul_le_mul h h' (by positivity) (by norm_num: (0:ℝ) ≤ 2)]

namespace Packet

variable {B: Base} {E: Finset (ℕ × ℤ)} {J:ℕ × ℤ → ℕ}

lemma lengths (hv: ∀ i ∈ E, B.Valid i) (J:ℕ × ℤ → ℕ) (N:ℕ) :
    (∑ j ∈ range N, ∑ i ∈ E.filter (fun i => J i = j), (B.mass i)⁻¹^2) ≤ 8:= by
  simp only [sum_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => ?_) (B.sum_inv_mass_sq hv)
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact sq_nonneg _

def center (D: B.BlockKernel) (k j d:ℕ) (t:ℕ × ℤ):ℂ :=
  if k = 0 then D.response 0 j d t 0 else 0

def atom (D: B.BlockKernel) (s:ℝ → ℂ) {k:ℕ} (u: Word k) (b: Bool)
    (j d:ℕ) (t:ℕ × ℤ) (y:ℝ):ℂ :=
  s y*((D.prefixWeight (List.ofFn u) b y:ℂ) *
    ((D.response k j d t y-center D k j d t)*B.osc k t y))

def cost (c₀ c₁ x:ℝ) (k:ℕ):ℝ :=
  if k = 0 then c₀ else c₁*(x/2)^k

structure Tests (D: B.BlockKernel) (E: Finset (ℕ × ℤ)) (J:ℕ × ℤ → ℕ)
    (S:ℕ × ℤ → ℝ → ℂ) (t:ℕ × ℤ) (a:ℂ) (w c₀ c₁ x:ℝ): Prop where
  integrable: ∀ i ∈ E, IntegrableOn (fun y => S i y*e (-(B.lam t/B.q)*y))
    (Set.Icc (-(1/2:ℝ)) (1/2))
  interpolate: ∀ i ∈ E,
    (∫ y in Set.Icc (-(1/2:ℝ)) (1/2), S i y*e (-(B.lam t/B.q)*y)) =
      if i = t then a/B.firstFactor (J t) t else 0
  residual: ∀ i ∈ E, ∀ {k:ℕ} (u: Word k) (b: Bool) (d:ℕ),
    IntegrableOn (atom D (S i) u b (J i) d t) (Set.Icc (-(1/2:ℝ)) (1/2)) ∧
      ‖∫ y in Set.Icc (-(1/2:ℝ)) (1/2), atom D (S i) u b (J i) d t y‖ * w ≤
        cost c₀ c₁ x k*(B.mass i)⁻¹^2

def Sorted (H:ℕ → ℝ → ℝ) (E: Finset (ℕ × ℤ)) (J:ℕ × ℤ → ℕ)
    (S:ℕ × ℤ → ℝ → ℂ): Prop :=
  ∀ j, ∀ y ∈ Set.Icc (-(1/2:ℝ)) (1/2),
    (H (j+1) y:ℂ) = ∑ i ∈ E.filter (fun i => J i = j), S i y

variable {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {H:ℕ → ℝ → ℝ} {δ κ:ℝ}
  {S:ℕ × ℤ → ℝ → ℂ} {t:ℕ × ℤ} {a:ℂ} {w c₀ c₁ x:ℝ}

private lemma integral_split (h: B.Initial v p δ κ) (hs: Sorted H E J S)
    (ht: t ∈ E) (q: Tests (B.alternating v p H) E J S t a w c₀ c₁ x)
    {k:ℕ} (u: Word k) (b: Bool) (j d:ℕ) :
    let D:= B.alternating v p H
    (∫ y in Set.Icc (-(1/2:ℝ)) (1/2), B.groupIntegrand v p H u b j d t y) =
      (∑ i ∈ E.filter (fun i => J i = j),
        ∫ y in Set.Icc (-(1/2:ℝ)) (1/2), atom D (S i) u b j d t y) +
      (if J t = j then a/B.firstFactor (J t) t else 0)*center D k j d t:= by
  intro D
  let F:= E.filter (fun i => J i = j)
  let I:= Set.Icc (-(1/2:ℝ)) (1/2)
  let g:= fun i y => S i y*e (-(B.lam t/B.q)*y)
  have hi (i) (hif: i ∈ F): IntegrableOn (atom D (S i) u b j d t) I:= by
    obtain ⟨hi, he⟩ := mem_filter.mp hif
    rw [← he]
    exact (q.residual i hi u b d).1
  have hg (i) (hif: i ∈ F): IntegrableOn (g i) I:= q.integrable i (mem_filter.mp hif).1
  have h₀: (∑ i ∈ F, ∫ y in I, g i y) =
      if J t = j then a/B.firstFactor (J t) t else 0:= by
    refine (sum_congr rfl (fun i hif => q.interpolate i (mem_filter.mp hif).1)).trans ?_
    simp [sum_ite_eq', ht]
  rw [← h₀, ← integral_finsetSum F hi, ← integral_finsetSum F hg,
    ← integral_mul_const, ← integral_add (integrable_finsetSum F hi)
      ((integrable_finsetSum F hg).mul_const _)]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  simp only [groupIntegrand, Complex.real_smul, Complex.ofReal_mul, hs j y hy,
    atom, g, ← sum_mul, F, D]
  cases k with
  | zero =>
    have ho: B.osc 0 t y = e (-(B.lam t/B.q)*y) := by
      simp only [osc, zero_add, pow_one, inv_neg, div_eq_mul_inv, mul_neg]
    simp only [List.ofFn_zero, h.prefixWeight_nil H b (abs_le.mpr hy), ho, Complex.ofReal_one]
    ring
  | succ k => simp [center, mul_assoc]

def main (D: B.BlockKernel) (J:ℕ × ℤ → ℕ) (t:ℕ × ℤ) (a:ℂ)
    (k j d:ℕ):ℂ :=
  if k = 0 ∧ J t = j then
    B.firstAmplitude j t*(a/B.firstFactor (J t) t*D.response 0 j d t 0)
  else 0

private lemma group_split (h: B.Initial v p δ κ) (hs: Sorted H E J S)
    (ht: t ∈ E) (q: Tests (B.alternating v p H) E J S t a w c₀ c₁ x) (k j d:ℕ) :
    let D:= B.alternating v p H
    B.groupIntegral v p H k j d t-main D J t a k j d =
      ∑ u: Word k, ∑ b: Bool, Blocks.sign b •
        (B.prefixPhase (List.ofFn u) b j t*∑ i ∈ E.filter (fun i => J i = j),
          ∫ y in Set.Icc (-(1/2:ℝ)) (1/2), atom D (S i) u b j d t y) := by
  intro D
  rw [groupIntegral]
  simp only [integral_split h hs ht q, mul_add, smul_add, sum_add_distrib]
  rw [sub_eq_iff_eq_add]
  congr 1
  cases k with
  | zero =>
    simp only [Fintype.sum_unique, List.ofFn_zero, center, ite_true, ← smul_mul_assoc,
      ← sum_mul, B.sum_prefixPhase_nil, main, true_and]
    split <;> simp [D]
  | succ k => simp [center, main]

private lemma weighted_sum {ι: Type*} {F: Finset ι} {f: ι → ℂ} {g: ι → ℝ}
    (hw: 0 ≤ w) (hf: ∀ i ∈ F, ‖f i‖ * w ≤ g i) :
    ‖∑ i ∈ F, f i‖ * w ≤ ∑ i ∈ F, g i:= by
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw).trans ?_
  rw [sum_mul]
  exact sum_le_sum hf

lemma group_bound (h: B.Initial v p δ κ) (hs: Sorted H E J S)
    (ht: t ∈ E) (hw: 0 ≤ w)
    (q: Tests (B.alternating v p H) E J S t a w c₀ c₁ x) (k j d:ℕ) :
    ‖B.groupIntegral v p H k j d t-main (B.alternating v p H) J t a k j d‖ * w ≤
      2*2^k*cost c₀ c₁ x k *
        ∑ i ∈ E.filter (fun i => J i = j), (B.mass i)⁻¹^2:= by
  rw [group_split h hs ht q]
  let F:= E.filter (fun i => J i = j)
  let C:= ∑ i ∈ F, cost c₀ c₁ x k*(B.mass i)⁻¹^2
  have hc: (∑ _: Word k, ∑ _: Bool, C) =
      2*2^k*cost c₀ c₁ x k*∑ i ∈ F, (B.mass i)⁻¹^2:= by
    simp only [sum_const, card_univ, nsmul_eq_mul, Word, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, C, ← mul_sum]
    push_cast
    ring
  refine le_trans ?_ hc.le
  refine weighted_sum hw fun u _ => weighted_sum hw fun b _ => ?_
  rw [norm_smul, Real.norm_eq_abs, Blocks.abs_sign, one_mul, norm_mul, prefixPhase,
    norm_e, one_mul]
  refine weighted_sum hw fun i hi => ?_
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  rw [← he]
  exact (q.residual i hi u b d).2

lemma prefix_bound (h: B.Initial v p δ κ) (hs: Sorted H E J S)
    (hv: ∀ i ∈ E, B.Valid i) (ht: t ∈ E) (hw: 0 ≤ w)
    (q: Tests (B.alternating v p H) E J S t a w c₀ c₁ x)
    (hc₀: 0 ≤ c₀) (hc₁: 0 ≤ c₁) (hx: 0 ≤ x) (k N:ℕ) (d:ℕ → ℕ) :
    ‖∑ j ∈ range N, (B.groupIntegral v p H k j (d j) t -
      main (B.alternating v p H) J t a k j (d j))‖ * w ≤
        16*(if k = 0 then c₀ else c₁*x^k) := by
  refine (weighted_sum hw fun j _ => group_bound h hs ht hw q k j (d j)).trans ?_
  rw [← mul_sum]
  have hc: 0 ≤ cost c₀ c₁ x k:= by unfold cost; split <;> positivity
  refine (mul_le_mul_of_nonneg_left (lengths hv J N)
    (by positivity: 0 ≤ 2*2^k*cost c₀ c₁ x k)).trans ?_
  unfold cost
  split
  · subst k
    simp
    linarith
  · rw [div_pow]
    exact le_of_eq (by field_simp; ring)

lemma sum_cost (hc₀: 0 ≤ c₀) (hc₁: 0 ≤ c₁) (hx: 0 ≤ x)
    (hx' : x ≤ 1/2) (L:ℕ) :
    (∑ k ∈ range L, 16*(if k = 0 then c₀ else c₁*x^k)) ≤
      16*c₀+32*c₁*x:= by
  cases L with
  | zero => simp only [sum_range_zero]; positivity
  | succ L =>
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, ite_true, pow_succ', ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (geometric hx hx' L)
      (by positivity: 0 ≤ 16*c₁*x)]

lemma main_sum (D: B.BlockKernel) (J:ℕ × ℤ → ℕ) (t:ℕ × ℤ) (a:ℂ)
    {L:ℕ} (hL: J t+2 ≤ L) :
    (∑ k ∈ range L, ∑ j ∈ range (L-(k+1)), main D J t a k j (L-(k+j+2))) =
      a*(B.firstAmplitude (J t) t*D.response 0 (J t) (L-(J t+2)) t 0 /
        B.firstFactor (J t) t) := by
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),
    sum_eq_single_of_mem (J t) (mem_range.mpr (by omega))]
  · simp only [main, ite_true, and_self, Nat.zero_add]
    ring
  · intro j _ hj
    simp [main, Ne.symm hj]
  · intro k _ hk
    exact sum_eq_zero fun j _ => by simp [main, hk]

end Packet

namespace Initial

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ}
  {H:ℕ → ℝ → ℝ} {A:ℕ → ℝ} {δ κ:ℝ}
  {E: Finset (ℕ × ℤ)} {J:ℕ × ℤ → ℕ} {S:ℕ × ℤ → ℝ → ℂ}
  {t:ℕ × ℤ} {a:ℂ} {L:ℕ} {w c₀ c₁ x R:ℝ}

lemma packet_error (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (hs: Packet.Sorted H E J S) (hv: ∀ i ∈ E, B.Valid i) (ht: t ∈ E)
    (q: Packet.Tests (B.alternating v p H) E J S t a w c₀ c₁ x)
    (hw: 0 ≤ w) (ha: ‖a‖ * w ≤ R) (hL: J t+2 ≤ L)
    (hμ: |B.mu t| * B.α⁻¹^(J t+1) ≤ 1/4)
    (hc₀: 0 ≤ c₀) (hc₁: 0 ≤ c₁) (hx: 0 ≤ x) (hx' : x ≤ 1/2) :
    ‖B.blockCoeff v p H L t-B.blockCoeff v p 0 L t-a‖ * w ≤
      R*(2*Real.pi*B.α⁻¹)+16*c₀+32*c₁*x:= by
  let D:= B.alternating v p H
  let z:= B.firstAmplitude (J t) t*D.response 0 (J t) (L-(J t+2)) t 0 /
    B.firstFactor (J t) t
  have e₀: ‖a*(z-1)‖ * w ≤ R*(2*Real.pi*B.α⁻¹) :=
    h.firstFactor_weighted s (hv t ht) hμ (L-(J t+2)) 0 hw ha
  have er: ‖B.blockCoeff v p H L t-B.blockCoeff v p 0 L t-a*z‖ * w ≤
      16*c₀+32*c₁*x:= by
    rw [h.expansion_integral s, show a*z = _ from (Packet.main_sum D J t a hL).symm]
    simp only [← sum_sub_distrib]
    refine le_trans ?_ (Packet.sum_cost hc₀ hc₁ hx hx' L)
    exact Packet.weighted_sum hw fun k _ => Packet.prefix_bound h hs hv ht hw q
      hc₀ hc₁ hx k (L-(k+1)) (fun j => L-(k+j+2))
  rw [show B.blockCoeff v p H L t-B.blockCoeff v p 0 L t-a =
    a*(z-1)+(B.blockCoeff v p H L t-B.blockCoeff v p 0 L t-a*z) by ring]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hw).trans ?_
  rw [add_mul, add_assoc (R*_)]
  exact add_le_add e₀ er

lemma remainder_of_packets (h: B.Initial v p δ κ) (s: SmallBlocks H δ κ A)
    (hs: Packet.Sorted H E J S) (hv: ∀ i ∈ E, B.Valid i)
    {W:ℕ × ℤ → ℝ} {target:ℕ × ℤ → ℂ}
    (hw: ∀ i ∈ E, 1 ≤ W i) (ha: InBall E W R target)
    (q: ∀ i ∈ E, Packet.Tests (B.alternating v p H) E J S i (target i) (W i) c₀ c₁ x)
    (hL: ∀ i ∈ E, J i+2 ≤ L)
    (hμ: ∀ i ∈ E, |B.mu i| * B.α⁻¹^(J i+1) ≤ 1/4)
    (hc₀: 0 ≤ c₀) (hc₁: 0 ≤ c₁) (hx: 0 ≤ x) (hx' : x ≤ 1/2)
    (budget: R*(2*Real.pi*B.α⁻¹)+16*c₀+32*c₁*x ≤ R/3) :
    ∀ i ∈ E, ‖B.blockCoeff v p H L i-B.blockCoeff v p 0 L i-target i‖ * W i ≤ R/3 :=
  fun i hi => (h.packet_error s hs hv hi (q i hi) (zero_le_one.trans (hw i hi))
    (ha.2 i hi) (hL i hi) (hμ i hi) hc₀ hc₁ hx hx').trans budget

end Initial

end P61.Base
end

-- SeedDecay
namespace P61.Base.SeedDecay

open Real

variable {H C X t m γ τ:ℝ}

lemma order_bound {s:ℝ} (hH: 0 < H) (hC: 0 ≤ C) (hs: 0 ≤ s)
    (ht: H*s^2*exp 1 ≤ t)
    (h: ∀ n:ℕ, X*t^n ≤ C*H^n*(n.factorial:ℝ)^2) :
    X ≤ C*exp 1*exp (-s) := by
  let n:= ⌊s⌋₊
  have hn: (n:ℝ) ≤ s:= Nat.floor_le hs
  have hnext: s ≤ (n:ℝ)+1:= (Nat.lt_floor_add_one _).le
  have hd: H*(n:ℝ)^2*exp 1 ≤ t:= by
    refine le_trans ?_ ht
    gcongr
  have htpos: 0 < t^n:= by
    by_cases hz: n = 0
    · simp [hz]
    have hnp: 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact pow_pos (lt_of_lt_of_le (by positivity) hd) _
  have hf: (n.factorial:ℝ) ≤ (n:ℝ)^n:= by
    exact_mod_cast Nat.factorial_le_pow n
  have he: exp (n:ℝ) = exp 1^n:= by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  have hx: X*exp (n:ℝ) ≤ C:= by
    apply le_of_mul_le_mul_right _ htpos
    calc
      _ = X*t^n*exp (n:ℝ) := by ring
      _ ≤ C*H^n*(n.factorial:ℝ)^2*exp (n:ℝ) :=
        mul_le_mul_of_nonneg_right (h n) (exp_pos _).le
      _ ≤ C*H^n*((n:ℝ)^n)^2*exp (n:ℝ) := by gcongr
      _ = C*(H*(n:ℝ)^2*exp 1)^n:= by
        rw [he, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
        ring
      _ ≤ C*t^n:= by gcongr
  calc
    X = X*exp (n:ℝ)*exp (-(n:ℝ)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ C*exp (-(n:ℝ)) := mul_le_mul_of_nonneg_right hx (exp_pos _).le
    _ ≤ C*exp 1*exp (-s) := by
      rw [mul_assoc C, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC

lemma of_div (hH: 0 < H) (ht: 0 < t) (hC: 0 ≤ C)
    (h: ∀ n:ℕ, X ≤ C*H^n*(n.factorial:ℝ)^2/t^n) :
    X ≤ C*exp 1*exp (-((2*√H)⁻¹*√t)) := by
  refine order_bound hH hC (by positivity) ?_ (fun n => (le_div_iff₀ (pow_pos ht n)).mp (h n))
  rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hH.le, Real.sq_sqrt ht.le]
  have he: exp 1 ≤ 4:= by linarith [Real.exp_one_lt_d9]
  calc
    _ = t/4*exp 1:= by field_simp; ring
    _ ≤ t/4*4:= mul_le_mul_of_nonneg_left he (by positivity)
    _ = t:= by ring

lemma fourier_bound (hH: 0 < H) (hm: 0 ≤ m) (hC: 0 ≤ C)
    (h: ∀ n:ℕ, X*(2*π*m)^n ≤ C*H^n*(n.factorial:ℝ)^2) :
    X ≤ C*exp 1*exp (-((√H)⁻¹*√m)) := by
  refine order_bound hH hC (by positivity) ?_ h
  rw [mul_pow, inv_pow, Real.sq_sqrt hH.le, Real.sq_sqrt hm, ← mul_assoc,
    mul_inv_cancel₀ hH.ne', one_mul, mul_comm m]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9, Real.pi_gt_three]) hm

def loss (γ:ℝ) (p:ℕ):ℝ:= ((2*p).factorial:ℝ)/γ^(2*p)

lemma polynomial_bound (hγ: 0 < γ) (hm: 0 ≤ m) (p:ℕ) :
    m^p ≤ loss γ p*exp (γ*√m) := by
  have h:= Real.pow_div_factorial_le_exp (γ*√m) (by positivity) (2*p)
  have hp: 0 < ((2*p).factorial:ℝ) := by positivity
  rw [div_le_iff₀ hp, mul_pow, pow_mul (√m), Real.sq_sqrt hm] at h
  rw [loss, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simpa only [mul_comm] using h

lemma absorb (hγ: 0 < γ) (hm: 0 ≤ m) (p:ℕ) :
    m^p*exp (-(γ*√m)) ≤ loss (γ/2) p*exp (-(γ/2*√m)) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (polynomial_bound (half_pos hγ) hm p) (exp_pos _).le) ?_
  rw [mul_assoc, ← Real.exp_add, show γ/2*√m + -(γ*√m) = -(γ/2*√m) by ring]

variable {B: Base} {K M:ℕ} {i:ℕ × ℤ}

private lemma mass_lower (B: Base) (hi: i.2 ≠ 0) :
    1 ≤ B.mass i ∧ (i.1 ≠ 0 → B.α ≤ B.mass i) := by
  have hk: 1 ≤ |(i.2:ℝ)| := by
    have hz: (1:ℤ) ≤ |i.2| := Int.add_one_le_of_lt (abs_pos.mpr hi)
    exact_mod_cast hz
  have ha: 1 ≤ B.α:= by linarith [B.alpha_ge]
  rw [B.mass_eq]
  have hpow: 1 ≤ B.α^i.1:= one_le_pow₀ ha
  refine ⟨one_le_mul_of_one_le_of_one_le hpow hk, fun hj => ?_⟩
  have hle: B.α^1 ≤ B.α^i.1 :=
    pow_le_pow_right₀ ha (Nat.pos_of_ne_zero hj)
  rw [pow_one] at hle
  exact hle.trans (le_mul_of_one_le_right (zero_le_one.trans hpow) hk)

lemma prefactor (B: Base) (hi: i.2 ≠ 0) (K:ℕ) :
    (if i.1 = 0 then B.α⁻¹^K else 1)*(1+B.mass i) ≤
      2*B.α⁻¹^K*B.mass i^(K+1) := by
  obtain ⟨hm, hj⟩ := mass_lower B hi
  have hm' : 0 ≤ B.mass i:= zero_le_one.trans hm
  have hr:= B.r_pos
  have ha: (if i.1 = 0 then B.α⁻¹^K else 1) ≤ B.α⁻¹^K*B.mass i^K:= by
    split
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
    next h =>
      rw [← mul_pow]
      exact one_le_pow₀ ((one_le_inv_mul₀ B.alpha_pos).mpr (hj h))
  calc
    _ ≤ B.α⁻¹^K*B.mass i^K*(2*B.mass i) :=
      mul_le_mul ha (by linarith) (by positivity) (by positivity)
    _ = _:= by rw [pow_succ]; ring

def constant (C H:ℝ) (K:ℕ):ℝ :=
  2*C*exp 1*loss ((√H)⁻¹/2) (K+1)

lemma constant_nonneg (hC: 0 ≤ C) (hH: 0 < H) (K:ℕ) :
    0 ≤ constant C H K:= by
  unfold constant loss
  positivity

def Moments (B: Base) (H C:ℝ) (K:ℕ) (i:ℕ × ℤ) (X:ℝ): Prop :=
  ∀ n:ℕ, X*(2*π*B.mass i)^n ≤
    C*((if i.1 = 0 then B.α⁻¹^K else 1)*(1+B.mass i)) *
      H^n*(n.factorial:ℝ)^2

lemma decay (hH: 0 < H) (hC: 0 ≤ C) (hi: i.2 ≠ 0)
    (h: Moments B H C K i X) :
    X ≤ constant C H K*B.α⁻¹^K*exp (-((√H)⁻¹/2*√(B.mass i))) := by
  have hr:= B.r_pos
  have hm: 0 ≤ B.mass i:= abs_nonneg _
  have hc: 0 ≤ C*((if i.1 = 0 then B.α⁻¹^K else 1)*(1+B.mass i)) := by
    split <;> positivity
  refine le_trans (fourier_bound hH hm hc h) ?_
  calc
    _ ≤ C*(2*B.α⁻¹^K*B.mass i^(K+1))*exp 1 *
        exp (-((√H)⁻¹*√(B.mass i))) := by
          have hb:= prefactor B hi K
          gcongr
    _ = 2*C*exp 1*B.α⁻¹^K *
        (B.mass i^(K+1)*exp (-((√H)⁻¹*√(B.mass i)))) := by ring
    _ ≤ 2*C*exp 1*B.α⁻¹^K *
        (loss ((√H)⁻¹/2) (K+1)*exp (-((√H)⁻¹/2*√(B.mass i)))) :=
      mul_le_mul_of_nonneg_left (absorb (by positivity) hm (K+1)) (by positivity)
    _ = _:= by unfold constant; ring

def weight (B: Base) (τ:ℝ) (i:ℕ × ℤ) := exp (τ*√(B.mass i))

lemma one_le_weight (B: Base) (hτ: 0 ≤ τ) (i:ℕ × ℤ) :
    1 ≤ weight B τ i :=
  Real.one_le_exp (by positivity)

lemma weighted (hC: 0 ≤ C) (hτ: τ ≤ γ)
    (h: X ≤ C*exp (-(γ*√(B.mass i)))) :
    X*weight B τ i ≤ C:= by
  unfold weight
  refine le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le) ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_of_le_one_right hC
  apply Real.exp_le_one_iff.mpr
  linarith [mul_le_mul_of_nonneg_right hτ (Real.sqrt_nonneg (B.mass i))]

lemma radius_bound (B: Base) (hMK: M ≤ K)
    (hb: 3*C*B.α⁻¹^(K-M) ≤ 1) :
    C*B.α⁻¹^K ≤ B.α⁻¹^M/3:= by
  have hp:= mul_le_mul_of_nonneg_right hb (pow_nonneg B.r_pos.le M)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hMK, one_mul] at hp
  linarith

lemma initial {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {L:ℕ} {E: Finset (ℕ × ℤ)}
    (hH: 0 < H) (hC: 0 ≤ C) (hτ: τ ≤ (√H)⁻¹/2) (hMK: M ≤ K)
    (hb: 3*constant C H K*B.α⁻¹^(K-M) ≤ 1)
    (hi: ∀ i ∈ E, i.2 ≠ 0)
    (h: ∀ i ∈ E, Moments B H C K i ‖B.blockCoeff v p 0 L i‖) :
    ∀ i ∈ E, ‖B.blockCoeff v p 0 L i‖ * weight B τ i ≤ B.α⁻¹^M/3:= by
  intro i hie
  have hc:= mul_nonneg (constant_nonneg hC hH K) (pow_nonneg B.r_pos.le K)
  exact (weighted hc hτ (decay hH hC (hi i hie) (h i hie))).trans (radius_bound B hMK hb)

end P61.Base.SeedDecay

-- GroupWeight27
section
open Real MeasureTheory Finset

namespace P61.Base.Packet

variable (B: Base) (τ:ℝ)

def scale (i:ℕ × ℤ):ℝ:= τ*√(B.mass i)/128
def interior (i:ℕ × ℤ):ℕ:= ⌊scale B τ i/log B.α⌋₊
def weight (i:ℕ × ℤ):ℝ:= exp (τ*√(B.mass i))

def gap (t i:ℕ × ℤ) (k:ℕ):ℝ:= |B.lam t-(-B.q)^k*B.lam i|
def decay (t i:ℕ × ℤ) (k:ℕ):ℝ:= exp (-(33/32*τ*√(gap B t i k)))

def gain (i:ℕ × ℤ) (k:ℕ):ℝ :=
  if k = 0 then B.q^interior B τ i/2 else 1

def reserve (i:ℕ × ℤ):ℝ:= exp (-(scale B τ i/(4*log B.α)))
def transfer:ℝ:= 1+SeedDecay.loss (τ/32) 1

variable {B τ} {i t:ℕ × ℤ} {k:ℕ}

lemma weight_one (B: Base) (hτ: 0 ≤ τ) (i:ℕ × ℤ): 1 ≤ weight B τ i :=
  one_le_exp (by positivity)

lemma transfer_pos (τ:ℝ): 0 < transfer τ:= by
  unfold transfer SeedDecay.loss
  norm_num
  positivity

private lemma log_alpha (B: Base): 1 ≤ log B.α:= by
  rw [← exp_le_exp, exp_log B.alpha_pos]
  linarith [exp_one_lt_d9, B.alpha_ge]

lemma gain_zero (B: Base) (τ:ℝ) (i:ℕ × ℤ): gain B τ i 0 ≤ reserve B τ i:= by
  have hq: B.q ≤ exp (-(1/4)) := by linarith [B.hq₂, add_one_le_exp (-(1/4))]
  have hhalf: (1:ℝ)/2 ≤ exp (-(1/4)) := by linarith [add_one_le_exp (-(1/4))]
  have hround: scale B τ i/log B.α < (interior B τ i:ℝ)+1 :=
    Nat.lt_floor_add_one _
  simp only [gain, ite_true, reserve]
  calc
    _ = B.q^interior B τ i*(1/2) := by ring
    _ ≤ exp (-(1/4))^interior B τ i*exp (-(1/4)) :=
      mul_le_mul (pow_le_pow_left₀ B.q_pos.le hq _) hhalf (by norm_num) (by positivity)
    _ ≤ _:= by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      rw [show scale B τ i/(4*log B.α) = (scale B τ i/log B.α)/4 by ring]
      linarith

lemma mass_gap (B: Base) (t i:ℕ × ℤ) (k:ℕ) :
    B.mass t ≤ B.q^k*B.mass i+gap B t i k:= by
  have h:= abs_add_le ((-B.q)^k*B.lam i) (B.lam t-(-B.q)^k*B.lam i)
  rw [add_sub_cancel, abs_mul, abs_pow, abs_neg, abs_of_pos B.q_pos] at h
  exact h

private lemma sqrt_mass_gap (B: Base) (t i:ℕ × ℤ) (k:ℕ) :
    √(B.mass t) ≤ (if k = 0 then 1 else 7/8)*√(B.mass i)+√(gap B t i k) := by
  let c:ℝ:= if k = 0 then 1 else 7/8
  have hc: 0 ≤ c:= by unfold c; split <;> norm_num
  have hc' : B.q^k ≤ c^2:= by
    unfold c
    split
    · subst k
      norm_num
    · have hk: 1 ≤ k:= by omega
      have h:= pow_le_pow_of_le_one B.q_pos.le B.q_lt_one.le hk
      rw [pow_one] at h
      linarith [B.hq₂]
  have hm: 0 ≤ B.mass i:= abs_nonneg _
  have hd: 0 ≤ gap B t i k:= abs_nonneg _
  change _ ≤ c*_+_
  rw [sqrt_le_left (by positivity)]
  refine (mass_gap B t i k).trans ?_
  rw [add_sq, mul_pow, sq_sqrt hm, sq_sqrt hd]
  linarith [mul_le_mul_of_nonneg_right hc' hm,
    show 0 ≤ 2*(c*√(B.mass i))*√(gap B t i k) by positivity]

private lemma mass_loss (hτ: 0 < τ) (hi: B.Valid i) (t:ℕ × ℤ) (k:ℕ) :
    B.mass t ≤ transfer τ*B.mass i*exp (τ/32*√(gap B t i k)) := by
  have hm:= B.one_le_mass hi
  have hd: 0 ≤ gap B t i k:= abs_nonneg _
  have h₀:= SeedDecay.polynomial_bound (show 0 < τ/32 by positivity) hd 1
  rw [pow_one] at h₀
  have he: 1 ≤ exp (τ/32*√(gap B t i k)) := one_le_exp (by positivity)
  have hq: B.q^k ≤ 1:= pow_le_one₀ B.q_pos.le B.q_lt_one.le
  refine (mass_gap B t i k).trans ?_
  rw [transfer, add_mul, one_mul, add_mul]
  refine add_le_add ?_ (h₀.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by unfold SeedDecay.loss; positivity) hm) (exp_pos _).le))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hq.trans he) (zero_le_one.trans hm)

private lemma exponent_gap (hτ: 0 < τ) (B: Base) (t i:ℕ × ℤ) (k:ℕ) :
    τ/32*√(gap B t i k)-33/32*τ*√(gap B t i k)+τ*√(B.mass t) +
      (if k = 0 then -(scale B τ i/(4*log B.α)) else 0) ≤
        τ*√(B.mass i)-scale B τ i/(4*log B.α) := by
  have hs:= mul_le_mul_of_nonneg_left (sqrt_mass_gap B t i k) hτ.le
  split <;> rename_i hk
  · subst k
    simp only [ite_true] at hs
    linarith
  · simp only [hk, ite_false] at hs
    have hlog:= log_alpha B
    have hscale: scale B τ i/(4*log B.α) ≤ scale B τ i :=
      div_le_self (by unfold scale; positivity) (by linarith)
    unfold scale at *
    linarith [show 0 ≤ τ*√(B.mass i) by positivity]

lemma transport (hτ: 0 < τ) (hi: B.Valid i) (t:ℕ × ℤ) (k:ℕ) :
    B.mass t*decay B τ t i k*gain B τ i k*weight B τ t ≤
      transfer τ*B.mass i*weight B τ i*reserve B τ i:= by
  have hg: gain B τ i k ≤
      exp (if k = 0 then -(scale B τ i/(4*log B.α)) else 0) := by
    split
    · subst k
      exact gain_zero B τ i
    · simp [gain, *]
  have hd: 0 ≤ B.mass t:= abs_nonneg _
  have hp:= transfer_pos τ
  have hm: 0 ≤ B.mass i:= abs_nonneg _
  have hq:= B.q_pos
  have hgn: 0 ≤ gain B τ i k:= by unfold gain; split <;> positivity
  unfold decay weight reserve
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (mass_loss hτ hi t k) (exp_pos _).le)
      hg hgn (by positivity)) (exp_pos _).le).trans ?_
  simp only [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm) hp.le
  linarith only [exponent_gap hτ B t i k]

lemma allocate (hτ: 0 < τ) (hi: B.Valid i) {G U:ℝ} (hU: 0 ≤ U)
    (hG: B.mass i^5*G ≤ U*exp (√(scale B τ i)/4)) :
    B.mass i^3*G*reserve B τ i ≤
      U*exp (log B.α/16)*(B.mass i)⁻¹^2:= by
  have hm:= zero_lt_one.trans_le (B.one_le_mass hi)
  have hA: 0 < log B.α:= zero_lt_one.trans_le (log_alpha B)
  have hσ: 0 ≤ scale B τ i:= by unfold scale; positivity
  have hex: √(scale B τ i)/4 + -(scale B τ i/(4*log B.α)) ≤ log B.α/16:= by
    have h:= sq_nonneg (2*√(scale B τ i)-log B.α)
    rw [sub_sq, mul_pow, sq_sqrt hσ] at h
    field_simp
    linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = B.mass i^5*G*reserve B τ i:= by ring
    _ ≤ U*exp (√(scale B τ i)/4)*reserve B τ i :=
      mul_le_mul_of_nonneg_right hG (exp_pos _).le
    _ ≤ _:= by
      rw [reserve, mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) hU

def lossFactor (B: Base) (τ R U:ℝ):ℝ :=
  R*transfer τ*U*exp (log B.α/16)

lemma pay_source (hτ: 0 < τ) (hi: B.Valid i) {G U R:ℝ} {a:ℂ}
    (hU: 0 ≤ U) (hg: 0 ≤ G)
    (hG: B.mass i^5*G ≤ U*exp (√(scale B τ i)/4))
    (ha: ‖a‖ * weight B τ i ≤ R) (t:ℕ × ℤ) (k:ℕ) :
    ‖a‖ * B.mass i^2*G*(B.mass t*decay B τ t i k*gain B τ i k*weight B τ t) ≤
      lossFactor B τ R U*(B.mass i)⁻¹^2:= by
  have hR: 0 ≤ R:= (mul_nonneg (norm_nonneg _) (exp_pos _).le).trans ha
  have ht:= transfer_pos τ
  have hm: 0 ≤ B.mass i:= abs_nonneg _
  calc
    _ ≤ ‖a‖ * B.mass i^2*G*(transfer τ*B.mass i*weight B τ i*reserve B τ i) :=
      mul_le_mul_of_nonneg_left (transport hτ hi t k) (by positivity)
    _ = (‖a‖ * weight B τ i)*transfer τ*(B.mass i^3*G*reserve B τ i) := by ring
    _ ≤ R*transfer τ*(U*exp (log B.α/16)*(B.mass i)⁻¹^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha ht.le) (allocate hτ hi hU hG)
        (by unfold reserve; positivity) (by positivity)
    _ = _:= by unfold lossFactor; ring

def frequency (B: Base) (t i:ℕ × ℤ) (k:ℕ):ℝ :=
  B.lam i/B.q+B.lam t*((-B.q)^(k+1))⁻¹

lemma frequency_abs (B: Base) (t i:ℕ × ℤ) (k:ℕ) :
    |frequency B t i k| = gap B t i k/B.q^(k+1) := by
  have he: frequency B t i k =
      (B.lam t-(-B.q)^k*B.lam i)/(-B.q)^(k+1) := by
    have hu: (-B.q)^k*B.lam i/(-B.q)^(k+1) = B.lam i / -B.q:= by
      rw [pow_succ, mul_div_mul_left _ _ (pow_ne_zero k (neg_ne_zero.mpr B.q_pos.ne'))]
    rw [frequency, ← div_eq_mul_inv, sub_div, hu, div_neg, sub_neg_eq_add, add_comm]
  rw [he, abs_div, abs_pow, abs_neg, abs_of_pos B.q_pos]
  rfl

def width (B: Base) (τ:ℝ) (k:ℕ):ℝ:= (7*π/τ^2)/B.q^(k+1)
def fourierLoss:ℝ:= 1/(1-(63/64:ℝ)^2)

lemma decay_le (hτ: 0 < τ) (B: Base) (t i:ℕ × ℤ) (k:ℕ) :
    exp (-(2*(63/64)*√(2*π * |frequency B t i k| / width B τ k))) ≤
      decay B τ t i k:= by
  have hp:= Real.pi_pos
  have hq:= B.q_pos
  have hd: 0 ≤ gap B t i k:= abs_nonneg _
  rw [decay, exp_le_exp, neg_le_neg_iff, frequency_abs, width]
  rw [show 2*π*(gap B t i k/B.q^(k+1))/(7*π/τ^2/B.q^(k+1)) =
    2*τ^2*gap B t i k/7 by field_simp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (2*_), sq_sqrt hd, sq_sqrt (by positivity)]
  nlinarith only [show 0 ≤ τ^2*gap B t i k by positivity]

def modulated (B: Base) (g:ℝ → ℂ) (i:ℕ × ℤ) (y:ℝ):ℂ :=
  g y*e (B.lam i/B.q*y)
def scaled (B: Base) (τ:ℝ) (target:ℕ × ℤ → ℂ) (g:ℕ × ℤ → ℝ → ℂ)
    (i:ℕ × ℤ) (y:ℝ):ℂ :=
  target i/B.firstFactor (interior B τ i) i*modulated B (g i) i y

def amplitude (D: B.BlockKernel) (g:ℝ → ℂ) (u: Word k) (b: Bool)
    (j d:ℕ) (t:ℕ × ℤ) (y:ℝ):ℂ :=
  g y*((D.prefixWeight (List.ofFn u) b y:ℂ) *
    (D.response k j d t y-center D k j d t))

lemma atom_modulated (D: B.BlockKernel) (τ:ℝ) (target:ℕ × ℤ → ℂ)
    (g:ℕ × ℤ → ℝ → ℂ) (t i:ℕ × ℤ) (u: Word k) (b: Bool) (d:ℕ) (y:ℝ) :
    atom D (scaled B τ target g i) u b (interior B τ i) d t y =
      target i/B.firstFactor (interior B τ i) i *
        (amplitude D (g i) u b (interior B τ i) d t y*e (frequency B t i k*y)) := by
  rw [atom, scaled, modulated, amplitude, frequency, add_mul, e_add, osc]
  ring

end P61.Base.Packet
end

-- BlockBounds
section
open Finset

namespace P61.Base

abbrev SizeBound:= (ℝ → ℂ) → ℝ → Prop

structure SumBounds (S: SizeBound): Prop where
  zero: S (fun _ => 0) 0
  add: ∀ {f g:ℝ → ℂ} {a b:ℝ}, S f a → S g b → S (fun x => f x+g x) (a+b)
  scale: ∀ {f:ℝ → ℂ} {a:ℝ}, S f a → ∀ z:ℂ, S (fun x => f x*z) (a * ‖z‖)
  mono: ∀ {f:ℝ → ℂ} {a b:ℝ}, S f a → a ≤ b → S f b

structure ProductBounds (B: Base) (S: SizeBound): Prop extends SumBounds S where
  one: S (fun _ => 1) 1
  mul: ∀ {f g:ℝ → ℂ} {a b:ℝ}, S f a → S g b → S (fun x => f x*g x) (a*b)
  step: ∀ {f:ℝ → ℂ} {b:ℝ}, S f b → ∀ a: Bool, S (fun x => f (B.advance a x)) b

variable {B: Base} {S: SizeBound} {C:ℝ}

lemma SumBounds.sum (s: SumBounds S) {I: Type} (E: Finset I) (f: I → ℝ → ℂ) (b: I → ℝ)
    (h: ∀ i ∈ E, S (f i) (b i)) :
    S (fun x => ∑ i ∈ E, f i x) (∑ i ∈ E, b i) := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa only [sum_empty] using s.zero
  | @insert i E hi ih =>
    simp only [sum_insert hi]
    exact s.add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma ProductBounds.after (s: B.ProductBounds S) {f:ℝ → ℂ} {b:ℝ}
    (hf: S f b) (w: List Bool): S (fun x => f (B.after w x)) b:= by
  induction w with
  | nil => exact hf
  | cons a w ih => exact s.step ih a

namespace BlockKernel

variable (D: B.BlockKernel)

structure FactorBounds (S: SizeBound) (C:ℝ): Prop where
  pos: 0 < C
  single: ∀ a, S (fun x => (D.p a x:ℂ)) C
  long: ∀ a u, u ≠ [] → S (fun x => (D.K a u x:ℂ)) (C^(u.length+1))

variable {D}

private lemma geom_blocks (hC: 0 < C) (n:ℕ) :
    (∑ j ∈ range n, C^(j+2)*(2*C)^(n-(j+1))) ≤ C*(2*C)^n:= by
  induction n with
  | zero => simp [hC.le]
  | succ n ih =>
    rw [sum_range_succ']
    have he (j:ℕ): C^(j+1+2)*(2*C)^(n+1-(j+1+1)) =
        C*(C^(j+2)*(2*C)^(n-(j+1))) := by
      rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← pow_succ']
    simp only [he, ← mul_sum, Nat.add_sub_cancel, Nat.zero_add, pow_succ _ n]
    nlinarith only [mul_le_mul_of_nonneg_left ih hC.le]

lemma FactorBounds.partitions (s: B.ProductBounds S) (h: D.FactorBounds S C)
    (w: List Bool): S (fun x => (D.F w x:ℂ)) ((2*C)^w.length) := by
  induction w using listInduction with
  | step w ih =>
    cases w with
    | nil => simpa only [F, Complex.ofReal_one, List.length_nil, pow_zero] using s.one
    | cons a w =>
      have hs:= s.mul (h.single a) (s.step (ih w (by simp)) a)
      have hl: S (fun x => ∑ j ∈ range w.length, (D.term a w x j:ℂ))
          (∑ j ∈ range w.length, C^(j+2)*(2*C)^(w.length-(j+1))) := by
        refine s.toSumBounds.sum (range w.length) (fun j x => (D.term a w x j:ℂ)) _ ?_
        intro j hj
        have ht: (w.take (j+1)).length = j+1 :=
          (List.length_take).trans (min_eq_left (mem_range.mp hj))
        have hne: w.take (j+1) ≠ [] := by intro he; rw [he, List.length_nil] at ht; omega
        have hk:= h.long a _ hne
        rw [ht] at hk
        have hf:= ih (w.drop (j+1)) (by simp)
        rw [List.length_drop] at hf
        simp only [term, Complex.ofReal_mul]
        exact s.mul hk (s.step (s.after hf (w.take (j+1))) a)
      simp only [F_cons, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, List.length_cons]
      apply s.mono (s.add hs hl)
      rw [pow_succ]
      linarith [geom_blocks h.pos w.length]

end BlockKernel
end P61.Base
end

-- BlockTailBounds
section
open Finset

namespace P61.Base.BlockKernel

variable {B: Base} {D: B.BlockKernel} {S: SizeBound} {C:ℝ}

private lemma increment (B: Base) (l:ℕ) (μ:ℝ) :
    ‖e (μ*((1-B.α⁻¹)*B.α⁻¹^l))-1‖ ≤ 2*Real.pi * |μ| * B.α⁻¹^l:= by
  have hr:= B.r_pos
  have hle:= B.r_lt_one
  have h:= e_mul_lipschitz μ ((1-B.α⁻¹)*B.α⁻¹^l) 0
  rw [mul_zero, show e 0 = 1 by simp [e], sub_zero,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle.le) (pow_nonneg hr.le _))] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg hr.le _)
    (by linarith)) (by positivity))

lemma Deletes.bound_step (h: D.Deletes) (s: SumBounds S) (hc: 0 < C)
    (hw: ∀ w, S (fun x => (D.F w x:ℂ)) (C^w.length))
    (l:ℕ) (μ:ℝ) :
    S (fun x => D.tail (l+1) x μ-D.tail l x μ)
      (C*(2*Real.pi * |μ|)*(2*C*B.α⁻¹)^l) := by
  let z:= fun w: Word l => e (μ*futureN B.α⁻¹ w.read 0 l) *
    (e (μ*((1-B.α⁻¹)*B.α⁻¹^l))-1)
  let f:= fun (w: Word l) (x:ℝ) => (D.F (List.ofFn w ++ [true]) x:ℂ)*z w
  let b:= C^(l+1)*(2*Real.pi * |μ| * B.α⁻¹^l)
  have hf (w: Word l): S (f w) b:= by
    have h₀:= hw (List.ofFn w ++ [true])
    rw [List.length_append, List.length_ofFn, List.length_singleton] at h₀
    refine s.mono (s.scale h₀ (z w)) ?_
    unfold b z
    rw [norm_mul, norm_e, one_mul]
    exact mul_le_mul_of_nonneg_left (increment _ _ _) (pow_nonneg hc.le _)
  have he: (∑ _: Word l, b) = C*(2*Real.pi * |μ|)*(2*C*B.α⁻¹)^l:= by
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    unfold b
    push_cast
    rw [pow_succ, mul_pow, mul_pow]
    ring
  rw [← he]
  simp only [h.tail_step, Complex.real_smul]
  exact s.sum univ f (fun _ => b) (fun w _ => hf w)

private lemma sum_powers {r:ℝ} (hr: 0 ≤ r) (hr' : r ≤ 1/2) (l:ℕ) :
    (∑ j ∈ range l, r^j) ≤ 2:= by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ']
    simp only [pow_succ, pow_zero, ← sum_mul]
    linarith [mul_le_mul_of_nonneg_right ih hr]

lemma Deletes.bound_tail (h: D.Deletes) (s: SumBounds S) (hc: 0 < C)
    (hw: ∀ w, S (fun x => (D.F w x:ℂ)) (C^w.length))
    (hr: 2*C*B.α⁻¹ ≤ 1/2) (l:ℕ) (μ:ℝ) :
    S (fun x => D.tail l x μ-1) (4*Real.pi*C * |μ|) := by
  have he (x:ℝ): D.tail l x μ-1 =
      ∑ j ∈ range l, (D.tail (j+1) x μ-D.tail j x μ) := by
    rw [sum_range_sub (fun j => D.tail j x μ), D.tail_zero]
  simp only [he]
  refine s.mono (s.sum (range l) (fun j x => D.tail (j+1) x μ-D.tail j x μ)
    (fun j => C*(2*Real.pi * |μ|)*(2*C*B.α⁻¹)^j)
    (fun j _ => h.bound_step s hc hw j μ)) ?_
  rw [← mul_sum]
  have hb:= B.r_pos
  refine (mul_le_mul_of_nonneg_left (sum_powers (by positivity) hr l)
    (by positivity: 0 ≤ C*(2*Real.pi * |μ|))).trans ?_
  exact le_of_eq (by ring)

lemma FactorBounds.tail_bound (h: D.FactorBounds S C) (s: B.ProductBounds S)
    (hd: D.Deletes) (hr: 4*C*B.α⁻¹ ≤ 1/2) (l:ℕ) (μ:ℝ) :
    S (fun x => D.tail l x μ-1) (8*Real.pi*C * |μ|) := by
  have hc:= h.pos
  rw [show 8*Real.pi*C * |μ| = 4*Real.pi*(2*C) * |μ| by ring]
  exact hd.bound_tail s.toSumBounds (by positivity) (h.partitions s)
    (by linarith) l μ

end P61.Base.BlockKernel
end

-- SeedGevrey
section
open Finset
open scoped ContDiff

namespace P61.Base

def gevreyWeight (H:ℝ) (n:ℕ):ℝ:= H^n*(n.factorial:ℝ)^2

def gevreyTerm (H:ℝ) (f:ℝ → ℂ) (x:ℝ) (n:ℕ):ℝ :=
  ‖iteratedDeriv n f x‖ / gevreyWeight H n

structure gevrey (H:ℝ) (f:ℝ → ℂ) (b:ℝ): Prop where
  pos: 0 < H
  smooth: ContDiff ℝ ∞ f
  bound: ∀ (x:ℝ) (n:ℕ), (∑ i ∈ range (n+1), gevreyTerm H f x i) ≤ b

variable {H H' a b:ℝ} {f g:ℝ → ℂ}

lemma gevreyWeight_pos (hH: 0 < H) (n:ℕ): 0 < gevreyWeight H n:= by
  unfold gevreyWeight
  have: 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  positivity

lemma gevreyTerm_nonneg (hH: 0 < H) (f:ℝ → ℂ) (x:ℝ) (n:ℕ) :
    0 ≤ gevreyTerm H f x n :=
  div_nonneg (norm_nonneg _) (gevreyWeight_pos hH n).le

namespace gevrey

lemma norm_le (hf: gevrey H f a) (x:ℝ): ‖f x‖ ≤ a:= by
  simpa [gevreyTerm, gevreyWeight] using hf.bound x 0

lemma nonneg (hf: gevrey H f a): 0 ≤ a:= (norm_nonneg _).trans (hf.norm_le 0)

lemma deriv_le (hf: gevrey H f a) (x:ℝ) (n:ℕ) :
    ‖iteratedDeriv n f x‖ ≤ a*gevreyWeight H n:= by
  apply (div_le_iff₀ (gevreyWeight_pos hf.pos n)).mp
  exact (single_le_sum (f:= gevreyTerm H f x)
    (fun i _ => gevreyTerm_nonneg hf.pos f x i) (mem_range.mpr (Nat.lt_succ_self n))).trans
    (hf.bound x n)

lemma const (hH: 0 < H) (z:ℂ): gevrey H (fun _ => z) ‖z‖ := by
  refine ⟨hH, contDiff_const, fun x n => ?_⟩
  rw [sum_range_succ']
  simp [gevreyTerm, gevreyWeight, iteratedDeriv_const]

lemma mono (hf: gevrey H f a) (h: a ≤ b): gevrey H f b :=
  ⟨hf.pos, hf.smooth, fun x n => (hf.bound x n).trans h⟩

lemma add (hf: gevrey H f a) (hg: gevrey H g b) :
    gevrey H (fun x => f x+g x) (a+b) := by
  refine ⟨hf.pos, hf.smooth.add hg.smooth, fun x n => ?_⟩
  refine le_trans ?_ (add_le_add (hf.bound x n) (hg.bound x n))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold gevreyTerm
  rw [iteratedDeriv_fun_add (hf.smooth.contDiffAt.of_le (mod_cast le_top))
    (hg.smooth.contDiffAt.of_le (mod_cast le_top)), ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (gevreyWeight_pos hf.pos i).le

lemma triangle (u v:ℕ → ℝ) (hu: ∀ i, 0 ≤ u i) (hv: ∀ i, 0 ≤ v i) (n:ℕ) :
    (∑ k ∈ range n, ∑ i ∈ range (k+1), u i*v (k-i)) ≤
      (∑ i ∈ range n, u i)*∑ j ∈ range n, v j:= by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have he (k:ℕ): (∑ i ∈ range (k+1), u i*v (k-i)) =
        u 0*v k+∑ i ∈ range k, u (i+1)*v (k-(i+1)) := by
      rw [sum_range_succ', Nat.sub_zero, add_comm]
    simp_rw [he, sum_add_distrib, ← mul_sum]
    rw [sum_range_succ' (fun k => ∑ i ∈ range k, u (i+1)*v (k-(i+1)))]
    simp only [sum_range_zero, add_zero, Nat.succ_sub_succ_eq_sub]
    rw [sum_range_succ' u, add_comm _ (u 0), add_mul]
    apply add_le_add (le_refl _)
    refine (ih (fun i => u (i+1)) (fun i => hu _)).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [sum_range_succ v]; exact le_add_of_nonneg_right (hv n))
      (sum_nonneg fun i _ => hu _)

lemma weight_mul (hH: 0 < H) {i k:ℕ} (hi: i ≤ k) :
    (k.choose i:ℝ)*(gevreyWeight H i*gevreyWeight H (k-i)) ≤ gevreyWeight H k:= by
  have hchoose: (1:ℝ) ≤ k.choose i:= by exact_mod_cast Nat.choose_pos hi
  have hfac: (k.choose i:ℝ)*i.factorial*(k-i).factorial = k.factorial:= by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have he: (k.choose i:ℝ)^2*(gevreyWeight H i*gevreyWeight H (k-i)) =
      gevreyWeight H k:= by
    unfold gevreyWeight
    rw [← hfac, show H^k = H^i*H^(k-i) by rw [← pow_add, Nat.add_sub_of_le hi]]
    ring
  rw [← he]
  exact mul_le_mul_of_nonneg_right (by nlinarith)
    (mul_pos (gevreyWeight_pos hH _) (gevreyWeight_pos hH _)).le

lemma leibniz_term (hH: 0 < H) (f g:ℝ → ℂ) (x:ℝ) {i k:ℕ} (hi: i ≤ k) :
    ‖(k.choose i:ℂ)*iteratedDeriv i f x*iteratedDeriv (k-i) g x‖ / gevreyWeight H k ≤
      gevreyTerm H f x i*gevreyTerm H g x (k-i) := by
  unfold gevreyTerm
  rw [norm_mul, norm_mul, Complex.norm_natCast, div_mul_div_comm]
  apply (div_le_div_iff₀ (gevreyWeight_pos hH _)
    (mul_pos (gevreyWeight_pos hH _) (gevreyWeight_pos hH _))).mpr
  calc
    _ = ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (k-i) g x‖ *
        ((k.choose i:ℝ)*(gevreyWeight H i*gevreyWeight H (k-i))) := by ring
    _ ≤ _:= mul_le_mul_of_nonneg_left (weight_mul hH hi) (by positivity)

lemma mul (hf: gevrey H f a) (hg: gevrey H g b) :
    gevrey H (fun x => f x*g x) (a*b) := by
  refine ⟨hf.pos, hf.smooth.mul hg.smooth, fun x n => ?_⟩
  have hu:= gevreyTerm_nonneg hf.pos f x
  have hv:= gevreyTerm_nonneg hf.pos g x
  refine le_trans ?_ ((triangle _ _ hu hv (n+1)).trans
    (mul_le_mul (hf.bound x n) (hg.bound x n) (sum_nonneg fun i _ => hv i) hf.nonneg))
  refine sum_le_sum fun k _ => ?_
  unfold gevreyTerm
  rw [iteratedDeriv_fun_mul (hf.smooth.contDiffAt.of_le (mod_cast le_top))
    (hg.smooth.contDiffAt.of_le (mod_cast le_top))]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (gevreyWeight_pos hf.pos k).le).trans ?_
  rw [sum_div]
  exact sum_le_sum fun i hi => leibniz_term hf.pos f g x (Nat.le_of_lt_succ (mem_range.mp hi))

lemma affine (hf: gevrey H f a) (u w:ℝ) (hH' : 0 < H') (hu: |u| * H ≤ H') :
    gevrey H' (fun x => f (u*x+w)) a:= by
  have hs: ContDiff ℝ ∞ (fun x => f (x+w)) :=
    hf.smooth.comp (contDiff_id.add contDiff_const)
  refine ⟨hH', hf.smooth.comp (f:= fun x => u*x+w) (by fun_prop), fun x n => ?_⟩
  refine le_trans ?_ (hf.bound (u*x+w) n)
  refine sum_le_sum fun i _ => ?_
  unfold gevreyTerm
  rw [iteratedDeriv_comp_const_smul (n:= i) (hs.of_le (mod_cast le_top)) u,
    iteratedDeriv_comp_add_const, norm_smul, norm_pow, Real.norm_eq_abs]
  apply (div_le_div_iff₀ (gevreyWeight_pos hH' _) (gevreyWeight_pos hf.pos _)).mpr
  rw [mul_comm (|u| ^ i), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold gevreyWeight
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (abs_nonneg u) hf.pos.le) hu i)
    (sq_nonneg _)

lemma mono_parameter (hf: gevrey H f a) (h: H ≤ H'): gevrey H' f a:= by
  simpa using hf.affine 1 0 (hf.pos.trans_le h) (by simpa using h)

lemma productBounds (B: Base) (hH: 0 < H): B.ProductBounds (gevrey H) where
  zero:= by simpa using const hH 0
  add:= fun hf hg => hf.add hg
  scale:= fun hf z => hf.mul (const hH z)
  mono:= fun hf h => hf.mono h
  one:= by simpa using const hH 1
  mul:= fun hf hg => hf.mul hg
  step:= by
    intro f b hf d
    apply hf.affine (-B.q) ((1+B.q)*(bit d-1/2)) hH
    rw [abs_neg, abs_of_pos B.q_pos]
    exact mul_le_of_le_one_left hH.le B.q_lt_one.le

end gevrey

lemma BlockKernel.FactorBounds.gevrey_tail_bound {B: Base} {D: B.BlockKernel} {C:ℝ}
    (h: D.FactorBounds (gevrey H) C) (hd: D.Deletes)
    (hr: 4*C*B.α⁻¹ ≤ 1/2) (l:ℕ) (μ:ℝ) :
    gevrey H (fun x => D.tail l x μ-1) (8*Real.pi*C * |μ|) :=
  h.tail_bound (gevrey.productBounds B (h.single false).pos) hd hr l μ

end P61.Base
end

-- SeedPeriod
section
open MeasureTheory Finset

namespace P61.Base.Seed

def d (B: Base):ℝ:= 1+B.q
def c (B: Base):ℝ:= d B/2
def s (B: Base):ℝ:= d B/B.q

variable {B: Base} {v:ℝ → ℝ} {h δ κ:ℝ}

lemma d_pos (B: Base): 0 < d B:= by unfold d; linarith [B.q_pos]
lemma s_pos (B: Base): 0 < s B:= div_pos (d_pos B) B.q_pos
lemma qs (B: Base): B.q*s B = d B:= by
  unfold s
  exact mul_div_cancel₀ _ B.q_pos.ne'

def ray (h:ℝ) (v:ℝ → ℝ) (x:ℝ):ℝ:= ∑' n:ℕ, v (x+n*h)

def period (h:ℝ) (v:ℝ → ℝ) (x:ℝ):ℝ:= ray h v x+ray h v (h-x)

lemma summable_ray (hv: ∀ x, v x ≠ 0 → |x| ≤ 7) (hh: 0 < h) (x:ℝ) :
    Summable (fun n:ℕ => v (x+n*h)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((7-x)/h)
  apply summable_of_ne_finset_zero (s:= range N)
  intro n hn
  have hle: (N:ℝ) ≤ n:= by exact_mod_cast Nat.le_of_not_lt (mt mem_range.mpr hn)
  by_contra he
  have hu:= le_trans (le_abs_self _) (hv _ he)
  linarith [(div_lt_iff₀ hh).mp (hN.trans_le hle)]

lemma ray_step (hv: ∀ x, v x ≠ 0 → |x| ≤ 7) (hh: 0 < h) (x:ℝ) :
    ray h v x = v x+ray h v (x+h) := by
  unfold ray
  rw [(summable_ray hv hh x).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  congr 1
  apply tsum_congr
  intro n
  push_cast
  ring_nf

lemma ray_measurable (hv: Measurable v) (h:ℝ): Measurable (ray h v) := by
  unfold ray
  apply Measurable.tsum
  intro n
  exact hv.comp (measurable_id.add_const _)

def flow (B: Base) (v:ℝ → ℝ) (x:ℝ):ℝ :=
  B.q*ray (d B) v (c B-B.q*x)-ray (s B) v (s B-x)

def prob (B: Base) (v:ℝ → ℝ) (x:ℝ):ℝ :=
  if v x = 0 then (if x < 0 then 0 else 1) else flow B v x/v x

def kernel (B: Base) (v:ℝ → ℝ) (a: Bool) (x:ℝ):ℝ :=
  if a then prob B v x else 1-prob B v x

structure Balance (B: Base) (v:ℝ → ℝ): Prop where
  even: ∀ x, v (-x) = v x
  support: ∀ x, v x ≠ 0 → |x| ≤ 7
  pd: ∀ x, period (d B) v x = 1/d B
  ps: ∀ x, period (s B) v x = 1/s B

namespace Balance

lemma mass_eq (B: Base): B.q*(1/d B) = 1/s B:= by
  have hd:= d_pos B
  have hq:= B.q_pos
  unfold s
  field_simp

lemma split (b: Balance B v) (x:ℝ): flow B v x+flow B v (-x) = v x:= by
  have hd:= b.pd (c B-B.q*x)
  have hs:= b.ps x
  unfold period at hd hs
  rw [show d B-(c B-B.q*x) = c B-B.q*(-x) by unfold c; ring] at hd
  rw [ray_step b.support (s_pos B) x, show x+s B = s B-(-x) by ring] at hs
  unfold flow
  linear_combination B.q*hd-hs+mass_eq B

lemma reflect (b: Balance B v) (x:ℝ) :
    flow B v x+flow B v (s B-x) = B.q*v (c B-B.q*x) := by
  have hd:= b.pd (c B-B.q*x)
  have hs:= b.ps x
  unfold period at hd hs
  rw [show d B-(c B-B.q*x) = c B-B.q*(s B-x)+d B by
    rw [mul_sub, qs]; unfold c; ring] at hd
  have hl:= ray_step b.support (d_pos B) (c B-B.q*(s B-x))
  have he: v (c B-B.q*(s B-x)) = v (c B-B.q*x) := by
    rw [show c B-B.q*(s B-x) = -(c B-B.q*x) by rw [mul_sub, qs]; unfold c; ring,
      b.even]
  unfold flow
  rw [sub_sub_cancel]
  linear_combination B.q*hd-hs+mass_eq B+B.q*(hl+he)

end Balance

structure Shape (B: Base) (v:ℝ → ℝ) (κ:ℝ): Prop extends Balance B v where
  density: ∀ x, 0 ≤ v x
  κpos: 0 < κ
  lo: ∀ z, 0 ≤ z → v (z+s B) ≤ B.q*v (c B+B.q*z)
  mid: ∀ z, 0 ≤ z → z ≤ 5/4 →
    κ*v z+v (z+s B) ≤ B.q*v (c B+B.q*z)
  hi: ∀ z, 0 ≤ z → B.q*v (c B+B.q*z)+κ*v z ≤ v z

namespace Shape

variable (b: Shape B v κ)
include b

private lemma shifted (y:ℝ) (hy: 0 ≤ y) :
    ray (s B) v (y+s B) ≤ B.q*ray (d B) v (c B+B.q*y) ∧
    B.q*ray (d B) v (c B+B.q*y) ≤ ray (s B) v y:= by
  unfold ray
  rw [← tsum_mul_left]
  have hu:= (summable_ray b.support (d_pos B) (c B+B.q*y)).mul_left B.q
  have hy' (n:ℕ) := add_nonneg hy (mul_nonneg (Nat.cast_nonneg n) (s_pos B).le)
  have he (n:ℕ): c B+B.q*(y+(n:ℝ)*s B) =
      c B+B.q*y+n*d B:= by
    linear_combination (n:ℝ)*qs B
  constructor
  · refine (summable_ray b.support (s_pos B) _).tsum_le_tsum (fun n => ?_) hu
    rw [← he, show y+s B+(n:ℝ)*s B = y+n*s B+s B by ring]
    exact b.lo _ (hy' _)
  · refine hu.tsum_le_tsum (fun n => ?_) (summable_ray b.support (s_pos B) _)
    rw [← he]
    exact (le_add_of_nonneg_right (mul_nonneg b.κpos.le (b.density _))).trans (b.hi _ (hy' _))

lemma neg_flow (y:ℝ) (hy: 0 ≤ y) :
    0 ≤ flow B v (-y) ∧ flow B v (-y)+κ*v y ≤ v y ∧
    (y ≤ 5/4 → κ*v y ≤ flow B v (-y)) := by
  have ha:= (b.shifted y hy).1
  have hb:= b.shifted (y+s B) (add_nonneg hy (s_pos B).le)
  rw [show c B+B.q*(y+s B) = c B+B.q*y+d B by rw [mul_add, qs]; ring] at hb
  unfold flow
  rw [mul_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm (s B) y]
  refine ⟨sub_nonneg.mpr ha, ?_⟩
  rw [ray_step b.support (d_pos B), ray_step b.support (s_pos B)]
  constructor
  · linarith [b.hi y hy, hb.2, ray_step b.support (s_pos B) (y+s B)]
  · intro h
    linarith [b.mid y hy h, hb.1]

lemma flow_nonneg (x:ℝ): 0 ≤ flow B v x:= by
  rcases le_total 0 x with h|h
  · linarith [b.split x, (b.neg_flow x h).2.1, mul_nonneg b.κpos.le (b.density x)]
  · simpa only [neg_neg] using (b.neg_flow _ (neg_nonneg.mpr h)).1

lemma flow_lower (x:ℝ) (hx: -(5/4) ≤ x): κ*v x ≤ flow B v x:= by
  rcases le_total 0 x with h|h
  · linarith [b.split x, (b.neg_flow x h).2.1]
  · simpa only [neg_neg, b.even] using
      (b.neg_flow _ (neg_nonneg.mpr h)).2.2 (by linarith)

lemma weighted (x:ℝ): v x*prob B v x = flow B v x:= by
  unfold prob
  split_ifs with h <;> first
    | rw [h, zero_mul]; linarith [b.flow_nonneg x, b.flow_nonneg (-x), b.split x]
    | exact mul_div_cancel₀ _ h

lemma weighted_false (x:ℝ): v x*(1-prob B v x) = flow B v (-x) := by
  rw [mul_sub, mul_one, b.weighted]
  linarith [b.split x]

lemma stationary (y:ℝ) :
    (∑ a, v (B.prestate a y)*kernel B v a (B.prestate a y)) = B.q*v y:= by
  simp only [Fintype.sum_bool, kernel, ite_true, Bool.false_eq_true, ite_false,
    b.weighted, b.weighted_false]
  have hq:= B.q_pos
  have he: -B.prestate false y = s B-B.prestate true y:= by
    norm_num [prestate, bit, s, d]
    field_simp
    ring
  have hf: c B-B.q*B.prestate true y = y:= by
    norm_num [prestate, bit, c, d]
    field_simp
    ring
  rw [he, b.reflect, hf]

lemma nonneg (a: Bool) (x:ℝ): 0 ≤ kernel B v a x:= by
  by_cases h: v x = 0
  · cases a <;> simp only [kernel, prob, h] <;> split_ifs <;> norm_num
  have hpos:= (b.density _).lt_of_ne (Ne.symm h)
  apply nonneg_of_mul_nonneg_right _ hpos
  cases a
  · exact (b.weighted_false x).symm ▸ b.flow_nonneg (-x)
  · exact (b.weighted x).symm ▸ b.flow_nonneg x

lemma lower {x:ℝ} (hx: 0 < v x) (a: Bool)
    (h: if a then -(5/4) ≤ x else x ≤ 5/4): κ ≤ kernel B v a x:= by
  apply le_of_mul_le_mul_left _ hx
  rw [mul_comm (v x) κ]
  cases a with
  | true =>
    change κ*v x ≤ v x*prob B v x
    rw [b.weighted]
    exact b.flow_lower x h
  | false =>
    change x ≤ 5/4 at h
    change κ*v x ≤ v x*(1-prob B v x)
    rw [b.weighted_false]
    simpa only [b.even] using b.flow_lower (-x) (by linarith)

end Shape

lemma measurable_kernel (B: Base) (hm: Measurable v) (a: Bool) :
    Measurable (kernel B v a) := by
  have hf: Measurable (flow B v) :=
    (measurable_const.mul ((ray_measurable hm _).comp
      (measurable_const.sub (measurable_const.mul measurable_id)))).sub
        ((ray_measurable hm _).comp (measurable_const.sub measurable_id))
  have hp: Measurable (prob B v) :=
    Measurable.ite (hm (measurableSet_singleton 0))
      (Measurable.ite (measurableSet_Iio (a:= 0)) measurable_const measurable_const)
      (hf.div hm)
  cases a
  · exact measurable_const.sub hp
  · exact hp

lemma Shape.initial (b: Shape B v κ) (hm: Measurable v) (hi: Integrable v)
    (ht: (∫ x, v x) = 1) (hδ: 0 < δ) (hd: ∀ x, |x| ≤ 2 → δ ≤ v x) :
    B.Initial v (kernel B v) δ κ where
  density:= b.density
  support:= b.support
  integrable:= hi
  meas_v:= hm
  mass:= ht
  meas_p:= measurable_kernel B hm
  nonneg:= b.nonneg
  total x:= by simp [kernel]
  stationary:= b.stationary
  δpos:= hδ
  κpos:= b.κpos
  v_lower:= hd
  enter a x hx:= by
    apply b.lower (hδ.trans_le (hd x (B.enter_bound a x hx))) a
    have hy:= abs_le.mp hx
    cases a <;> norm_num [advance, bit] at hy ⊢
    · by_contra! h
      nlinarith [hy.1, B.q_pos]
    · by_contra! h
      nlinarith [hy.2, B.q_pos]
  inside a x hx:= by
    apply b.lower (hδ.trans_le (hd x (abs_le.mpr (by constructor <;> linarith [hx.1, hx.2]))))
    cases a <;> simp <;> linarith [hx.1, hx.2]

end P61.Base.Seed
end

-- SeedPeriodBox
section
open MeasureTheory Finset intervalIntegral

namespace P61.Base.Seed

def box (h:ℝ) (v:ℝ → ℝ) (x:ℝ):ℝ :=
  (∫ t in x-h/2..x+h/2, v t)/h

def Radius (v:ℝ → ℝ) (R:ℝ): Prop:= ∀ x, v x ≠ 0 → |x| ≤ R

variable {v:ℝ → ℝ} {h k R:ℝ}

lemma Radius.mono (hv: Radius v R) {r:ℝ} (hr: R ≤ r): Radius v r :=
  fun x hx => (hv x hx).trans hr

lemma Radius.compact (hv: Radius v R): HasCompactSupport v :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -R) (b:= R))
    (fun x hx => abs_le.mp (hv x hx))

lemma Radius.box (hv: Radius v R) (hh: 0 < h): Radius (box h v) (R+h/2) := by
  intro x hx
  by_contra! he
  apply hx
  unfold Seed.box
  have ht: ∀ t ∈ Set.uIcc (x-h/2) (x+h/2), v t = 0:= by
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    by_contra hne
    obtain ⟨ha, hb⟩ := abs_le.mp (hv t hne)
    exact (not_le.mpr he) (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [integral_congr (g:= fun _ => 0) (fun t ht' => ht t ht')]
  simp

lemma box_continuous (hv: Continuous v) (h:ℝ): Continuous (box h v) := by
  have hc:= continuous_primitive (μ:= volume) (fun a b => hv.intervalIntegrable a b) 0
  have he: box h v = fun x =>
      ((∫ t in 0..x+h/2, v t)-∫ t in 0..x-h/2, v t)/h:= by
    funext x
    rw [integral_interval_sub_left (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
    rfl
  rw [he]
  exact ((hc.comp (continuous_id.add_const _)).sub
    (hc.comp (show Continuous (fun x:ℝ => x-h/2) from continuous_id.sub continuous_const))).div_const _

lemma box_even (hv: ∀ x, v (-x) = v x) (h x:ℝ): box h v (-x) = box h v x:= by
  unfold box
  have hh:= integral_comp_neg (a:= x-h/2) (b:= x+h/2) v
  simp only [hv] at hh
  rw [hh, show -(x+h/2) = -x-h/2 by ring, show -(x-h/2) = -x+h/2 by ring]

lemma box_nonneg (hv: ∀ x, 0 ≤ v x) (hh: 0 < h) (x:ℝ): 0 ≤ box h v x :=
  div_nonneg (integral_nonneg_of_forall (by linarith) hv) hh.le

lemma ray_cut (hv: Radius v R) (hh: 0 < h) {N:ℕ} {x:ℝ} (hn: R < x+N*h) :
    ray h v x = ∑ n ∈ range N, v (x+n*h) := by
  apply tsum_eq_sum
  intro n hne
  have hle: (N:ℝ) ≤ n:= by exact_mod_cast Nat.le_of_not_lt (mt mem_range.mpr hne)
  by_contra h
  linarith [(le_abs_self _).trans (hv _ h), mul_le_mul_of_nonneg_right hle hh.le]

private lemma ray_box (hv: Continuous v) (hr: Radius v R) (hh: 0 < h)
    {N:ℕ} {x:ℝ} (hn: R < x-h/2+N*h) :
    ray h (box h v) x = (∫ t in x-h/2..x-h/2+N*h, v t)/h:= by
  rw [ray_cut (hr.box hh) hh (N:= N) (by linarith)]
  let u:ℕ → ℝ:= fun n => x-h/2+n*h
  have ha (n:ℕ): box h v (x+n*h) = (∫ t in u n..u (n+1), v t)/h:= by
    unfold u box
    push_cast
    ring_nf
  simp only [ha, ← sum_div]
  rw [sum_integral_adjacent_intervals (a:= u) (fun _ _ => hv.intervalIntegrable _ _)]
  simp [u]

lemma period_box (hv: Continuous v) (hr: Radius v R) (he: ∀ x, v (-x) = v x)
    (hh: 0 < h) (x:ℝ): period h (box h v) x = (∫ t, v t)/h:= by
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + |x| + h)/h)
  have hh' := (div_lt_iff₀ hh).mp hN
  have hx:= abs_le.mp (le_refl |x|)
  have h₁: R < x-h/2+N*h:= by linarith [hx.1]
  have h₂: R < h-x-h/2+N*h:= by linarith [hx.2]
  unfold period
  rw [ray_box hv hr hh h₁, ray_box hv hr hh h₂, ← add_div, add_comm]
  have hn:= integral_comp_neg (a:= h-x-h/2) (b:= h-x-h/2+N*h) v
  simp only [he] at hn
  rw [hn, show -(h-x-h/2) = x-h/2 by ring,
    integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  congr 1
  apply integral_eq_integral_of_support_subset
  intro z hz
  obtain ⟨ha, hb⟩ := abs_le.mp (hr z hz)
  exact ⟨by linarith, by linarith⟩

private lemma box_sum (hv: Continuous v) (h k x:ℝ) (N:ℕ) :
    (∑ n ∈ range N, box k v (x+n*h)) =
      (∫ t in x-k/2..x+k/2, ∑ n ∈ range N, v (t+n*h))/k:= by
  rw [intervalIntegral.integral_finsetSum (f:= fun n:ℕ => fun t => v (t+n*h))
    (fun _ _ => (hv.comp (continuous_id.add_const _)).intervalIntegrable _ _), sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_comp_add_right]
  unfold box
  ring_nf

lemma period_preserved (hv: Continuous v) (hr: Radius v R) (hh: 0 < h) (hk: 0 < k)
    {w:ℝ} (hp: ∀ x, period h v x = w) (x:ℝ): period h (box k v) x = w:= by
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + |x| + k)/h)
  have hh' := (div_lt_iff₀ hh).mp hN
  have hx:= abs_le.mp (le_refl |x|)
  let f:= fun z:ℝ => ∑ n ∈ range N, v (z+n*h)
  have hc: Continuous f :=
    continuous_finsetSum _ (fun _ _ => hv.comp (continuous_id.add_const _))
  have hi: ∀ t ∈ Set.uIcc (x-k/2) (x+k/2), f t+f (h-t) = w:= by
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    have h₁: R < t+N*h:= by linarith [hx.1, ht.1]
    have h₂: R < h-t+N*h:= by linarith [hx.2, ht.2]
    rw [← hp t, period, ray_cut hr hh h₁, ray_cut hr hh h₂]
  have h₁: R+k/2 < x+N*h:= by linarith [hx.1]
  have h₂: R+k/2 < h-x+N*h:= by linarith [hx.2]
  unfold period
  rw [ray_cut (hr.box hk) hh h₁, ray_cut (hr.box hk) hh h₂,
    box_sum hv, box_sum hv, ← add_div]
  have ht:= integral_comp_sub_left (a:= x-k/2) (b:= x+k/2) f h
  rw [show h-(x+k/2) = h-x-k/2 by ring, show h-(x-k/2) = h-x+k/2 by ring] at ht
  change ((∫ t in x-k/2..x+k/2, f t) +
    ∫ t in h-x-k/2..h-x+k/2, f t)/k = w
  rw [← ht, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((show Continuous (fun t => f (h-t)) from hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _),
    integral_congr (g:= fun _ => w) (fun t htt => hi t htt), intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp
  ring

lemma mass_of_period (hv: Continuous v) (hr: Radius v R) (he: ∀ x, v (-x) = v x)
    (hh: 0 < h) (hp: ∀ x, period h v x = 1/h): (∫ t, v t) = 1:= by
  have heq:= period_preserved hv hr hh hh hp 0
  rw [period_box hv hr he hh] at heq
  exact (div_left_inj' hh.ne').mp heq

lemma Balance.initial_mass {B: Base} (b: Balance B v) (hv: Continuous v) :
    (∫ x, v x) = 1 :=
  mass_of_period hv (R:= 7) b.support b.even (d_pos B) b.pd

lemma Shape.initial_continuous {B: Base} {κ δ:ℝ} (b: Shape B v κ) (hv: Continuous v)
    (hδ: 0 < δ) (hd: ∀ x, |x| ≤ 2 → δ ≤ v x) :
    B.Initial v (kernel B v) δ κ :=
  b.initial hv.measurable (hv.integrable_of_hasCompactSupport
    (Radius.compact (R:= 7) b.support)) (b.initial_mass hv) hδ hd

end P61.Base.Seed
end

-- SeedPeriodBell
section
open MeasureTheory intervalIntegral

namespace P61.Base.Seed

structure Bell (v:ℝ → ℝ) (R:ℝ): Prop where
  cont: Continuous v
  even: ∀ x, v (-x) = v x
  radius: Radius v R
  nn: ∀ x, 0 ≤ v x
  dec: ∀ x y, 0 ≤ x → x ≤ y → v y ≤ v x
  mass: (∫ x, v x) = 1

namespace Bell
variable {v:ℝ → ℝ} {R h:ℝ} (b: Bell v R)
include b

lemma abs_eq (x:ℝ): v |x| = v x:= by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, b.even]

lemma radial {x y:ℝ} (hxy: |x| ≤ |y|): v y ≤ v x:= by
  simpa only [b.abs_eq] using b.dec _ _ (abs_nonneg x) hxy

lemma box_dec (hh: 0 < h) (x y:ℝ) (hx: 0 ≤ x) (hy: x ≤ y) :
    box h v y ≤ box h v x:= by
  have hm: (∫ t in x..y, v (t+h/2)) ≤ (∫ t in x..y, v (t-h/2)) := by
    refine integral_mono_on hy
      ((show Continuous (fun t => v (t+h/2)) from
        b.cont.comp (continuous_id.add_const _)).intervalIntegrable _ _)
      ((show Continuous (fun t => v (t-h/2)) from
        b.cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _) ?_
    intro t ht
    apply b.radial
    rw [abs_of_nonneg (by linarith [ht.1]: 0 ≤ t+h/2)]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
  rw [integral_comp_add_right, integral_comp_sub_right] at hm
  apply div_le_div_of_nonneg_right _ hh.le
  have ha: (∫ t in x-h/2..x+h/2, v t)+(∫ t in x+h/2..y+h/2, v t) =
      (∫ t in x-h/2..y-h/2, v t)+∫ t in y-h/2..y+h/2, v t:= by
    rw [integral_add_adjacent_intervals (b.cont.intervalIntegrable _ _) (b.cont.intervalIntegrable _ _),
      integral_add_adjacent_intervals (b.cont.intervalIntegrable _ _) (b.cont.intervalIntegrable _ _)]
  linarith

lemma box_period (hh: 0 < h) (x:ℝ): period h (box h v) x = 1/h:= by
  rw [period_box b.cont b.radius b.even hh, b.mass]

lemma average (hh: 0 < h): Bell (box h v) (R+h/2) where
  cont:= box_continuous b.cont _
  even:= box_even b.even _
  radius:= b.radius.box hh
  nn:= box_nonneg b.nn hh
  dec:= b.box_dec hh
  mass:= mass_of_period (box_continuous b.cont _) (b.radius.box hh)
    (box_even b.even _) hh (b.box_period hh)

lemma box_le (hh: 0 < h) (x:ℝ): box h v x ≤ 1/h:= by
  unfold box
  rw [integral_of_le (by linarith)]
  apply div_le_div_of_nonneg_right _ hh.le
  rw [← b.mass]
  exact setIntegral_le_integral (b.cont.integrable_of_hasCompactSupport b.radius.compact)
    (Filter.Eventually.of_forall b.nn)

lemma half (hr: R < 1): box 1 v (1/2) = 1/2:= by
  have hm: (∫ t in (-1:ℝ)..1, v t) = 1:= by
    rw [integral_eq_integral_of_support_subset, b.mass]
    intro x hx
    obtain ⟨ha, hb⟩ := abs_le.mp (b.radius x hx)
    exact ⟨by linarith, by linarith⟩
  have hr' := integral_comp_neg (a:= 0) (b:= 1) v
  simp only [b.even, neg_zero] at hr'
  rw [← integral_add_adjacent_intervals (b.cont.intervalIntegrable (-1) 0)
    (b.cont.intervalIntegrable 0 1)] at hm
  unfold box
  norm_num
  linarith

lemma box_lower (hh: 0 < h) {x a z A:ℝ} (ha: x-h/2 ≤ a) (haz: a ≤ z)
    (hz: z ≤ x+h/2) (hb: ∀ u ∈ Set.Icc a z, A ≤ v u) :
    (z-a)*A/h ≤ box h v x:= by
  have hn: (∫ _ in a..z, A) ≤ ∫ u in a..z, v u :=
    integral_mono_on haz (continuous_const.intervalIntegrable _ _)
      (b.cont.intervalIntegrable _ _) hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hn
  apply div_le_div_of_nonneg_right _ hh.le
  exact hn.trans (integral_mono_interval ha haz hz
    (Filter.Eventually.of_forall b.nn) (b.cont.intervalIntegrable _ _))

lemma edge_lower (hh: 0 < h) {z ε A:ℝ} (ha: A ≤ v z) (hε: 0 ≤ ε)
    (he: ε ≤ z) (heh: ε ≤ h) :
    ε*A/h ≤ box h v (z+h/2-ε) := by
  have ht:= b.box_lower (x:= z+h/2-ε) hh (a:= z-ε) (z:= z) (A:= A)
    (by linarith) (by linarith) (by linarith)
    (fun t ht => ha.trans (b.dec _ _ (by linarith [ht.1]) ht.2))
  simpa only [sub_sub_cancel] using ht

lemma edge_upper (hh: 0 < h) {x u A:ℝ} (hu: R < u)
    (hl: 0 ≤ x-h/2) (hx: x-h/2 ≤ u) (hu' : u ≤ x+h/2)
    (ha: v (x-h/2) ≤ A) :
    box h v x ≤ (u-(x-h/2))*A/h:= by
  have hz: (∫ t in u..x+h/2, v t) = 0:= by
    rw [integral_congr (g:= fun _ => 0) ?_]
    · simp
    intro t ht
    rw [Set.uIcc_of_le hu'] at ht
    by_contra hn
    exact hu.not_ge (ht.1.trans ((le_abs_self _).trans (b.radius _ hn)))
  have ht: (∫ t in x-h/2..u, v t) ≤ ∫ _ in x-h/2..u, A :=
    integral_mono_on hx (b.cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun t ht => (b.dec _ _ hl ht.1).trans ha)
  rw [intervalIntegral.integral_const, smul_eq_mul] at ht
  unfold box
  rw [← integral_add_adjacent_intervals (b.cont.intervalIntegrable _ u)
    (b.cont.intervalIntegrable u _), hz, add_zero]
  exact div_le_div_of_nonneg_right ht hh.le

end Bell

end P61.Base.Seed
end

-- SeedPeriodTriple
namespace P61.Base.Seed

def core (B: Base):ℝ:= (1+d B+s B)/2
def inner (B: Base):ℝ:= core B+0.02
def outer (B: Base):ℝ:= core B+0.04

def seed (B: Base) (ψ:ℝ → ℝ):ℝ → ℝ:= box (s B) (box (d B) (box 1 ψ))

structure Bump (ψ:ℝ → ℝ): Prop extends Bell ψ 0.04 where
  pos: 0 < ψ 0.03

def floorVal (ψ:ℝ → ℝ):ℝ:= ψ 0.03/1000000000

lemma d_range (B: Base): 1.70 ≤ d B ∧ d B ≤ 1.72:= by
  unfold d
  constructor <;> linarith [B.hq₁, B.hq₂]

lemma s_range (B: Base): 2.38 ≤ s B ∧ s B ≤ 2.43:= by
  unfold s d
  rw [le_div_iff₀ B.q_pos, div_le_iff₀ B.q_pos]
  constructor <;> linarith [B.hq₁, B.hq₂]

lemma inner_min (B: Base): 2.51 ≤ inner B:= by
  unfold inner core
  linarith [(d_range B).1, (s_range B).1]

lemma outer_max (B: Base): outer B ≤ 2.606:= by
  have he:= qs B
  unfold outer core d
  unfold d at he
  apply le_of_mul_le_mul_left _ B.q_pos
  nlinarith [B.hq₁, B.hq₂]

lemma inner_le_outer (B: Base): inner B ≤ outer B:= by unfold inner outer; linarith

namespace Bump
variable {ψ:ℝ → ℝ} (b: Bump ψ)
include b

lemma floor_pos: 0 < floorVal ψ:= div_pos b.pos (by norm_num)

lemma one: Bell (box 1 ψ) 0.54:= by
  convert b.average (h:= 1) (by norm_num) using 1
  norm_num

lemma two (B: Base): Bell (box (d B) (box 1 ψ)) (0.54+d B/2) :=
  b.one.average (d_pos B)

lemma three (B: Base): Bell (seed B ψ) (outer B) := by
  unfold seed outer core
  convert (b.two B).average (s_pos B) using 1
  ring

lemma seed_period (B: Base) (x:ℝ): period 1 (seed B ψ) x = 1:= by
  have hp: ∀ y, period 1 (box 1 ψ) y = 1:= by
    intro y
    simpa using b.box_period (h:= 1) (by norm_num) y
  have hu:= period_preserved b.one.cont b.one.radius (by norm_num: (0:ℝ) < 1) (d_pos B) hp
  exact period_preserved (b.two B).cont (b.two B).radius (by norm_num: (0:ℝ) < 1)
    (s_pos B) hu x

lemma balance (B: Base): Balance B (seed B ψ) where
  even:= (b.three B).even
  support:= (b.three B).radius.mono (by linarith [outer_max B]: outer B ≤ 7)
  pd:= period_preserved (b.two B).cont (b.two B).radius (d_pos B) (s_pos B)
    (b.one.box_period (d_pos B))
  ps:= (b.two B).box_period (s_pos B)

lemma uniform (B: Base) {x:ℝ} (hx: |x| ≤ inner B): floorVal ψ ≤ seed B ψ x:= by
  have hd:= d_range B
  have hs:= s_range B
  have ha:= b.edge_lower (h:= 1) (by norm_num) (le_refl (ψ 0.03))
    (ε:= 0.003) (by norm_num) (by norm_num) (by norm_num)
  have ha' : ψ 0.03/1000 ≤ box 1 ψ 0.527:= by
    norm_num at ha
    linarith [b.pos]
  have hb:= b.one.edge_lower (d_pos B) ha'
    (ε:= 0.003) (by norm_num) (by norm_num) (by linarith [hd.1])
  have hb' : ψ 0.03/1000000 ≤ box (d B) (box 1 ψ) (0.527+d B/2-0.003) := by
    apply le_trans _ hb
    rw [le_div_iff₀ (d_pos B)]
    nlinarith [b.pos, hd.2]
  have hc:= (b.two B).edge_lower (s_pos B) hb'
    (ε:= 0.003) (by norm_num) (by linarith [hd.1]) (by linarith [hs.1])
  let z:= 0.527+d B/2-0.003+s B/2-0.003
  have hz: |x| ≤ |z| := by
    apply le_trans _ (le_abs_self _)
    unfold z
    unfold inner core at hx
    linarith
  apply le_trans _ ((b.three B).radial hz)
  apply le_trans _ hc
  unfold floorVal
  rw [le_div_iff₀ (s_pos B)]
  nlinarith [b.pos, hs.2]

lemma central (B: Base) {x:ℝ} (hx: |x| ≤ 1.76): 0.0167 ≤ seed B ψ x:= by
  have hd:= d_range B
  have hs:= s_range B
  have hf:= b.half (by norm_num)
  have hg: 0.12 ≤ box (d B) (box 1 ψ) 0.92:= by
    apply le_trans _ (b.one.box_lower (d_pos B) (a:= 0.08) (z:= 0.5)
      (A:= 1/2) (by linarith [hd.1]) (by norm_num) (by linarith [hd.1]) ?_)
    · rw [le_div_iff₀ (d_pos B)]
      linarith [hd.2]
    · intro t ht
      rw [← hf]
      exact b.one.dec _ _ (by linarith [ht.1]) (by linarith [ht.2])
  have hle: |x| ≤ |(1.76:ℝ)| := hx.trans (le_abs_self _)
  apply le_trans _ ((b.three B).radial hle)
  apply le_trans _ ((b.two B).box_lower (s_pos B) (a:= 0.58) (z:= 0.92) (A:= 0.12)
    (by linarith [hs.1]) (by norm_num) (by linarith [hs.1]) ?_)
  · rw [le_div_iff₀ (s_pos B)]
    linarith [hs.2]
  · intro t ht
    exact hg.trans ((b.two B).dec _ _ (by linarith [ht.1]) ht.2)

lemma edge (B: Base) {x:ℝ} (hx: s B ≤ x): seed B ψ x ≤ 0.0111:= by
  have hd:= d_range B
  have hs:= s_range B
  have hf: box 1 ψ (1.19-d B/2) ≤ 1:= by
    simpa using b.box_le (h:= 1) (by norm_num) (1.19-d B/2)
  have hg: box (d B) (box 1 ψ) 1.19 ≤ 0.125:= by
    apply le_trans (b.one.edge_upper (d_pos B) (u:= 0.541) (by norm_num)
      (by linarith [hd.2]) (by linarith [hd.1]) (by linarith [hd.1]) hf)
    rw [div_le_iff₀ (d_pos B)]
    linarith [hd.1, hd.2]
  apply le_trans ((b.three B).dec _ _ (s_pos B).le hx)
  have hgf: box (d B) (box 1 ψ) (s B-s B/2) ≤ 0.125 :=
    ((b.two B).dec 1.19 _ (by norm_num) (by linarith [hs.1])).trans hg
  apply le_trans ((b.two B).edge_upper (s_pos B) (u:= 1.401) (by linarith [hd.2])
    (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [hs.1]) hgf)
  rw [div_le_iff₀ (s_pos B)]
  linarith [hs.1]

end Bump

end P61.Base.Seed

-- SeedPeriodStable
namespace P61.Base.Seed

def tolerance (ψ:ℝ → ℝ):ℝ:= min (floorVal ψ/20) 0.000001

structure Perturb (B: Base) (ψ u:ℝ → ℝ): Prop where
  cont: Continuous u
  even: ∀ x, u (-x) = u x
  radius: Radius u (inner B)
  pd: ∀ x, period (d B) u x = 0
  ps: ∀ x, period (s B) u x = 0
  size: ∀ x, |u x| ≤ tolerance ψ

variable {B: Base} {ψ u v:ℝ → ℝ}

lemma tolerance_pos (b: Bump ψ): 0 < tolerance ψ :=
  lt_min (div_pos b.floor_pos (by norm_num)) (by norm_num)

lemma period_add (hv: Radius v 7) (hu: Radius u 7) {h:ℝ} (hh: 0 < h) (x:ℝ) :
    period h (v+u) x = period h v x+period h u x:= by
  have he (y:ℝ): ray h (v+u) y = ray h v y+ray h u y :=
    (summable_ray hv hh y).tsum_add (summable_ray hu hh y)
  unfold period
  rw [he, he]
  ring

lemma outside_zero {R:ℝ} (hr: Radius v R) {x:ℝ} (hx: R < x): v x = 0:= by
  by_contra he
  exact hx.not_ge ((le_abs_self _).trans (hr _ he))

lemma beyond (B: Base) {z:ℝ} (hz: 2.51 ≤ z): outer B < c B+B.q*z:= by
  unfold c
  nlinarith [B.hq₁, (d_range B).1, outer_max B]

namespace Perturb

variable (b: Bump ψ) (p: Perturb B ψ u)
include b p

lemma balance: Balance B (seed B ψ+u) := by
  have hv:= b.balance B
  have hu: Radius u 7:= p.radius.mono ((inner_le_outer B).trans (by linarith [outer_max B]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp only [Pi.add_apply, hv.even, p.even]
  · intro x hx
    by_contra hn
    exact hx (by simp [show seed B ψ x = 0 by by_contra h; exact hn (hv.support x h),
      show u x = 0 by by_contra h; exact hn (hu x h)])
  · intro x
    rw [period_add hv.support hu (d_pos B), hv.pd, p.pd, add_zero]
  · intro x
    rw [period_add hv.support hu (s_pos B), hv.ps, p.ps, add_zero]

lemma bound: Radius (seed B ψ+u) (outer B) := by
  intro x hx
  by_contra hn
  have ha: seed B ψ x = 0:= by by_contra h; exact hn ((b.three B).radius x h)
  have hu: u x = 0:= by by_contra h; exact hn ((p.radius x h).trans (inner_le_outer B))
  exact hx (by simp [ha, hu])

omit b in
lemma small (x:ℝ): |u x| ≤ floorVal ψ/20 ∧ |u x| ≤ 0.000001 :=
  le_min_iff.mp (p.size x)

lemma lower {x:ℝ} (hx: |x| ≤ inner B) :
    floorVal ψ/2 ≤ (seed B ψ+u) x:= by
  rw [Pi.add_apply]
  linarith [b.uniform B hx, (abs_le.mp (p.small x).1).1, b.floor_pos]

lemma nn (x:ℝ): 0 ≤ (seed B ψ+u) x:= by
  by_cases hx: |x| ≤ inner B
  · exact (div_nonneg b.floor_pos.le (by norm_num)).trans (lower b p hx)
  · have hu: u x = 0:= by by_contra he; exact hx (p.radius x he)
    rw [Pi.add_apply, hu, add_zero]
    exact (b.three B).nn _

lemma le_two (x:ℝ): (seed B ψ+u) x ≤ 2:= by
  have he: seed B ψ x ≤ 1/s B:= (b.two B).box_le (s_pos B) _
  have ha: 1/s B ≤ 1:= by rw [div_le_iff₀ (s_pos B)]; linarith [(s_range B).1]
  rw [Pi.add_apply]
  linarith [(abs_le.mp (p.small x).2).2]

lemma mid (z:ℝ) (hz: 0 ≤ z) (hz' : z ≤ 5/4) :
    0.0001*(seed B ψ+u) z+(seed B ψ+u) (z+s B) ≤
      B.q*(seed B ψ+u) (c B+B.q*z) := by
  have hx: |c B+B.q*z| ≤ 1.76:= by
    unfold c
    apply abs_le.mpr
    constructor <;> nlinarith [(d_range B).1, (d_range B).2, B.hq₁, B.hq₂]
  have ha: 0.016699 ≤ (seed B ψ+u) (c B+B.q*z) := by
    rw [Pi.add_apply]
    linarith [b.central B hx, (abs_le.mp (p.small (c B+B.q*z)).2).1]
  have hb: (seed B ψ+u) (z+s B) ≤ 0.011101:= by
    rw [Pi.add_apply]
    linarith [b.edge B (show s B ≤ z+s B by linarith), (abs_le.mp (p.small (z+s B)).2).2]
  nlinarith [B.hq₁, le_two b p z]

lemma lo (z:ℝ) (hz: 0 ≤ z) :
    (seed B ψ+u) (z+s B) ≤ B.q*(seed B ψ+u) (c B+B.q*z) := by
  rcases le_total z (5/4) with h|h
  · linarith [mid b p z hz h, nn b p z]
  · rw [outside_zero (bound b p) (by linarith [(s_range B).1, outer_max B]: outer B < z+s B)]
    exact mul_nonneg B.q_pos.le (nn b p _)

lemma hi (z:ℝ) (hz: 0 ≤ z) :
    B.q*(seed B ψ+u) (c B+B.q*z)+0.0001*(seed B ψ+u) z ≤
      (seed B ψ+u) z:= by
  rcases le_total z 2.51 with h|h
  · have hx: |z| ≤ inner B:= by rw [abs_of_nonneg hz]; exact h.trans (inner_min B)
    have hh: z ≤ c B+B.q*z:= by unfold c; nlinarith [(d_range B).1, B.hq₁]
    have hu:= mul_le_mul_of_nonneg_right B.hq₂ (nn b p (c B+B.q*z))
    have hd:= (b.three B).dec _ _ hz hh
    simp only [Pi.add_apply] at hu ⊢
    linarith [b.uniform B hx, b.floor_pos, (abs_le.mp (p.small z).1).1,
      (abs_le.mp (p.small (c B+B.q*z)).1).2]
  · rw [outside_zero (bound b p) (beyond B h), mul_zero, zero_add]
    linarith [nn b p z]

lemma shape: Shape B (seed B ψ+u) 0.0001 :=
  ⟨balance b p, nn b p, by norm_num, lo b p, mid b p, hi b p⟩

lemma initial :
    B.Initial (seed B ψ+u) (kernel B (seed B ψ+u)) (floorVal ψ/2) 0.0001 :=
  (shape b p).initial_continuous ((b.three B).cont.add p.cont)
    (div_pos b.floor_pos (by norm_num))
    (fun _ hx => lower b p (hx.trans (by linarith [inner_min B])))

end Perturb

lemma Bump.initial (b: Bump ψ) (B: Base) :
    B.Initial (seed B ψ) (kernel B (seed B ψ)) (floorVal ψ/2) 0.0001:= by
  have hz: Perturb B ψ 0:= by
    refine ⟨continuous_const, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact False.elim (hx rfl)
    · simp [period, ray]
    · simp [period, ray]
    · intro x
      simpa using (tolerance_pos b).le
  simpa using Perturb.initial b hz

end P61.Base.Seed

-- SeedPeriodSmooth
section
open MeasureTheory intervalIntegral
open scoped ContDiff

namespace P61.Base.Seed

def raw (ε x:ℝ):ℝ:= expNegInvGlue (ε+x)*expNegInvGlue (ε-x)
def bump (ε x:ℝ):ℝ:= raw ε x/∫ t, raw ε t

variable {ε:ℝ}

lemma raw_smooth (ε:ℝ): ContDiff ℝ ∞ (raw ε) :=
  (expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma raw_radius (ε:ℝ): Radius (raw ε) ε:= by
  intro x hx
  apply abs_le.mpr
  constructor
  · by_contra! h
    exact hx (by rw [raw, expNegInvGlue.zero_of_nonpos (by linarith: ε+x ≤ 0), zero_mul])
  · by_contra! h
    exact hx (by rw [raw, expNegInvGlue.zero_of_nonpos (by linarith: ε-x ≤ 0), mul_zero])

lemma raw_nn (ε x:ℝ): 0 ≤ raw ε x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma raw_pos {x:ℝ} (hx: |x| < ε): 0 < raw ε x:= by
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  exact mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))

lemma raw_integral (hε: 0 < ε): 0 < ∫ t, raw ε t :=
  (raw_smooth ε).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (raw_radius ε).compact (raw_nn ε) (raw_pos (x:= 0) (by simpa using hε)).ne'

lemma raw_dec (hε: 0 < ε) (x y:ℝ) (hx: 0 ≤ x) (hy: x ≤ y) :
    raw ε y ≤ raw ε x:= by
  by_cases h: ε ≤ y
  · rw [raw, expNegInvGlue.zero_of_nonpos (by linarith: ε-y ≤ 0), mul_zero]
    exact raw_nn _ _
  have h₁: 0 < ε+y:= by linarith
  have h₂: 0 < ε-y:= by linarith
  have h₃: 0 < ε+x:= by linarith
  have h₄: 0 < ε-x:= by linarith
  simp only [raw, expNegInvGlue, h₁.not_ge, h₂.not_ge, h₃.not_ge, h₄.not_ge, ite_false,
    ← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg hε.le (show 0 ≤ y^2-x^2 by nlinarith)]

lemma bump_smooth (ε:ℝ): ContDiff ℝ ∞ (bump ε) := (raw_smooth ε).div_const _

lemma bump_bell (hε: 0 < ε): Bell (bump ε) ε where
  cont:= (bump_smooth ε).continuous
  even x:= by
    unfold bump raw
    rw [← sub_eq_add_neg, sub_neg_eq_add, mul_comm (expNegInvGlue (ε-x))]
  radius x hx:= raw_radius _ x (fun hz => hx (by rw [bump, hz, zero_div]))
  nn x:= div_nonneg (raw_nn _ _) (raw_integral hε).le
  dec x y hx hy:= div_le_div_of_nonneg_right (raw_dec hε x y hx hy) (raw_integral hε).le
  mass:= by
    unfold bump
    rw [MeasureTheory.integral_div, div_self (raw_integral hε).ne']

lemma bump_four: Bump (bump 0.04) :=
  ⟨bump_bell (by norm_num), div_pos (raw_pos (by norm_num)) (raw_integral (by norm_num))⟩

lemma box_smooth {v:ℝ → ℝ} (hv: ContDiff ℝ ∞ v) (h:ℝ) :
    ContDiff ℝ ∞ (box h v) := by
  let F (x:ℝ) := ∫ t in 0..x, v t
  have hf (x:ℝ): HasDerivAt F (v x) x :=
    integral_hasDerivAt_right (hv.continuous.intervalIntegrable 0 x)
      hv.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuous.continuousAt
  have hd: ContDiff ℝ ∞ F:= by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (hf x).differentiableAt, ?_⟩
    rwa [show deriv F = v from funext (fun x => (hf x).deriv)]
  have he: box h v = fun x => (F (x+h/2)-F (x-h/2))/h:= by
    funext x
    unfold F box
    rw [integral_interval_sub_left (hv.continuous.intervalIntegrable _ _)
      (hv.continuous.intervalIntegrable _ _)]
  rw [he]
  exact ((hd.comp (contDiff_id.add contDiff_const)).sub
    (hd.comp (contDiff_id.sub contDiff_const))).div_const _

def cutoff:ℝ → ℝ:= box 1 (bump 0.02)

lemma cutoff_spec :
    ContDiff ℝ ∞ cutoff ∧ Bell cutoff 0.52 ∧ (∀ x, period 1 cutoff x = 1) := by
  have hb:= bump_bell (by norm_num: (0:ℝ) < 0.02)
  refine ⟨box_smooth (bump_smooth _) _, ?_, ?_⟩
  · unfold cutoff
    convert hb.average (h:= 1) (by norm_num) using 1
    norm_num
  · intro x
    simpa [cutoff] using hb.box_period (h:= 1) (by norm_num) x

lemma seed_smooth (B: Base): ContDiff ℝ ∞ (seed B (bump 0.04)) :=
  box_smooth (box_smooth (box_smooth (bump_smooth _) _) _) _

lemma concrete_initial (B: Base) :
    B.Initial (seed B (bump 0.04)) (kernel B (seed B (bump 0.04)))
      (floorVal (bump 0.04)/2) 0.0001 :=
  bump_four.initial B

lemma concrete_perturbed {B: Base} {u:ℝ → ℝ} (hu: Perturb B (bump 0.04) u) :
    B.Initial (seed B (bump 0.04)+u) (kernel B (seed B (bump 0.04)+u))
      (floorVal (bump 0.04)/2) 0.0001 :=
  Perturb.initial bump_four hu

end P61.Base.Seed
end

-- SeedPeriodKernel
section
open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed

variable {B: Base} {v ψ u:ℝ → ℝ}

def centralFlow (B: Base) (v:ℝ → ℝ) (x:ℝ):ℝ :=
  B.q*(∑ n ∈ range 3, v (c B-B.q*x+n*d B)) -
    ∑ n ∈ range 3, v (s B-x+n*s B)

lemma flow_central (hr: Radius v (outer B)) {x:ℝ} (hx: |x| ≤ 3) :
    flow B v x = centralFlow B v x:= by
  have h₁: outer B < c B-B.q*x+(↑(3:ℕ):ℝ)*d B:= by
    unfold c
    norm_num
    nlinarith [B.hq₂, B.q_pos, (abs_le.mp hx).2, (d_range B).1, outer_max B]
  have h₂: outer B < s B-x+(↑(3:ℕ):ℝ)*s B:= by
    norm_num
    linarith [(abs_le.mp hx).2, (s_range B).1, outer_max B]
  rw [flow, ray_cut hr (d_pos B) h₁, ray_cut hr (s_pos B) h₂]
  rfl

lemma centralFlow_smooth (B: Base) (hv: ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (centralFlow B v) := by
  unfold centralFlow
  apply ContDiff.sub
  · apply ContDiff.mul contDiff_const
    apply ContDiff.sum
    intro n _
    exact hv.comp ((contDiff_const.sub (contDiff_const.mul contDiff_id)).add contDiff_const)
  · apply ContDiff.sum
    intro n _
    exact hv.comp ((contDiff_const.sub contDiff_id).add contDiff_const)

lemma negative_end (hr: Radius v (outer B)) {x:ℝ} (hx: 2.51 ≤ x) :
    flow B v (-x) = 0:= by
  have hd: outer B < c B-B.q*(-x)+(↑(0:ℕ):ℝ)*d B:= by
    simpa using beyond B hx
  have hs: outer B < s B-(-x)+(↑(0:ℕ):ℝ)*s B:= by
    norm_num
    linarith [(s_range B).1, outer_max B]
  rw [flow, ray_cut hr (d_pos B) hd, ray_cut hr (s_pos B) hs]
  simp

lemma prob_left (hr: Radius v (outer B)) {x:ℝ} (hx: x ≤ -2.51) :
    prob B v x = 0:= by
  have hf: flow B v x = 0:= by
    simpa using negative_end hr (x:= -x) (by linarith)
  simp [prob, hf, show x < 0 by linarith]

lemma prob_right (b: Balance B v) (hr: Radius v (outer B)) {x:ℝ} (hx: 2.51 ≤ x) :
    prob B v x = 1:= by
  have hf:= b.split x
  rw [negative_end hr hx, add_zero] at hf
  unfold prob
  split_ifs with h hx'
  · linarith
  · rfl
  · rw [hf, div_self h]

lemma prob_reflect (b: Balance B v) (h: v 0 ≠ 0) (x:ℝ) :
    prob B v (-x) = 1-prob B v x:= by
  unfold prob
  rw [b.even]
  by_cases hx: v x = 0
  · have hn: x ≠ 0:= by rintro rfl; exact h hx
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp [hx, hl, show ¬ -x < 0 by linarith]
    · simp [hx, hl.not_gt, neg_lt_zero.mpr hl]
  rw [if_neg hx, if_neg hx, eq_sub_iff_add_eq, ← add_div, add_comm, b.split, div_self hx]

lemma prob_smooth (b: Balance B v) (hr: Radius v (outer B)) (hv: ContDiff ℝ ∞ v)
    (hp: ∀ x, |x| ≤ 2.51 → 0 < v x): ContDiff ℝ ∞ (prob B v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h: |x| ≤ 2.51
  · have hx:= (hp x h).ne'
    have hs:= (centralFlow_smooth B hv).contDiffAt.div hv.contDiffAt hx
    apply hs.congr_of_eventuallyEq
    have ha: ∀ᶠ y in 𝓝 x, |y| < 3 :=
      (continuous_abs.continuousAt (Iio_mem_nhds (show |x| < 3 by linarith)))
    filter_upwards [ha, hv.continuous.continuousAt.eventually_ne hx] with y hy hne
    rw [prob, if_neg hne, flow_central hr hy.le]
    rfl
  · rw [abs_le, not_and_or, not_le, not_le] at h
    rcases h with h|h
    · apply (contDiffAt_const (c:= (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      exact prob_left hr (le_of_lt hy)
    · apply (contDiffAt_const (c:= (1:ℝ))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact prob_right b hr (le_of_lt hy)

lemma kernel_smooth (b: Balance B v) (hr: Radius v (outer B)) (hv: ContDiff ℝ ∞ v)
    (hp: ∀ x, |x| ≤ 2.51 → 0 < v x) (a: Bool): ContDiff ℝ ∞ (kernel B v a) := by
  cases a
  · exact contDiff_const.sub (prob_smooth b hr hv hp)
  · exact prob_smooth b hr hv hp

lemma unperturbed_smooth (B: Base) (a: Bool) :
    ContDiff ℝ ∞ (kernel B (seed B (bump 0.04)) a) :=
  kernel_smooth (bump_four.balance B) (bump_four.three B).radius (seed_smooth B)
    (fun _ hx => bump_four.floor_pos.trans_le (bump_four.uniform B (hx.trans (inner_min B)))) a

lemma perturbed_smooth (p: Perturb B (bump 0.04) u) (hu: ContDiff ℝ ∞ u) (a: Bool) :
    ContDiff ℝ ∞ (kernel B (seed B (bump 0.04)+u) a) :=
  kernel_smooth (Perturb.balance bump_four p) (Perturb.bound bump_four p)
    ((seed_smooth B).add hu) (fun _ hx =>
      (half_pos bump_four.floor_pos).trans_le (Perturb.lower bump_four p (hx.trans (inner_min B)))) a

end P61.Base.Seed
end

-- SeedPeriodLift
section
open scoped ContDiff

namespace P61.Base.Seed

def mirror (v:ℝ → ℝ) (x:ℝ):ℝ:= v (-x)

def symmPart (v:ℝ → ℝ) (x:ℝ):ℝ:= (v x+v (-x))/2

def diff (t:ℝ) (v:ℝ → ℝ) (x:ℝ):ℝ:= v (x-t/2)-v (x+t/2)

def fullPeriod (h:ℝ) (v:ℝ → ℝ) (x:ℝ):ℝ :=
  ray h v x+ray h (mirror v) (h-x)

def lift (B: Base) (g:ℝ → ℝ):ℝ → ℝ :=
  symmPart (diff (d B) (diff (s B) (cutoff*g)))

variable {h t r:ℝ} {v g:ℝ → ℝ} {B: Base}

lemma Radius.mirror (hv: Radius v r): Radius (mirror v) r:= by
  intro x hx
  simpa using hv (-x) hx

lemma Radius.symmPart (hv: Radius v r): Radius (symmPart v) r:= by
  intro x hx
  by_contra hn
  have ha: v x = 0:= by by_contra he; exact hn (hv x he)
  have hb: v (-x) = 0:= by by_contra he; exact hn (hv.mirror x he)
  exact hx (by simp [Seed.symmPart, ha, hb])

lemma Radius.diff (hv: Radius v r) (ht: 0 < t): Radius (diff t v) (r+t/2) := by
  intro x hx
  by_cases he: v (x-t/2) = 0
  · have hn: v (x+t/2) ≠ 0:= by
      intro hn
      exact hx (by simp [Seed.diff, he, hn])
    obtain ⟨ha, hb⟩ := abs_le.mp (hv _ hn)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨ha, hb⟩ := abs_le.mp (hv _ he)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma fullPeriod_periodic (hv: Radius v 7) (hh: 0 < h) :
    Function.Periodic (fullPeriod h v) h:= by
  intro x
  unfold fullPeriod
  rw [show h-(x+h) = -x by ring, ray_step hv hh x,
    ray_step hv.mirror hh (-x), show -x+h = h-x by ring]
  simp only [mirror, neg_neg]
  ring

lemma fullPeriod_symm (hv: Radius v 7) (hh: 0 < h) :
    period h (symmPart v) = symmPart (fullPeriod h v) := by
  have hr (x:ℝ): ray h (symmPart v) x = (ray h v x+ray h (mirror v) x)/2:= by
    unfold ray symmPart
    rw [tsum_div_const]
    congr 1
    exact (summable_ray hv hh x).tsum_add (summable_ray hv.mirror hh x)
  funext x
  rw [period, hr, hr, symmPart, ← (fullPeriod_periodic hv hh).sub_eq' (x:= x)]
  unfold fullPeriod
  rw [sub_sub_cancel]
  ring

lemma fullPeriod_diff (hv: Radius v 7) (hh: 0 < h) (t:ℝ) :
    fullPeriod h (diff t v) = diff t (fullPeriod h v) := by
  have ha (x:ℝ): ray h (diff t v) x = ray h v (x-t/2)-ray h v (x+t/2) := by
    unfold ray
    rw [← (summable_ray hv hh _).tsum_sub (summable_ray hv hh _)]
    apply tsum_congr
    intro n
    unfold diff
    ring_nf
  have hb (x:ℝ): ray h (mirror (diff t v)) x =
      ray h (mirror v) (x+t/2)-ray h (mirror v) (x-t/2) := by
    unfold ray
    rw [← (summable_ray hv.mirror hh _).tsum_sub (summable_ray hv.mirror hh _)]
    apply tsum_congr
    intro n
    unfold mirror diff
    ring_nf
  funext x
  rw [fullPeriod, ha, hb, diff]
  unfold fullPeriod
  ring_nf

lemma fullPeriod_zero (hv: Radius v 7) (hh: 0 < h) :
    fullPeriod h (diff h v) = 0:= by
  funext x
  rw [fullPeriod_diff hv hh, diff, show x+h/2 = x-h/2+h by ring,
    fullPeriod_periodic hv hh (x-h/2), sub_self]
  rfl

lemma fullPeriod_cutoff (hg: Function.Periodic g 1) :
    fullPeriod 1 (cutoff*g) = g:= by
  funext x
  have ha: ray 1 (cutoff*g) x = ray 1 cutoff x*g x:= by
    unfold ray
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [Pi.mul_apply, hg.nat_mul n x]
  have hb: ray 1 (mirror (cutoff*g)) (1-x) = ray 1 cutoff (1-x)*g x:= by
    unfold ray
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [mirror, Pi.mul_apply, cutoff_spec.2.1.even,
      show -(1-x+(n:ℝ)*1) = x-1-n*1 by ring, (hg.nat_mul n).sub_eq, hg.sub_eq]
  rw [fullPeriod, ha, hb, ← add_mul, ← period, cutoff_spec.2.2, one_mul]

lemma cutoff_radius (g:ℝ → ℝ): Radius (cutoff*g) 0.52:= by
  intro x hx
  exact cutoff_spec.2.1.radius x (fun h => hx (by simp [h]))

lemma lift_radius (B: Base) (g:ℝ → ℝ): Radius (lift B g) (inner B) := by
  unfold lift inner core
  convert (((cutoff_radius g).diff (s_pos B)).diff (d_pos B)).symmPart using 1
  ring

lemma lift_even (B: Base) (g:ℝ → ℝ) (x:ℝ): lift B g (-x) = lift B g x:= by
  unfold lift symmPart
  rw [neg_neg, add_comm]

lemma lift_periods (B: Base) (g:ℝ → ℝ) :
    (∀ x, period (d B) (lift B g) x = 0) ∧ (∀ x, period (s B) (lift B g) x = 0) := by
  have hu: Radius (cutoff*g) 7:= (cutoff_radius g).mono (by norm_num)
  have hv: Radius (diff (s B) (cutoff*g)) 7 :=
    ((cutoff_radius g).diff (s_pos B)).mono (by linarith [(s_range B).2])
  have hw: Radius (diff (d B) (diff (s B) (cutoff*g))) 7 :=
    (((cutoff_radius g).diff (s_pos B)).diff (d_pos B)).mono
      (by linarith [(d_range B).2, (s_range B).2])
  constructor
  · intro x
    rw [lift, fullPeriod_symm hw (d_pos B), fullPeriod_zero hv (d_pos B)]
    simp [symmPart]
  · intro x
    rw [lift, fullPeriod_symm hw (s_pos B), fullPeriod_diff hv (s_pos B),
      fullPeriod_zero hu (s_pos B)]
    simp [symmPart, diff]

lemma lift_period_one (B: Base) (hg: Function.Periodic g 1) :
    period 1 (lift B g) = symmPart (diff (d B) (diff (s B) g)) := by
  have hu: Radius (cutoff*g) 7:= (cutoff_radius g).mono (by norm_num)
  have hv: Radius (diff (s B) (cutoff*g)) 7 :=
    ((cutoff_radius g).diff (s_pos B)).mono (by linarith [(s_range B).2])
  have hw: Radius (diff (d B) (diff (s B) (cutoff*g))) 7 :=
    (((cutoff_radius g).diff (s_pos B)).diff (d_pos B)).mono
      (by linarith [(d_range B).2, (s_range B).2])
  have hp: (0:ℝ) < 1:= by norm_num
  rw [lift, fullPeriod_symm hw hp, fullPeriod_diff hv hp, fullPeriod_diff hu hp,
    fullPeriod_cutoff hg]

lemma lift_smooth (B: Base) (hg: ContDiff ℝ ∞ g): ContDiff ℝ ∞ (lift B g) := by
  have hd {f:ℝ → ℝ} (t:ℝ) (hf: ContDiff ℝ ∞ f): ContDiff ℝ ∞ (diff t f) :=
    (hf.comp (contDiff_id.sub contDiff_const)).sub (hf.comp (contDiff_id.add contDiff_const))
  have hf:= hd (d B) (hd (s B) (cutoff_spec.1.mul hg))
  exact (hf.add (hf.comp contDiff_id.neg)).div_const _

lemma lift_size (B: Base) {A:ℝ} (hg: ∀ x, |g x| ≤ A) (x:ℝ): |lift B g x| ≤ 4*A:= by
  have hu (y:ℝ): |(cutoff*g) y| ≤ A:= by
    have h: cutoff y ≤ 1:= by
      simpa [cutoff] using (bump_bell (by norm_num: (0:ℝ) < 0.02)).box_le
        (h:= 1) (by norm_num) y
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg (cutoff_spec.2.1.nn y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (hg y)
  have hd {f:ℝ → ℝ} {a:ℝ} (t:ℝ) (hf: ∀ y, |f y| ≤ a) (y:ℝ) :
      |diff t f y| ≤ a+a :=
    (abs_sub _ _).trans (add_le_add (hf _) (hf _))
  have hf:= hd (d B) (hd (s B) hu)
  unfold lift symmPart
  rw [abs_div, abs_of_pos (by norm_num: (0:ℝ) < 2), div_le_iff₀ (by norm_num: (0:ℝ) < 2)]
  apply (abs_add_le _ _).trans
  linarith [hf x, hf (-x)]

lemma lift_perturb (B: Base) (hg: ContDiff ℝ ∞ g) (hs: ∀ x, |g x| ≤ tolerance (bump 0.04)/4) :
    Perturb B (bump 0.04) (lift B g) where
  cont:= (lift_smooth B hg).continuous
  even:= lift_even B g
  radius:= lift_radius B g
  pd:= (lift_periods B g).1
  ps:= (lift_periods B g).2
  size x:= (lift_size B hs x).trans (by linarith)

lemma lift_initial (B: Base) (hg: ContDiff ℝ ∞ g) (hs: ∀ x, |g x| ≤ tolerance (bump 0.04)/4) :
    B.Initial (seed B (bump 0.04)+lift B g) (kernel B (seed B (bump 0.04)+lift B g))
      (floorVal (bump 0.04)/2) 0.0001 :=
  concrete_perturbed (lift_perturb B hg hs)

end P61.Base.Seed
end

-- SeedStartPeriod
section
open MeasureTheory intervalIntegral Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed

variable {v:ℝ → ℝ}

lemma period_periodic (hr: Radius v 7) (he: ∀ x, v (-x) = v x) :
    Function.Periodic (period 1 v) 1:= by
  have hm: mirror v = v:= funext he
  have hp:= fullPeriod_periodic hr (by norm_num: (0:ℝ) < 1)
  unfold fullPeriod at hp
  rw [hm] at hp
  exact hp

lemma period_even (hr: Radius v 7) (he: ∀ x, v (-x) = v x) (x:ℝ) :
    period 1 v (-x) = period 1 v x:= by
  rw [← (period_periodic hr he).sub_eq' (x:= x)]
  unfold period
  rw [sub_sub_cancel, add_comm]

lemma ray_smooth (hr: Radius v 7) (hv: ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (ray 1 v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (7-x)
  have hc: ContDiff ℝ ∞ (fun y:ℝ => ∑ n ∈ range N, v (y+n*1)) := by
    apply ContDiff.sum
    intro n _
    exact hv.comp (contDiff_id.add contDiff_const)
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show 7-(N:ℝ) < x by linarith)] with y hy
  exact ray_cut hr (by norm_num: (0:ℝ) < 1) (by linarith: 7 < y+N*1)

lemma period_smooth (hr: Radius v 7) (hv: ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (period 1 v) :=
  (ray_smooth hr hv).add ((ray_smooth hr hv).comp (contDiff_const.sub contDiff_id))

lemma period_finite (hr: Radius v 7) {x:ℝ} (hx: x ∈ Set.Icc (0:ℝ) 1) :
    period 1 v x = (∑ n ∈ range 8, v (x+n*1))+∑ n ∈ range 8, v (1-x+n*1) := by
  have hh: (0:ℝ) < 1:= by norm_num
  rw [period, ray_cut hr hh (N:= 8) (by norm_num; linarith [hx.1]),
    ray_cut hr hh (N:= 8) (by norm_num; linarith [hx.2])]

lemma period_integral (hr: Radius v 7) (he: ∀ x, v (-x) = v x) (hv: Continuous v) :
    (∫ t in (0:ℝ)..1, period 1 v t) = ∫ t, v t:= by
  let f:= fun t:ℝ => ∑ n ∈ range 8, v (t+n*1)
  have hc: Continuous f :=
    continuous_finsetSum _ (fun _ _ => hv.comp (continuous_id.add_const _))
  have hc' : Continuous (fun t => f (1-t)) := hc.comp (continuous_const.sub continuous_id)
  have hh: (0:ℝ) < 1:= by norm_num
  have ha: (∫ t in (0:ℝ)..1, period 1 v t) = (∫ t in (0:ℝ)..1, f t+f (1-t)) := by
    apply integral_congr
    rw [Set.uIcc_of_le hh.le]
    exact fun _ ht => period_finite hr ht
  rw [ha, intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    integral_comp_sub_left, sub_self, sub_zero]
  have hp:= period_box hv hr he hh (1/2)
  rw [period, show (1:ℝ)-1/2 = 1/2 by norm_num, ray_cut (hr.box hh) hh (N:= 8) (by norm_num)] at hp
  have heq (n:ℕ): box 1 v (1/2+n*1) = ∫ t in (0:ℝ)..1, v (t+n*1) := by
    rw [integral_comp_add_right, box, div_one]
    ring_nf
  unfold f
  rw [intervalIntegral.integral_finsetSum (f:= fun n:ℕ => fun t => v (t+n*1))
    (fun _ _ => (hv.comp (continuous_id.add_const _)).intervalIntegrable _ _)]
  simpa only [heq, div_one] using hp

end P61.Base.Seed
end

-- SeedStartTwo
section
open MeasureTheory Finset
open scoped ContDiff

namespace P61.Base.Seed

def pair (B: Base) (v:ℝ → ℝ) (a b: Bool) (x:ℝ):ℝ :=
  v x*kernel B v a x*kernel B v b (B.advance a x)

def offset (B: Base) (a b: Bool):ℝ:= B.α⁻¹*(bit b-bit a)

def two (B: Base) (v:ℝ → ℝ) (x:ℝ):ℝ :=
  ∑ a: Bool, ∑ b: Bool, pair B v a b (x-offset B a b)

def twoError (B: Base) (v:ℝ → ℝ) (x:ℝ):ℝ:= period 1 (two B v) x-1

def gStar (B: Base):ℝ → ℝ:= twoError B (seed B (bump 0.04))

structure Prepared (B: Base) (v:ℝ → ℝ): Prop where
  initial: B.Initial v (kernel B v) (floorVal (bump 0.04)/2) 0.0001
  balance: Balance B v
  radius: Radius v (outer B)
  smooth: ContDiff ℝ ∞ v
  probSmooth: ∀ a, ContDiff ℝ ∞ (kernel B v a)

variable {B: Base} {v u:ℝ → ℝ}

lemma prepared_seed (B: Base): Prepared B (seed B (bump 0.04)) :=
  ⟨concrete_initial B, bump_four.balance B, (bump_four.three B).radius,
    seed_smooth B, unperturbed_smooth B⟩

lemma prepared_perturb (p: Perturb B (bump 0.04) u) (hu: ContDiff ℝ ∞ u) :
    Prepared B (seed B (bump 0.04)+u) :=
  ⟨concrete_perturbed p, Perturb.balance bump_four p, Perturb.bound bump_four p,
    (seed_smooth B).add hu, perturbed_smooth p hu⟩

lemma pair_path (B: Base) (v:ℝ → ℝ) (a b: Bool) (x:ℝ) :
    pair B v a b x = v x*(B.alternating v (kernel B v) 0).path [a,b] x:= by
  simp [pair, BlockKernel.path, alternating, mul_assoc]

lemma pair_marginal (B: Base) (v:ℝ → ℝ) (x:ℝ) :
    (∑ a: Bool, ∑ b: Bool, pair B v a b x) = v x:= by
  simp [pair, kernel]
  ring

lemma offset_bound (B: Base) (a b: Bool): |offset B a b| ≤ B.α⁻¹:= by
  unfold offset
  rw [abs_mul, abs_of_pos B.r_pos]
  apply mul_le_of_le_one_right B.r_pos.le
  cases a <;> cases b <;> norm_num [bit]

lemma offset_small (B: Base) (a b: Bool): |offset B a b| ≤ 0.01:= by
  apply (offset_bound B a b).trans
  rw [inv_le_comm₀ B.alpha_pos (by norm_num: (0:ℝ) < 0.01)]
  norm_num
  exact B.alpha_ge

lemma advance_neg (B: Base) (a: Bool) (x:ℝ) :
    B.advance a (-x) = -B.advance (!a) x:= by
  cases a <;> norm_num [advance, bit] <;> ring

namespace Prepared

variable (p: Prepared B v)
include p

lemma nonzero: v 0 ≠ 0 :=
  (p.initial.δpos.trans_le (p.initial.v_lower _ (by norm_num: |(0:ℝ)| ≤ 2))).ne'

lemma kernel_neg (a: Bool) (x:ℝ): kernel B v a (-x) = kernel B v (!a) x:= by
  cases a <;> simp [kernel, prob_reflect p.balance p.nonzero]

lemma pair_neg (a b: Bool) (x:ℝ): pair B v a b (-x) = pair B v (!a) (!b) x:= by
  rw [pair, p.balance.even, p.kernel_neg, advance_neg, p.kernel_neg, pair]

lemma pair_smooth (a b: Bool): ContDiff ℝ ∞ (pair B v a b) := by
  have ha: ContDiff ℝ ∞ (B.advance a) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact (p.smooth.mul (p.probSmooth a)).mul ((p.probSmooth b).comp ha)

lemma pair_radius (a b: Bool): Radius (pair B v a b) (outer B) := by
  intro x hx
  exact p.radius x (fun h => hx (by simp [pair, h]))

lemma pair_shift_radius (a b: Bool) :
    Radius (fun x => pair B v a b (x-offset B a b)) 3:= by
  intro x hx
  have he:= p.pair_radius a b (x-offset B a b) hx
  have ha:= abs_add_le (x-offset B a b) (offset B a b)
  rw [sub_add_cancel] at ha
  linarith [outer_max B, offset_small B a b]

lemma two_radius: Radius (two B v) 3:= by
  intro x hx
  by_contra h
  have he (a b: Bool): pair B v a b (x-offset B a b) = 0 :=
    Classical.byContradiction fun hn => h (p.pair_shift_radius a b x hn)
  exact hx (by simp [two, he])

lemma two_nonneg (x:ℝ): 0 ≤ two B v x:= by
  apply sum_nonneg
  intro a _
  exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (p.initial.density _)
    (p.initial.nonneg _ _)) (p.initial.nonneg _ _)

lemma two_even (x:ℝ): two B v (-x) = two B v x:= by
  have he (a b: Bool) :
      pair B v a b (-x-offset B a b) =
      pair B v (!a) (!b) (x-offset B (!a) (!b)) := by
    rw [show -x-offset B a b = -(x-offset B (!a) (!b)) by
      cases a <;> cases b <;> norm_num [offset, bit] <;> ring, p.pair_neg]
  simp only [two, Fintype.sum_bool, he, Bool.not_false, Bool.not_true]
  ring

lemma two_smooth: ContDiff ℝ ∞ (two B v) := by
  apply ContDiff.sum
  intro a _
  apply ContDiff.sum
  intro b _
  exact (p.pair_smooth a b).comp (contDiff_id.sub contDiff_const)

lemma two_mass: (∫ x, two B v x) = 1:= by
  have hi (a b: Bool): Integrable (pair B v a b) :=
    (p.pair_smooth a b).continuous.integrable_of_hasCompactSupport (p.pair_radius a b).compact
  have hs (a b: Bool): Integrable (fun x => pair B v a b (x-offset B a b)) :=
    (show Continuous (fun x => pair B v a b (x-offset B a b)) from
      (p.pair_smooth a b).continuous.comp (continuous_id.sub continuous_const))
      |>.integrable_of_hasCompactSupport (p.pair_shift_radius a b).compact
  calc
    _ = ∑ a: Bool, ∑ b: Bool, ∫ x, pair B v a b x:= by
      unfold two
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hs a b))]
      apply sum_congr rfl
      intro a _
      rw [integral_finsetSum _ (fun b _ => hs a b)]
      exact sum_congr rfl fun b _ => integral_sub_right_eq_self _ _
    _ = ∫ x, ∑ a: Bool, ∑ b: Bool, pair B v a b x:= by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
      exact sum_congr rfl fun a _ => (integral_finsetSum _ (fun b _ => hi a b)).symm
    _ = 1:= by simp only [pair_marginal, p.initial.mass]

lemma twoError_spec :
    Function.Periodic (twoError B v) 1 ∧
      (∀ x, twoError B v (-x) = twoError B v x) ∧
      (∫ x in (0:ℝ)..1, twoError B v x) = 0 ∧ ContDiff ℝ ∞ (twoError B v) := by
  have hr: Radius (two B v) 7:= p.two_radius.mono (by norm_num)
  have hs:= period_smooth hr p.two_smooth
  refine ⟨fun x => ?_, fun x => ?_, ?_, hs.sub contDiff_const⟩
  · rw [twoError, twoError, period_periodic hr p.two_even x]
  · rw [twoError, twoError, period_even hr p.two_even]
  · unfold twoError
    rw [intervalIntegral.integral_sub (hs.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), period_integral hr p.two_even p.two_smooth.continuous,
      p.two_mass, intervalIntegral.integral_const]
    norm_num

end Prepared

lemma gStar_spec (B: Base) :
    Function.Periodic (gStar B) 1 ∧ (∀ x, gStar B (-x) = gStar B x) ∧
      (∫ x in (0:ℝ)..1, gStar B x) = 0 ∧ ContDiff ℝ ∞ (gStar B) :=
  (prepared_seed B).twoError_spec

end P61.Base.Seed
end

-- SeedStartDiff
namespace P61.Base.Seed

open scoped ContDiff

variable {B: Base} {v w f g:ℝ → ℝ}

def move (B: Base) (f:ℝ → ℝ) (x:ℝ):ℝ:= f (x-B.α⁻¹)-f x
def drift (B: Base) (f:ℝ → ℝ) (x:ℝ):ℝ:= move B f x+move B f (-x)
def defect (B: Base) (v:ℝ → ℝ):ℝ → ℝ:= period 1 (two B v)-period 1 v

lemma Radius.sub {R:ℝ} (hv: Radius v R) (hw: Radius w R): Radius (v-w) R:= by
  intro x hx
  by_contra hn
  have ha: v x = 0:= by by_contra he; exact hn (hv x he)
  have hb: w x = 0:= by by_contra he; exact hn (hw x he)
  exact hx (by simp [ha, hb])

lemma period_sub (hv: Radius v 7) (hw: Radius w 7) (x:ℝ) :
    period 1 (v-w) x = period 1 v x-period 1 w x:= by
  have hr (y:ℝ): ray 1 (v-w) y = ray 1 v y-ray 1 w y :=
    (summable_ray hv (by norm_num) y).tsum_sub (summable_ray hw (by norm_num) y)
  unfold period
  rw [hr, hr]
  ring

lemma drift_even (B: Base) (f:ℝ → ℝ) (x:ℝ): drift B f (-x) = drift B f x:= by
  unfold drift
  rw [neg_neg, add_comm]

lemma drift_sub (B: Base) (f g:ℝ → ℝ) :
    drift B (f-g) = drift B f-drift B g:= by
  funext x
  simp only [drift, move, Pi.sub_apply]
  ring

namespace Prepared

variable (p: Prepared B v)
include p

lemma two_sub: two B v-v = drift B (pair B v false true) := by
  funext x
  rw [Pi.sub_apply]
  have hm:= pair_marginal B v x
  have hr (y:ℝ): pair B v true false y = pair B v false true (-y) :=
    (p.pair_neg false true y).symm
  simp only [two, Fintype.sum_bool, offset, bit, Bool.false_eq_true, ite_false, ite_true,
    sub_self, mul_zero, sub_zero, mul_one, zero_sub, mul_neg, sub_neg_eq_add, add_zero, hr,
    drift, move] at hm ⊢
  rw [show -(x+B.α⁻¹) = -x-B.α⁻¹ by ring]
  linarith

lemma drift_radius: Radius (drift B (pair B v false true)) 3:= by
  rw [← p.two_sub]
  exact p.two_radius.sub (p.radius.mono (by linarith [outer_max B]))

lemma defect_eq: defect B v = period 1 (drift B (pair B v false true)) := by
  rw [← p.two_sub]
  funext x
  exact (period_sub (p.two_radius.mono (by norm_num)) p.balance.support x).symm

lemma defect_sub (q: Prepared B w) :
    defect B v-defect B w =
      period 1 (drift B (pair B v false true-pair B w false true)) := by
  rw [p.defect_eq, q.defect_eq, drift_sub]
  funext x
  exact (period_sub (p.drift_radius.mono (by norm_num))
    (q.drift_radius.mono (by norm_num)) x).symm

end Prepared

lemma gStar_eq (B: Base) :
    gStar B = period 1 (drift B (pair B (seed B (bump 0.04)) false true)) := by
  rw [← (prepared_seed B).defect_eq]
  funext x
  rw [defect, Pi.sub_apply, bump_four.seed_period]
  rfl

lemma lift_neg (B: Base) (g:ℝ → ℝ): lift B (-g) = -lift B g:= by
  funext x
  simp only [lift, symmPart, diff, Pi.neg_apply, Pi.mul_apply]
  ring

lemma prepared_corrected (B: Base) (hg: ContDiff ℝ ∞ g)
    (hs: ∀ x, |g x| ≤ tolerance (bump 0.04)/4) :
    Prepared B (seed B (bump 0.04)-lift B g) := by
  have hp:= lift_perturb (g:= -g) B hg.neg (fun x => by simpa using hs x)
  have hu:= prepared_perturb hp (lift_smooth B hg.neg)
  rw [lift_neg, ← sub_eq_add_neg] at hu
  exact hu

lemma corrected_error (B: Base) (hp: Function.Periodic g 1) :
    twoError B (seed B (bump 0.04)-lift B g) =
      gStar B-symmPart (diff (d B) (diff (s B) g)) +
        (defect B (seed B (bump 0.04)-lift B g)-defect B (seed B (bump 0.04))) := by
  have hr: Radius (lift B g) 7:= (lift_radius B g).mono
    ((inner_le_outer B).trans (by linarith [outer_max B]))
  funext x
  simp only [gStar, twoError, defect, Pi.sub_apply, Pi.add_apply]
  rw [period_sub (bump_four.balance B).support hr, lift_period_one B hp]
  ring

end P61.Base.Seed

-- SeedStartBounds
section
open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed

variable {B: Base} {v w f:ℝ → ℝ} {n:ℕ} {A:ℝ}

private lemma ray_deriv_le (hr: Radius f 3) (hf: ContDiff ℝ ∞ f)
    (h: ∀ y, |iteratedDeriv n f y| ≤ A) {x:ℝ} (hx: 0 ≤ x) :
    |iteratedDeriv n (ray 1 f) x| ≤ 4*A:= by
  have he: ray 1 f =ᶠ[𝓝 x] fun z => ∑ k ∈ range 4, f (z+k*1) := by
    filter_upwards [lt_mem_nhds (show -1 < x by linarith)] with z hz
    exact ray_cut hr (by norm_num: (0:ℝ) < 1) (N:= 4) (by norm_num; linarith)
  have hc (k:ℕ): ContDiff ℝ ∞ (fun z => f (z+k*1)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [he.iteratedDeriv_eq n,
    iteratedDeriv_fun_sum (f:= fun k:ℕ => fun z => f (z+k*1))
      (fun k _ => (hc k).contDiffAt.of_le (mod_cast le_top))]
  simp only [iteratedDeriv_comp_add_const]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_card_nsmul _ _ A (fun k _ => h _)).trans (by simp [nsmul_eq_mul])

lemma period_deriv_le (hr: Radius f 3) (he: ∀ x, f (-x) = f x)
    (hf: ContDiff ℝ ∞ f) (h: ∀ y, |iteratedDeriv n f y| ≤ A) (x:ℝ) :
    |iteratedDeriv n (period 1 f) x| ≤ 8*A:= by
  have hs: Radius f 7:= hr.mono (by norm_num)
  have hh:= period_periodic hs he
  have hz: (fun y => period 1 f (y-(⌊x⌋:ℝ))) = period 1 f:= by
    funext y
    simpa using (hh.int_mul ⌊x⌋).sub_eq y
  have hz' := congrArg (fun g => iteratedDeriv n g x) hz
  have heq: iteratedDeriv n (period 1 f) (Int.fract x) =
      iteratedDeriv n (period 1 f) x:= by
    simpa only [iteratedDeriv_comp_sub_const, Int.fract] using hz'
  have hc:= ray_smooth hs hf
  have hc' : ContDiff ℝ ∞ (fun y => ray 1 f (1-y)) :=
    hc.comp (contDiff_const.sub contDiff_id)
  rw [← heq]
  unfold period
  rw [iteratedDeriv_fun_add (hc.contDiffAt.of_le (mod_cast le_top))
    (hc'.contDiffAt.of_le (mod_cast le_top)), iteratedDeriv_comp_const_sub]
  apply (abs_add_le _ _).trans
  simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith [ray_deriv_le hr hf h (Int.fract_nonneg x),
    ray_deriv_le hr hf h (sub_nonneg.mpr (Int.fract_lt_one x).le)]

lemma move_smooth (B: Base) (hf: ContDiff ℝ ∞ f): ContDiff ℝ ∞ (move B f) :=
  (hf.comp (contDiff_id.sub contDiff_const)).sub hf

lemma drift_smooth (B: Base) (hf: ContDiff ℝ ∞ f): ContDiff ℝ ∞ (drift B f) :=
  (move_smooth B hf).add ((move_smooth B hf).comp contDiff_id.neg)

lemma move_deriv_le (B: Base) (hf: ContDiff ℝ ∞ f)
    (h: ∀ y, |iteratedDeriv (n+1) f y| ≤ A) (x:ℝ) :
    |iteratedDeriv n (move B f) x| ≤ A*B.α⁻¹:= by
  have hc: ContDiff ℝ ∞ (fun y => f (y-B.α⁻¹)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  unfold move
  rw [iteratedDeriv_fun_sub (hc.contDiffAt.of_le (mod_cast le_top))
    (hf.contDiffAt.of_le (mod_cast le_top)), iteratedDeriv_comp_sub_const]
  have hb (y:ℝ): ‖deriv (iteratedDeriv n f) y‖ ≤ A:= by
    simpa only [Real.norm_eq_abs, iteratedDeriv_succ] using h y
  have hm:= (convex_univ: Convex ℝ (Set.univ: Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (contDiff_infty.mp hf (n+1)).differentiable_iteratedDeriv n
      (Nat.cast_lt.mpr n.lt_succ_self) y)
    (fun y _ => hb y) (Set.mem_univ x) (Set.mem_univ (x-B.α⁻¹))
  simpa only [Real.norm_eq_abs, sub_right_comm x B.α⁻¹ x, sub_self, zero_sub, abs_neg,
    abs_of_pos B.r_pos] using hm

lemma drift_deriv_le (B: Base) (hf: ContDiff ℝ ∞ f)
    (h: ∀ y, |iteratedDeriv (n+1) f y| ≤ A) (x:ℝ) :
    |iteratedDeriv n (drift B f) x| ≤ 2*A*B.α⁻¹:= by
  have hc:= move_smooth B hf
  have hc' : ContDiff ℝ ∞ (fun y => move B f (-y)) := hc.comp contDiff_id.neg
  unfold drift
  rw [iteratedDeriv_fun_add (hc.contDiffAt.of_le (mod_cast le_top))
    (hc'.contDiffAt.of_le (mod_cast le_top)), iteratedDeriv_comp_neg]
  apply (abs_add_le _ _).trans
  simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith [move_deriv_le B hf h x, move_deriv_le B hf h (-x)]

lemma drift_period_bound (B: Base) (hr: Radius (drift B f) 3) (hf: ContDiff ℝ ∞ f)
    (h: ∀ y, |iteratedDeriv (n+1) f y| ≤ A) (x:ℝ) :
    |iteratedDeriv n (period 1 (drift B f)) x| ≤ 16*A*B.α⁻¹:= by
  apply (period_deriv_le hr (drift_even B f) (drift_smooth B hf) (drift_deriv_le B hf h) x).trans
  exact le_of_eq (by ring)

lemma gStar_deriv_le (B: Base)
    (h: ∀ y, |iteratedDeriv (n+1) (pair B (seed B (bump 0.04)) false true) y| ≤ A) (x:ℝ) :
    |iteratedDeriv n (gStar B) x| ≤ 16*A*B.α⁻¹:= by
  rw [gStar_eq]
  exact drift_period_bound B (prepared_seed B).drift_radius
    ((prepared_seed B).pair_smooth _ _) h x

lemma Prepared.defect_deriv_le (p: Prepared B v) (q: Prepared B w)
    (h: ∀ y, |iteratedDeriv (n+1) (pair B v false true-pair B w false true) y| ≤ A) (x:ℝ) :
    |iteratedDeriv n (defect B v-defect B w) x| ≤ 16*A*B.α⁻¹:= by
  rw [p.defect_sub q]
  have hc: ContDiff ℝ ∞ (pair B v false true-pair B w false true) :=
    (p.pair_smooth _ _).sub (q.pair_smooth _ _)
  apply drift_period_bound B _ hc h
  rw [drift_sub]
  exact p.drift_radius.sub q.drift_radius

end P61.Base.Seed
end

-- SeedStartSums
section
open Finset

namespace P61.Base.Seed

variable {B: Base} {v w f:ℝ → ℝ} {A H:ℝ}

private lemma square_le (n:ℕ): ((n:ℝ)+1)^2 ≤ 4^n:= by
  have he: (n:ℝ)+1 ≤ 2^n:= by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α:= ℝ) n]
  calc
    _ ≤ ((2:ℝ)^n)^2:= by gcongr
    _ = _:= by rw [← pow_mul, mul_comm n, pow_mul]; norm_num

private lemma half_sum (n:ℕ): (∑ i ∈ range n, (1/2:ℝ)^i) ≤ 2:= by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    linarith

lemma projected_sum_le (B: Base) (hA: 0 ≤ A) (hH: 0 < H)
    (hf: ∀ i x, |iteratedDeriv i f x| ≤
      16*(A*H^(i+1)*((i+1).factorial:ℝ)^2)*B.α⁻¹)
    (x:ℝ) (N:ℕ) :
    (∑ i ∈ range (N+1), |iteratedDeriv i f x| / ((8*H)^i*(i.factorial:ℝ)^2)) ≤
      32*H*A*B.α⁻¹:= by
  have hr:= B.r_pos
  have hc: 0 ≤ 16*H*A*B.α⁻¹:= by positivity
  calc
    _ ≤ ∑ i ∈ range (N+1), (16*H*A*B.α⁻¹)*(1/2)^i:= by
      apply sum_le_sum
      intro i _
      have hfact: 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
      apply (div_le_iff₀ (by positivity: 0 < (8*H)^i*(i.factorial:ℝ)^2)).mpr
      apply (hf i x).trans
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        mul_pow ((i:ℝ)+1), pow_succ, mul_pow (8:ℝ)]
      calc
        _ ≤ 16*(A*(H^i*H)*(4^i*(i.factorial:ℝ)^2))*B.α⁻¹:= by
          gcongr
          exact square_le i
        _ = _:= by
          have ht: (1/2:ℝ)^i*8^i = 4^i:= by rw [← mul_pow]; norm_num
          rw [← ht]
          ring
    _ ≤ 32*H*A*B.α⁻¹:= by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (half_sum (N+1)) hc).trans
      exact le_of_eq (by ring)

lemma gStar_sum_le (B: Base) (hA: 0 ≤ A) (hH: 0 < H)
    (h: ∀ i y, |iteratedDeriv i (pair B (seed B (bump 0.04)) false true) y| ≤
      A*H^i*(i.factorial:ℝ)^2)
    (x:ℝ) (N:ℕ) :
    (∑ i ∈ range (N+1), |iteratedDeriv i (gStar B) x| / ((8*H)^i*(i.factorial:ℝ)^2)) ≤
      32*H*A*B.α⁻¹ :=
  projected_sum_le B hA hH (fun i => gStar_deriv_le B (h (i+1))) x N

lemma Prepared.defect_sum_le (p: Prepared B v) (q: Prepared B w) (hA: 0 ≤ A) (hH: 0 < H)
    (h: ∀ i y, |iteratedDeriv i (pair B v false true-pair B w false true) y| ≤
      A*H^i*(i.factorial:ℝ)^2)
    (x:ℝ) (N:ℕ) :
    (∑ i ∈ range (N+1), |iteratedDeriv i (defect B v-defect B w) x| /
      ((8*H)^i*(i.factorial:ℝ)^2)) ≤ 32*H*A*B.α⁻¹ :=
  projected_sum_le B hA hH (fun i => p.defect_deriv_le q (h (i+1))) x N

end P61.Base.Seed
end

-- SeedStartComplex
section
open Finset
open scoped ContDiff

namespace P61.Base.Seed

variable {B: Base} {v w f:ℝ → ℝ} {A H:ℝ}

lemma ofReal_smooth_iff :
    ContDiff ℝ ∞ (fun x => (f x:ℂ)) ↔ ContDiff ℝ ∞ f:= by
  constructor
  · intro h
    exact Complex.reCLM.contDiff.comp h
  · intro h
    exact Complex.ofRealCLM.contDiff.comp h

lemma ofReal_deriv (hf: ContDiff ℝ ∞ f) (i:ℕ) :
    iteratedDeriv i (fun x => (f x:ℂ)) = fun x => Complex.ofReal (iteratedDeriv i f x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd:= (contDiff_infty.mp hf (i+1)).differentiable_iteratedDeriv i
      (Nat.cast_lt.mpr i.lt_succ_self) x
    exact hd.hasDerivAt.ofReal_comp.deriv

lemma ofReal_deriv_norm (hf: ContDiff ℝ ∞ f) (i:ℕ) (x:ℝ) :
    ‖iteratedDeriv i (fun y => (f y:ℂ)) x‖ = |iteratedDeriv i f x| := by
  rw [ofReal_deriv hf]
  simp

lemma ofReal_sum (hf: ContDiff ℝ ∞ f) (H x:ℝ) (N:ℕ) :
    (∑ i ∈ range (N+1), ‖iteratedDeriv i (fun y => (f y:ℂ)) x‖ /
      (H^i*(i.factorial:ℝ)^2)) =
    ∑ i ∈ range (N+1), |iteratedDeriv i f x| / (H^i*(i.factorial:ℝ)^2) := by
  simp only [ofReal_deriv_norm hf]

lemma gStar_complex_sum_le (B: Base) (hA: 0 ≤ A) (hH: 0 < H)
    (h: ∀ i y, ‖iteratedDeriv i (fun t =>
      (pair B (seed B (bump 0.04)) false true t:ℂ)) y‖ ≤ A*(H^i*(i.factorial:ℝ)^2))
    (x:ℝ) (N:ℕ) :
    (∑ i ∈ range (N+1), ‖iteratedDeriv i (fun y => (gStar B y:ℂ)) x‖ /
      ((8*H)^i*(i.factorial:ℝ)^2)) ≤ 32*H*A*B.α⁻¹:= by
  rw [ofReal_sum (gStar_spec B).2.2.2]
  apply gStar_sum_le B hA hH _ x N
  intro i y
  rw [← ofReal_deriv_norm ((prepared_seed B).pair_smooth false true)]
  rw [mul_assoc]
  exact h _ _

lemma Prepared.defect_smooth (p: Prepared B v): ContDiff ℝ ∞ (defect B v) :=
  (period_smooth (p.two_radius.mono (by norm_num)) p.two_smooth).sub
    (period_smooth p.balance.support p.smooth)

lemma Prepared.defect_complex_sum_le (p: Prepared B v) (q: Prepared B w)
    (hA: 0 ≤ A) (hH: 0 < H)
    (h: ∀ i y, ‖iteratedDeriv i (fun t => ((pair B v false true-pair B w false true) t:ℂ)) y‖ ≤
      A*(H^i*(i.factorial:ℝ)^2))
    (x:ℝ) (N:ℕ) :
    (∑ i ∈ range (N+1), ‖iteratedDeriv i (fun y => ((defect B v-defect B w) y:ℂ)) x‖ /
      ((8*H)^i*(i.factorial:ℝ)^2)) ≤ 32*H*A*B.α⁻¹:= by
  have hs: ContDiff ℝ ∞ (defect B v-defect B w) := p.defect_smooth.sub q.defect_smooth
  have ht: ContDiff ℝ ∞ (pair B v false true-pair B w false true) :=
    (p.pair_smooth _ _).sub (q.pair_smooth _ _)
  rw [ofReal_sum hs]
  apply p.defect_sum_le q hA hH _ x N
  intro i y
  rw [← ofReal_deriv_norm ht]
  rw [mul_assoc]
  exact h _ _

end P61.Base.Seed
end

-- SeedMoments27
section
open Finset MeasureTheory Filter Real
open scoped ContDiff Topology

namespace P61.Base.SeedDecay

variable {f:ℝ → ℂ} {H C T D a b z:ℝ}

private lemma wave_cont (z:ℝ): Continuous (fun x:ℝ => e (z*x)) := by
  unfold e
  fun_prop

private def slope (z:ℝ) := ((2*π*z:ℝ):ℂ)*Complex.I

private lemma wave_deriv (z x:ℝ) :
    HasDerivAt (fun y => e (z*y)) (e (z*x)*slope z) x:= by
  have h:= (((hasDerivAt_id' x).const_mul z).const_mul (2*π)).ofReal_comp
  unfold e slope
  simpa only [mul_one] using (h.mul_const Complex.I).cexp

private lemma norm_slope (z:ℝ): ‖slope z‖ = 2*π * |z| := by
  rw [slope, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity: 0 < 2*π)]

private lemma ibp_step (hs: ContDiff ℝ ∞ f) (n:ℕ)
    (he: iteratedDeriv n f b*e (z*b) = iteratedDeriv n f a*e (z*a)) :
    (∫ x in a..b, iteratedDeriv (n+1) f x*e (z*x)) =
    -((∫ x in a..b, iteratedDeriv n f x*e (z*x))*slope z) := by
  have hd (x:ℝ): HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x:= by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iff_iteratedDeriv.mp hs).2 n (ENat.natCast_lt_top n) x).hasDerivAt
  have hc (j:ℕ): Continuous (fun x => iteratedDeriv j f x*e (z*x)) :=
    (hs.continuous_iteratedDeriv j (mod_cast le_top)).mul (wave_cont z)
  have hh (x:ℝ): HasDerivAt (fun y => iteratedDeriv n f y*e (z*y))
      (iteratedDeriv (n+1) f x*e (z*x)+iteratedDeriv n f x*e (z*x)*slope z) x:= by
    rw [mul_assoc (iteratedDeriv n f x)]
    exact (hd x).mul (wave_deriv z x)
  have hc' : Continuous (fun x => iteratedDeriv n f x*e (z*x)*slope z) :=
    (hc n).mul (continuous_const (y:= slope z))
  have ht:= intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= a) (b:= b)
    (fun t _ => hh t) (((hc (n+1)).add hc').intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((hc (n+1)).intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _), intervalIntegral.integral_mul_const, he, sub_self] at ht
  exact eq_neg_of_add_eq_zero_left ht

lemma interval_moment_eq (hf: gevrey H f C) (a b z:ℝ)
    (he: ∀ n, iteratedDeriv n f b*e (z*b) = iteratedDeriv n f a*e (z*a)) (j:ℕ) :
    ‖∫ x in a..b, iteratedDeriv j f x*e (z*x)‖ =
      ‖∫ x in a..b, f x*e (z*x)‖ * (2*π * |z|)^j:= by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ibp_step hf.smooth j (he j), norm_neg, norm_mul, norm_slope, ih, pow_succ, mul_assoc]

lemma interval_moment (hf: gevrey H f C) (a b z:ℝ)
    (he: ∀ n, iteratedDeriv n f b*e (z*b) = iteratedDeriv n f a*e (z*a)) (n:ℕ) :
    ‖∫ x in a..b, f x*e (z*x)‖ * (2*π * |z|)^n ≤ |b-a| * C*gevreyWeight H n:= by
  rw [← interval_moment_eq hf a b z he n, mul_assoc, mul_comm |b-a|]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x _
  rw [norm_mul, norm_e, mul_one]
  exact hf.deriv_le x n

lemma line_moment (hf: gevrey H f C) {R:ℝ} (hR: 0 ≤ R)
    (hr: ∀ x, f x ≠ 0 → |x| ≤ R) (z:ℝ) (n:ℕ) :
    ‖∫ x, f x*e (z*x)‖ * (2*π * |z|)^n ≤ 2*(R+1)*C*gevreyWeight H n:= by
  have hz (x:ℝ) (hx: R < |x|) (j:ℕ): iteratedDeriv j f x = 0:= by
    have he: f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact by_contra fun h => (not_lt_of_ge (hr y h)) hy
    rw [he.iteratedDeriv_eq j]
    simp
  have hb: ∀ j, iteratedDeriv j f (R+1)*e (z*(R+1)) =
      iteratedDeriv j f (-(R+1))*e (z*(-(R+1))) := by
    intro j
    have hp: R < |R+1| := by rw [abs_of_pos (by positivity)]; linarith
    rw [hz _ hp, hz _ (by rw [abs_neg]; exact hp), zero_mul, zero_mul]
  have h:= interval_moment hf _ _ _ hb n
  rw [intervalIntegral.integral_eq_integral_of_support_subset,
    show |R+1 - -(R+1)| = 2*(R+1) by rw [abs_of_pos (by linarith)]; ring] at h
  · exact h
  · intro x hx
    have hx' : f x ≠ 0:= fun h => hx (by simp [h])
    obtain ⟨hl, hu⟩ := abs_le.mp (hr x hx')
    exact ⟨by linarith, by linarith⟩

lemma periodic_moment (hf: gevrey H f C) (hp: Function.Periodic f 1)
    (k:ℤ) (n:ℕ) :
    ‖∫ x in (0:ℝ)..1, f x*e (k*x)‖ * (2*π * |(k:ℝ)|)^n ≤ C*gevreyWeight H n:= by
  have he (j:ℕ): iteratedDeriv j f 1*e (k*1) = iteratedDeriv j f 0*e (k*0) := by
    have h:= iteratedDeriv_comp_add_const j f 1
    rw [show (fun t => f (t+1)) = f from funext hp] at h
    have h' := congrFun h 0
    simp only [zero_add] at h'
    rw [← h', mul_one, mul_zero, e_int, show e 0 = 1 by simp [e]]
  simpa only [sub_zero, abs_one, one_mul] using interval_moment hf _ _ _ he n

private lemma wave_zero {k:ℤ} (hk: k ≠ 0) :
    (∫ x in (0:ℝ)..1, e (k*x)) = 0:= by
  have h:= intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= 0) (b:= 1)
    (fun t _ => wave_deriv k t)
    (((wave_cont k).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, mul_one, mul_zero, e_int,
    show e 0 = 1 by simp [e], sub_self] at h
  have hn: slope k ≠ 0:= by
    apply norm_ne_zero_iff.mp
    rw [norm_slope]
    have: (k:ℝ) ≠ 0:= by exact_mod_cast hk
    positivity
  exact (mul_eq_zero.mp h).resolve_right hn

open Seed

private lemma tiles (g:ℝ → ℂ) (hc: Continuous g)
    (hr: ∀ x, g x ≠ 0 → |x| ≤ 7) :
    (∫ x, g x) = ∫ x in (0:ℝ)..1,
      ((∑ m ∈ range 8, g (x+m))+∑ m ∈ range 8, g (x-((m:ℝ)+1))) := by
  have hc₁ (m:ℕ): Continuous (fun x:ℝ => g (x+m)) :=
    hc.comp (continuous_id.add_const _)
  have hc₂ (m:ℕ): Continuous (fun x:ℝ => g (x-((m:ℝ)+1))) :=
    hc.comp (continuous_id.sub continuous_const)
  have h₁ (m:ℕ) :
      (∫ x in (0:ℝ)..1, g (x+m)) = ∫ x in (m:ℝ)..↑(m+1), g x:= by
    rw [intervalIntegral.integral_comp_add_right, zero_add, Nat.cast_add, Nat.cast_one, add_comm]
  have h₂ (m:ℕ) :
      (∫ x in (0:ℝ)..1, g (x-((m:ℝ)+1))) = -(∫ x in -(m:ℝ)..-↑(m+1), g x) := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, Nat.cast_add, Nat.cast_one,
      show (1:ℝ)-(m+1) = -m by ring, intervalIntegral.integral_symm]
  rw [intervalIntegral.integral_add
    ((continuous_finsetSum _ (fun m _ => hc₁ m)).intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun m _ => hc₂ m)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f:= fun m:ℕ => fun x:ℝ => g (x+m))
      (fun m _ => (hc₁ m).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f:= fun m:ℕ => fun x:ℝ => g (x-((m:ℝ)+1)))
      (fun m _ => (hc₂ m).intervalIntegrable _ _)]
  simp only [h₁, h₂, sum_neg_distrib]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:= fun m:ℕ => (m:ℝ))
      (fun _ _ => hc.intervalIntegrable _ _),
    intervalIntegral.sum_integral_adjacent_intervals (a:= fun m:ℕ => -(m:ℝ))
      (fun _ _ => hc.intervalIntegrable _ _), Nat.cast_zero, neg_zero,
    ← intervalIntegral.integral_symm, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  obtain ⟨hl, hu⟩ := abs_le.mp (hr x hx)
  norm_num
  exact ⟨by linarith, by linarith⟩

lemma period_fourier {u:ℝ → ℝ} (hr: Radius u 7) (he: ∀ x, u (-x) = u x)
    (hc: Continuous u) (k:ℤ) :
    (∫ x, (u x:ℂ)*e (k*x)) =
      ∫ x in (0:ℝ)..1, (period 1 u x:ℂ)*e (k*x) := by
  let g:= fun x:ℝ => (u x:ℂ)*e (k*x)
  have hgc: Continuous g:= (Complex.continuous_ofReal.comp hc).mul (wave_cont k)
  have hgr (x:ℝ) (hx: g x ≠ 0): |x| ≤ 7 :=
    hr x (fun h => hx (by simp [g, h]))
  rw [tiles g hgc hgr]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num: (0:ℝ) ≤ 1)]
  intro x hx
  have h₁ (m:ℕ): g (x+m) = (u (x+m*1):ℂ)*e (k*x) := by
    have hs: e (k*(x+m)) = e (k*x) := by
      rw [add_comm x]
      simpa using e_int_shift k (m:ℤ) x
    simp only [g, hs, mul_one]
  have h₂ (m:ℕ): g (x-((m:ℝ)+1)) = (u (1-x+m*1):ℂ)*e (k*x) := by
    have hs: e (k*(x-((m:ℝ)+1))) = e (k*x) := by
      rw [sub_eq_add_neg, add_comm x]
      simpa using e_int_shift k (-((m:ℤ)+1)) x
    unfold g
    rw [hs, show x-((m:ℝ)+1) = -(1-x+m*1) by ring, he]
  dsimp only
  rw [period_finite hr hx, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
  rw [add_mul, sum_mul, sum_mul]
  simp only [h₁, h₂]

variable {B: Base} {v:ℝ → ℝ}

lemma two_fourier (p: Prepared B v) {k:ℤ} (hk: k ≠ 0) :
    (∫ x, (two B v x:ℂ)*e (k*x)) =
      ∫ x in (0:ℝ)..1, (twoError B v x:ℂ)*e (k*x) := by
  have hr: Radius (two B v) 7:= p.two_radius.mono (by norm_num)
  have hc: Continuous (fun x => (period 1 (two B v) x:ℂ)*e (k*x)) :=
    (Complex.continuous_ofReal.comp (period_smooth hr p.two_smooth).continuous).mul (wave_cont k)
  rw [period_fourier hr p.two_even p.two_smooth.continuous]
  simp only [twoError, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    ((wave_cont k).intervalIntegrable _ _), wave_zero hk, sub_zero]

lemma two_moment (p: Prepared B v) (hg: gevrey H (fun x => (twoError B v x:ℂ)) C)
    {k:ℤ} (hk: k ≠ 0) (n:ℕ) :
    ‖∫ x, (two B v x:ℂ)*e (k*x)‖ * (2*π * |(k:ℝ)|)^n ≤ C*gevreyWeight H n:= by
  rw [two_fourier p hk]
  exact periodic_moment hg (fun x => congrArg Complex.ofReal (p.twoError_spec.1 x)) k n

variable {L:ℕ} {i:ℕ × ℤ} {U:ℝ}

private lemma line_three (hf: gevrey H f C) (hr: ∀ x, f x ≠ 0 → |x| ≤ 3)
    (z:ℝ) (n:ℕ) :
    ‖∫ x, f x*e (z*x)‖ * (2*π * |z|)^n ≤ 8*C*gevreyWeight H n:= by
  simpa only [show (2:ℝ)*(3+1) = 8 by norm_num] using
    line_moment hf (by norm_num: (0:ℝ) ≤ 3) hr z n

lemma moments_two (p: Prepared B v)
    (hg: gevrey H (fun x => (twoError B v x:ℂ)) (D*B.α⁻¹^2))
    (hD: 0 ≤ D) (hT: 0 ≤ T) (hU: 0 ≤ U)
    (ht: ∀ k:ℤ, ∃ f:ℝ → ℂ, (∀ x, f x ≠ 0 → |x| ≤ 3) ∧
      gevrey H f (T*B.α⁻¹^2 * |(k:ℝ)|) ∧
      B.blockCoeff v (kernel B v) 0 L (0,k) =
        (∫ x, (two B v x:ℂ)*e (k*x))+∫ x, f x*e (k*x))
    (hl: ∃ f:ℝ → ℂ, (∀ x, f x ≠ 0 → |x| ≤ 3) ∧
      gevrey H f (U*(1+B.mass i)) ∧
      B.blockCoeff v (kernel B v) 0 L i = ∫ x, f x*e (B.lam i*x))
    (hi: i.2 ≠ 0) :
    Moments B H (D+8*T+8*U) 2 i ‖B.blockCoeff v (kernel B v) 0 L i‖ := by
  intro n
  rw [mul_assoc _ (H^n), ← gevreyWeight]
  have hn:= (gevreyWeight_pos hg.pos n).le
  rcases i with ⟨j,k⟩
  cases j with
  | zero =>
    obtain ⟨f, hr, hf, he⟩ := ht k
    rw [he]
    simp only [mass, lam, pow_zero, one_mul, ite_true]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    refine (add_le_add (two_moment p hg hi n) (line_three hf hr k n)).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hn
    calc
      _ ≤ (D+8*T)*(B.α⁻¹^2*(1 + |(k:ℝ)|)) := by
        linarith only [show 0 ≤ D*B.α⁻¹^2 * |(k:ℝ)| by positivity,
          show 0 ≤ T*B.α⁻¹^2 by positivity]
      _ ≤ _:= mul_le_mul_of_nonneg_right (by linarith only [hU]) (by positivity)
  | succ j =>
    obtain ⟨f, hr, hf, he⟩ := hl
    rw [he]
    simp only [Nat.succ_ne_zero, ite_false, one_mul]
    refine (line_three hf hr _ n).trans ?_
    rw [← mul_assoc 8]
    apply mul_le_mul_of_nonneg_right _ hn
    exact mul_le_mul_of_nonneg_right (by linarith only [hD, hT])
      (add_nonneg zero_le_one (abs_nonneg _))

end P61.Base.SeedDecay
end

-- SeedSharp27
section
open Finset MeasureTheory Filter Real
open scoped ContDiff Topology

namespace P61.Base.SeedDecay

variable {f:ℝ → ℂ} {H C ρ a b:ℝ}

lemma integrable_line (hf: gevrey H f C) (hr: ∀ x, f x ≠ 0 → |x| < 1/2)
    (z:ℝ): Integrable (fun x => f x*e (z*x)) := by
  have hc: Continuous (fun x:ℝ => f x*e (z*x)) :=
    hf.smooth.continuous.mul (by unfold e; fun_prop)
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a:= -(1/2:ℝ)) (b:= 1/2)) ?_)
  intro x hx
  exact abs_le.mp (hr _ (fun h => hx (by simp [h]))).le

private lemma weight_eq (hH: 0 < H) (z:ℝ) (j:ℕ) :
    ((√(2*π * |z| / H))^j/(j.factorial:ℝ))^2 =
      (2*π * |z|)^j/gevreyWeight H j:= by
  rw [div_pow, ← pow_mul, Nat.mul_comm j, pow_mul, sq_sqrt (by positivity),
    div_pow, div_div, gevreyWeight]

lemma interval_moment_sum (hf: gevrey H f C) (hab: a ≤ b) (z:ℝ)
    (he: ∀ j, iteratedDeriv j f b*e (z*b) = iteratedDeriv j f a*e (z*a)) (N:ℕ) :
    ‖∫ x in a..b, f x*e (z*x)‖ *
      (∑ j ∈ range (N+1), ((√(2*π * |z| / H))^j/(j.factorial:ℝ))^2) ≤
      (b-a)*C:= by
  let g (j:ℕ) (x:ℝ) := gevreyTerm H f x j
  have hc (j:ℕ): Continuous (g j) :=
    (hf.smooth.continuous_iteratedDeriv j (mod_cast le_top)).norm.div_const _
  have hm (j:ℕ) :
      ‖∫ x in a..b, f x*e (z*x)‖ * ((√(2*π * |z| / H))^j/(j.factorial:ℝ))^2 ≤
        ∫ x in a..b, g j x:= by
    rw [weight_eq hf.pos, ← mul_div_assoc, ← interval_moment_eq hf a b z he]
    unfold g gevreyTerm
    rw [intervalIntegral.integral_div]
    refine div_le_div_of_nonneg_right ?_ (gevreyWeight_pos hf.pos j).le
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    simp only [norm_mul, norm_e, mul_one]
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (N+1), ∫ x in a..b, g j x:= sum_le_sum fun j _ => hm j
    _ = ∫ x in a..b, ∑ j ∈ range (N+1), g j x:= by
      rw [intervalIntegral.integral_finsetSum (f:= g)
        (fun j _ => (hc j).intervalIntegrable _ _)]
    _ ≤ ∫ _ in a..b, C:= intervalIntegral.integral_mono_on hab
      ((continuous_finsetSum _ (fun j _ => hc j)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x _ => hf.bound x N)
    _ = _:= by rw [intervalIntegral.integral_const, smul_eq_mul]

lemma sharp_of_sums {X Y u:ℝ} (hX: 0 ≤ X) (hρ: 0 ≤ ρ) (hρ' : ρ < 1)
    (h: ∀ N:ℕ, X*(∑ j ∈ range (N+1), (u^j/(j.factorial:ℝ))^2) ≤ Y) :
    X ≤ Y/(1-ρ^2)*exp (-(2*ρ*u)) := by
  have he: HasSum (fun j:ℕ => (ρ*u)^j/(j.factorial:ℝ)) (exp (ρ*u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hg:= hasSum_geometric_of_lt_one (sq_nonneg ρ) (pow_lt_one₀ hρ hρ' (by decide: 2 ≠ 0))
  have hh: X*exp (ρ*u)^2 ≤ Y*(1-ρ^2)⁻¹:= by
    refine le_of_tendsto_of_tendsto ((he.tendsto_sum_nat.pow 2).const_mul X)
      (hg.tendsto_sum_nat.const_mul Y) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let S:= range (N+1)
    let p (j:ℕ):ℝ:= u^j/j.factorial
    let q (j:ℕ) := ρ^j
    have hp: (∑ j ∈ S, (ρ*u)^j/(j.factorial:ℝ)) = ∑ j ∈ S, p j*q j:= by
      refine sum_congr rfl fun j _ => ?_
      unfold p q
      rw [mul_pow]
      ring
    have hq: (∑ j ∈ S, (ρ^2)^j) = ∑ j ∈ S, (q j)^2:= by
      refine sum_congr rfl fun j _ => ?_
      unfold q
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    change X*(∑ j ∈ S, (ρ*u)^j/(j.factorial:ℝ))^2 ≤ Y*∑ j ∈ S, (ρ^2)^j
    rw [hp, hq]
    refine (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq S p q) hX).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h N) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _),
    show 2*ρ*u = ρ*u+ρ*u by ring, exp_add, ← sq, div_eq_mul_inv]
  exact hh

lemma sharp_interval (hf: gevrey H f C) (hab: a ≤ b) (z:ℝ)
    (he: ∀ j, iteratedDeriv j f b*e (z*b) = iteratedDeriv j f a*e (z*a))
    (hρ: 0 ≤ ρ) (hρ' : ρ < 1) :
    ‖∫ x in a..b, f x*e (z*x)‖ ≤
      (b-a)*C/(1-ρ^2)*exp (-(2*ρ*√(2*π * |z| / H))) :=
  sharp_of_sums (norm_nonneg _) hρ hρ' (interval_moment_sum hf hab z he)

lemma sharp_supported (hf: gevrey H f C) (hab: a ≤ b)
    (hr: ∀ x, f x ≠ 0 → x ∈ Set.Icc a b) (hρ: 0 ≤ ρ) (hρ' : ρ < 1) (z:ℝ) :
    ‖∫ x, f x*e (z*x)‖ ≤
      (b-a)*C/(1-ρ^2)*exp (-(2*ρ*√(2*π * |z| / H))) := by
  have hd (j:ℕ) {s: Set ℝ} (hs: IsOpen s) (hs' : ∀ x ∈ s, f x = 0) :
      Set.EqOn (iteratedDeriv j f) (fun _ => 0) (closure s) := by
    refine Set.EqOn.closure ?_ (hf.smooth.continuous_iteratedDeriv j (mod_cast le_top)) continuous_const
    intro x hx
    have he: f =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hs.mem_nhds hx] with y hy using hs' y hy
    rw [he.iteratedDeriv_eq j]
    simp
  have ha (j:ℕ): iteratedDeriv j f a = 0 :=
    hd j (s:= Set.Iio a) isOpen_Iio
      (fun x hx => by_contra fun hn => (not_lt_of_ge (hr x hn).1) hx)
      (by simp [closure_Iio])
  have hb (j:ℕ): iteratedDeriv j f b = 0 :=
    hd j (s:= Set.Ioi b) isOpen_Ioi
      (fun x hx => by_contra fun hn => (not_lt_of_ge (hr x hn).2) hx)
      (by simp [closure_Ioi])
  have ht:= sharp_interval hf hab z (fun j => by rw [ha, hb, zero_mul, zero_mul]) hρ hρ'
  rw [intervalIntegral.integral_eq_integral_of_support_subset] at ht
  · exact ht
  · intro x hx
    have hx' : f x ≠ 0:= fun h => hx (by simp [h])
    have hne: a ≠ x:= by
      intro h
      apply hx'
      rw [← h]
      simpa using ha 0
    exact ⟨lt_of_le_of_ne (hr x hx').1 hne, (hr x hx').2⟩

lemma sharp_line (hf: gevrey H f C) (hr: ∀ x, f x ≠ 0 → |x| < 1/2)
    (hρ: 0 ≤ ρ) (hρ' : ρ < 1) (z:ℝ) :
    ‖∫ x, f x*e (z*x)‖ ≤ C/(1-ρ^2)*exp (-(2*ρ*√(2*π * |z| / H))) := by
  simpa only [show (1:ℝ)/2 - -(1/2) = 1 by norm_num, one_mul] using
    sharp_supported hf (by norm_num: -(1/2:ℝ) ≤ 1/2)
      (fun x hx => abs_le.mp (hr x hx).le) hρ hρ' z

lemma sharp_periodic (hf: gevrey H f C) (hp: Function.Periodic f 1)
    (hρ: 0 ≤ ρ) (hρ' : ρ < 1) (k:ℤ) :
    ‖∫ x in (0:ℝ)..1, f x*e (k*x)‖ ≤
      C/(1-ρ^2)*exp (-(2*ρ*√(2*π * |(k:ℝ)| / H))) := by
  have he (j:ℕ): iteratedDeriv j f 1*e (k*1) = iteratedDeriv j f 0*e (k*0) := by
    have h:= iteratedDeriv_comp_add_const j f 1
    rw [show (fun t => f (t+1)) = f from funext hp] at h
    have h' := congrFun h 0
    simp only [zero_add] at h'
    rw [← h', mul_one, mul_zero, e_int, show e 0 = 1 by simp [e]]
  simpa only [sub_zero, one_mul] using sharp_interval hf zero_le_one k he hρ hρ'

lemma gevrey_wave (hH: 0 < H) (z:ℝ) :
    gevrey H (fun x => e (z*x)) (exp (2*√(2*π * |z| / H))) := by
  let A:= ((2*π*z:ℝ):ℂ)*Complex.I
  have hA: ‖A‖ = 2*π * |z| := by
    rw [show A = ((2*π*z:ℝ):ℂ)*Complex.I by rfl,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity: 0 < 2*π)]
  have hd (x:ℝ): HasDerivAt (fun y => e (z*y)) (e (z*x)*A) x:= by
    have h:= (((hasDerivAt_id' x).const_mul z).const_mul (2*π)).ofReal_comp
    unfold e A
    simpa only [mul_one] using (h.mul_const Complex.I).cexp
  have hi (j:ℕ): iteratedDeriv j (fun x => e (z*x)) = fun x => e (z*x)*A^j:= by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      rw [((hd x).mul_const (A^j)).deriv, pow_succ]
      ring
  have hs: ContDiff ℝ ∞ (fun x => e (z*x)) := by
    unfold e
    exact (ContDiff.mul (Seed.ofReal_smooth_iff.mpr (by fun_prop)) contDiff_const).cexp
  refine ⟨hH, hs, fun x N => ?_⟩
  let u:= √(2*π * |z| / H)
  let p (j:ℕ) := u^j/(j.factorial:ℝ)
  have hp (j:ℕ): 0 ≤ p j:= by unfold p u; positivity
  have he: HasSum p (exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ht: (∑ j ∈ range (N+1), p j) ≤ exp u :=
    (he.summable.sum_le_tsum _ (fun j _ => hp j)).trans_eq he.tsum_eq
  calc
    _ = ∑ j ∈ range (N+1), (p j)^2:= by
      refine sum_congr rfl fun j _ => ?_
      unfold gevreyTerm p u
      rw [hi, norm_mul, norm_e, one_mul, norm_pow, hA, weight_eq hH]
    _ ≤ (∑ j ∈ range (N+1), p j)^2 :=
      sum_sq_le_sq_sum_of_nonneg (fun j _ => hp j)
    _ ≤ (exp u)^2:= pow_le_pow_left₀ (sum_nonneg fun j _ => hp j) ht _
    _ = exp (2*u) := by rw [two_mul, exp_add, sq]

lemma gevrey_wave_scaled (B: Base) {τ:ℝ} (hτ: 0 < τ) (i:ℕ × ℤ) :
    gevrey (13*π/τ^2) (fun x => e (B.lam i/B.q*x))
      (exp (124*(τ*√(B.mass i)/128))) := by
  have hq:= B.q_pos
  have hm: 0 ≤ B.mass i:= abs_nonneg _
  refine (gevrey_wave (by positivity) _).mono (exp_le_exp.mpr ?_)
  rw [abs_div, abs_of_pos hq]
  change 2*√(2*π*(B.mass i/B.q)/(13*π/τ^2)) ≤ _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), mul_pow, div_pow, mul_pow τ, sq_sqrt hm]
  have h: 8/(13*B.q) ≤ (31/32:ℝ)^2:= by
    rw [div_le_iff₀ (by positivity)]
    linarith [B.hq₁]
  calc
    _ = 8/(13*B.q)*(τ^2*B.mass i) := by
      have hπ:= Real.pi_pos
      field_simp
      ring
    _ ≤ (31/32:ℝ)^2*(τ^2*B.mass i) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _:= by ring

end P61.Base.SeedDecay
end

-- GroupAtom27
section
open Real MeasureTheory Finset

namespace P61.Base.Packet

variable {B: Base} {D: B.BlockKernel} {τ R U c₀ c₁ x:ℝ} {i t:ℕ × ℤ}
  {E: Finset (ℕ × ℤ)} {g:ℕ × ℤ → ℝ → ℂ} {G:ℕ × ℤ → ℝ}
  {target:ℕ × ℤ → ℂ} {k:ℕ}

def multiplier (B: Base) (τ R U:ℝ):ℝ :=
  lossFactor B τ R U*fourierLoss

lemma multiplier_nonneg (B: Base) (τ:ℝ) (hR: 0 ≤ R) (hU: 0 ≤ U) :
    0 ≤ multiplier B τ R U:= by
  have ht:= transfer_pos τ
  have hf: 0 < fourierLoss:= by norm_num [fourierLoss]
  unfold multiplier lossFactor
  positivity

private lemma cost_mul (z:ℝ) :
    cost (z*c₀) (z*c₁) x k = z*cost c₀ c₁ x k:= by
  unfold cost
  split <;> ring

lemma leading (hi: B.Valid i) (a:ℂ) {j:ℕ}
    (hμ: |B.mu i| * B.α⁻¹^(j+1) ≤ 1/4) :
    ‖a/B.firstFactor j i‖ * B.α⁻¹^(j+1) ≤ ‖a‖ * B.mass i^2:= by
  rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ (B.firstFactor_pos hi hμ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.firstFactor_mass hi hμ) (norm_nonneg _)

def ProductEstimate (D: B.BlockKernel) (τ:ℝ)
    (g:ℕ × ℤ → ℝ → ℂ) (G:ℕ × ℤ → ℝ) (i t:ℕ × ℤ) (c₀ c₁ x:ℝ): Prop :=
  ∀ {k:ℕ} (u: Word k) (b: Bool) (d:ℕ),
    gevrey (width B τ k) (amplitude D (g i) u b (interior B τ i) d t)
      (B.α⁻¹^(interior B τ i+1)*G i*B.mass t*gain B τ i k*cost c₀ c₁ x k)

private lemma bound_atom (hτ: 0 < τ) (hi: B.Valid i) (hU: 0 ≤ U)
    (hg: 0 ≤ G i) (hG: B.mass i^5*G i ≤ U*exp (√(scale B τ i)/4))
    (ha: ‖target i‖ * weight B τ i ≤ R)
    (hμ: |B.mu i| * B.α⁻¹^(interior B τ i+1) ≤ 1/4)
    (hc₀: 0 ≤ c₀) (hc₁: 0 ≤ c₁) (hx: 0 ≤ x)
    (hr: ∀ y, g i y ≠ 0 → |y| < 1/2)
    (hP: ProductEstimate D τ g G i t c₀ c₁ x)
    (u: Word k) (b: Bool) (d:ℕ) :
    IntegrableOn (atom D (scaled B τ target g i) u b (interior B τ i) d t)
      (Set.Icc (-(1/2:ℝ)) (1/2)) ∧
    ‖∫ y in Set.Icc (-(1/2:ℝ)) (1/2),
      atom D (scaled B τ target g i) u b (interior B τ i) d t y‖ * weight B τ t ≤
      cost (multiplier B τ R U*c₀) (multiplier B τ R U*c₁) x k*(B.mass i)⁻¹^2:= by
  let f:= amplitude D (g i) u b (interior B τ i) d t
  let z:= frequency B t i k
  let j:= interior B τ i
  let a:= target i/B.firstFactor j i
  let C:= B.α⁻¹^(j+1)*G i*B.mass t*gain B τ i k*cost c₀ c₁ x k
  have hf: gevrey (width B τ k) f C:= hP u b d
  have hs (y:ℝ) (hy: f y ≠ 0): |y| < 1/2:= hr y (by
    intro he
    exact hy (by simp [f, amplitude, he]))
  have he: atom D (scaled B τ target g i) u b j d t =
      fun y => a*(f y*e (z*y)) :=
    funext (atom_modulated D τ target g t i u b d)
  rw [he]
  refine ⟨((SeedDecay.integrable_line hf hs z).const_mul _).integrableOn, ?_⟩
  have he' (y:ℝ) (hy: y ∉ Set.Icc (-(1/2:ℝ)) (1/2)): f y*e (z*y) = 0:= by
    have hzero: f y = 0:= by_contra fun hn => hy (abs_le.mp (hs y hn).le)
    rw [hzero, zero_mul]
  have hF: ‖∫ y, f y*e (z*y)‖ ≤ C*fourierLoss*decay B τ t i k:= by
    refine (SeedDecay.sharp_line hf hs (show (0:ℝ) ≤ 63/64 by norm_num)
      (by norm_num) z).trans ?_
    rw [fourierLoss, ← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (decay_le hτ B t i k)
      (div_nonneg hf.nonneg (by norm_num))

  have hw: 0 ≤ weight B τ t:= (exp_pos _).le
  have hc: 0 ≤ cost c₀ c₁ x k:= by unfold cost; split <;> positivity
  have ht: 0 ≤ B.mass t:= abs_nonneg _
  have hd: 0 ≤ decay B τ t i k:= (exp_pos _).le
  have hq:= B.q_pos
  have hn: 0 ≤ gain B τ i k:= by unfold gain; split <;> positivity
  have hl: 0 ≤ fourierLoss:= by norm_num [fourierLoss]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero he', norm_mul, cost_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (norm_nonneg _)) hw).trans ?_
  let P:= B.mass t*decay B τ t i k*gain B τ i k*weight B τ t
  have hP' : 0 ≤ P:= by unfold P; positivity
  calc
    _ = ‖a‖ * B.α⁻¹^(j+1)*(G i*P)*(fourierLoss*cost c₀ c₁ x k) := by
      unfold C P
      ring
    _ ≤ ‖target i‖ * B.mass i^2*(G i*P)*(fourierLoss*cost c₀ c₁ x k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (leading hi (target i) hμ) (by positivity)) (by positivity)
    _ ≤ lossFactor B τ R U*(B.mass i)⁻¹^2*(fourierLoss*cost c₀ c₁ x k) := by
      rw [← mul_assoc _ (G i)]
      exact mul_le_mul_of_nonneg_right (pay_source hτ hi hU hg hG ha t k) (by positivity)
    _ = _:= by unfold multiplier; ring

lemma Tests.of_gevrey (hτ: 0 < τ) (hU: 0 ≤ U) (hv: ∀ i ∈ E, B.Valid i)
    (ha: InBall E (weight B τ) R target)
    (hμ: ∀ i ∈ E, |B.mu i| * B.α⁻¹^(interior B τ i+1) ≤ 1/4)
    (hc₀: 0 ≤ c₀) (hc₁: 0 ≤ c₁) (hx: 0 ≤ x)
    (hg: ∀ i ∈ E, 0 ≤ G i)
    (hG: ∀ i ∈ E, B.mass i^5*G i ≤ U*exp (√(scale B τ i)/4))
    (hr: ∀ i ∈ E, ∀ y, g i y ≠ 0 → |y| < 1/2)
    (hcont: ∀ i ∈ E, Continuous (g i))
    (he: ∀ i ∈ E, (∫ y in Set.Icc (-(1/2:ℝ)) (1/2),
      modulated B (g i) i y*e (-(B.lam t/B.q)*y)) = if t = i then 1 else 0)
    (hP: ∀ i ∈ E, ProductEstimate D τ g G i t c₀ c₁ x) :
    Tests D E (interior B τ) (scaled B τ target g) t (target t) (weight B τ t)
      (multiplier B τ R U*c₀) (multiplier B τ R U*c₁) x:= by
  refine ⟨?_, ?_, fun i hi _ => bound_atom hτ (hv i hi) hU (hg i hi) (hG i hi)
    (ha.2 i hi) (hμ i hi) hc₀ hc₁ hx (hr i hi) (hP i hi)⟩
  · intro i hi
    have h:= hcont i hi
    apply Continuous.integrableOn_Icc
    unfold scaled modulated e
    fun_prop
  · intro i hi
    simp only [scaled, mul_assoc, integral_const_mul]
    rw [he i hi]
    by_cases ht: t = i
    · subst t
      simp
    · simp [ht, Ne.symm ht]

end P61.Base.Packet
end

-- ShiftUpperChord
namespace P61.Base

variable (B: Base) {n:ℕ} {k u:ℤ}

private lemma one_le_abs_int {z:ℤ} (hz: z ≠ 0): 1 ≤ |(z:ℝ)| := by
  have h: (1:ℤ) ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr hz)
  exact_mod_cast h

private lemma upper_height (hn: 0 < n): 100 ≤ |(-B.α)^n| := by
  rw [abs_pow, abs_neg, abs_of_pos B.alpha_pos]
  have ht:= pow_le_pow_right₀ (by linarith [B.alpha_ge]: 1 ≤ B.α) (Nat.succ_le_of_lt hn)
  rw [pow_one] at ht
  exact B.alpha_ge.trans ht

private lemma upper_norm (hn: 0 < n) (hu: u ≠ 0)
    (hle: |(u:ℝ)| ≤ |(k:ℝ)|) :
    1 ≤ |(k:ℝ)-u*(-B.α)^n| * |(k:ℝ)-u*B.q^n| := by
  have h₁: (k:ℝ)-u*(-B.α)^n ≠ 0:= by
    intro he
    apply (B.irrational_neg_alpha_pow hn).ne_rational k u
    rw [eq_div_iff (by exact_mod_cast hu: (u:ℝ) ≠ 0), mul_comm]
    exact (sub_eq_zero.mp he).symm
  have h₂: (k:ℝ)-u*B.q^n ≠ 0:= by
    have ht: |(u:ℝ)*B.q^n| < |(k:ℝ)| := by
      rw [abs_mul, abs_of_pos (pow_pos B.q_pos _)]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right
        (zero_lt_one.trans_le (one_le_abs_int hu)) (pow_lt_one₀ B.q_pos.le B.q_lt_one hn.ne')) hle
    intro he
    exact ht.ne (congrArg abs (sub_eq_zero.mp he).symm)
  let z:ℤ:= k^2-k*u*B.freqTrace n+u^2*(-(B.b:ℤ))^n
  have hz: (z:ℝ) = ((k:ℝ)-u*(-B.α)^n)*(k-u*B.q^n) := by
    have ht: (-(B.b:ℝ))^n = (-B.α)^n*B.q^n:= by
      rw [← mul_pow, neg_mul, B.hmul]
    unfold z
    push_cast
    rw [B.freqTrace_eq, ht]
    ring
  have hnz: z ≠ 0:= by
    intro he
    rw [he, Int.cast_zero] at hz
    exact mul_ne_zero h₁ h₂ hz.symm
  rw [← abs_mul, ← hz]
  exact one_le_abs_int hnz

private lemma upper_distance (hn: 0 < n) (hk: k ≠ 0)
    (hnear: |(-B.α)^n| ≤ 8 * |(k:ℝ)|)
    (hd: |(k:ℝ)/(-B.α)^n-u| ≤ 1/2) :
    1 ≤ 4 * |(k:ℝ)/(-B.α)^n-u| * |(k:ℝ)| ^ 2:= by
  let Y:= (-B.α)^n
  let x:= (k:ℝ)/Y
  have hY: 100 ≤ |Y| := B.upper_height hn
  have hy: 0 < |Y| := by linarith
  have hx: |x| * |Y| = |(k:ℝ)| := by
    rw [← abs_mul, show x*Y = (k:ℝ) by exact div_mul_cancel₀ _ (abs_pos.mp hy)]
  change |x-u| ≤ 1/2 at hd
  change 1 ≤ 4 * |x-u| * |(k:ℝ)| ^ 2
  change |Y| ≤ 8 * |(k:ℝ)| at hnear
  by_cases hu: u = 0
  · rw [hu, Int.cast_zero, sub_zero]
    have hlow: 1/8 ≤ |x| := by
      apply le_of_mul_le_mul_right _ hy
      rw [hx]
      linarith
    have hk2: 2 ≤ |(k:ℝ)| ^ 2:= by nlinarith [show 2 ≤ |(k:ℝ)| by linarith]
    nlinarith only [mul_le_mul_of_nonneg_left hk2 (abs_nonneg x), hlow]
  have hk1:= one_le_abs_int hk
  have hu1:= one_le_abs_int hu
  have hdiff: |(u:ℝ)| - |x| ≤ 1/2:= by
    rw [abs_sub_comm] at hd
    exact (abs_sub_abs_le_abs_sub _ _).trans hd
  have hle: |(u:ℝ)| ≤ |(k:ℝ)| := by
    have hx2: |x| * 2 ≤ |(k:ℝ)| :=
      (mul_le_mul_of_nonneg_left (by linarith: 2 ≤ |Y|) (abs_nonneg _)).trans_eq hx
    linarith
  have hb: |Y| ≤ 2 * |(k:ℝ)| := by
    have hlow:= mul_le_mul_of_nonneg_right (by linarith: 1/2 ≤ |x|) hy.le
    linarith
  have hconj: |(k:ℝ)-u*B.q^n| ≤ 2 * |(k:ℝ)| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (pow_pos B.q_pos _)]
    have hm:= mul_le_of_le_one_right (abs_nonneg (u:ℝ))
      (pow_le_one₀ B.q_pos.le B.q_lt_one.le (n:= n))
    linarith
  have hnorm:= B.upper_norm hn hu hle
  have he: |(k:ℝ)-u*Y| = |x-u| * |Y| := by
    rw [← abs_mul, sub_mul, show x*Y = (k:ℝ) from div_mul_cancel₀ _ (abs_pos.mp hy)]
  change 1 ≤ |(k:ℝ)-u*Y| * _ at hnorm
  rw [he, mul_assoc] at hnorm
  refine hnorm.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hb hconj (abs_nonneg _) (by positivity)) (abs_nonneg _)) ?_
  exact le_of_eq (by ring)

lemma shiftUpperChord {i:ℕ × ℤ} {ℓ:ℕ} (hi: i.2 ≠ 0) (hj: i.1 < ℓ)
    (hl: B.α^ℓ ≤ 8*B.mass i) :
    (B.mass i^2)⁻¹ ≤ ‖1-e (B.lam i/B.α^ℓ)‖ := by
  let k:ℤ:= (-1)^ℓ*i.2
  let n:= ℓ-i.1
  have hn: 0 < n:= Nat.sub_pos_of_lt hj
  have hk: k ≠ 0:= mul_ne_zero (pow_ne_zero _ (by norm_num)) hi
  have habs: |(k:ℝ)| = |(i.2:ℝ)| := by
    unfold k
    push_cast
    rw [abs_mul, abs_neg_one_pow, one_mul]
  have he: i.1+n = ℓ:= Nat.add_sub_of_le hj.le
  have ha:= B.alpha_pos
  have hpow: B.α^i.1*B.α^n = B.α^ℓ:= by rw [← pow_add, he]
  have hnear: |(-B.α)^n| ≤ 8 * |(k:ℝ)| := by
    rw [abs_pow, abs_neg, abs_of_pos ha, habs]
    apply le_of_mul_le_mul_left _ (pow_pos ha i.1)
    rw [hpow, mul_left_comm, ← B.mass_eq]
    exact hl
  have hx: B.lam i/B.α^ℓ = (k:ℝ)/(-B.α)^n:= by
    rw [div_eq_div_iff (pow_ne_zero _ ha.ne') (pow_ne_zero _ (neg_ne_zero.mpr ha.ne')),
      lam, mul_right_comm, ← pow_add, he, neg_pow]
    unfold k
    push_cast
    ring
  let x:= B.lam i/B.α^ℓ
  let z:= round x
  have hd: |x-z| ≤ 1/2:= abs_sub_round x
  have ht: 1 ≤ 4 * |x-z| * |(k:ℝ)| ^ 2:= by
    change |B.lam i/B.α^ℓ-z| ≤ 1/2 at hd
    unfold x
    rw [hx] at hd ⊢
    exact B.upper_distance hn hk hnear hd
  have hu: e (x-z) = e x:= by
    calc
      _ = e (x-z)*e z:= by rw [e_int, mul_one]
      _ = e x:= by rw [← e_add, sub_add_cancel]
  have hch:= small_chord_lower hd
  rw [hu] at hch
  have hm: |(k:ℝ)| ≤ B.mass i:= by
    rw [habs, B.mass_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [B.alpha_ge]))
  have hp: 0 < B.mass i:= zero_lt_one.trans_le ((one_le_abs_int hk).trans hm)
  rw [inv_le_iff_one_le_mul₀ (pow_pos hp 2)]
  exact ht.trans (mul_le_mul hch (pow_le_pow_left₀ (abs_nonneg _) hm 2)
    (sq_nonneg _) (norm_nonneg _))

end P61.Base

-- InterpolationBounds
namespace P61.Base

variable (B: Base)

private lemma pair_norm {d:ℕ} (hd: 0 < d) (k u:ℤ)
    (hne: k ≠ 0 ∨ u ≠ 0) :
    1 ≤ |(k:ℝ)-(-B.α)^d*u| * |(k:ℝ)-B.q^d*u| := by
  have hk: (k:ℝ)-(-B.α)^d*u ≠ 0:= by
    by_cases hu: u = 0
    · have hh:= hne.resolve_right (not_not.mpr hu)
      simpa [hu] using (Int.cast_ne_zero.mpr hh: (k:ℝ) ≠ 0)
    intro h
    apply (B.irrational_neg_alpha_pow hd).ne_rational k u
    exact (eq_div_iff (Int.cast_ne_zero.mpr hu)).mpr (sub_eq_zero.mp h).symm
  have hq: (k:ℝ)-B.q^d*u ≠ 0:= by
    by_cases hu: u = 0
    · have hh:= hne.resolve_right (not_not.mpr hu)
      simpa [hu] using (Int.cast_ne_zero.mpr hh: (k:ℝ) ≠ 0)
    intro h
    apply (B.irrational_neg_alpha_pow hd).ne_rational (B.freqTrace d*u-k) u
    apply (eq_div_iff (Int.cast_ne_zero.mpr hu)).mpr
    push_cast
    rw [B.freqTrace_eq, add_mul]
    linarith
  let n:ℤ:= k^2-B.freqTrace d*k*u+(-(B.b:ℤ))^d*u^2
  have he: ((k:ℝ)-(-B.α)^d*u)*((k:ℝ)-B.q^d*u) = (n:ℝ) := by
    dsimp [n]
    push_cast
    rw [B.freqTrace_eq, ← B.hmul, ← neg_mul, mul_pow]
    ring
  have hn: n ≠ 0:= by
    intro h
    exact mul_ne_zero hk hq (by rw [he, h, Int.cast_zero])
  rw [← abs_mul, he]
  have hh: (1:ℤ) ≤ |n| := Int.add_one_le_of_lt (abs_pos.mpr hn)
  exact_mod_cast hh

private lemma layer_gap_of_lt {j l:ℕ} (hlt: j < l) (k u:ℤ)
    (hne: k ≠ 0 ∨ u ≠ 0) :
    1 ≤ |B.lam (j,k)-B.lam (l,u)| * (|(k:ℝ)| + |(u:ℝ)|) := by
  have h:= B.pair_norm (Nat.sub_pos_of_lt hlt) k u hne
  have hleft: |(k:ℝ)-(-B.α)^(l-j)*u| ≤ |B.lam (j,k)-B.lam (l,u)| := by
    have he: B.lam (j,k)-B.lam (l,u) =
        (-B.α)^j*((k:ℝ)-(-B.α)^(l-j)*u) := by
      simp only [lam, mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    rw [he, abs_mul, abs_pow, abs_neg, abs_of_pos B.alpha_pos]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (by linarith [B.alpha_ge]))
  have hright: |(k:ℝ)-B.q^(l-j)*u| ≤ |(k:ℝ)| + |(u:ℝ)| := by
    refine (abs_sub _ _).trans (add_le_add (le_refl _) ?_)
    rw [abs_mul, abs_pow, abs_of_pos B.q_pos]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ B.q_pos.le B.q_lt_one.le)
  exact h.trans (mul_le_mul hleft hright (abs_nonneg _) (abs_nonneg _))

lemma interpolation_gap {j l:ℕ} (hne: j ≠ l) {k:ℤ} (hk: k ≠ 0) (u:ℤ) :
    1 ≤ |B.lam (j,k)-B.lam (l,u)| * (|(k:ℝ)| + |(u:ℝ)|) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact B.layer_gap_of_lt h k u (.inl hk)
  rw [abs_sub_comm, add_comm]
  exact B.layer_gap_of_lt h u k (.inr hk)

lemma interpolation_sine {i:ℕ × ℤ} (hi: B.Valid i) {l:ℕ} (hl: i.1 ≠ l)
    (ha: B.α^l ≤ 2*B.mass i) :
    1 ≤ 3*B.mass i^2 * |Real.sin (Real.pi*(B.lam i/(-B.α)^l))| := by
  let x:= B.lam i/(-B.α)^l
  let u:= round x
  have hx: |x-(u:ℝ)| ≤ 1/2:= abs_sub_round x
  have hα: 1 ≤ B.α^l:= one_le_pow₀ (by linarith [B.alpha_ge])
  have hm: 1 ≤ B.mass i:= B.one_le_mass hi
  have hp: 0 ≤ B.mass i:= by linarith
  have habs: |(-B.α)^l| = B.α^l:= by rw [abs_pow, abs_neg, abs_of_pos B.alpha_pos]
  have hu: |(u:ℝ)| ≤ 2*B.mass i:= by
    have hxx: |x| ≤ B.mass i:= by
      dsimp [x]
      rw [abs_div, habs]
      exact div_le_self (abs_nonneg _) hα
    have hle:= abs_sub x (x-(u:ℝ))
    rw [sub_sub_cancel] at hle
    linarith
  have hk: |(i.2:ℝ)| ≤ B.mass i:= by
    rw [B.mass_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [B.alpha_ge]))
  have hgap:= B.interpolation_gap hl hi.1 u
  have he: B.lam (i.1,i.2)-B.lam (l,u) = (-B.α)^l*(x-(u:ℝ)) := by
    have hn: (-B.α)^l ≠ 0:= pow_ne_zero _ (neg_ne_zero.mpr B.alpha_pos.ne')
    dsimp [x]
    rw [mul_sub, mul_div_cancel₀ _ hn]
    rfl
  rw [he, abs_mul, habs] at hgap
  have hh: 1 ≤ 6*B.mass i^2 * |x-(u:ℝ)| := by
    refine hgap.trans ?_
    calc
      _ ≤ (2*B.mass i * |x-(u:ℝ)|)*(3*B.mass i) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (by linarith) (by positivity) (by positivity)
      _ = _:= by ring
  have hb: |Real.pi*(x-(u:ℝ))| ≤ Real.pi/2:= by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hs:= Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hs
  have hsin: |Real.sin (Real.pi*(x-(u:ℝ)))| = |Real.sin (Real.pi*x)| := by
    rw [mul_sub, mul_comm Real.pi (u:ℝ), Real.sin_sub_int_mul_pi, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin] at hs
  refine hh.trans ?_
  change 6*B.mass i^2 * |x-(u:ℝ)| ≤ 3*B.mass i^2 * |Real.sin (Real.pi*x)|
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (B.mass i))]

end P61.Base

namespace P61.Interpolation

private lemma e_pow_mul (x:ℝ) (n:ℕ): e x^n = e (x*n) := by
  induction n with
  | zero => simp [e]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, e_add]

private lemma e_ne_one {x:ℝ} (hn: x ≠ 0) (hs: |x| < 1): e x ≠ 1:= by
  intro he
  have hz: ‖e x-1‖ = 0:= by simp [he]
  rw [e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_eq_zero] at hz
  have hzero: Real.sin (Real.pi*x) = 0:= by
    rw [show 2*Real.pi*x/2 = Real.pi*x by ring] at hz
    linarith
  have hb:= abs_lt.mp hs
  have h₀:= Real.pi_pos
  exact mul_ne_zero h₀.ne' hn ((Real.sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith: -Real.pi < Real.pi*x) (by nlinarith)).mp hzero)

noncomputable def grid (M:ℕ) (x:ℝ):ℂ :=
  ∑ v ∈ Finset.range M, e ((x/M)*(v-((M:ℝ)-1)/2))

lemma grid_origin (M:ℕ): grid M 0 = M:= by
  simp [grid, e]

lemma grid_zero {M:ℕ} {k:ℤ} (hk: k ≠ 0) (hM: |(k:ℝ)| < M) :
    grid M k = 0:= by
  have hpos: (0:ℝ) < M:= lt_of_le_of_lt (abs_nonneg _) hM
  let x:= (k:ℝ)/M
  have hx: |x| < 1:= by
    dsimp [x]
    rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, one_mul]
    exact hM
  have hne:= e_ne_one (x:= x) (div_ne_zero (Int.cast_ne_zero.mpr hk) hpos.ne') hx
  have hgeom:= geom_sum_mul (e x) M
  rw [e_pow_mul, show x*M = (k:ℝ) by exact div_mul_cancel₀ _ hpos.ne',
    e_int, sub_self] at hgeom
  have hsum:= (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  calc
    grid M k = (∑ v ∈ Finset.range M, (e x)^v)*e (-x*((M:ℝ)-1)/2) := by
      rw [grid, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [e_pow_mul, ← e_add]
      dsimp [x]
      congr 1
      ring
    _ = 0:= by rw [hsum, zero_mul]

end P61.Interpolation

-- ShiftLowerChord
namespace P61.Base

private lemma lower_chord_sin (x:ℝ) :
    ‖1-e x‖ = 2 * |Real.sin (Real.pi*x)| := by
  rw [norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num: (0:ℝ) < 2),
    show 2*Real.pi*x/2 = Real.pi*x by ring]

private lemma lower_chord_round (x:ℝ) :
    4 * |x-(round x:ℝ)| ≤ ‖1-e x‖ := by
  let u:= round x
  have hx:= abs_sub_round x
  have hb: |Real.pi*(x-(u:ℝ))| ≤ Real.pi/2:= by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    unfold u
    nlinarith [Real.pi_pos]
  have hs:= Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne',
    mul_sub, mul_comm Real.pi (u:ℝ), Real.sin_sub_int_mul_pi, abs_mul, abs_zpow,
    abs_neg, abs_one, one_zpow, one_mul] at hs
  rw [lower_chord_sin]
  unfold u at hs
  linarith

private lemma lower_chord_abs {x y:ℝ} (h: |x| = |y|) :
    ‖1-e x‖ = ‖1-e y‖ := by
  rw [lower_chord_sin, lower_chord_sin]
  rcases abs_eq_abs.mp h with h | h
  · rw [h]
  · rw [h, mul_neg, Real.sin_neg, abs_neg]

lemma shiftLowerLocal (B: Base) {d:ℕ} {k:ℤ} (hd: 0 < d) (hk: k ≠ 0) :
    1 ≤ B.mass (d, k) * ‖1-e (B.lam (d, k))‖ := by
  let x:= B.lam (d, k)
  let u:= round x
  have hk₁: (1:ℝ) ≤ |(k:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |k| from Int.add_one_le_of_lt (abs_pos.mpr hk))
  have hkm: |(k:ℝ)| ≤ |x| := by
    change _ ≤ B.mass (d, k)
    rw [B.mass_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [B.alpha_ge]))
  have hu: |(u:ℝ)| ≤ |x| + 1/2:= by
    have h:= abs_sub x (x-(u:ℝ))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl (abs_sub_round x))
  have hg:= B.interpolation_gap (Nat.ne_of_gt hd) hk u
  have hz: B.lam (0, u) = (u:ℝ) := by simp [lam]
  rw [hz] at hg
  change 1 ≤ |x-(u:ℝ)| * _ at hg
  change 1 ≤ |x| * ‖1-e x‖
  calc
    _ ≤ |x-(u:ℝ)| * (|(k:ℝ)| + |(u:ℝ)|) := hg
    _ ≤ |x-(u:ℝ)| * (4 * |x|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |x| * (4 * |x-(u:ℝ)|) := by ring
    _ ≤ _:= mul_le_mul_of_nonneg_left (lower_chord_round x) (abs_nonneg _)

lemma shiftLowerChord (B: Base) {i:ℕ × ℤ} {ℓ:ℕ}
    (hi: i.2 ≠ 0) (hj: ℓ < i.1) :
    (B.mass i)⁻¹ ≤ ‖1-e (B.lam i/B.α^ℓ)‖ := by
  have hp: 0 < B.α:= B.alpha_pos
  have hm: 0 < B.mass i:= by
    rw [B.mass_eq]
    exact mul_pos (by positivity) (abs_pos.mpr (Int.cast_ne_zero.mpr hi))
  let d:= i.1-ℓ
  have he: |B.lam i/B.α^ℓ| = |B.lam (d, i.2)| := by
    rw [abs_div, abs_of_pos (by positivity: 0 < B.α^ℓ)]
    change B.mass i/B.α^ℓ = B.mass (d, i.2)
    rw [B.mass_eq, B.mass_eq, div_eq_iff (by positivity: B.α^ℓ ≠ 0)]
    change B.α^i.1 * |(i.2:ℝ)| = B.α^d * |(i.2:ℝ)| * B.α^ℓ
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hj.le]
  have hle: B.mass (d, i.2) ≤ B.mass i:= by
    change |B.lam (d, i.2)| ≤ |B.lam i|
    rw [← he, abs_div, abs_of_pos (by positivity: 0 < B.α^ℓ)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith [B.alpha_ge]))
  rw [lower_chord_abs he, inv_le_iff_one_le_mul₀ hm, mul_comm]
  exact (B.shiftLowerLocal (Nat.sub_pos_of_lt hj) hi).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end P61.Base

-- ShiftBothChord
namespace P61.Base

variable (B: Base) {i:ℕ × ℤ} {ℓ:ℕ}

private lemma shift_mass_ge_one (hi: i.2 ≠ 0): 1 ≤ B.mass i:= by
  have hk: (1:ℤ) ≤ |i.2| := Int.add_one_le_of_lt (abs_pos.mpr hi)
  rw [B.mass_eq]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [B.alpha_ge]))
    (by exact_mod_cast hk)

lemma shiftBothChord (hi: i.2 ≠ 0) (hj: i.1 ≠ ℓ) (hl: B.α^ℓ ≤ 8*B.mass i) :
    (B.mass i^2)⁻¹ ≤ ‖1-e (B.lam i/B.α^ℓ)‖ := by
  rcases lt_or_gt_of_ne hj with h | h
  · exact B.shiftUpperChord hi h hl
  have hm:= B.shift_mass_ge_one hi
  have hp:= zero_lt_one.trans_le hm
  refine le_trans ?_ (B.shiftLowerChord hi h)
  exact (inv_le_inv₀ (pow_pos hp 2) hp).mpr (by rw [sq]; exact le_mul_of_one_le_left hp.le hm)

lemma shiftNearStep (hi: i.2 ≠ 0) (hj: i.1 ≠ ℓ) (hl: B.α^ℓ ≤ 8*B.mass i)
    {d:ℕ} {M:ℂ} {V:ℝ} (hM: M ≠ 0)
    (hV: V ≤ 2*(2*B.mass i^2)^d * ‖M‖) :
    M*(1-e (B.lam i/B.α^ℓ)) ≠ 0 ∧
    2*V ≤ 2*(2*B.mass i^2)^(d+1) * ‖M*(1-e (B.lam i/B.α^ℓ))‖ := by
  have hp:= pow_pos (zero_lt_one.trans_le (B.shift_mass_ge_one hi)) 2
  have hc:= B.shiftBothChord hi hj hl
  refine ⟨mul_ne_zero hM (norm_pos_iff.mp ((inv_pos.mpr hp).trans_le hc)), ?_⟩
  have hu:= (inv_le_iff_one_le_mul₀ hp).mp hc
  rw [norm_mul, pow_succ]
  calc
    _ ≤ 2*(2*(2*B.mass i^2)^d * ‖M‖) := by gcongr
    _ ≤ _*(‖1-e (B.lam i/B.α^ℓ)‖ * B.mass i^2) :=
      le_mul_of_one_le_right (by positivity) hu
    _ = _:= by ring

def shiftPair (x:ℝ) (b: Bool):ℂ:= if b then -e x else 1

lemma shiftPair_sums {ι: Type*} (s: Finset ι) (w: ι → ℂ) (x:ℝ) :
    (∑ r ∈ s, ∑ b: Bool, w r*shiftPair x b) = (∑ r ∈ s, w r)*(1-e x) ∧
    (∑ r ∈ s, ∑ b: Bool, ‖w r*shiftPair x b‖) = 2*∑ r ∈ s, ‖w r‖ := by
  constructor
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fintype.sum_bool, shiftPair, Bool.false_eq_true, ite_false, ite_true]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [shiftPair, norm_e, two_mul]

lemma shiftPair_response (x z h:ℝ) :
    (∑ b: Bool, shiftPair x b*e (z*(if b then h/2 else -(h/2)))) =
      e (z * -(h/2))*(1-e (z*h+x)) := by
  simp only [Fintype.sum_bool, shiftPair, Bool.false_eq_true, ite_false, ite_true]
  rw [neg_mul, one_mul, mul_sub, mul_one, ← e_add, ← e_add,
    show x+z*(h/2) = z * -(h/2)+(z*h+x) by ring]
  ring

lemma shiftPair_zero (i t:ℕ × ℤ) :
    let h:= B.q/B.α^t.1
    let z:= B.lam t/B.q-B.lam i/B.q
    (∑ b: Bool, shiftPair (B.lam i/B.α^t.1) b *
      e (z*(if b then h/2 else -(h/2)))) = 0:= by
  dsimp only
  rw [shiftPair_response]
  have he: (B.lam t/B.q-B.lam i/B.q)*(B.q/B.α^t.1) +
      B.lam i/B.α^t.1 = (((-1:ℤ)^t.1*t.2:ℤ):ℝ) := by
    have hq:= B.q_pos.ne'
    have ha:= B.alpha_pos.ne'
    rw [lam, neg_pow]
    push_cast
    field_simp
    ring
  rw [he, e_int, sub_self, mul_zero]

lemma shiftNearWeights (hi: i.2 ≠ 0) (hj: i.1 ≠ ℓ) (hl: B.α^ℓ ≤ 8*B.mass i)
    {d:ℕ} {ι: Type*} (s: Finset ι) (w: ι → ℂ) (hM: (∑ r ∈ s, w r) ≠ 0)
    (hV: (∑ r ∈ s, ‖w r‖) ≤ 2*(2*B.mass i^2)^d * ‖∑ r ∈ s, w r‖) :
    let W:= fun r b => w r*shiftPair (B.lam i/B.α^ℓ) b
    (∑ r ∈ s, ∑ b: Bool, W r b) ≠ 0 ∧
    (∑ r ∈ s, ∑ b: Bool, ‖W r b‖) ≤
      2*(2*B.mass i^2)^(d+1) * ‖∑ r ∈ s, ∑ b: Bool, W r b‖ := by
  dsimp only
  obtain ⟨hm, hv⟩ := shiftPair_sums s w (B.lam i/B.α^ℓ)
  rw [hm, hv]
  exact B.shiftNearStep hi hj hl hM hV

lemma shiftNearProduct (hi: i.2 ≠ 0) (s: Finset ℕ)
    (hs: ∀ ℓ ∈ s, i.1 ≠ ℓ ∧ B.α^ℓ ≤ 8*B.mass i)
    {M:ℂ} {V:ℝ} (hM: M ≠ 0) (hV: V ≤ 2 * ‖M‖) :
    let M' := M*∏ ℓ ∈ s, (1-e (B.lam i/B.α^ℓ))
    M' ≠ 0 ∧ 2^s.card*V ≤ 2*(2*B.mass i^2)^s.card * ‖M'‖ := by
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hM hV
  | @insert ℓ s hℓ ih =>
    obtain ⟨hj, hl⟩ := hs ℓ (Finset.mem_insert_self _ _)
    obtain ⟨hm, hv⟩ := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
    dsimp only
    rw [Finset.card_insert_of_notMem hℓ, Finset.prod_insert hℓ, mul_comm (1-e _),
      ← mul_assoc M, pow_succ', mul_assoc 2 _ V]
    exact B.shiftNearStep hi hj hl hm hv

end P61.Base

-- SeedBumpDeriv
section
open scoped ContDiff

namespace P61.Base.Seed

private lemma glue_hasDeriv (n:ℕ) (x:ℝ) :
    HasDerivAt (iteratedDeriv n expNegInvGlue) (iteratedDeriv (n+1) expNegInvGlue x) x:= by
  have hc: ContDiff ℝ ∞ expNegInvGlue:= expNegInvGlue.contDiff
  rw [iteratedDeriv_succ]
  exact ((contDiff_infty.mp hc (n+1)).differentiable_iteratedDeriv n
    (Nat.cast_lt.mpr n.lt_succ_self) x).hasDerivAt

lemma glue_ode (x:ℝ): x^2*iteratedDeriv 1 expNegInvGlue x = expNegInvGlue x:= by
  have hd: HasDerivAt expNegInvGlue ((x⁻¹)^2*expNegInvGlue x) x:= by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  rw [iteratedDeriv_one, hd.deriv]
  by_cases hx: x = 0
  · subst x
    simp
  · field_simp

lemma glue_recurrence (n:ℕ) (x:ℝ) :
    x^2*iteratedDeriv (n+1) expNegInvGlue x =
      (1-2*n*x)*iteratedDeriv n expNegInvGlue x -
        (n:ℝ)*(n-1:ℝ)*iteratedDeriv (n-1) expNegInvGlue x:= by
  induction n generalizing x with
  | zero =>
    simpa using glue_ode x
  | succ n ih =>
    have hl:= ((hasDerivAt_id' x).pow 2).mul (glue_hasDeriv (n+1) x)
    have hr:= (((hasDerivAt_const x (1:ℝ)).sub
      ((hasDerivAt_id' x).const_mul (2*(n:ℝ)))).mul (glue_hasDeriv n x)).sub
      ((glue_hasDeriv (n-1) x).const_mul ((n:ℝ)*(n-1:ℝ)))
    have hd:= hl.unique (hr.congr_of_eventuallyEq (Filter.Eventually.of_forall ih))
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Nat.cast_succ] at hd ⊢
    cases n with
    | zero => norm_num at hd ⊢; linarith
    | succ n =>
      simp only [Pi.pow_apply, Pi.sub_apply, Nat.succ_sub_one, Nat.cast_succ] at hd ⊢
      linarith

lemma glue_flat (n:ℕ) {x:ℝ} (hx: x ≤ 0) :
    iteratedDeriv n expNegInvGlue x = 0:= by
  rcases hx.eq_or_lt with rfl|h
  · induction n with
    | zero => simp
    | succ n ih =>
      have he:= glue_recurrence (n+1) 0
      simpa [ih] using he.symm
  · have he: expNegInvGlue =ᶠ[nhds x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    simp

end P61.Base.Seed
end

-- SeedBumpDerivBound
namespace P61.Base.Seed

private lemma abs_glue_step (n:ℕ) {x:ℝ} (hx: 0 < x) :
    |x^2*iteratedDeriv (n+2) expNegInvGlue x| ≤
      |iteratedDeriv (n+1) expNegInvGlue x| +
        2*((n:ℝ)+1)*x * |iteratedDeriv (n+1) expNegInvGlue x| +
        ((n:ℝ)+1)*n * |iteratedDeriv n expNegInvGlue x| := by
  rw [glue_recurrence (n+1)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel, sub_mul, one_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (by positivity: 0 ≤ 2*((n:ℝ)+1)*x)]
  · rw [abs_mul, abs_of_nonneg (by positivity: 0 ≤ ((n:ℝ)+1)*n)]

private lemma weighted_step (n m:ℕ) {x:ℝ} (hx: 0 < x) :
    (x⁻¹)^m * |iteratedDeriv (n+2) expNegInvGlue x| ≤
      (x⁻¹)^(m+2) * |iteratedDeriv (n+1) expNegInvGlue x| +
      2*((n:ℝ)+1)*((x⁻¹)^(m+1) * |iteratedDeriv (n+1) expNegInvGlue x|) +
      ((n:ℝ)+1)*n*((x⁻¹)^(m+2) * |iteratedDeriv n expNegInvGlue x|) := by
  have he: (x⁻¹)^m * |iteratedDeriv (n+2) expNegInvGlue x| =
      (x⁻¹)^(m+2) * |x^2*iteratedDeriv (n+2) expNegInvGlue x| := by
    rw [abs_mul (x^2), abs_of_nonneg (sq_nonneg x), pow_add]
    field_simp
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_glue_step n hx) (by positivity: 0 ≤ (x⁻¹)^(m+2))).trans
  refine le_of_eq ?_
  rw [pow_add x⁻¹ m 2, pow_succ x⁻¹ m]
  field_simp

private lemma quota_middle (n j:ℕ) (hj: 2*n ≤ j) :
    2*((n:ℝ)+1)*((3:ℝ)^(n+1)*((j+1).factorial:ℝ)) ≤
      (3:ℝ)^(n+1)*((j+2).factorial:ℝ) := by
  rw [Nat.factorial_succ (j+1), Nat.cast_mul]
  have h: 2*((n:ℝ)+1) ≤ ((j+1+1:ℕ):ℝ) := by exact_mod_cast (show 2*(n+1) ≤ j+1+1 by omega)
  apply (mul_le_mul_of_nonneg_right h (by positivity: 0 ≤ (3:ℝ)^(n+1)*((j+1).factorial:ℝ))).trans
  exact le_of_eq (by ring)

private lemma quota_last (n j:ℕ) (hj: 2*n ≤ j) :
    ((n:ℝ)+1)*n*((3:ℝ)^n*(j.factorial:ℝ)) ≤
      (3:ℝ)^(n+1)*((j+2).factorial:ℝ) := by
  rw [Nat.factorial_succ (j+1), Nat.factorial_succ j]
  push_cast
  have h: (n:ℝ) ≤ j:= by exact_mod_cast (show n ≤ j by omega)
  calc
    _ ≤ ((j:ℝ)+1+1)*(j+1)*(3^(n+1)*(j.factorial:ℝ)) := by
      gcongr <;> linarith
    _ = _:= by ring

private lemma glue_weight_zero (m:ℕ) {x:ℝ} (hx: 0 < x) :
    (x⁻¹)^m * |expNegInvGlue x| ≤ (m.factorial:ℝ) := by
  have hm: 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [abs_of_nonneg (expNegInvGlue.nonneg _), expNegInvGlue, if_neg hx.not_ge,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (m.factorial:ℝ)]
  exact (div_le_iff₀ hm).mp (Real.pow_div_factorial_le_exp _ (inv_pos.mpr hx).le m)

lemma glue_weighted (n m:ℕ) {x:ℝ} (hx: 0 < x) :
    (x⁻¹)^m * |iteratedDeriv n expNegInvGlue x| ≤
      3^n*((m+2*n).factorial:ℝ) := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simpa using glue_weight_zero m hx
  | one =>
    have hw:= glue_weight_zero (m+2) hx
    rw [← glue_ode x, abs_mul, abs_of_nonneg (sq_nonneg _), pow_add] at hw
    have he: (x⁻¹)^m*(x⁻¹)^2*(x^2 * |iteratedDeriv 1 expNegInvGlue x|) =
        (x⁻¹)^m * |iteratedDeriv 1 expNegInvGlue x| := by field_simp
    rw [he] at hw
    simpa using hw.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num: (1:ℝ) ≤ 3))
  | more n ih ih' =>
    let j:= m+2+2*n
    have hj: 2*n ≤ j:= by unfold j; omega
    have ha:= ih' (m+2)
    have hb:= ih' (m+1)
    have hc:= ih (m+2)
    rw [show m+2+2*(n+1) = j+2 by unfold j; omega] at ha
    rw [show m+1+2*(n+1) = j+1 by unfold j; omega] at hb
    rw [show m+2*(n+2) = j+2 by unfold j; omega]
    have hb' := (mul_le_mul_of_nonneg_left hb
      (by positivity: 0 ≤ 2*((n:ℝ)+1))).trans (quota_middle n j hj)
    have hc' := (mul_le_mul_of_nonneg_left hc
      (by positivity: 0 ≤ ((n:ℝ)+1)*n)).trans (quota_last n j hj)
    apply (weighted_step n m hx).trans
    apply (add_le_add (add_le_add ha hb') hc').trans
    rw [pow_succ (3:ℝ) (n+1)]
    exact le_of_eq (by ring)

lemma glue_deriv_le (n:ℕ) (x:ℝ) :
    |iteratedDeriv n expNegInvGlue x| ≤ 12^n*(n.factorial:ℝ)^2:= by
  rcases le_or_gt x 0 with h|h
  · rw [glue_flat n h, abs_zero]
    positivity
  have hw: |iteratedDeriv n expNegInvGlue x| ≤ 3^n*((2*n).factorial:ℝ) := by
    simpa using glue_weighted n 0 h
  have hc: (2*n).factorial ≤ 2^(2*n)*n.factorial^2:= by
    have he:= Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n = n by omega] at he
    rw [← he, sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  have hc' : ((2*n).factorial:ℝ) ≤ (2:ℝ)^(2*n)*(n.factorial:ℝ)^2:= by exact_mod_cast hc
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left hc' (by positivity: 0 ≤ (3:ℝ)^n)).trans
  rw [pow_mul, ← mul_assoc, ← mul_pow]
  norm_num

end P61.Base.Seed

-- SeedBumpDerivNorm
section
open Finset MeasureTheory
open scoped ContDiff

namespace P61.Base.Seed

private lemma glue_product_term {n i:ℕ} (hi: i ≤ n) :
    (n.choose i:ℝ)*(12^i*(i.factorial:ℝ)^2) *
        (12^(n-i)*((n-i).factorial:ℝ)^2) ≤
      12^n*(n.factorial:ℝ)^2:= by
  have he: (n.choose i:ℝ)*i.factorial*(n-i).factorial = n.factorial:= by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hc: (1:ℝ) ≤ n.choose i:= by exact_mod_cast Nat.choose_pos hi
  have hf: (i.factorial:ℝ)*(n-i).factorial ≤ n.factorial:= by
    rw [← he, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hc
  calc
    _ = (12^i*12^(n-i))*((n.choose i:ℝ)*i.factorial*(n-i).factorial) *
          ((i.factorial:ℝ)*(n-i).factorial) := by ring
    _ ≤ 12^n*(n.factorial:ℝ)^2:= by
      rw [← pow_add, Nat.add_sub_of_le hi, he, sq, ← mul_assoc ((12:ℝ)^n) (n.factorial:ℝ) (n.factorial:ℝ)]
      exact mul_le_mul_of_nonneg_left hf (by positivity)

lemma raw_deriv_le (ε:ℝ) (n:ℕ) (x:ℝ) :
    |iteratedDeriv n (raw ε) x| ≤ ((n:ℝ)+1)*(12^n*(n.factorial:ℝ)^2) := by
  have hl: ContDiff ℝ ∞ (fun x => expNegInvGlue (ε+x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)
  have hr: ContDiff ℝ ∞ (fun x => expNegInvGlue (ε-x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  unfold raw
  rw [iteratedDeriv_fun_mul (hl.contDiffAt.of_le (mod_cast le_top)) (hr.contDiffAt.of_le (mod_cast le_top))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (12^n*(n.factorial:ℝ)^2) ?_).trans
  · simp [nsmul_eq_mul]
  intro i hi
  have hi' : i ≤ n:= Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_sub, smul_eq_mul,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  apply le_trans _ (glue_product_term hi')
  exact mul_le_mul (mul_le_mul_of_nonneg_left (glue_deriv_le i _) (by positivity))
    (glue_deriv_le _ _) (abs_nonneg _) (by positivity)

lemma bump_deriv_le {ε:ℝ} (hp: 0 < ε) (n:ℕ) (x:ℝ) :
    |iteratedDeriv n (bump ε) x| ≤
      (((n:ℝ)+1)*(12^n*(n.factorial:ℝ)^2))/∫ t, raw ε t:= by
  unfold bump
  rw [iteratedDeriv_div_const, abs_div, abs_of_pos (raw_integral hp)]
  exact div_le_div_of_nonneg_right (raw_deriv_le _ _ _) (raw_integral hp).le

private lemma weighted_half (N:ℕ) :
    (∑ n ∈ range N, ((n:ℝ)+1)*(1/2)^n) ≤ 4:= by
  suffices (∑ n ∈ range N, ((n:ℝ)+1)*(1/2)^n) +
      (2*(N:ℝ)+4)*(1/2)^N = 4 by
    exact le_trans (le_add_of_nonneg_right (by positivity)) this.le
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    push_cast
    linarith

lemma factorial_sum_le {M:ℝ} (hM: 0 < M) (f:ℝ → ℝ)
    (h: ∀ n x, |iteratedDeriv n f x| ≤ (((n:ℝ)+1)*(12^n*(n.factorial:ℝ)^2))/M)
    (x:ℝ) (N:ℕ) :
    (∑ n ∈ range (N+1), |iteratedDeriv n f x| / (24^n*(n.factorial:ℝ)^2)) ≤ 4/M:= by
  apply le_trans _ (div_le_div_of_nonneg_right (weighted_half (N+1)) hM.le)
  rw [sum_div]
  apply sum_le_sum
  intro n _
  have hn: 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_div_of_nonneg_right (h n x) (by positivity: 0 ≤ 24^n*(n.factorial:ℝ)^2)).trans
  refine le_of_eq ?_
  rw [show (1/2:ℝ) = 12/24 by norm_num, div_pow]
  field_simp

lemma bump_sum_le {ε:ℝ} (hp: 0 < ε) (x:ℝ) (N:ℕ) :
    (∑ n ∈ range (N+1), |iteratedDeriv n (bump ε) x| /
      (24^n*(n.factorial:ℝ)^2)) ≤ 4/∫ t, raw ε t :=
  factorial_sum_le (raw_integral hp) _ (bump_deriv_le hp) x N

end P61.Base.Seed
end

-- ShiftHat27
section
open Finset MeasureTheory ComplexConjugate
open scoped ContDiff

namespace P61.Base.ShiftHat

structure Table where
  I: Type
  s: Finset I
  x: I → ℝ
  w: I → ℂ

def hat (f:ℝ → ℂ) (z:ℝ):ℂ:= ∫ y, f y*e (-z*y)

namespace Table

variable (P Q: Table)

def mass:ℂ:= ∑ i ∈ P.s, P.w i
def variation:ℝ:= ∑ i ∈ P.s, ‖P.w i‖
def symbol (z:ℝ):ℂ:= ∑ i ∈ P.s, P.w i*e (z*P.x i)
def radius (R:ℝ): Prop:= ∀ i ∈ P.s, |P.x i| ≤ R

lemma symbol_zero: P.symbol 0 = P.mass:= by
  simp [symbol, mass, e]

def prod: Table where
  I:= P.I × Q.I
  s:= P.s ×ˢ Q.s
  x i:= P.x i.1+Q.x i.2
  w i:= P.w i.1*Q.w i.2

lemma prod_symbol (z:ℝ): (P.prod Q).symbol z = P.symbol z*Q.symbol z:= by
  simp only [symbol, prod, sum_product, sum_mul_sum, mul_add, e_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma prod_mass: (P.prod Q).mass = P.mass*Q.mass:= by
  simpa only [symbol_zero] using P.prod_symbol Q 0

lemma prod_variation: (P.prod Q).variation = P.variation*Q.variation:= by
  simp only [variation, prod, sum_product, sum_mul_sum, norm_mul]

lemma prod_radius {R S:ℝ} (hP: P.radius R) (hQ: Q.radius S) :
    (P.prod Q).radius (R+S) := by
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := mem_product.mp hi
  exact (abs_add_le _ _).trans (add_le_add (hP _ hi₁) (hQ _ hi₂))

lemma combine (S: Finset ℕ) (F:ℕ → Table) (r:ℕ → ℝ)
    (h: ∀ ℓ ∈ S, (F ℓ).radius (r ℓ)) :
    ∃ P: Table, P.radius (∑ ℓ ∈ S, r ℓ) ∧
      P.variation = (∏ ℓ ∈ S, (F ℓ).variation) ∧
      ∀ z, P.symbol z = ∏ ℓ ∈ S, (F ℓ).symbol z:= by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨Unit, {()}, fun _ => 0, fun _ => 1⟩, ?_⟩
    simp [radius, variation, symbol, e]
  | @insert ℓ S hℓ ih =>
    obtain ⟨T, hr, hv, hz⟩ := ih (fun n hn => h n (mem_insert_of_mem hn))
    refine ⟨(F ℓ).prod T, ?_, ?_, ?_⟩
    · rw [sum_insert hℓ]
      exact (F ℓ).prod_radius T (h ℓ (mem_insert_self ..)) hr
    · rw [prod_variation, hv, prod_insert hℓ]
    · intro z
      rw [prod_symbol, hz, prod_insert hℓ]

def point (M:ℕ) (h:ℝ) (v:ℕ):ℝ :=
  h/M*((v:ℝ)-((M:ℝ)-1)/2)

def grid (M:ℕ) (h η:ℝ): Table where
  I:= ℕ
  s:= range M
  x:= point M h
  w v:= e (η*point M h v)/M

lemma grid_radius (M:ℕ) {h:ℝ} (hh: 0 ≤ h) (η:ℝ) :
    (grid M h η).radius (h/2) := by
  change ∀ v ∈ range M, |point M h v| ≤ h/2
  intro v hv
  have hv' : (v:ℝ)+1 ≤ M:= by exact_mod_cast (show v+1 ≤ M from mem_range.mp hv)
  have hv₀: 0 ≤ (v:ℝ) := by positivity
  have hM: 0 < (M:ℝ) := by linarith
  rw [point, abs_mul, abs_of_nonneg (div_nonneg hh hM.le)]
  calc
    _ ≤ h/M*((M:ℝ)/2) :=
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        (div_nonneg hh hM.le)
    _ = _:= by field_simp

lemma grid_variation {M:ℕ} (hM: 0 < M) (h η:ℝ) :
    (grid M h η).variation = 1:= by
  have hp: (M:ℝ) ≠ 0:= by exact_mod_cast hM.ne'
  simp only [grid, variation, norm_div, norm_e, Complex.norm_natCast, sum_const, card_range,
    nsmul_eq_mul]
  field_simp

lemma grid_symbol (M:ℕ) (h η z:ℝ) :
    (grid M h η).symbol z = Interpolation.grid M ((z+η)*h)/M:= by
  simp only [grid, symbol, Interpolation.grid, sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [div_mul_eq_mul_div, ← e_add]
  unfold point
  congr 2
  ring

def pair (h x:ℝ): Table where
  I:= Bool
  s:= univ
  x b:= if b then h/2 else -(h/2)
  w:= shiftPair x

lemma pair_radius {h:ℝ} (hh: 0 ≤ h) (x:ℝ): (pair h x).radius (h/2) := by
  change ∀ b: Bool, b ∈ univ → |if b then h/2 else -(h/2)| ≤ h/2
  intro b _
  cases b <;> simp [abs_of_nonneg (div_nonneg hh (by norm_num: (0:ℝ) ≤ 2))]

lemma pair_variation (h x:ℝ): (pair h x).variation = 2:= by
  change (∑ b: Bool, ‖shiftPair x b‖) = 2
  rw [Fintype.sum_bool]
  norm_num [shiftPair, norm_e]

lemma pair_symbol (h x z:ℝ) :
    (pair h x).symbol z = e (z * -(h/2))*(1-e (z*h+x)) :=
  shiftPair_response _ _ _

lemma pair_mass (h x:ℝ): (pair h x).mass = 1-e x:= by
  rw [← symbol_zero, pair_symbol, zero_mul, zero_mul, zero_add, show e 0 = 1 by simp [e], one_mul]

def coeff (i: P.I):ℂ:= P.w i/P.mass

lemma normalized (hm: P.mass ≠ 0): (∑ i ∈ P.s, P.coeff i) = 1:= by
  unfold coeff
  rw [← sum_div]
  exact div_self hm

lemma cost_eq: (∑ i ∈ P.s, ‖P.coeff i‖) = P.variation / ‖P.mass‖ := by
  simp only [coeff, norm_div, variation, sum_div]

lemma cost_le {C:ℝ} (hm: P.mass ≠ 0) (h: P.variation ≤ C * ‖P.mass‖) :
    (∑ i ∈ P.s, ‖P.coeff i‖) ≤ C:= by
  rw [P.cost_eq]
  exact (div_le_iff₀ (norm_pos_iff.mpr hm)).mpr h

def G (φ:ℝ → ℝ) (y:ℝ):ℂ:= ∑ i ∈ P.s, P.coeff i*(φ (y+P.x i):ℂ)

def J (φ:ℝ → ℝ) (ξ y:ℝ):ℂ:= e (ξ*y)*P.G φ y

variable {φ:ℝ → ℝ} {H a R S C:ℝ}

lemma radius_G (hp: P.radius S) (hr: Seed.Radius φ R) (y:ℝ) (hy: P.G φ y ≠ 0) :
    |y| ≤ R+S:= by
  by_contra h
  apply hy
  refine sum_eq_zero fun i hi => ?_
  have hz: φ (y+P.x i) = 0:= by
    by_contra hn
    exact h (calc
      |y| = |y+P.x i-P.x i| := by rw [add_sub_cancel_right]
      _ ≤ _:= (abs_sub _ _).trans (add_le_add (hr _ hn) (hp _ hi)))
  rw [hz, Complex.ofReal_zero, mul_zero]

lemma radius_J (hp: P.radius S) (hr: Seed.Radius φ R) (ξ y:ℝ)
    (hy: P.J φ ξ y ≠ 0): |y| ≤ R+S :=
  P.radius_G hp hr y (right_ne_zero_of_mul hy)

private lemma sumBounds (hH: 0 < H): SumBounds (gevrey H) where
  zero:= by simpa using gevrey.const hH 0
  add:= fun hf hg => hf.add hg
  scale:= fun hf z => hf.mul (gevrey.const hH z)
  mono:= fun hf h => hf.mono h

lemma gevrey_G (hf: gevrey H (fun y => (φ y:ℂ)) a)
    (hm: P.mass ≠ 0) (hv: P.variation ≤ C * ‖P.mass‖) :
    gevrey H (P.G φ) (C*a) := by
  refine gevrey.mono ((sumBounds hf.pos).sum P.s
    (fun i y => P.coeff i*(φ (y+P.x i):ℂ)) (fun i => ‖P.coeff i‖ * a) ?_) ?_
  · intro i _
    have h:= hf.affine 1 (P.x i) hf.pos (by simp)
    simpa only [one_mul] using (gevrey.const hf.pos (P.coeff i)).mul h
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (P.cost_le hm hv) hf.nonneg

lemma smooth_J (hf: gevrey H (fun y => (φ y:ℂ)) a)
    (hm: P.mass ≠ 0) (hv: P.variation ≤ C * ‖P.mass‖) (ξ:ℝ) :
    ContDiff ℝ ∞ (P.J φ ξ) := by
  refine ContDiff.mul ?_ (P.gevrey_G hf hm hv).smooth
  unfold e
  exact (ContDiff.mul (Seed.ofReal_smooth_iff.mpr (by fun_prop)) contDiff_const).cexp

def bar: Table:= { P with w:= fun i => conj (P.w i) }

lemma bar_mass: P.bar.mass = conj P.mass:= by
  simp only [mass, bar, map_sum]

lemma bar_variation: P.bar.variation = P.variation:= by
  simp [variation, bar]

lemma bar_bar: P.bar.bar = P:= by
  simp [bar]

private lemma e_neg (x:ℝ): e (-x) = conj (e x) := by
  rw [e, e, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma bar_symbol (z:ℝ): P.bar.symbol (-z) = conj (P.symbol z) := by
  simp only [symbol, bar, neg_mul, e_neg, map_sum, map_mul]

lemma conj_J (φ:ℝ → ℝ) (ξ y:ℝ): P.bar.J φ (-ξ) y = conj (P.J φ ξ y) := by
  simp only [J, G, coeff, mass, neg_mul, e_neg, map_sum, map_mul, map_div₀,
    Complex.conj_ofReal, bar]

lemma hat_J (hc: Continuous φ) (hr: Seed.Radius φ R) (ξ z:ℝ) :
    hat (P.J φ ξ) z =
      hat (fun y => (φ y:ℂ)) (z-ξ)*P.symbol (z-ξ)/P.mass:= by
  let F:= fun y:ℝ => (φ y:ℂ)*e (-(z-ξ)*y)
  have hF: Integrable F:= by
    have hcont: Continuous F:= by unfold F e; fun_prop
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a:= -R) (b:= R)) ?_)
    intro y hy
    exact abs_le.mp (hr _ (fun he => hy (by simp [F, he])))
  let c:= fun i => P.coeff i*e ((z-ξ)*P.x i)
  have hi (i: P.I) (_: i ∈ P.s) :
      Integrable (fun y => c i*F (y+P.x i)) :=
    (hF.comp_add_right (P.x i)).const_mul _
  have he (y:ℝ) :
      P.J φ ξ y*e (-z*y) = ∑ i ∈ P.s, c i*F (y+P.x i) := by
    rw [J, G, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = P.coeff i*(φ (y+P.x i):ℂ)*(e (ξ*y)*e (-z*y)) := by ring
      _ = P.coeff i*(φ (y+P.x i):ℂ) *
          (e ((z-ξ)*P.x i)*e (-(z-ξ)*(y+P.x i))) := by
        rw [← e_add, ← e_add]
        congr 2
        ring
      _ = _:= by unfold c F; ring
  unfold hat
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul, integral_add_right_eq_self]
  rw [symbol, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold c coeff F
  ring

lemma interpolate (hr: Seed.Radius φ (1/10)) (hc: Continuous φ)
    (hφ: (∫ y, φ y) = 1) (hp: P.radius (4/11)) (hm: P.mass ≠ 0)
    {ι: Type} [DecidableEq ι] (ζ: ι → ℝ) (i t: ι)
    (hz: t ≠ i → P.symbol (ζ t-ζ i) = 0) :
    (∫ y in Set.Icc (-(1/2:ℝ)) (1/2), P.J φ (ζ i) y*e (-(ζ t)*y)) =
      if t = i then 1 else 0:= by
  have hs (y:ℝ) (hy: y ∉ Set.Icc (-(1/2:ℝ)) (1/2)) :
      P.J φ (ζ i) y*e (-(ζ t)*y) = 0:= by
    by_contra hn
    exact hy (abs_le.mp ((P.radius_J hp hr _ _ (left_ne_zero_of_mul hn)).trans (by norm_num)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  change hat (P.J φ (ζ i)) (ζ t) = _
  rw [P.hat_J hc hr]
  by_cases h: t = i
  · rw [if_pos h, h, sub_self, P.symbol_zero]
    have h0: hat (fun y => (φ y:ℂ)) 0 = 1:= by
      simp [hat, e, integral_complex_ofReal, hφ]
    rw [h0, one_mul, div_self hm]
  · rw [if_neg h, hz h, mul_zero, zero_div]

lemma bump_gevrey {ε:ℝ} (hε: 0 < ε) :
    gevrey 24 (fun y => (Seed.bump ε y:ℂ)) (4/∫ t, Seed.raw ε t) := by
  refine ⟨by norm_num, Seed.ofReal_smooth_iff.mpr (Seed.bump_smooth _), fun y n => ?_⟩
  unfold gevreyTerm gevreyWeight
  rw [Seed.ofReal_sum (Seed.bump_smooth ε)]
  exact Seed.bump_sum_le hε y n

lemma bump_interpolate (hp: P.radius (4/11)) (hm: P.mass ≠ 0)
    {ι: Type} [DecidableEq ι] (ζ: ι → ℝ) (i t: ι)
    (hz: t ≠ i → P.symbol (ζ t-ζ i) = 0) :
    (∫ y in Set.Icc (-(1/2:ℝ)) (1/2),
      P.J (Seed.bump (1/10)) (ζ i) y*e (-(ζ t)*y)) = if t = i then 1 else 0:= by
  have b:= Seed.bump_bell (by norm_num: (0:ℝ) < 1/10)
  exact P.interpolate b.radius b.cont b.mass hp hm ζ i t hz

end Table
end P61.Base.ShiftHat
end

-- ShiftFar27
section
open Finset

namespace P61.Interpolation

lemma grid_second_moment (M:ℕ) :
    ∑ v ∈ range M, ((v:ℝ)-((M:ℝ)-1)/2)^2 =
      ((M:ℝ)^3-M)/12:= by
  let p (v:ℕ):ℝ:= ((v:ℝ)-M/2)^3/3-v/12
  calc
    _ = ∑ v ∈ range M, (p (v+1)-p v) := by
      refine sum_congr rfl fun v _ => ?_
      unfold p
      push_cast
      ring
    _ = _:= by
      rw [sum_range_sub]
      unfold p
      push_cast
      ring

private lemma pair_error (y:ℝ) :
    ‖e y+e (-y)-2‖ ≤ (2*Real.pi)^2*y^2:= by
  have he: e (-y)*e y = 1:= by rw [← e_add, neg_add_cancel]; simp [e]
  have hsq: (e y+e (-y)-2)*e y = (e y-1)^2:= by
    rw [sub_mul, add_mul, he]
    ring
  have h: ‖e y-1‖ ≤ 2*Real.pi * |y| := by
    simpa only [show e 0 = 1 by simp [e], sub_zero] using e_lipschitz y 0
  calc
    ‖e y+e (-y)-2‖ = ‖(e y+e (-y)-2)*e y‖ := by rw [norm_mul, norm_e, mul_one]
    _ = ‖e y-1‖ ^ 2:= by rw [hsq, norm_pow]
    _ ≤ (2*Real.pi * |y|)^2:= pow_le_pow_left₀ (norm_nonneg _) h _
    _ = _:= by rw [mul_pow, sq_abs]

lemma norm_grid_div_le_one {M:ℕ} (hM: 0 < M) (x:ℝ) :
    ‖grid M x/M‖ ≤ 1:= by
  have hp: (0:ℝ) < M:= by exact_mod_cast hM
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp, one_mul, grid]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

lemma norm_grid_div_sub_one {M:ℕ} (hM: 0 < M) (x:ℝ) :
    ‖grid M x/M-1‖ ≤ Real.pi^2/6*x^2:= by
  have hp: (0:ℝ) < M:= by exact_mod_cast hM
  have hn: (M:ℂ) ≠ 0:= by exact_mod_cast hM.ne'
  let f (v:ℕ):ℝ:= x/M*((v:ℝ)-((M:ℝ)-1)/2)
  have href: ∑ v ∈ range M, e (-(f v)) = grid M x:= by
    change _ = ∑ v ∈ range M, e (f v)
    rw [← sum_range_reflect (fun v => e (f v)) M]
    refine sum_congr rfl fun v hv => ?_
    congr 1
    have hv' := mem_range.mp hv
    unfold f
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hpair: 2*(grid M x-M) =
      ∑ v ∈ range M, (e (f v)+e (-(f v))-2) := by
    rw [sum_sub_distrib, sum_add_distrib, href, sum_const, card_range, nsmul_eq_mul]
    change 2*(grid M x-M) = grid M x+grid M x-M*2
    ring
  rw [div_sub_one hn, norm_div, Complex.norm_natCast, div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ) by norm_num)
  calc
    _ = ‖2*(grid M x-M)‖ := by rw [norm_mul]; norm_num
    _ ≤ ∑ v ∈ range M, (2*Real.pi)^2*(f v)^2:= by
      rw [hpair]
      exact (norm_sum_le _ _).trans (sum_le_sum fun v _ => pair_error (f v))
    _ = (2*Real.pi)^2*((x/M)^2*(((M:ℝ)^3-M)/12)) := by
      unfold f
      simp only [mul_pow (x/M), ← mul_sum, grid_second_moment]
    _ ≤ (2*Real.pi)^2*((x/M)^2*((M:ℝ)^3/12)) := by
      gcongr
      exact sub_le_self _ hp.le
    _ = _:= by field_simp; ring

end P61.Interpolation

namespace P61.Base

open P61.Interpolation

private lemma sum_layer_diffs (f:ℕ → ℝ) (hf: Antitone f)
    (hp: ∀ k, 0 ≤ f k) (S: Finset ℕ) (n:ℕ) (hn: ∀ ℓ ∈ S, n ≤ ℓ) :
    ∑ ℓ ∈ S, (f ℓ-f (ℓ+1)) ≤ f n:= by
  induction S using Finset.strongInductionOn generalizing n with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, sum_empty]
      exact hp n
    let k:= S.min' hS
    have hk: k ∈ S:= min'_mem S hS
    have hnext: ∀ ℓ ∈ S.erase k, k+1 ≤ ℓ:= by
      intro ℓ hℓ
      obtain ⟨hne, hm⟩ := mem_erase.mp hℓ
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (min'_le S ℓ hm) (Ne.symm hne))
    have ht:= ih _ (erase_ssubset hk) (k+1) hnext
    rw [← add_sum_erase _ _ hk]
    linarith only [ht, hf (hn k hk)]

private lemma prod_error_le_sum (g:ℕ → ℂ) (S: Finset ℕ)
    (hg: ∀ k ∈ S, ‖g k‖ ≤ 1) :
    ‖(∏ k ∈ S, g k)-1‖ ≤ ∑ k ∈ S, ‖g k-1‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [prod_insert hk, sum_insert hk]
    have ht:= ih (fun ℓ hℓ => hg ℓ (mem_insert_of_mem hℓ))
    rw [show g k*(∏ ℓ ∈ S, g ℓ)-1 =
      (g k-1)+g k*((∏ ℓ ∈ S, g ℓ)-1) by ring]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg k (mem_insert_self _ _))).trans ht

variable (B: Base)

private lemma div_pow_antitone {x:ℝ} (hx: 0 ≤ x) :
    Antitone (fun ℓ:ℕ => x/B.α^ℓ) := by
  intro j k hjk
  exact div_le_div_of_nonneg_left hx (pow_pos B.alpha_pos j)
    (pow_le_pow_right₀ (by linarith [B.alpha_ge]) hjk)

lemma shiftLayerRadius_le (S: Finset ℕ) :
    ∑ ℓ ∈ S, B.q/B.α^ℓ/2 ≤ 4/11:= by
  let f (ℓ:ℕ) := (4/11:ℝ)/B.α^ℓ
  have hp (k:ℕ): 0 ≤ f k:= div_nonneg (by norm_num) (pow_pos B.alpha_pos _).le
  have hstep (ℓ:ℕ): B.q/B.α^ℓ/2 ≤ f ℓ-f (ℓ+1) := by
    have ha:= B.alpha_pos
    unfold f
    rw [pow_succ]
    field_simp
    nlinarith [B.hq₂, B.alpha_ge]
  refine (sum_le_sum fun ℓ _ => hstep ℓ).trans ?_
  simpa only [f, pow_zero, div_one] using
    sum_layer_diffs f (B.div_pow_antitone (by norm_num)) hp S 0 (fun _ _ => Nat.zero_le _)

lemma shiftFarProd_sub_one_le (M:ℕ → ℕ) (i:ℕ × ℤ) (S: Finset ℕ)
    (hM: ∀ ℓ ∈ S, 0 < M ℓ) (n:ℕ) (hn: ∀ ℓ ∈ S, n ≤ ℓ) :
    ‖(∏ ℓ ∈ S, grid (M ℓ) (B.lam i/B.α^ℓ)/M ℓ)-1‖ ≤
      7/4*(B.mass i/B.α^n)^2:= by
  let x (ℓ:ℕ) := B.mass i/B.α^ℓ
  let f (ℓ:ℕ) := 7/4*(x ℓ)^2
  have hm: 0 ≤ B.mass i:= abs_nonneg _
  have hx (ℓ:ℕ): 0 ≤ x ℓ:= div_nonneg hm (pow_pos B.alpha_pos _).le
  have hf: Antitone f:= by
    intro j k hjk
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hx k) (B.div_pow_antitone hm hjk) _) (by norm_num)
  have hp (k:ℕ): 0 ≤ f k:= mul_nonneg (by norm_num) (sq_nonneg _)
  have hpi: Real.pi^2/6 ≤ 5/3:= by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine (prod_error_le_sum _ S (fun ℓ hℓ => norm_grid_div_le_one (hM ℓ hℓ) _)).trans ?_
  refine le_trans (sum_le_sum ?_) (sum_layer_diffs f hf hp S n hn)
  intro ℓ hℓ
  have hstep: (x (ℓ+1))^2 ≤ (x ℓ)^2/100:= by
    have ha: 100 ≤ B.α^2:= by nlinarith [B.alpha_ge]
    unfold x
    rw [pow_succ B.α ℓ, ← div_div, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) ha
  refine (norm_grid_div_sub_one (hM ℓ hℓ) _).trans ?_
  have he: (B.lam i/B.α^ℓ)^2 = (x ℓ)^2:= by
    unfold x mass
    rw [div_pow, div_pow, sq_abs]
  rw [he]
  unfold f
  linarith only [hstep, mul_le_mul_of_nonneg_right hpi (sq_nonneg (x ℓ)), sq_nonneg (x ℓ)]

lemma shiftFarProd_error (M:ℕ → ℕ) (i:ℕ × ℤ) (S: Finset ℕ)
    (hM: ∀ ℓ ∈ S, 0 < M ℓ) (hS: ∀ ℓ ∈ S, 2*B.mass i ≤ B.α^ℓ) :
    ‖(∏ ℓ ∈ S, grid (M ℓ) (B.lam i/B.α^ℓ)/M ℓ)-1‖ ≤ 7/16:= by
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs, prod_empty, sub_self, norm_zero]
    norm_num
  let k:= S.min' hs
  have h: B.mass i/B.α^k ≤ 1/2:= by
    rw [div_le_iff₀ (pow_pos B.alpha_pos k)]
    linarith [hS k (min'_mem S hs)]
  have hp: 0 ≤ B.mass i/B.α^k:= div_nonneg (abs_nonneg _) (pow_pos B.alpha_pos _).le
  refine (B.shiftFarProd_sub_one_le M i S hM k (fun ℓ hℓ => min'_le S ℓ hℓ)).trans ?_
  linarith only [pow_le_pow_left₀ hp h 2]

lemma shiftFarProd_lower_two (M:ℕ → ℕ) (i:ℕ × ℤ) (S: Finset ℕ)
    (hM: ∀ ℓ ∈ S, 0 < M ℓ) (hS: ∀ ℓ ∈ S, 2*B.mass i ≤ B.α^ℓ) :
    9/16 ≤ ‖∏ ℓ ∈ S, grid (M ℓ) (B.lam i/B.α^ℓ)/M ℓ‖ := by
  have h:= B.shiftFarProd_error M i S hM hS
  have ht:= norm_le_norm_sub_add (1:ℂ)
    (∏ ℓ ∈ S, grid (M ℓ) (B.lam i/B.α^ℓ)/M ℓ)
  rw [norm_one, norm_sub_rev] at ht
  linarith

lemma shiftFarProd_lower {M:ℕ} (hM: 0 < M) (i:ℕ × ℤ) (S: Finset ℕ)
    (hS: ∀ ℓ ∈ S, 8*B.mass i < B.α^ℓ) :
    1/2 ≤ ‖∏ ℓ ∈ S, grid M (B.lam i/B.α^ℓ)/M‖ := by
  refine le_trans (by norm_num: (1:ℝ)/2 ≤ 9/16)
    (B.shiftFarProd_lower_two (fun _ => M) i S (fun _ _ => hM) ?_)
  intro ℓ hℓ
  linarith [hS ℓ hℓ, show 0 ≤ B.mass i from abs_nonneg _]

end P61.Base
end

-- ShiftAssemble27
section
open Finset MeasureTheory ComplexConjugate
open scoped ContDiff

namespace P61.Base.ShiftHat

variable (B: Base)

def freq (i:ℕ × ℤ):ℝ:= B.lam i/B.q
def step (ℓ:ℕ):ℝ:= B.q/B.α^ℓ
def signed (i:ℕ × ℤ):ℤ:= (-1)^i.1*i.2

lemma step_pos (ℓ:ℕ): 0 < step B ℓ:= div_pos B.q_pos (pow_pos B.alpha_pos _)

lemma freq_step (i:ℕ × ℤ) (ℓ:ℕ) :
    freq B i*step B ℓ = B.lam i/B.α^ℓ:= by
  unfold freq step
  rw [← mul_div_assoc, div_mul_cancel₀ _ B.q_pos.ne']

lemma freq_own_step (i:ℕ × ℤ) :
    freq B i*step B i.1 = signed i:= by
  rw [freq_step, lam, neg_pow]
  unfold signed
  push_cast
  have ha:= B.alpha_pos
  field_simp

def gridSize (E: Finset (ℕ × ℤ)) := 2*E.sup (fun i => i.2.natAbs)+1

lemma gridSize_pos (E: Finset (ℕ × ℤ)): 0 < gridSize E:= Nat.succ_pos _

variable {E: Finset (ℕ × ℤ)} {i t:ℕ × ℤ}

lemma signed_bound (hi: i ∈ E): |signed i| ≤ ((E.sup (fun t => t.2.natAbs):ℕ):ℤ) := by
  rw [signed, abs_mul, abs_neg_one_pow, one_mul, ← Int.natCast_natAbs]
  exact_mod_cast (Finset.le_sup (f:= fun t:ℕ × ℤ => t.2.natAbs) hi)

lemma target_zero (hi: i ∈ E) (ht: t ∈ E) (hne: t ≠ i) (h: i.1 = t.1) :
    (Table.grid (gridSize E) (step B i.1) 0).symbol (freq B t-freq B i) = 0:= by
  have hk: signed t-signed i ≠ 0:= by
    rw [signed, signed, h, ← mul_sub]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.mpr
      (fun he => hne (Prod.ext h.symm he)))
  have hb: |signed t-signed i| < (gridSize E:ℤ) := by
    unfold gridSize
    have:= (abs_sub _ _).trans (add_le_add (signed_bound ht) (signed_bound hi))
    omega
  have he: (freq B t-freq B i)*step B i.1 = ((signed t-signed i:ℤ):ℝ) := by
    rw [sub_mul, freq_own_step, h, freq_own_step, Int.cast_sub]
  rw [Table.grid_symbol, add_zero, he, Interpolation.grid_zero hk (by exact_mod_cast hb),
    zero_div]

lemma far_zero (ht: t ∈ E) (hk: t.2 ≠ 0) (i:ℕ × ℤ) :
    (Table.grid (gridSize E) (step B t.1) (freq B i)).symbol (freq B t-freq B i) = 0:= by
  have hn: signed t ≠ 0:= mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
  have hb: |signed t| < (gridSize E:ℤ) := by
    unfold gridSize
    have:= signed_bound ht
    omega
  rw [Table.grid_symbol, sub_add_cancel, freq_own_step,
    Interpolation.grid_zero hn (by exact_mod_cast hb), zero_div]

def others (E: Finset (ℕ × ℤ)) (i:ℕ × ℤ) := (E.image Prod.fst).erase i.1
def distant (E: Finset (ℕ × ℤ)) (i:ℕ × ℤ) :=
  (others E i).filter fun ℓ => 2*B.mass i ≤ B.α^ℓ
def nearby (E: Finset (ℕ × ℤ)) (i:ℕ × ℤ) :=
  (others E i).filter fun ℓ => ¬ 2*B.mass i ≤ B.α^ℓ

lemma displacement (hi: i ∈ E) :
    step B i.1/2+(∑ ℓ ∈ distant B E i, step B ℓ/2) +
      (∑ ℓ ∈ nearby B E i, step B ℓ/2) ≤ 4/11:= by
  unfold distant nearby others
  rw [add_assoc, sum_filter_add_sum_filter_not, add_sum_erase _ (fun ℓ => step B ℓ/2)
    (show i.1 ∈ E.image Prod.fst from mem_image_of_mem Prod.fst hi)]
  exact B.shiftLayerRadius_le _

def budget (E: Finset (ℕ × ℤ)) (i:ℕ × ℤ) :=
  2*(2*B.mass i^2)^(nearby B E i).card

structure IsRow (E: Finset (ℕ × ℤ)) (i:ℕ × ℤ) (P: Table): Prop where
  radius: P.radius (4/11)
  mass: P.mass ≠ 0
  cost: P.variation ≤ budget B E i * ‖P.mass‖
  zero: ∀ t ∈ E, t ≠ i → P.symbol (freq B t-freq B i) = 0

lemma exists_row (hE: ∀ t ∈ E, t.2 ≠ 0) (hi: i ∈ E): ∃ P, IsRow B E i P:= by
  let T:= Table.grid (gridSize E) (step B i.1) 0
  let F:= fun ℓ => Table.grid (gridSize E) (step B ℓ) (freq B i)
  let N:= fun ℓ => Table.pair (step B ℓ) (B.lam i/B.α^ℓ)
  have hM:= gridSize_pos E
  have hT: T.mass = 1:= by
    unfold T
    rw [← Table.symbol_zero, Table.grid_symbol, add_zero, zero_mul, Interpolation.grid_origin]
    exact div_self (by exact_mod_cast hM.ne')
  obtain ⟨U, hu, hv, hz⟩ :=
    Table.combine (distant B E i) F (fun ℓ => step B ℓ/2)
      (fun ℓ _ => Table.grid_radius _ (step_pos B ℓ).le _)
  obtain ⟨V, hr, hw, hy⟩ :=
    Table.combine (nearby B E i) N (fun ℓ => step B ℓ/2)
      (fun ℓ _ => Table.pair_radius (step_pos B ℓ).le _)
  have hU: 9/16 ≤ ‖U.mass‖ := by
    rw [← Table.symbol_zero, hz]
    simp only [F, Table.grid_symbol, zero_add, freq_step]
    exact B.shiftFarProd_lower_two (fun _ => gridSize E) i _ (fun _ _ => hM)
      (fun _ h => (mem_filter.mp h).2)
  have hV: V.mass = ∏ ℓ ∈ nearby B E i, (1-e (B.lam i/B.α^ℓ)) := by
    rw [← Table.symbol_zero, hy]
    simp only [N, Table.symbol_zero, Table.pair_mass]
  have hd (ℓ) (hℓ: ℓ ∈ nearby B E i): i.1 ≠ ℓ ∧ B.α^ℓ ≤ 8*B.mass i:= by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hℓ
    exact ⟨(mem_erase.mp h₁).1.symm, by linarith [show 0 ≤ B.mass i from abs_nonneg _]⟩
  obtain ⟨hm, hc⟩ := B.shiftNearProduct (hE i hi) _ hd
    (norm_pos_iff.mp (by linarith: 0 < ‖U.mass‖)) (by linarith: 1 ≤ 2 * ‖U.mass‖)
  refine ⟨(T.prod U).prod V, ?_, ?_, ?_, ?_⟩
  · have h:= (T.prod U).prod_radius V
      (T.prod_radius U (Table.grid_radius _ (step_pos B _).le _) hu) hr
    exact fun a ha => (h _ ha).trans (displacement B hi)
  · rw [Table.prod_mass, Table.prod_mass, hT, one_mul, hV]
    exact hm
  · simp only [F, Table.grid_variation hM, prod_const_one] at hv
    simp only [N, Table.pair_variation, prod_const] at hw
    rw [Table.prod_variation, Table.prod_variation, hv, hw, Table.prod_mass,
      Table.prod_mass, hT, one_mul, hV, show T.variation = 1 from Table.grid_variation hM _ _]
    simpa only [budget, mul_one, one_mul] using hc
  · intro t ht hne
    rw [Table.prod_symbol, Table.prod_symbol]
    by_cases h: i.1 = t.1
    · rw [show T.symbol _ = 0 from target_zero B hi ht hne h, zero_mul, zero_mul]
    have ho: t.1 ∈ others E i :=
      mem_erase.mpr ⟨Ne.symm h, mem_image_of_mem _ ht⟩
    by_cases hf: 2*B.mass i ≤ B.α^t.1
    · have hu₀: U.symbol (freq B t-freq B i) = 0:= by
        rw [hz]
        exact prod_eq_zero (mem_filter.mpr ⟨ho, hf⟩) (far_zero B ht (hE t ht) i)
      rw [hu₀, mul_zero, zero_mul]
    · have hv₀: V.symbol (freq B t-freq B i) = 0:= by
        rw [hy]
        exact prod_eq_zero (mem_filter.mpr ⟨ho, hf⟩) (B.shiftPair_zero i t)
      rw [hv₀, mul_zero]

lemma layer_count (E: Finset (ℕ × ℤ)) (hk: i.2 ≠ 0) :
    B.α^(nearby B E i).card ≤ 2*B.mass i:= by
  let D:= nearby B E i
  have ha: 1 ≤ B.α:= by linarith [B.alpha_ge]
  have hi: B.α^i.1 ≤ B.mass i:= by
    rw [B.mass_eq]
    have hk' : (1:ℤ) ≤ |i.2| := Int.add_one_le_of_lt (abs_pos.mpr hk)
    exact le_mul_of_one_le_right (pow_pos B.alpha_pos _).le (by exact_mod_cast hk')
  have hj: i.1 ∉ D:= fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  by_contra! h
  have hh: insert i.1 D ⊆ range D.card:= by
    intro ℓ hℓ
    have he: B.α^ℓ ≤ 2*B.mass i:= by
      rcases mem_insert.mp hℓ with rfl | he
      · linarith [show 0 ≤ B.mass i from abs_nonneg _]
      · exact (lt_of_not_ge (mem_filter.mp he).2).le
    exact mem_range.mpr (lt_of_not_ge fun hn => h.not_ge
      ((pow_le_pow_right₀ ha hn).trans he))
  have hc:= card_le_card hh
  rw [card_insert_of_notMem hj, card_range] at hc
  omega

lemma log_cost {α m:ℝ} {d:ℕ} (ha: 1 < α) (hm: 0 < m) (hd: α^d ≤ 2*m) :
    (2*m^2)^d ≤ Real.exp (4*Real.log (2+m)^2/Real.log α) := by
  have ha₀: 0 < α:= zero_lt_one.trans ha
  have hA:= Real.log_pos ha
  have hl: 0 ≤ Real.log (2+m) := Real.log_nonneg (by linarith)
  have h₁:= Real.log_le_log (pow_pos ha₀ _) hd
  rw [Real.log_pow] at h₁
  have h₂: (2*m)^3 ≤ (2+m)^4:= by
    nlinarith only [hm, sq_nonneg m, sq_nonneg (m^2)]
  have h₃: 2*m^2 ≤ (2+m)^3:= by
    nlinarith only [hm, sq_nonneg m, pow_pos hm 3]
  have h₂' := Real.log_le_log (by positivity) h₂
  have h₃' := Real.log_le_log (by positivity) h₃
  rw [Real.log_pow, Real.log_pow] at h₂'
  rw [Real.log_pow] at h₃'
  norm_num at h₂' h₃'
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
      Real.log_pow, le_div_iff₀ hA]
  calc
    _ ≤ d*(3*Real.log (2+m))*Real.log α:= by gcongr
    _ = (3*(d*Real.log α))*Real.log (2+m) := by ring
    _ ≤ (4*Real.log (2+m))*Real.log (2+m) :=
      mul_le_mul_of_nonneg_right (by linarith) hl
    _ = _:= by ring

def cost (i:ℕ × ℤ) := 2*Real.exp (4*Real.log (2+B.mass i)^2/Real.log B.α)

lemma budget_le_cost (E: Finset (ℕ × ℤ)) (hk: i.2 ≠ 0) :
    budget B E i ≤ cost B i:= by
  have hm: 0 < B.mass i:= by
    rw [B.mass_eq]
    exact mul_pos (pow_pos B.alpha_pos _) (abs_pos.mpr (by exact_mod_cast hk))
  exact mul_le_mul_of_nonneg_left
    (log_cost (by linarith [B.alpha_ge]) hm (layer_count B E hk)) (by norm_num)

lemma freq_bar (i:ℕ × ℤ): freq B (barFreq i) = -freq B i:= by
  simp [freq, lam, barFreq, neg_div]

lemma budget_bar (E: Finset (ℕ × ℤ)) (i:ℕ × ℤ) :
    budget B E (barFreq i) = budget B E i:= by
  simp [budget, nearby, others, mass_eq, barFreq]

lemma IsRow.bar {P: Table} (h: IsRow B E i P) (hb: ∀ t ∈ E, barFreq t ∈ E) :
    IsRow B E (barFreq i) P.bar:= by
  refine ⟨h.radius, ?_, ?_, ?_⟩
  · rw [Table.bar_mass]
    exact (map_ne_zero _).mpr h.mass
  · rw [Table.bar_variation, Table.bar_mass, budget_bar]
    simpa using h.cost
  · intro t ht hne
    have hn: barFreq t ≠ i:= fun he => hne (by rw [← he, barFreq_barFreq])
    rw [show freq B t-freq B (barFreq i) = -(freq B (barFreq t)-freq B i) by
      rw [freq_bar, freq_bar]; ring, Table.bar_symbol, h.zero _ (hb t ht) hn, map_zero]

lemma exists_family (hE: ∀ t ∈ E, t.2 ≠ 0) (hb: ∀ t ∈ E, barFreq t ∈ E) :
    ∃ U: (ℕ × ℤ) → Table, ∀ i ∈ E, IsRow B E i (U i) ∧ U (barFreq i) = (U i).bar:= by
  let: Nonempty Table:= ⟨Table.pair 0 0⟩
  choose! U hu using fun i (hi: i ∈ E) => exists_row B hE hi
  refine ⟨fun i => if 0 < i.2 then U i else (U (barFreq i)).bar, fun i hi => ?_⟩
  dsimp only
  have hn:= hE i hi
  have he: (barFreq i).2 = -i.2:= rfl
  rcases lt_or_gt_of_ne hn with hn | hn
  · rw [if_neg hn.not_gt, if_pos (show 0 < (barFreq i).2 by omega)]
    refine ⟨?_, (Table.bar_bar _).symm⟩
    simpa only [barFreq_barFreq] using IsRow.bar B (hu _ (hb _ hi)) hb
  · rw [if_pos hn, if_neg (show ¬ 0 < (barFreq i).2 by omega), barFreq_barFreq]
    exact ⟨hu _ hi, rfl⟩

def bumpCost:= 4/∫ t, Seed.raw (1/10) t
def envelope (P: Table):ℝ → ℂ:= P.G (Seed.bump (1/10))
def interp (U: (ℕ × ℤ) → Table) (i:ℕ × ℤ):ℝ → ℂ :=
  (U i).J (Seed.bump (1/10)) (freq B i)

structure Row (E: Finset (ℕ × ℤ)) (U: (ℕ × ℤ) → Table) (i:ℕ × ℤ): Prop where
  shifts: (U i).radius (4/11)
  normalized: (∑ r ∈ (U i).s, (U i).coeff r) = 1
  variation: (∑ r ∈ (U i).s, ‖(U i).coeff r‖) ≤ cost B i
  gevreyG: gevrey 24 (envelope (U i)) (cost B i*bumpCost)
  supportG: ∀ y, envelope (U i) y ≠ 0 → |y| ≤ 51/110
  supportJ: ∀ y, interp B U i y ≠ 0 → |y| ≤ 51/110
  smooth: ContDiff ℝ ∞ (interp B U i)
  conjugate: ∀ y, interp B U (barFreq i) y = conj (interp B U i y)
  eval: ∀ t ∈ E, (∫ y in Set.Icc (-(1/2:ℝ)) (1/2),
    interp B U i y*e (-(freq B t)*y)) = if t = i then 1 else 0

lemma finite_interpolation (hE: ∀ t ∈ E, t.2 ≠ 0) (hb: ∀ t ∈ E, barFreq t ∈ E) :
    ∃ U, ∀ i ∈ E, Row B E U i:= by
  obtain ⟨U, hu⟩ := exists_family B hE hb
  refine ⟨U, fun i hi => ?_⟩
  obtain ⟨h, he⟩ := hu _ hi
  have hc:= h.cost.trans (mul_le_mul_of_nonneg_right
    (budget_le_cost B E (hE i hi)) (norm_nonneg _))
  have hε: (0:ℝ) < 1/10:= by norm_num
  have hp:= (Seed.bump_bell hε).radius
  have hg:= Table.bump_gevrey hε
  refine ⟨h.radius, (U i).normalized h.mass, (U i).cost_le h.mass hc,
    (U i).gevrey_G hg h.mass hc, ?_, ?_, (U i).smooth_J hg h.mass hc _, ?_, ?_⟩
  · exact fun y hy => ((U i).radius_G h.radius hp y hy).trans (by norm_num)
  · exact fun y hy => ((U i).radius_J h.radius hp (freq B i) y hy).trans (by norm_num)
  · intro y
    rw [interp, he, freq_bar]
    exact (U i).conj_J _ _ _
  · exact fun t ht => (U i).bump_interpolate h.radius h.mass (freq B) i t (h.zero t ht)

end P61.Base.ShiftHat
end

-- ShiftCost27
section
open Real

namespace P61.Base.ShiftHat

variable {m τ C:ℝ}

private lemma log_cube (hm: 1 ≤ m) :
    log (2+m)^3 ≤ 768*√(√m) := by
  have hn: 0 ≤ m:= zero_le_one.trans hm
  have hp: 0 < 2+m:= by linarith
  have hl: 0 ≤ log (2+m) := log_nonneg (by linarith)
  have hx: exp (log (2+m)/4) ≤ 2*√(√m) := by
    apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (by positivity)
    rw [← exp_nat_mul, show (↑(4:ℕ):ℝ)*(log (2+m)/4) = log (2+m) by push_cast; ring,
      exp_log hp, mul_pow, show (4:ℕ) = 2*2 by decide,
      pow_mul (√(√m)), sq_sqrt (sqrt_nonneg _), sq_sqrt hn]
    norm_num
    linarith
  have hv:= Real.pow_div_factorial_le_exp (log (2+m)/4) (by positivity) 3
  norm_num [Nat.factorial] at hv
  linarith only [hv, hx]

private def cubicRate (τ:ℝ) := √(τ/128)/3072

private lemma log_envelope (hτ: 0 < τ) (hm: 1 ≤ m) :
    5*log m+4*log (2+m)^2 ≤
      9*(9/cubicRate τ)^2+√(τ*√m/128)/4:= by
  let l:= log (2+m)
  have hp: 0 < m:= zero_lt_one.trans_le hm
  have hl: 1 ≤ l:= by
    unfold l
    rw [← exp_le_exp, exp_log (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hl' : log m ≤ l:= log_le_log hp (by linarith)
  have hc: 0 < cubicRate τ:= by unfold cubicRate; positivity
  have hx: cubicRate τ*l^3 ≤ √(τ*√m/128)/4:= by
    refine (mul_le_mul_of_nonneg_left (log_cube hm) hc.le).trans_eq ?_
    rw [show τ*√m/128 = τ/128*√m by ring, sqrt_mul (by positivity)]
    unfold cubicRate
    ring
  change 5*log m+4*l^2 ≤ _
  refine le_trans (b:= 9*l^2) (by nlinarith only [hl, hl']) ?_
  by_cases h: l ≤ 9/cubicRate τ
  · have h₀: 0 ≤ l:= zero_le_one.trans hl
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · have hb:= (div_le_iff₀ hc).mp (le_of_not_ge h)
    have h₁: 9*l^2 ≤ cubicRate τ*l^3:= by
      linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg l)]
    exact le_add_of_nonneg_of_le (by positivity) (h₁.trans hx)

lemma uniform_cost (hτ: 0 < τ) (hC: 0 ≤ C) :
    ∃ U:ℝ, 1 ≤ U ∧ ∀ m:ℝ, 1 ≤ m →
      m^5*(2*exp (4*log (2+m)^2)*C) ≤ U*exp (√(τ*√m/128)/4) := by
  let A:= 9*(9/cubicRate τ)^2
  refine ⟨max 1 (2*C*exp A), le_max_left _ _, fun m hm => ?_⟩
  have hp: 0 < m:= zero_lt_one.trans_le hm
  have he: exp (5*log m) = m^5:= by
    simpa only [Nat.cast_ofNat, exp_log hp] using exp_nat_mul (log m) 5
  calc
    _ = 2*C*exp (5*log m+4*log (2+m)^2) := by rw [exp_add, he]; ring
    _ ≤ 2*C*exp (A+√(τ*√m/128)/4) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (log_envelope hτ hm)) (by positivity)
    _ ≤ _:= by
      rw [exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

lemma cost_envelope (hτ: 0 < τ) :
    ∃ U:ℝ, 1 ≤ U ∧ ∀ (B: Base) (i:ℕ × ℤ), B.Valid i →
      B.mass i^5*(cost B i*bumpCost) ≤ U*exp (√(τ*√(B.mass i)/128)/4) := by
  have hc: 0 ≤ bumpCost :=
    div_nonneg (by norm_num) (Seed.raw_integral (by norm_num: (0:ℝ) < 1/10)).le
  obtain ⟨U, hu, he⟩ := uniform_cost hτ hc
  refine ⟨U, hu, fun B i hi => ?_⟩
  have hm:= B.one_le_mass hi
  have ha: 1 ≤ log B.α:= by
    rw [← exp_le_exp, exp_log B.alpha_pos]
    linarith [Real.exp_one_lt_d9, B.alpha_ge]
  have hm' := zero_le_one.trans hm
  refine le_trans ?_ (he _ hm)
  unfold cost
  gcongr
  exact div_le_self (by positivity) ha

def phaseThreshold (τ:ℝ) := (4*SeedDecay.loss (τ/256) 1)^2

private lemma rounded (B: Base) (s:ℝ) :
    exp (s/2)*√B.α ≤ B.α^(⌊s/log B.α⌋₊ + 1) := by
  have ha: 0 < log B.α:= log_pos (by linarith [B.alpha_ge])
  have hn:= (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s/log B.α))
  have h₀: 0 ≤ (⌊s/log B.α⌋₊ : ℝ)*log B.α:= by positivity
  have hp:= B.alpha_pos
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (exp_pos _).ne'
    (by positivity), log_exp, log_sqrt hp.le, log_pow, Nat.cast_add, Nat.cast_one]
  linarith only [h₀, hn]

lemma last_phase (hτ: 0 < τ) (B: Base) (hB: phaseThreshold τ ≤ B.α) (i:ℕ × ℤ) :
    |B.mu i| * B.α⁻¹^(⌊(τ*√(B.mass i)/128)/log B.α⌋₊ + 1) ≤ 1/4:= by
  let s:= τ*√(B.mass i)/128
  have hm: 0 ≤ B.mass i:= abs_nonneg _
  have h:= SeedDecay.polynomial_bound (show 0 < τ/256 by positivity) hm 1
  rw [pow_one, show τ/256*√(B.mass i) = s/2 by unfold s; ring] at h
  have h₁: 4*SeedDecay.loss (τ/256) 1 ≤ √B.α:= by
    exact le_of_sq_le_sq (hB.trans_eq (sq_sqrt B.alpha_pos.le).symm) (sqrt_nonneg _)
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos B.alpha_pos _) (by norm_num),
    one_mul]
  calc
    _ ≤ SeedDecay.loss (τ/256) 1*exp (s/2)*4 :=
      mul_le_mul_of_nonneg_right ((B.abs_mu_le_mass i).trans h) (by norm_num)
    _ = exp (s/2)*(4*SeedDecay.loss (τ/256) 1) := by ring
    _ ≤ exp (s/2)*√B.α:= mul_le_mul_of_nonneg_left h₁ (exp_pos _).le
    _ ≤ _:= rounded B s

end P61.Base.ShiftHat
end

-- FourPhase
section
open Finset ComplexConjugate

namespace P61.Base

namespace FourPhase

def Axis (z:ℂ): Prop :=
  z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I

def diag (b: Bool) (z:ℂ):ℝ :=
  if b then z.re+z.im else z.re-z.im

def flipSign (x:ℝ):ℝ:= if 0 ≤ x then -1 else 1

def pick (z:ℂ):ℂ :=
  ⟨(flipSign (diag true z)+flipSign (diag false z))/2,
   (flipSign (diag true z)-flipSign (diag false z))/2⟩

lemma pick_axis (z:ℂ): Axis (pick z) := by
  by_cases hp: 0 ≤ diag true z <;> by_cases hm: 0 ≤ diag false z
  · right; left; apply Complex.ext <;> norm_num [pick, flipSign, hp, hm]
  · right; right; right; apply Complex.ext <;> norm_num [pick, flipSign, hp, hm]
  · right; right; left; apply Complex.ext <;> norm_num [pick, flipSign, hp, hm]
  · left; apply Complex.ext <;> norm_num [pick, flipSign, hp, hm]

lemma pick_conj (z:ℂ): pick (conj z) = conj (pick z) := by
  have hp: diag true (conj z) = diag false z:= by simp [diag, sub_eq_add_neg]
  have hm: diag false (conj z) = diag true z:= by simp [diag]
  apply Complex.ext <;> simp only [pick, hp, hm, Complex.conj_re, Complex.conj_im] <;> ring

lemma diag_pick (b: Bool) (z:ℂ) :
    diag b (pick z) = flipSign (diag b z) := by
  cases b <;> simp [pick, diag] <;> ring

lemma diag_add (b: Bool) (z w:ℂ): diag b (z+w) = diag b z+diag b w:= by
  cases b <;> simp [diag] <;> ring

lemma diag_sub (b: Bool) (z w:ℂ): diag b (z-w) = diag b z-diag b w:= by
  cases b <;> simp [diag] <;> ring

lemma diag_smul (b: Bool) (t:ℝ) (z:ℂ): diag b (t • z) = t*diag b z:= by
  cases b <;> simp [diag] <;> ring

lemma norm_sq (z:ℂ): ‖z‖ ^ 2 = z.re^2+z.im^2:= by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma diag_error (b: Bool) (z:ℂ) {R:ℝ} (hr: 0 < R)
    (hz: ‖z‖ ≤ 2/3*R): |diag b z| ≤ 17/18*R:= by
  have hs: ‖z‖ ^ 2 ≤ (2/3*R)^2:= by gcongr
  rw [norm_sq] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  cases b <;> simp only [diag, Bool.false_eq_true, ite_true, ite_false] <;>
    nlinarith [sq_nonneg (z.re-z.im), sq_nonneg (z.re+z.im), sq_nonneg R]

lemma norm_bound (z:ℂ) {s:ℝ} (hs: 0 ≤ s)
    (hz: ∀ b, |diag b z| ≤ s): ‖z‖ ≤ s:= by
  have u: |diag true z| ^ 2 ≤ s^2:= by gcongr; exact hz true
  have v: |diag false z| ^ 2 ≤ s^2:= by gcongr; exact hz false
  rw [sq_abs] at u v
  simp [diag] at u v
  apply le_of_sq_le_sq _ hs
  rw [norm_sq]
  linarith

lemma scalar_step {x y t R:ℝ} (ht: 0 < t)
    (hx: |x| ≤ t*R) (hy: |y-R*flipSign x| ≤ 17/18*R) :
    |(1/(1+t/2))*x+((t/2)/(1+t/2))*y| ≤ t*(35/36)*R:= by
  have hm: |x+t/2*(R*flipSign x)| ≤ t/2*R:= by
    rw [abs_le] at hx ⊢
    unfold flipSign
    split <;> constructor <;> nlinarith
  have he: |t/2*(y-R*flipSign x)| ≤ t/2*(17/18*R) := by
    rw [abs_mul, abs_of_pos (by positivity: 0 < t/2)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have h: |x+t/2*y| ≤ t*(35/36)*R:= by
    rw [show x+t/2*y = x+t/2*(R*flipSign x) +
      t/2*(y-R*flipSign x) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  rw [show 1/(1+t/2)*x+t/2/(1+t/2)*y =
    (x+t/2*y)/(1+t/2) by ring, abs_div,
    abs_of_pos (by positivity: 0 < 1+t/2)]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans h

end FourPhase

open FourPhase

structure PhaseRealizes (B: Base) (E: Finset (ℕ × ℤ)) (W:ℕ × ℤ → ℝ)
    (R:ℝ) (L Q:ℕ): Prop where
  radius: 0 < R
  weight: ∀ i ∈ E, 1 ≤ W i
  even: ∀ i ∈ E, W (barFreq i) = W i
  length: L ≤ Q
  approx: ∀ a:ℕ × ℤ → ℂ, (∀ i ∈ E, Axis (a i)) →
    (∀ i ∈ E, a (barFreq i) = conj (a i)) →
    ∃ ρ: WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ‖B.coeff ρ L i-(R/W i) • a i‖ * W i ≤ 2/3*R

variable {B: Base} {E: Finset (ℕ × ℤ)} {W:ℕ × ℤ → ℝ} {R:ℝ} {L Q:ℕ}

namespace PhaseRealizes

lemma normalized (h: B.PhaseRealizes E W R L Q) (a:ℕ × ℤ → ℂ)
    (ha: ∀ i ∈ E, Axis (a i)) (hc: ∀ i ∈ E, a (barFreq i) = conj (a i)) :
    ∃ ρ: WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ‖W i • B.coeff ρ L i-R • a i‖ ≤ 2/3*R:= by
  obtain ⟨ρ, hρ, he⟩ := h.approx a ha hc
  refine ⟨ρ, hρ, fun i hi => ?_⟩
  have hw: 0 < W i:= lt_of_lt_of_le zero_lt_one (h.weight i hi)
  have eq: W i • (B.coeff ρ L i-(R/W i) • a i) =
      W i • B.coeff ρ L i-R • a i:= by
    rw [smul_sub, smul_smul, show W i*(R/W i) = R by field_simp]
  rw [← eq, norm_smul, Real.norm_eq_abs, abs_of_pos hw, mul_comm]
  exact he i hi

lemma step (h: B.PhaseRealizes E W R L Q) {t:ℝ} (ht: 0 < t)
    {ρ: WordDensity} (hρ: B.Consistent ρ Q)
    (hu: ∀ i ∈ E, ∀ b, |diag b (W i • B.coeff ρ L i)| ≤ t*R) :
    ∃ ρ' : WordDensity, B.Consistent ρ' Q ∧
      ∀ i ∈ E, ∀ b, |diag b (W i • B.coeff ρ' L i)| ≤ t*(35/36)*R:= by
  let a:= fun i => pick (W i • B.coeff ρ L i)
  have ha: ∀ i ∈ E, a (barFreq i) = conj (a i) := by
    intro i hi
    unfold a
    rw [h.even i hi, B.coeff_bar, ← pick_conj]
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨σ, hσ, hs⟩ := h.normalized a (fun i _ => pick_axis _) ha
  let p:= 1/(1+t/2)
  let q:= t/2/(1+t/2)
  have hp: 0 ≤ p:= by unfold p; positivity
  have hq: 0 ≤ q:= by unfold q; positivity
  have hsum: p+q = 1:= by
    unfold p q
    rw [← add_div, div_self (by positivity)]
  refine ⟨mixDensity p q ρ σ, hρ.mix hσ hp hq hsum, ?_⟩
  intro i hi b
  have he:= diag_error b _ h.radius (hs i hi)
  rw [diag_sub, diag_smul b R, show a i = pick _ from rfl, diag_pick] at he
  rw [coeff_mix hρ hσ h.length, smul_add, smul_comm (W i) p, smul_comm (W i) q,
    diag_add, diag_smul b p, diag_smul b q]
  exact scalar_step ht (hu i hi b) he

lemma iterate (h: B.PhaseRealizes E W R L Q) (n:ℕ) :
    ∃ ρ: WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ E, ∀ b, |diag b (W i • B.coeff ρ L i)| ≤ 2*(35/36)^n*R:= by
  induction n with
  | zero =>
    obtain ⟨ρ, hρ, hs⟩ := h.normalized (fun _ => 1) (fun _ _ => Or.inl rfl)
      (fun _ _ => by simp)
    refine ⟨ρ, hρ, ?_⟩
    intro i hi b
    have he:= diag_error b _ h.radius (hs i hi)
    rw [diag_sub, diag_smul b R, show diag b 1 = 1 by cases b <;> simp [FourPhase.diag],
      mul_one, abs_le] at he
    rw [pow_zero, abs_le]
    constructor <;> linarith [h.radius]
  | succ n ih =>
    obtain ⟨ρ, hρ, hu⟩ := ih
    rw [pow_succ, ← mul_assoc]
    exact h.step (by positivity) hρ hu

lemma small (h: B.PhaseRealizes E W R L Q) {η:ℝ} (hη: 0 < η) :
    ∃ ρ: WordDensity, B.Consistent ρ Q ∧ ∀ i ∈ E, ‖B.coeff ρ L i‖ ≤ η:= by
  have hr:= h.radius
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη (by positivity: 0 < 2*R))
    (by norm_num: (35/36:ℝ) < 1)
  obtain ⟨ρ, hρ, hs⟩ := h.iterate n
  refine ⟨ρ, hρ, ?_⟩
  intro i hi
  have hd:= norm_bound _ (by positivity: 0 ≤ 2*(35/36:ℝ)^n*R) (hs i hi)
  have hw:= h.weight i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith: 0 ≤ W i)] at hd
  refine (le_mul_of_one_le_left (norm_nonneg _) hw).trans (hd.trans ?_)
  linarith [(lt_div_iff₀ (by positivity: 0 < 2*R)).mp hn]

end PhaseRealizes

def PhaseLaws (B: Base): Prop :=
  ∀ E: Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀:ℕ, ∃ L ≥ L₀, ∃ W R, ∀ Q ≥ L, B.PhaseRealizes E W R L Q

lemma PhaseLaws.densityLaws (h: B.PhaseLaws): B.DensityLaws:= by
  intro N hN η hη L₀
  let E:= B.freqSet N ∪ (B.freqSet N).image barFreq
  have he: E.Nonempty:= by
    refine ⟨B.reduced 1, mem_union_left _ (B.reduced_mem (by decide) ?_)⟩
    exact Nat.succ_le_of_lt hN
  have hv: ∀ i ∈ E, B.Valid i:= by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact B.freqSet_valid hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    simpa only [Valid, barFreq, neg_ne_zero, dvd_neg] using B.freqSet_valid hj
  have hb: ∀ i ∈ E, barFreq i ∈ E:= by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [barFreq_barFreq]
    exact mem_union_left _ hj
  obtain ⟨L, hL, W, R, hw⟩ := h E he hv hb L₀
  refine ⟨L, hL, fun Q hQ => ?_⟩
  have hr:= hw Q (by omega)
  obtain ⟨ρ, hρ, hs⟩ := hr.small hη
  exact ⟨ρ, hρ, fun i hi => hs i (mem_union_left _ hi)⟩

end P61.Base
end

-- FourPhaseBlocks
section
open Finset ComplexConjugate

namespace P61.Base

structure PhaseBlockEstimate (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ)
    (E: Finset (ℕ × ℤ)) (W:ℕ × ℤ → ℝ) (R:ℝ) (L:ℕ): Prop where
  radius: 0 < R
  weight: ∀ i ∈ E, 1 ≤ W i
  even: ∀ i ∈ E, W (barFreq i) = W i
  initial: ∀ i ∈ E, ‖B.blockCoeff v p 0 L i‖ * W i ≤ R/3
  remainder: ∀ s:ℕ × ℤ → ℂ, (∀ i ∈ E, FourPhase.Axis (s i)) →
    (∀ i ∈ E, s (barFreq i) = conj (s i)) →
    ∃ H A, SmallBlocks H δ κ A ∧ ∀ i ∈ E,
      ‖B.blockCoeff v p H L i-B.blockCoeff v p 0 L i-(R/W i) • s i‖ * W i ≤ R/3

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {δ κ R:ℝ}
  {E: Finset (ℕ × ℤ)} {W:ℕ × ℤ → ℝ} {L Q:ℕ}

lemma PhaseBlockEstimate.one (h: B.PhaseBlockEstimate v p δ κ E W R L)
    (h₀: B.Initial v p δ κ) (s:ℕ × ℤ → ℂ) (ha: ∀ i ∈ E, FourPhase.Axis (s i))
    (hc: ∀ i ∈ E, s (barFreq i) = conj (s i)) :
    ∃ ρ: WordDensity, (∀ Q, B.Consistent ρ Q) ∧
      ∀ i ∈ E, ‖B.coeff ρ L i-(R/W i) • s i‖ * W i ≤ 2/3*R:= by
  obtain ⟨H, A, hs, he⟩ := h.remainder s ha hc
  exact h₀.realize_one (a:= fun i => (R/W i) • s i) hs
    (fun i hi => zero_le_one.trans (h.weight i hi)) h.initial he

lemma PhaseBlockEstimate.realizes (h: B.PhaseBlockEstimate v p δ κ E W R L)
    (h₀: B.Initial v p δ κ) (hL: L ≤ Q): B.PhaseRealizes E W R L Q:= by
  refine ⟨h.radius, h.weight, h.even, hL, ?_⟩
  intro s ha hc
  obtain ⟨ρ, hρ, he⟩ := h.one h₀ s ha hc
  exact ⟨ρ, hρ Q, he⟩

def PhaseBlockEstimates (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ): Prop :=
  ∀ E: Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀:ℕ, ∃ L ≥ L₀, ∃ W R, B.PhaseBlockEstimate v p δ κ E W R L

lemma PhaseBlockEstimates.phaseLaws (h: B.PhaseBlockEstimates v p δ κ)
    (h₀: B.Initial v p δ κ): B.PhaseLaws:= by
  intro E hE hv hb L₀
  obtain ⟨L, hL, W, R, he⟩ := h E hE hv hb L₀
  exact ⟨L, hL, W, R, fun _ hQ => he.realizes h₀ hQ⟩

lemma PhaseBlockEstimates.densityLaws (h: B.PhaseBlockEstimates v p δ κ)
    (h₀: B.Initial v p δ κ): B.DensityLaws :=
  (h.phaseLaws h₀).densityLaws

end P61.Base
end

-- PhaseEnvelope
section
open Finset ComplexConjugate

namespace P61.Base

structure PhaseEnvelope (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ)
    (E: Finset (ℕ × ℤ)) (T:ℕ × ℤ → ℝ) (L:ℕ): Prop where
  pos: ∀ i ∈ E, 0 < T i
  even: ∀ i ∈ E, T (barFreq i) = T i
  initial: ∀ i ∈ E, ‖B.blockCoeff v p 0 L i‖ ≤ T i/3
  remainder: ∀ s:ℕ × ℤ → ℂ, (∀ i ∈ E, FourPhase.Axis (s i)) →
    (∀ i ∈ E, s (barFreq i) = conj (s i)) →
    ∃ H A, SmallBlocks H δ κ A ∧ ∀ i ∈ E,
      ‖B.blockCoeff v p H L i-B.blockCoeff v p 0 L i-T i • s i‖ ≤ T i/3

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {δ κ:ℝ}
  {E: Finset (ℕ × ℤ)} {T:ℕ × ℤ → ℝ} {L:ℕ}

lemma PhaseEnvelope.rescale (h: B.PhaseEnvelope v p δ κ E T L) {R:ℝ}
    (hr: 0 < R) (ht: ∀ i ∈ E, T i ≤ R) :
    B.PhaseBlockEstimate v p δ κ E (fun i => R/T i) R L:= by
  have mul {i} (hi: i ∈ E) {a:ℝ} (ha: a ≤ T i/3) :
      a*(R/T i) ≤ R/3:= by
    have hp:= h.pos i hi
    calc
      _ ≤ T i/3*(R/T i) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _:= by field_simp
  refine ⟨hr, fun i hi => (one_le_div (h.pos i hi)).mpr (ht i hi),
    fun i hi => by rw [h.even i hi], fun i hi => mul hi (h.initial i hi), ?_⟩
  intro s ha hc
  obtain ⟨H, A, hs, he⟩ := h.remainder s ha hc
  refine ⟨H, A, hs, ?_⟩
  intro i hi
  have hp:= h.pos i hi
  have heq: R/(R/T i) = T i:= by field_simp
  rw [heq]
  exact mul hi (he i hi)

lemma PhaseEnvelope.toEstimate (h: B.PhaseEnvelope v p δ κ E T L) :
    ∃ W R, B.PhaseBlockEstimate v p δ κ E W R L:= by
  have hn: ∀ i ∈ E, 0 ≤ T i:= fun i hi => (h.pos i hi).le
  let R:= 1+∑ i ∈ E, T i
  have hr: 0 < R:= add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg hn)
  refine ⟨_, _, h.rescale hr ?_⟩
  intro i hi
  exact (single_le_sum hn hi).trans (le_add_of_nonneg_left zero_le_one)

def PhaseEnvelopes (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ): Prop :=
  ∀ E: Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀:ℕ, ∃ L ≥ L₀, ∃ T, B.PhaseEnvelope v p δ κ E T L

lemma PhaseEnvelopes.estimates (h: B.PhaseEnvelopes v p δ κ) :
    B.PhaseBlockEstimates v p δ κ:= by
  intro E hE hv hb L₀
  obtain ⟨L, hL, T, he⟩ := h E hE hv hb L₀
  exact ⟨L, hL, he.toEstimate⟩

lemma PhaseEnvelopes.densityLaws (h: B.PhaseEnvelopes v p δ κ)
    (h₀: B.Initial v p δ κ): B.DensityLaws:= h.estimates.densityLaws h₀

end P61.Base
end

-- PhaseBudget
section
open Real ComplexConjugate

namespace P61.Base

lemma SeedDecay.initial_beta {B: Base} {H C β τ:ℝ} {i:ℕ × ℤ} {X:ℝ}
    (hH: 0 < H) (hC: 0 ≤ C) (hτ: τ ≤ (√H)⁻¹/2)
    (hB: 3*SeedDecay.constant C H 2 ≤ β*B.α) (hi: i.2 ≠ 0)
    (h: SeedDecay.Moments B H C 2 i X) :
    X*SeedDecay.weight B τ i ≤ β*B.α⁻¹/3:= by
  have hc:= mul_nonneg (SeedDecay.constant_nonneg hC hH 2) (sq_nonneg B.α⁻¹)
  refine (SeedDecay.weighted hc hτ (SeedDecay.decay hH hC hi h)).trans ?_
  have hu:= mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ B.alpha_pos).mpr hB) B.r_pos.le
  linarith only [hu]

namespace PhaseBudget

structure Params where
  H:ℝ
  C:ℝ
  τ:ℝ
  β:ℝ
  D:ℝ
  Hpos: 0 < H
  Cnonneg: 0 ≤ C
  τpos: 0 < τ
  rate: τ ≤ (√H)⁻¹/2
  βpos: 0 < β
  Dnonneg: 0 ≤ D

namespace Params

variable (P: Params) {B: Base} {i:ℕ × ℤ} {L:ℕ} {E: Finset (ℕ × ℤ)}
    {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {δ κ:ℝ}

def cutoff:ℝ:= max (3*SeedDecay.constant P.C P.H 2/P.β) ((3*P.D)^2)

def radius (B: Base):ℝ:= P.β*B.α⁻¹

def weight (B: Base) := SeedDecay.weight B P.τ

def target (B: Base) (i:ℕ × ℤ):ℝ:= P.radius B/P.weight B i

lemma radius_pos (B: Base): 0 < P.radius B:= mul_pos P.βpos B.r_pos

lemma weight_ge (B: Base) (i:ℕ × ℤ): 1 ≤ P.weight B i :=
  SeedDecay.one_le_weight B P.τpos.le i

lemma weight_bar (B: Base) (i:ℕ × ℤ): P.weight B (barFreq i) = P.weight B i:= by
  simp [weight, SeedDecay.weight, B.mass_eq, barFreq]

lemma target_pos (B: Base) (i:ℕ × ℤ): 0 < P.target B i :=
  div_pos (P.radius_pos B) (zero_lt_one.trans_le (P.weight_ge B i))

lemma exists_large (A₀:ℝ) :
    ∃ B: Base, A₀ ≤ B.α ∧ P.cutoff ≤ B.α:= by
  obtain ⟨N, hN⟩ := exists_nat_gt (max A₀ P.cutoff)
  obtain ⟨B, hB⟩ := P61.exists_base N
  have ha: (N:ℝ) ≤ B.a:= by exact_mod_cast hB
  have hal: (B.a:ℝ) ≤ B.α:= by rw [B.hα]; exact le_add_of_nonneg_right B.q_pos.le
  exact ⟨B, max_le_iff.mp (hN.le.trans (ha.trans hal))⟩

lemma initial (hB: P.cutoff ≤ B.α) (hi: B.Valid i)
    (h: SeedDecay.Moments B P.H P.C 2 i ‖B.blockCoeff v p 0 L i‖) :
    ‖B.blockCoeff v p 0 L i‖ * P.weight B i ≤ P.radius B/3:= by
  have hb:= (div_le_iff₀ P.βpos).mp (max_le_iff.mp hB).1
  rw [mul_comm B.α] at hb
  exact SeedDecay.initial_beta P.Hpos P.Cnonneg P.rate hb hi.1 h

lemma error_le (hB: P.cutoff ≤ B.α) :
    P.D*√(B.α⁻¹)*P.radius B ≤ P.radius B/3:= by
  have hb: (3*P.D)^2 ≤ B.α:= (max_le_iff.mp hB).2
  have hs: (3*P.D*√(B.α⁻¹))^2 ≤ 1:= by
    rw [mul_pow, Real.sq_sqrt B.r_pos.le, mul_inv_le_iff₀ B.alpha_pos, one_mul]
    exact hb
  have hd: P.D*√(B.α⁻¹) ≤ 1/3:= by nlinarith only [hs]
  exact (mul_le_mul_of_nonneg_right hd (P.radius_pos B).le).trans_eq (by ring)

def ResponseAt (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ)
    (E: Finset (ℕ × ℤ)) (L:ℕ): Prop :=
  ∀ s:ℕ × ℤ → ℂ, (∀ i ∈ E, FourPhase.Axis (s i)) →
    (∀ i ∈ E, s (barFreq i) = conj (s i)) →
    ∃ G A, SmallBlocks G δ κ A ∧ ∀ i ∈ E,
      ‖B.blockCoeff v p G L i-B.blockCoeff v p 0 L i-P.target B i • s i‖ *
        P.weight B i ≤ P.D*√(B.α⁻¹)*P.radius B

def Moments (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ): Prop :=
  ∀ L:ℕ, 2 ≤ L → ∀ i, B.Valid i →
    SeedDecay.Moments B P.H P.C 2 i ‖B.blockCoeff v p 0 L i‖

def Responses (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ): Prop :=
  ∀ E: Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) →
    (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀:ℕ, ∃ L ≥ max L₀ 2, P.ResponseAt B v p δ κ E L

lemma estimate (hB: P.cutoff ≤ B.α) (hv: ∀ i ∈ E, B.Valid i)
    (hm: ∀ i ∈ E, SeedDecay.Moments B P.H P.C 2 i ‖B.blockCoeff v p 0 L i‖)
    (hr: P.ResponseAt B v p δ κ E L) :
    B.PhaseBlockEstimate v p δ κ E (P.weight B) (P.radius B) L:= by
  refine ⟨P.radius_pos B, fun i _ => P.weight_ge B i, fun i _ => P.weight_bar B i,
    fun i hi => P.initial hB (hv i hi) (hm i hi), ?_⟩
  intro s ha hc
  obtain ⟨G, A, hg, he⟩ := hr s ha hc
  exact ⟨G, A, hg, fun i hi => (he i hi).trans (P.error_le hB)⟩

lemma envelope (h: B.PhaseBlockEstimate v p δ κ E (P.weight B) (P.radius B) L) :
    B.PhaseEnvelope v p δ κ E (P.target B) L:= by
  have unscale (i) {X:ℝ} (hx: X*P.weight B i ≤ P.radius B/3) :
      X ≤ P.target B i/3:= by
    unfold target
    rw [div_right_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le (P.weight_ge B i))).mpr hx
  refine ⟨fun i _ => P.target_pos B i, fun i _ => by simp only [target, P.weight_bar],
    fun i hi => unscale i (h.initial i hi), ?_⟩
  intro s ha hc
  obtain ⟨G, A, hg, he⟩ := h.remainder s ha hc
  exact ⟨G, A, hg, fun i hi => unscale i (he i hi)⟩

lemma at_length (hB: P.cutoff ≤ B.α) (hm: P.Moments B v p)
    (hr: P.Responses B v p δ κ) (hE: E.Nonempty) (hv: ∀ i ∈ E, B.Valid i)
    (hb: ∀ i ∈ E, barFreq i ∈ E) (L₀:ℕ) :
    ∃ L ≥ max L₀ 2, B.PhaseBlockEstimate v p δ κ E (P.weight B) (P.radius B) L ∧
      B.PhaseEnvelope v p δ κ E (P.target B) L:= by
  obtain ⟨L, hL, he⟩ := hr E hE hv hb L₀
  have hx:= P.estimate hB hv (fun i hi => hm L ((le_max_right _ _).trans hL) i (hv i hi)) he
  exact ⟨L, hL, hx, P.envelope hx⟩

lemma envelopes (hB: P.cutoff ≤ B.α) (hm: P.Moments B v p)
    (hr: P.Responses B v p δ κ): B.PhaseEnvelopes v p δ κ:= by
  intro E hE hv hb L₀
  obtain ⟨L, hL, _, he⟩ := P.at_length hB hm hr hE hv hb L₀
  exact ⟨L, (le_max_left _ _).trans hL, P.target B, he⟩

lemma densityLaws (hB: P.cutoff ≤ B.α) (h₀: B.Initial v p δ κ)
    (hm: P.Moments B v p) (hr: P.Responses B v p δ κ): B.DensityLaws :=
  (P.envelopes hB hm hr).densityLaws h₀

end Params
end PhaseBudget
end P61.Base
end

-- PhaseBudgetResponse
section
open Real ComplexConjugate

namespace P61.Base.PhaseBudget.Params

variable (P: Params) {B: Base} {L:ℕ} {E: Finset (ℕ × ℤ)}
    {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {δ κ:ℝ}

lemma axis_inBall (B: Base) (s:ℕ × ℤ → ℂ)
    (ha: ∀ i ∈ E, FourPhase.Axis (s i))
    (hc: ∀ i ∈ E, s (barFreq i) = conj (s i)) :
    InBall E (P.weight B) (P.radius B) (fun i => P.target B i • s i) := by
  constructor
  · intro i hi
    dsimp only
    rw [hc i hi, target, target, P.weight_bar]
    apply Complex.ext <;> simp
  · intro i hi
    have hs: ‖s i‖ = 1:= by
      rcases ha i hi with h | h | h | h <;> simp [h]
    have hw:= zero_lt_one.trans_le (P.weight_ge B i)
    rw [norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_pos (P.target_pos B i),
      target, div_mul_cancel₀ _ hw.ne']

lemma rpow_le (B: Base) :
    P.D*P.radius B*(B.α⁻¹)^(15/16:ℝ) ≤ P.D*√(B.α⁻¹)*P.radius B:= by
  have h: (B.α⁻¹)^(15/16:ℝ) ≤ √(B.α⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge B.r_pos B.r_lt_one.le (by norm_num)
  rw [mul_right_comm P.D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h P.Dnonneg) (P.radius_pos B).le

def BallAt (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ) (δ κ:ℝ)
    (E: Finset (ℕ × ℤ)) (L:ℕ): Prop :=
  ∀ a, InBall E (P.weight B) (P.radius B) a →
    ∃ G A, SmallBlocks G δ κ A ∧ ∀ i ∈ E,
      ‖B.blockCoeff v p G L i-B.blockCoeff v p 0 L i-a i‖ * P.weight B i ≤
        P.D*P.radius B*(B.α⁻¹)^(15/16:ℝ)

lemma response_of_ball (h: P.BallAt B v p δ κ E L) :
    P.ResponseAt B v p δ κ E L:= by
  intro s ha hc
  obtain ⟨G, A, hg, he⟩ := h _ (P.axis_inBall B s ha hc)
  exact ⟨G, A, hg, fun i hi => (he i hi).trans (P.rpow_le B)⟩

lemma responses_of_balls
    (h: ∀ E: Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) →
      (∀ i ∈ E, barFreq i ∈ E) → ∃ L₁, ∀ L ≥ L₁, P.BallAt B v p δ κ E L) :
    P.Responses B v p δ κ:= by
  intro E hE hv hb L₀
  obtain ⟨L₁, he⟩ := h E hE hv hb
  exact ⟨max (max L₀ 2) L₁, le_max_left _ _,
    P.response_of_ball (he _ (le_max_right _ _))⟩

lemma block_of_ball (hB: P.cutoff ≤ B.α) (hv: ∀ i ∈ E, B.Valid i)
    (hm: ∀ i ∈ E, SeedDecay.Moments B P.H P.C 2 i ‖B.blockCoeff v p 0 L i‖)
    (hr: P.BallAt B v p δ κ E L) :
    B.BlockEstimate v p δ κ E (P.weight B) (P.radius B) L:= by
  refine ⟨P.radius_pos B, fun i _ => P.weight_ge B i,
    fun i hi => P.initial hB (hv i hi) (hm i hi), ?_⟩
  intro a ha
  obtain ⟨G, A, hg, he⟩ := hr a ha
  exact ⟨G, A, hg, fun i hi => (he i hi).trans ((P.rpow_le B).trans (P.error_le hB))⟩

end P61.Base.PhaseBudget.Params
end

-- PhaseCost
section
open Real

namespace P61.Base.PhaseCost

open PhaseBudget

def errorFactor (τ U T c₀ c₁:ℝ):ℝ :=
  2*π+Packet.transfer τ*U*Packet.fourierLoss*(16*c₀+128*c₁*T)

structure Plan (P: Params) (δ κ T c₀ c₁:ℝ) where
  U:ℝ
  one_le: 1 ≤ U
  δpos: 0 < δ
  κpos: 0 < κ
  Tnonneg: 0 ≤ T
  zero_nonneg: 0 ≤ c₀
  tail_nonneg: 0 ≤ c₁
  width: 24 ≤ 7*π/P.τ^2
  envelope: ∀ (B: Base) (i:ℕ × ℤ), B.Valid i →
    B.mass i^5*(ShiftHat.cost B i*ShiftHat.bumpCost) ≤
      U*exp (√(Packet.scale B P.τ i)/4)
  β_le: P.β ≤ 1
  budget: 24*(2/κ)*U*P.β ≤ κ*δ/2
  error: errorFactor P.τ U T c₀ c₁ ≤ P.D

namespace Plan

variable {H C τ δ κ T c₀ c₁:ℝ} {P: Params} {B: Base}

lemma exists_plan (hh: 0 < H) (hc: 0 ≤ C) (ht: 0 < τ)
    (hr: τ ≤ (√H)⁻¹/2) (hw: 24 ≤ 7*π/τ^2)
    (hd: 0 < δ) (hk: 0 < κ) (hT: 0 ≤ T) (h₀: 0 ≤ c₀) (h₁: 0 ≤ c₁) :
    ∃ P: Params, P.H = H ∧ P.C = C ∧ P.τ = τ ∧ Nonempty (Plan P δ κ T c₀ c₁) := by
  obtain ⟨U, hu, hg⟩ := ShiftHat.cost_envelope ht
  have hU:= zero_lt_one.trans_le hu
  let β:= min 1 (κ*δ/2/(24*(2/κ)*U))
  have hb: 0 < β:= by unfold β; positivity
  have hcost: 24*(2/κ)*U*β ≤ κ*δ/2 :=
    (le_div_iff₀' (by positivity: 0 < 24*(2/κ)*U)).mp (min_le_right _ _)
  have he: 0 ≤ errorFactor τ U T c₀ c₁:= by
    have hl:= Packet.transfer_pos τ
    have hf: 0 < Packet.fourierLoss:= by norm_num [Packet.fourierLoss]
    unfold errorFactor
    positivity
  refine ⟨⟨H, C, τ, β, errorFactor τ U T c₀ c₁, hh, hc, ht, hr, hb, he⟩,
    rfl, rfl, rfl, ⟨⟨U, hu, hd, hk, hT, h₀, h₁, hw, hg, min_le_left _ _, hcost, le_rfl⟩⟩⟩

def threshold (_Q: Plan P δ κ T c₀ c₁):ℝ :=
  max (max P.cutoff (ShiftHat.phaseThreshold P.τ)) (max (2/κ) (8*T))

variable (Q: Plan P δ κ T c₀ c₁)

lemma thresholds (hB: Q.threshold ≤ B.α) :
    (P.cutoff ≤ B.α ∧ ShiftHat.phaseThreshold P.τ ≤ B.α) ∧
    (2/κ ≤ B.α ∧ 8*T ≤ B.α) := by
  simpa only [threshold, max_le_iff] using hB

lemma upper_ratio (hB: Q.threshold ≤ B.α): 4*T*B.α⁻¹ ≤ 1/2:= by
  rw [mul_inv_le_iff₀ B.alpha_pos]
  linarith only [(Q.thresholds hB).2.2]

lemma last_phase (hB: Q.threshold ≤ B.α) (i:ℕ × ℤ) :
    |B.mu i| * B.α⁻¹^(Packet.interior B P.τ i+1) ≤ 1/4 :=
  ShiftHat.last_phase P.τpos B (Q.thresholds hB).1.2 i

lemma radius_cost (B: Base) :
    24*(2/κ)*B.α*Q.U*P.radius B ≤ κ*δ/2:= by
  unfold Params.radius
  have ha:= B.alpha_pos
  calc
    _ = 24*(2/κ)*Q.U*P.β:= by field_simp
    _ ≤ _:= Q.budget

lemma gain (B: Base): B.α⁻¹*exp (log B.α/16) = (B.α⁻¹)^(15/16:ℝ) := by
  rw [Real.rpow_def_of_pos B.r_pos, Real.log_inv,
    show B.α⁻¹ = exp (-log B.α) by rw [exp_neg, exp_log B.alpha_pos], ← exp_add]
  congr 1
  ring

lemma remainder (B: Base) :
    P.radius B*(2*π*B.α⁻¹) +
      16*(Packet.multiplier B P.τ (P.radius B) Q.U*(c₀*B.α⁻¹)) +
      32*(Packet.multiplier B P.τ (P.radius B) Q.U*c₁)*(4*T*B.α⁻¹) ≤
        P.D*P.radius B*(B.α⁻¹)^(15/16:ℝ) := by
  have hR:= P.radius_pos B
  have hr:= B.r_pos
  have he: 1 ≤ exp (log B.α/16) :=
    one_le_exp (div_nonneg (log_nonneg (by linarith [B.alpha_ge])) (by norm_num))
  rw [← gain]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Q.error hR.le) (by positivity))
  unfold errorFactor Packet.multiplier Packet.lossFactor
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*π*P.radius B*B.α⁻¹ by positivity)]

end Plan
end P61.Base.PhaseCost
end

-- GroupBuild27
section
open MeasureTheory Finset Real ComplexConjugate

namespace P61.Base.Packet

variable (B: Base) (τ:ℝ)
variable {E: Finset (ℕ × ℤ)} {i t:ℕ × ℤ}

def envelopes (U: (ℕ × ℤ) → ShiftHat.Table) (i:ℕ × ℤ) := ShiftHat.envelope (U i)
def sizeBound (i:ℕ × ℤ) := ShiftHat.cost B i*ShiftHat.bumpCost

lemma modulated_eq (U: (ℕ × ℤ) → ShiftHat.Table) (i:ℕ × ℤ) :
    modulated B (envelopes U i) i = ShiftHat.interp B U i:= by
  funext y
  exact mul_comm _ _

lemma modulated_eval {U: (ℕ × ℤ) → ShiftHat.Table} (h: ShiftHat.Row B E U i)
    (ht: t ∈ E) :
    (∫ y in Set.Icc (-(1/2:ℝ)) (1/2),
      modulated B (envelopes U i) i y*e (-(B.lam t/B.q)*y)) =
        if t = i then 1 else 0:= by
  rw [modulated_eq]
  exact h.eval _ ht

lemma interior_bar (i:ℕ × ℤ): interior B τ (barFreq i) = interior B τ i:= by
  simp [interior, scale, mass_eq, barFreq]

lemma firstFactor_bar (j:ℕ) (i:ℕ × ℤ) :
    B.firstFactor j (barFreq i) = conj (B.firstFactor j i) := by
  have he (x:ℝ): e (-x) = conj (e x) := by
    rw [e, e, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
  have hlam: B.lam (barFreq i) = -B.lam i:= by simp [lam, barFreq]
  have hμ: B.mu (barFreq i) = -B.mu i:= by simp [mu, barFreq]
  have hθ: B.theta (barFreq i) = -B.theta i:= by
    rw [theta, theta, hlam, hμ, slope, slope]
    ring
  simp only [firstFactor, firstAmplitude, hlam, hμ, hθ, map_mul, map_sub, map_one, ← he]
  ring_nf

variable {B τ} {target:ℕ × ℤ → ℂ} {U: (ℕ × ℤ) → ShiftHat.Table}
  {R δ κ:ℝ}

lemma scaled_bar (hr: ShiftHat.Row B E U i) (ha: target (barFreq i) = conj (target i))
    (τ y:ℝ) :
    scaled B τ target (envelopes U) (barFreq i) y =
      conj (scaled B τ target (envelopes U) i y) := by
  rw [scaled, scaled, modulated_eq, modulated_eq, hr.conjugate, ha, interior_bar,
    firstFactor_bar, map_mul, map_div₀]

def group (B: Base) (τ:ℝ) (E: Finset (ℕ × ℤ)) (n:ℕ) :=
  E.filter fun i => interior B τ i+1 = n

def blocks (B: Base) (τ:ℝ) (E: Finset (ℕ × ℤ)) (target:ℕ × ℤ → ℂ)
    (U: (ℕ × ℤ) → ShiftHat.Table) (n:ℕ) (y:ℝ):ℝ :=
  (∑ i ∈ group B τ E n, scaled B τ target (envelopes U) i y).re

lemma blocks_eq (hr: ∀ i ∈ E, ShiftHat.Row B E U i) (hb: ∀ i ∈ E, barFreq i ∈ E)
    (ha: InBall E (weight B τ) R target) (n:ℕ) (y:ℝ) :
    (blocks B τ E target U n y:ℂ) =
      ∑ i ∈ group B τ E n, scaled B τ target (envelopes U) i y:= by
  let F:= group B τ E n
  let f:= fun i => scaled B τ target (envelopes U) i y
  have hc (i) (hi: i ∈ F): barFreq i ∈ F:= by
    obtain ⟨hi, hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hb _ hi, by rw [interior_bar]; exact hj⟩
  have he: conj (∑ i ∈ F, f i) = ∑ i ∈ F, f i:= by
    rw [map_sum]
    refine sum_bij' (fun i _ => barFreq i) (fun i _ => barFreq i) hc hc
      (fun _ _ => barFreq_barFreq _) (fun _ _ => barFreq_barFreq _) ?_
    intro i hi
    have hi' := (mem_filter.mp hi).1
    exact (scaled_bar (hr _ hi') (ha.1 _ hi') τ y).symm
  have him:= congrArg Complex.im he
  rw [Complex.conj_im] at him
  change (↑(∑ i ∈ F, f i).re:ℂ) = ∑ i ∈ F, f i
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

lemma blocks_sorted (hr: ∀ i ∈ E, ShiftHat.Row B E U i) (hb: ∀ i ∈ E, barFreq i ∈ E)
    (ha: InBall E (weight B τ) R target) :
    Sorted (blocks B τ E target U) E (interior B τ) (scaled B τ target (envelopes U)) := by
  intro j y _
  rw [blocks_eq hr hb ha]
  simp only [group, Nat.add_right_cancel_iff]

def charge (B: Base) (τ:ℝ) (target:ℕ × ℤ → ℂ) (i:ℕ × ℤ):ℝ :=
  ‖target i/B.firstFactor (interior B τ i) i‖ *
    (sizeBound B i*exp (124*scale B τ i))

def majorant (B: Base) (τ:ℝ) (E: Finset (ℕ × ℤ)) (target:ℕ × ℤ → ℂ) (n:ℕ) :=
  ∑ i ∈ group B τ E n, charge B τ target i

def largeWidth (τ:ℝ) := 13*π/τ^2

lemma blocks_gevrey (hτ: 0 < τ) (hl: 24 ≤ largeWidth τ)
    (hr: ∀ i ∈ E, ShiftHat.Row B E U i) (hb: ∀ i ∈ E, barFreq i ∈ E)
    (ha: InBall E (weight B τ) R target) (n:ℕ) :
    gevrey (largeWidth τ) (fun y => (blocks B τ E target U n y:ℂ))
      (majorant B τ E target n) := by
  have hp: 0 < largeWidth τ:= by linarith
  simp_rw [blocks_eq hr hb ha]
  refine (gevrey.productBounds B hp).toSumBounds.sum (group B τ E n)
    (scaled B τ target (envelopes U)) (charge B τ target) ?_
  intro i hi
  exact (gevrey.const hp _).mul
    (((hr i (mem_filter.mp hi).1).gevreyG.mono_parameter hl).mul
      (SeedDecay.gevrey_wave_scaled B hτ i))

lemma length_cost (B: Base) {C:ℝ} (hc: 0 ≤ C) (hC: C ≤ B.α) (hτ: 0 < τ)
    (i:ℕ × ℤ) :
    C^(interior B τ i+1)*B.α^(interior B τ i+1) ≤
      C*B.α*exp (2*scale B τ i) := by
  have hA:= log_pos (show 1 < B.α by linarith [B.alpha_ge])
  have ha:= B.alpha_pos
  have hs: 0 ≤ scale B τ i:= by unfold scale; positivity
  have hj: (interior B τ i:ℝ)*log B.α ≤ scale B τ i :=
    (le_div_iff₀ hA).mp (Nat.floor_le (div_nonneg hs hA.le))
  have hh: B.α^interior B τ i ≤ exp (scale B τ i) := by
    rwa [← log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp]
  rw [pow_succ, pow_succ, mul_mul_mul_comm, mul_comm _ (C*B.α), two_mul, exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((pow_le_pow_left₀ hc hC _).trans hh) hh
    (by positivity) (by positivity)) (by positivity)

lemma scale_bound {s:ℝ} (hs: 0 ≤ s): exp (√s/4)*exp (-(2*s)) ≤ 3:= by
  rw [← exp_add]
  refine (exp_le_exp.mpr ?_).trans (le_trans (exp_one_lt_d9.le) (by norm_num))
  nlinarith [sq_nonneg (√s-1), sq_sqrt hs]

lemma charge_le {C Z:ℝ} (hc: 0 ≤ C) (hC: C ≤ B.α) (hτ: 0 < τ)
    (hZ: 0 ≤ Z) (hi: B.Valid i)
    (hg: B.mass i^5*sizeBound B i ≤ Z*exp (√(scale B τ i)/4))
    (hμ: |B.mu i| * B.α⁻¹^(interior B τ i+1) ≤ 1/4)
    (ha: ‖target i‖ * weight B τ i ≤ R) :
    C^(interior B τ i+1)*charge B τ target i ≤
      3*C*B.α*Z*R*(B.mass i)⁻¹^2:= by
  let n:= interior B τ i+1
  let s:= scale B τ i
  let m:= B.mass i
  have hm: 1 ≤ m:= B.one_le_mass hi
  have hm₀: 0 < m:= zero_lt_one.trans_le hm
  have hG: 0 ≤ sizeBound B i:= by
    have hp:= Seed.raw_integral (by norm_num: (0:ℝ) < 1/10)
    unfold sizeBound ShiftHat.cost ShiftHat.bumpCost
    positivity
  have hs: 0 ≤ s:= by unfold s scale; positivity
  have hα:= B.alpha_pos
  have hR: 0 ≤ R:= (mul_nonneg (norm_nonneg _) (exp_pos _).le).trans ha
  have hw: weight B τ i = exp (128*s) := by
    unfold weight s scale
    congr 1
    ring
  have hz: m^2*sizeBound B i ≤ Z*exp (√s/4)*m⁻¹^2:= by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = m^4*sizeBound B i:= by ring
      _ ≤ m^5*sizeBound B i :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by decide)) hG
      _ ≤ _:= hg
  rw [charge, norm_div, div_eq_mul_inv]
  calc
    _ ≤ C^n*(‖target i‖ * (m^2*B.α^n)*(sizeBound B i*exp (124*s))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (B.firstFactor_inv hi hμ) (norm_nonneg _))
        (by positivity)) (by positivity)
    _ = (C^n*B.α^n) * ‖target i‖ * (m^2*sizeBound B i)*exp (124*s) := by ring
    _ ≤ (C*B.α*exp (2*s)) * ‖target i‖ * (Z*exp (√s/4)*m⁻¹^2) *
          exp (124*s) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (length_cost B hc hC hτ i) (norm_nonneg _)) hz
          (by positivity) (by positivity)) (exp_pos _).le
    _ = C*B.α*Z*(‖target i‖ * weight B τ i) *
          (exp (√s/4)*exp (-(2*s)))*m⁻¹^2:= by
      rw [hw]
      have he: exp (2*s)*exp (124*s) = exp (128*s)*exp (-(2*s)) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring
      linear_combination C*B.α*Z * ‖target i‖ * exp (√s/4)*m⁻¹^2*he
    _ ≤ C*B.α*Z*R*3*m⁻¹^2:= by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left ha (by positivity)) (scale_bound hs)
          (by positivity) (by positivity)) (sq_nonneg _)
    _ = _:= by unfold m; ring

lemma budget_le {C Z:ℝ} (hc: 0 ≤ C) (hC: C ≤ B.α) (hτ: 0 < τ)
    (hZ: 0 ≤ Z) (hv: ∀ i ∈ E, B.Valid i)
    (hg: ∀ i ∈ E, B.mass i^5*sizeBound B i ≤ Z*exp (√(scale B τ i)/4))
    (hμ: ∀ i ∈ E, |B.mu i| * B.α⁻¹^(interior B τ i+1) ≤ 1/4)
    (hR: 0 ≤ R) (ha: InBall E (weight B τ) R target) (N:ℕ) :
    (∑ j ∈ range N, C^(j+1)*majorant B τ E target (j+1)) ≤ 24*C*B.α*Z*R:= by
  have hα:= B.alpha_pos
  simp only [majorant, group, Nat.add_right_cancel_iff, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ E, 3*C*B.α*Z*R*(B.mass i)⁻¹^2:= by
      refine sum_le_sum fun i hi => ?_
      rw [sum_ite_eq]
      split
      · exact charge_le hc hC hτ hZ (hv _ hi) (hg _ hi) (hμ _ hi) (ha.2 _ hi)
      · positivity
    _ ≤ _:= by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (B.sum_inv_mass_sq hv) (by positivity)).trans
        (le_of_eq (by ring))

lemma blocks_support (hr: ∀ i ∈ E, ShiftHat.Row B E U i)
    (hb: ∀ i ∈ E, barFreq i ∈ E) (ha: InBall E (weight B τ) R target)
    (n:ℕ) (y:ℝ) (hy: blocks B τ E target U n y ≠ 0) :
    |y| ≤ 51/110:= by
  by_contra h
  apply hy
  apply Complex.ofReal_eq_zero.mp
  rw [blocks_eq hr hb ha]
  refine sum_eq_zero fun i hi => ?_
  have hz: ShiftHat.interp B U i y = 0:= by
    by_contra hn
    exact h ((hr _ (mem_filter.mp hi).1).supportJ _ hn)
  rw [scaled, modulated_eq, hz, mul_zero]

lemma blocks_small {Z:ℝ} (hk: 0 < κ) (hC: 2/κ ≤ B.α)
    (hτ: 0 < τ) (hl: 24 ≤ largeWidth τ) (hZ: 0 ≤ Z)
    (hv: ∀ i ∈ E, B.Valid i) (hb: ∀ i ∈ E, barFreq i ∈ E)
    (hr: ∀ i ∈ E, ShiftHat.Row B E U i)
    (hg: ∀ i ∈ E, B.mass i^5*sizeBound B i ≤ Z*exp (√(scale B τ i)/4))
    (hμ: ∀ i ∈ E, |B.mu i| * B.α⁻¹^(interior B τ i+1) ≤ 1/4)
    (hR: 0 ≤ R) (ha: InBall E (weight B τ) R target)
    (hcost: 24*(2/κ)*B.α*Z*R ≤ κ*δ/2) :
    SmallBlocks (blocks B τ E target U) δ κ (majorant B τ E target) := by
  have h:= blocks_gevrey hτ hl hr hb ha
  refine ⟨fun n => ?_, fun n y hy => ?_, fun n y => ?_, fun n => ?_⟩
  · exact (Seed.ofReal_smooth_iff.mp (h n).smooth).continuous.measurable
  · exact (blocks_support hr hb ha n y hy).trans (by norm_num)
  · simpa using (h n).norm_le y
  · exact (budget_le (by positivity) hC hτ hZ hv hg hμ hR ha n).trans hcost

lemma build (hτ: 0 < τ) (hl: 24 ≤ largeWidth τ) (hδ: 0 < δ) (hk: 0 < κ) :
    ∃ Z β:ℝ, 1 ≤ Z ∧ 0 < β ∧ β ≤ 1 ∧
      (∀ (B: Base) (i:ℕ × ℤ), B.Valid i →
        B.mass i^5*sizeBound B i ≤ Z*exp (√(scale B τ i)/4)) ∧
      ∀ B: Base, 2/κ ≤ B.α → ShiftHat.phaseThreshold τ ≤ B.α →
      ∀ E: Finset (ℕ × ℤ), (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
      ∃ U, (∀ i ∈ E, ShiftHat.Row B E U i) ∧
      ∀ target, InBall E (weight B τ) (β*B.α⁻¹) target →
        Sorted (blocks B τ E target U) E (interior B τ) (scaled B τ target (envelopes U)) ∧
        SmallBlocks (blocks B τ E target U) δ κ (majorant B τ E target) ∧
        ∀ n, gevrey (largeWidth τ) (fun y => (blocks B τ E target U n y:ℂ))
          (majorant B τ E target n) := by
  obtain ⟨Z, hZ, hg⟩ := ShiftHat.cost_envelope hτ
  have hZ₀:= zero_lt_one.trans_le hZ
  let β:= min 1 (κ*δ/(48*(2/κ)*Z))
  have hb₀: 0 < β:= by unfold β; positivity
  refine ⟨Z, β, hZ, hb₀, min_le_left _ _, hg, ?_⟩
  intro B hC hB E hv hb
  obtain ⟨U, hr⟩ := ShiftHat.finite_interpolation B (fun i hi => (hv i hi).1) hb
  refine ⟨U, hr, fun target ha => ⟨blocks_sorted hr hb ha, ?_, blocks_gevrey hτ hl hr hb ha⟩⟩
  refine blocks_small hk hC hτ hl hZ₀.le hv hb hr (fun i hi => hg B i (hv i hi))
    (fun i _ => ShiftHat.last_phase hτ B hB i) (mul_nonneg hb₀.le B.r_pos.le) ha ?_
  have hβ: β*(48*(2/κ)*Z) ≤ κ*δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hα:= B.alpha_pos
  rw [show 24*(2/κ)*B.α*Z*(β*B.α⁻¹) = β*(48*(2/κ)*Z)/2 by
        field_simp; ring]
  exact div_le_div_of_nonneg_right hβ (by norm_num)

end P61.Base.Packet
end

-- PhaseCostResponse
section
open Real

namespace P61.Base.PhaseCost

open PhaseBudget Packet

def Products (P: Params) (B: Base) (v:ℝ → ℝ) (p: Bool → ℝ → ℝ)
    (δ κ T c₀ c₁:ℝ): Prop :=
  ∀ {H₀:ℕ → ℝ → ℝ} {A:ℕ → ℝ}, SmallBlocks H₀ δ κ A →
    (∀ n, gevrey (largeWidth P.τ) (fun y => (H₀ n y:ℂ)) (A n)) →
    ∀ {g:ℕ × ℤ → ℝ → ℂ} {G:ℕ × ℤ → ℝ} {i t:ℕ × ℤ},
      gevrey (7*π/P.τ^2) (g i) (G i) →
      (∀ y, g i y ≠ 0 → |y| ≤ 1/2) →
      ProductEstimate (B.alternating v p H₀) P.τ g G i t
        (c₀*B.α⁻¹) c₁ (4*T*B.α⁻¹)

namespace Plan

variable {P: Params} {δ κ T c₀ c₁:ℝ} {B: Base} {E: Finset (ℕ × ℤ)}
    {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {L:ℕ}
    {F:ℕ × ℤ → ShiftHat.Table} {a:ℕ × ℤ → ℂ} (Q: Plan P δ κ T c₀ c₁)

include Q in
lemma large_width: 24 ≤ largeWidth P.τ:= by
  refine Q.width.trans ?_
  unfold largeWidth
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (sq_nonneg _)

lemma small (hB: Q.threshold ≤ B.α)
    (hv: ∀ i ∈ E, B.Valid i) (hb: ∀ i ∈ E, barFreq i ∈ E)
    (hf: ∀ i ∈ E, ShiftHat.Row B E F i) (ha: InBall E (P.weight B) (P.radius B) a) :
    SmallBlocks (blocks B P.τ E a F) δ κ (majorant B P.τ E a) :=
  blocks_small Q.κpos (Q.thresholds hB).2.1 P.τpos Q.large_width (zero_le_one.trans Q.one_le)
    hv hb hf (fun i hi => Q.envelope B i (hv i hi)) (fun i _ => Q.last_phase hB i)
    (P.radius_pos B).le ha (Q.radius_cost B)

lemma tests (hB: Q.threshold ≤ B.α)
    (hp: Products P B v p δ κ T c₀ c₁)
    (hv: ∀ i ∈ E, B.Valid i) (hb: ∀ i ∈ E, barFreq i ∈ E)
    (hf: ∀ i ∈ E, ShiftHat.Row B E F i) (ha: InBall E (P.weight B) (P.radius B) a)
    (t:ℕ × ℤ) (ht: t ∈ E) :
    Tests (B.alternating v p (blocks B P.τ E a F)) E (interior B P.τ)
      (scaled B P.τ a (envelopes F)) t (a t) (P.weight B t)
      (multiplier B P.τ (P.radius B) Q.U*(c₀*B.α⁻¹))
      (multiplier B P.τ (P.radius B) Q.U*c₁) (4*T*B.α⁻¹) := by
  have hT:= Q.Tnonneg
  have hr:= B.r_pos
  have hs:= Q.small hB hv hb hf ha
  have hg:= blocks_gevrey P.τpos Q.large_width hf hb ha
  refine Tests.of_gevrey P.τpos (zero_le_one.trans Q.one_le) hv ha
    (fun i _ => Q.last_phase hB i) (mul_nonneg Q.zero_nonneg hr.le) Q.tail_nonneg
    (by positivity) (G:= sizeBound B) (fun i hi => (hf i hi).gevreyG.nonneg)
    (fun i hi => Q.envelope B i (hv i hi)) ?_ ?_ ?_ ?_
  · exact fun i hi y hy => ((hf i hi).supportG y hy).trans_lt (by norm_num)
  · exact fun i hi => (hf i hi).gevreyG.smooth.continuous
  · intro i hi
    simpa only [eq_comm (a:= i)] using modulated_eval B (hf i hi) ht
  · exact fun i hi => hp hs hg ((hf i hi).gevreyG.mono_parameter Q.width)
      (fun y hy => ((hf i hi).supportG y hy).trans (by norm_num))

lemma ball (hB: Q.threshold ≤ B.α) (h: B.Initial v p δ κ)
    (hp: Products P B v p δ κ T c₀ c₁)
    (hv: ∀ i ∈ E, B.Valid i) (hb: ∀ i ∈ E, barFreq i ∈ E)
    (hf: ∀ i ∈ E, ShiftHat.Row B E F i) (hL: ∀ i ∈ E, interior B P.τ i+2 ≤ L) :
    P.BallAt B v p δ κ E L:= by
  intro a ha
  have hs:= Q.small hB hv hb hf ha
  have hm:= multiplier_nonneg B P.τ (P.radius_pos B).le (zero_le_one.trans Q.one_le)
  have hT:= Q.Tnonneg
  have hr:= B.r_pos
  refine ⟨_, _, hs, fun t ht => ?_⟩
  exact (h.packet_error hs (blocks_sorted hf hb ha) hv ht (Q.tests hB hp hv hb hf ha t ht)
    (zero_le_one.trans (P.weight_ge B t)) (ha.2 _ ht) (hL _ ht) (Q.last_phase hB t)
    (mul_nonneg hm (mul_nonneg Q.zero_nonneg hr.le)) (mul_nonneg hm Q.tail_nonneg)
    (by positivity) (Q.upper_ratio hB)).trans (Q.remainder B)

lemma balls (hB: Q.threshold ≤ B.α) (h: B.Initial v p δ κ)
    (hp: Products P B v p δ κ T c₀ c₁)
    (hv: ∀ i ∈ E, B.Valid i) (hb: ∀ i ∈ E, barFreq i ∈ E) :
    ∃ L₁, ∀ L ≥ L₁, P.BallAt B v p δ κ E L:= by
  obtain ⟨F, hf⟩ := ShiftHat.finite_interpolation B (fun i hi => (hv i hi).1) hb
  refine ⟨E.sup (interior B P.τ)+2, fun _ hL => Q.ball hB h hp hv hb hf ?_⟩
  exact fun i hi => (Nat.add_le_add_right (Finset.le_sup hi) 2).trans hL

lemma responses (hB: Q.threshold ≤ B.α) (h: B.Initial v p δ κ)
    (hp: Products P B v p δ κ T c₀ c₁): P.Responses B v p δ κ :=
  P.responses_of_balls (fun _ _ hv hb => Q.balls hB h hp hv hb)

end Plan
end P61.Base.PhaseCost
end

-- SeedBumpRatio
section
open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed

variable {f g q:ℝ → ℂ} {H J A C δ x:ℝ}

private lemma tail_term_le (hH: 0 < H) (hJ: H ≤ J) (f:ℝ → ℂ) (x:ℝ) (i:ℕ) :
    gevreyTerm J f x (i+1) ≤ (H/J)*gevreyTerm H f x (i+1) := by
  have hp:= hH.trans_le hJ
  have hr: H/J ≤ 1:= (div_le_one hp).mpr hJ
  have hi: (H/J)^(i+1) ≤ H/J :=
    pow_le_of_le_one (div_nonneg hH.le hp.le) hr (Nat.succ_ne_zero i)
  have he: gevreyTerm J f x (i+1) = (H/J)^(i+1)*gevreyTerm H f x (i+1) := by
    have hf: 0 < ((i+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    unfold gevreyTerm gevreyWeight
    rw [div_pow]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right hi (gevreyTerm_nonneg hH f x _)

lemma tail_sum_le (hf: gevrey H f A) (hJ: H ≤ J) (x:ℝ) (n:ℕ) :
    (∑ i ∈ range (n+1), gevreyTerm J f x (i+1)) ≤ (H/J)*A:= by
  have hs:= hf.bound x (n+1)
  rw [sum_range_succ'] at hs
  have ha:= (le_add_of_nonneg_right (gevreyTerm_nonneg hf.pos f x 0)).trans hs
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (div_nonneg hf.pos.le (hf.pos.le.trans hJ)))
  rw [mul_sum]
  exact sum_le_sum fun i _ => tail_term_le hf.pos hJ f x i

private lemma isolated_term (hJ: 0 < J) (hf: ContDiff ℝ ∞ f)
    (hg: ContDiff ℝ ∞ g) (he: (fun t => f t*g t) =ᶠ[𝓝 x] q) (k:ℕ) :
    ‖f x‖ * gevreyTerm J g x k ≤ gevreyTerm J q x k +
      ∑ i ∈ range k, gevreyTerm J f x (i+1)*gevreyTerm J g x (k-i.succ) := by
  let a:= fun i:ℕ => (k.choose i:ℂ)*iteratedDeriv i f x*iteratedDeriv (k-i) g x
  have hd:= he.iteratedDeriv_eq k
  rw [iteratedDeriv_fun_mul (hf.contDiffAt.of_le (mod_cast le_top))
    (hg.contDiffAt.of_le (mod_cast le_top))] at hd
  change (∑ i ∈ range (k+1), a i) = iteratedDeriv k q x at hd
  rw [sum_range_succ'] at hd
  have h0: a 0 = f x*iteratedDeriv k g x:= by simp [a]
  rw [h0] at hd
  have hm: ‖f x‖ * ‖iteratedDeriv k g x‖ ≤ ‖iteratedDeriv k q x‖ + ∑ i ∈ range k, ‖a (i+1)‖ := by
    rw [← norm_mul, show f x*iteratedDeriv k g x =
      iteratedDeriv k q x-∑ i ∈ range k, a (i+1) from eq_sub_of_add_eq' hd]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (norm_sum_le _ _))
  unfold gevreyTerm
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_right hm (gevreyWeight_pos hJ k).le).trans
  rw [add_div, sum_div]
  apply add_le_add (le_refl _)
  exact sum_le_sum fun i hi => gevrey.leibniz_term hJ f g x (mem_range.mp hi)

lemma ratio_sum_le (hf: gevrey H f A) (hg: ContDiff ℝ ∞ g) (hq: gevrey J q C)
    (hJ: H ≤ J) (hδ: 0 < δ) (hl: δ ≤ ‖f x‖) (hs: (H/J)*A ≤ δ/2)
    (he: (fun t => f t*g t) =ᶠ[𝓝 x] q) (n:ℕ) :
    (∑ i ∈ range (n+1), gevreyTerm J g x i) ≤ 2*C/δ:= by
  let u:= fun i:ℕ => gevreyTerm J f x (i+1)
  let v:= gevreyTerm J g x
  let t:= fun k:ℕ => ∑ i ∈ range k, u i*v (k-i.succ)
  have hu (i:ℕ): 0 ≤ u i:= gevreyTerm_nonneg hq.pos f x _
  have hv (i:ℕ): 0 ≤ v i:= gevreyTerm_nonneg hq.pos g x _
  have ht: (∑ k ∈ range (n+1), t k) ≤ (δ/2)*∑ j ∈ range (n+1), v j:= by
    rw [sum_range_succ']
    have hz: t 0 = 0:= by simp [t]
    rw [hz, add_zero]
    have he' (k:ℕ): t (k+1) = ∑ i ∈ range (k+1), u i*v (k-i) := by
      simp only [t, Nat.succ_sub_succ_eq_sub]
    simp_rw [he']
    apply (gevrey.triangle u v hu hv n).trans
    have hb: (∑ i ∈ range n, u i) ≤ δ/2:= by
      have hu' : (∑ i ∈ range (n+1), u i) ≤ δ/2:= (tail_sum_le hf hJ x n).trans hs
      rw [sum_range_succ] at hu'
      exact (le_add_of_nonneg_right (hu n)).trans hu'
    exact mul_le_mul hb (by rw [sum_range_succ]; exact le_add_of_nonneg_right (hv n))
      (sum_nonneg fun _ _ => hv _) (by positivity)
  have hbound: δ*(∑ k ∈ range (n+1), v k) ≤ C+δ/2*∑ k ∈ range (n+1), v k:= by
    apply le_trans _ (add_le_add (hq.bound x n) ht)
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => (mul_le_mul_of_nonneg_right hl (hv k)).trans
      (isolated_term hq.pos hf.smooth hg he k)
  rw [le_div_iff₀ hδ]
  change (∑ k ∈ range (n+1), v k)*δ ≤ 2*C
  linarith only [hbound]

end P61.Base.Seed
end

-- SeedBumpDerivBox
section
open Finset MeasureTheory intervalIntegral
open scoped ContDiff

namespace P61.Base.Seed

variable {f:ℝ → ℝ} {h ε A:ℝ}

private lemma box_first (hf: Continuous f) (h x:ℝ) :
    HasDerivAt (box h f) ((f (x+h/2)-f (x-h/2))/h) x:= by
  let F (y:ℝ) := ∫ t in 0..y, f t
  have hp (y:ℝ): HasDerivAt F (f y) y :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he: box h f = fun y => (F (y+h/2)-F (y-h/2))/h:= by
    funext y
    unfold F box
    rw [integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [he]
  have ha: HasDerivAt (fun y => F (y+h/2)) (f (x+h/2)) x:= by
    have hd:= (hp (x+h/2)).comp (h:= fun y:ℝ => y+h/2) (h₂:= F) x ((hasDerivAt_id' x).add_const (h/2))
    rw [mul_one] at hd
    exact hd
  have hb: HasDerivAt (fun y => F (y-h/2)) (f (x-h/2)) x:= by
    have hd:= (hp (x-h/2)).comp (h:= fun y:ℝ => y-h/2) (h₂:= F) x ((hasDerivAt_id' x).sub_const (h/2))
    rw [mul_one] at hd
    exact hd
  exact (ha.fun_sub hb).div_const h

lemma box_deriv (hf: ContDiff ℝ ∞ f) (h:ℝ) (n:ℕ) :
    iteratedDeriv n (box h f) = box h (iteratedDeriv n f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc:= hf.continuous_iteratedDeriv n (mod_cast le_top)
    have hc' := hf.continuous_iteratedDeriv (n+1) (mod_cast le_top)
    have hd:= (contDiff_infty.mp hf (n+1)).differentiable_iteratedDeriv n
      (Nat.cast_lt.mpr n.lt_succ_self)
    rw [iteratedDeriv_succ] at hc'
    funext x
    rw [iteratedDeriv_succ, ih, (box_first hc h x).deriv, iteratedDeriv_succ, box,
      integral_deriv_eq_sub (fun y _ => hd y) (hc'.intervalIntegrable _ _)]

lemma box_deriv_le (hf: ContDiff ℝ ∞ f) (hh: 0 < h) {n:ℕ}
    (hb: ∀ y, |iteratedDeriv n f y| ≤ A) (x:ℝ) :
    |iteratedDeriv n (box h f) x| ≤ A:= by
  rw [box_deriv hf, box, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have hm:= intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= x-h/2) (b:= x+h/2) (f:= iteratedDeriv n f) (C:= A)
    (fun y _ => by rw [Real.norm_eq_abs]; exact hb y)
  rw [Real.norm_eq_abs, show x+h/2-(x-h/2) = h by ring, abs_of_pos hh] at hm
  exact hm

lemma cutoff_deriv_le (n:ℕ) (x:ℝ) :
    |iteratedDeriv n cutoff x| ≤ (((n:ℝ)+1)*(12^n*(n.factorial:ℝ)^2)) /
      ∫ t, raw 0.02 t :=
  box_deriv_le (bump_smooth _) (by norm_num: (0:ℝ) < 1)
    (bump_deriv_le (by norm_num: (0:ℝ) < 0.02) n) x

lemma seed_deriv_le (B: Base) (hp: 0 < ε) (n:ℕ) (x:ℝ) :
    |iteratedDeriv n (seed B (bump ε)) x| ≤
      (((n:ℝ)+1)*(12^n*(n.factorial:ℝ)^2))/∫ t, raw ε t:= by
  have hc:= bump_smooth ε
  have hu:= box_deriv_le hc (by norm_num: (0:ℝ) < 1) (bump_deriv_le hp n)
  have hv:= box_deriv_le (box_smooth hc 1) (d_pos B) hu
  exact box_deriv_le (box_smooth (box_smooth hc 1) (d B)) (s_pos B) hv x

lemma cutoff_sum_le (x:ℝ) (N:ℕ) :
    (∑ n ∈ range (N+1), |iteratedDeriv n cutoff x| /
      (24^n*(n.factorial:ℝ)^2)) ≤ 4/∫ t, raw 0.02 t :=
  factorial_sum_le (raw_integral (by norm_num: (0:ℝ) < 0.02)) _ cutoff_deriv_le x N

lemma seed_sum_le (B: Base) (hp: 0 < ε) (x:ℝ) (N:ℕ) :
    (∑ n ∈ range (N+1), |iteratedDeriv n (seed B (bump ε)) x| /
      (24^n*(n.factorial:ℝ)^2)) ≤ 4/∫ t, raw ε t :=
  factorial_sum_le (raw_integral hp) _ (seed_deriv_le B hp) x N

end P61.Base.Seed
end

-- SeedBumpRatioReal
section
open Finset MeasureTheory Filter
open scoped ContDiff Topology

namespace P61.Base.Seed

abbrev realGevrey (H:ℝ) (f:ℝ → ℝ) (A:ℝ): Prop :=
  gevrey H (fun x => (f x:ℂ)) A

variable {f g:ℝ → ℝ} {H J A C:ℝ}

namespace realGevrey

lemma smooth (hf: realGevrey H f A): ContDiff ℝ ∞ f :=
  ofReal_smooth_iff.mp (gevrey.smooth hf)

lemma deriv_le (hf: realGevrey H f A) (i:ℕ) (x:ℝ) :
    |iteratedDeriv i f x| ≤ A*gevreyWeight H i:= by
  rw [← ofReal_deriv_norm (smooth hf)]
  exact gevrey.deriv_le hf x i

lemma plus (hf: realGevrey H f A) (hg: realGevrey H g C) :
    realGevrey H (f+g) (A+C) := by
  simpa only [realGevrey, Pi.add_apply, Complex.ofReal_add] using gevrey.add hf hg

lemma times (hf: realGevrey H f A) (hg: realGevrey H g C) :
    realGevrey H (f*g) (A*C) := by
  simpa only [realGevrey, Pi.mul_apply, Complex.ofReal_mul] using gevrey.mul hf hg

lemma negative (hf: realGevrey H f A): realGevrey H (-f) A:= by
  have hm:= gevrey.mul hf (gevrey.const hf.pos (-1))
  simpa [realGevrey] using hm

lemma minus (hf: realGevrey H f A) (hg: realGevrey H g C) :
    realGevrey H (f-g) (A+C) := by
  rw [sub_eq_add_neg]
  exact plus hf (negative hg)

lemma constant (hH: 0 < H) (a:ℝ): realGevrey H (fun _ => a) |a| := by
  simpa [realGevrey] using gevrey.const hH (a:ℂ)

lemma rescale (hf: realGevrey H f A) {a b:ℝ} (ha: |a| ≤ 1) :
    realGevrey H (fun x => f (a*x+b)) A :=
  gevrey.affine hf a b hf.pos (mul_le_of_le_one_left hf.pos.le ha)

lemma advance (hf: realGevrey H f A) (B: Base) (a: Bool) :
    realGevrey H (fun x => f (B.advance a x)) A :=
  rescale hf (a:= -B.q) (b:= (1+B.q)*(bit a-1/2))
    (by rw [abs_neg, abs_of_pos B.q_pos]; exact B.q_lt_one.le)

lemma finite (hH: 0 < H) (n:ℕ) {u:ℕ → ℝ → ℝ}
    (hu: ∀ i, realGevrey H (u i) A) :
    realGevrey H (fun x => ∑ i ∈ range n, u i x) (n*A) := by
  induction n with
  | zero => simpa using constant hH 0
  | succ n ih =>
    simpa only [sum_range_succ, Pi.add_def, Nat.cast_succ, add_mul, one_mul] using plus ih (hu n)

lemma central (hf: realGevrey H f A) (B: Base) :
    realGevrey H (centralFlow B f) (6*A) := by
  let a:= fun (n:ℕ) (x:ℝ) => f (c B-B.q*x+n*d B)
  let b:= fun (n:ℕ) (x:ℝ) => f (s B-x+n*s B)
  have ha (n:ℕ): realGevrey H (a n) A:= by
    have he: a n = fun x => f (-B.q*x+(c B+n*d B)) := by
      funext x
      unfold a
      ring_nf
    rw [he]
    exact rescale hf (by rw [abs_neg, abs_of_pos B.q_pos]; exact B.q_lt_one.le)
  have hb (n:ℕ): realGevrey H (b n) A:= by
    have he: b n = fun x => f (-1*x+(s B+n*s B)) := by
      funext x
      unfold b
      ring_nf
    rw [he]
    exact rescale hf (by norm_num)
  have hu:= finite hf.pos 3 ha
  have hv:= finite hf.pos 3 hb
  have hq: realGevrey H (fun _ => B.q) 1 :=
    gevrey.mono (constant hf.pos B.q) (by rw [abs_of_pos B.q_pos]; exact B.q_lt_one.le)
  exact gevrey.mono (minus (times hq hu) hv) (by norm_num; linarith)

end realGevrey

lemma seed_gevrey (B: Base): realGevrey 24 (seed B (bump 0.04)) (4/∫ t, raw 0.04 t) := by
  refine ⟨by norm_num, ofReal_smooth_iff.mpr (seed_smooth B), fun x N => ?_⟩
  unfold gevreyTerm gevreyWeight
  rw [ofReal_sum (seed_smooth B)]
  exact seed_sum_le B (by norm_num) x N

lemma cutoff_gevrey: realGevrey 24 cutoff (4/∫ t, raw 0.02 t) := by
  refine ⟨by norm_num, ofReal_smooth_iff.mpr cutoff_spec.1, fun x N => ?_⟩
  unfold gevreyTerm gevreyWeight
  rw [ofReal_sum cutoff_spec.1]
  exact cutoff_sum_le x N

lemma centralFlow_sub (B: Base) (v w:ℝ → ℝ) :
    centralFlow B (v-w) = centralFlow B v-centralFlow B w:= by
  funext x
  simp only [centralFlow, Pi.sub_apply, sum_sub_distrib]
  ring

end P61.Base.Seed
end

-- SeedBumpRatioProb
section
open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed

variable {B: Base} {v w g q:ℝ → ℝ} {H J A C D δ:ℝ}

lemma realGevrey.local_ratio (hv: realGevrey H v A) (hJ: H ≤ J)
    (hq: realGevrey J q C) (hg: ContDiff ℝ ∞ g)
    (hδ: 0 < δ) (hs: (H/J)*A ≤ δ/2) (hD: 0 ≤ D)
    (hl: ∀ x, |x| ≤ 2.51 → δ ≤ v x)
    (he: ∀ x, |x| ≤ 2.51 → (fun y => v y*g y) =ᶠ[𝓝 x] q)
    (ht: ∀ x, 2.51 < |x| → ∃ a, |a| ≤ D ∧ g =ᶠ[𝓝 x] fun _ => a) :
    realGevrey J g (D+2*C/δ) := by
  have hg' := ofReal_smooth_iff.mpr hg
  refine ⟨hq.pos, hg', fun x n => ?_⟩
  rcases le_or_gt |x| 2.51 with hx|hx
  · apply le_trans _ (le_add_of_nonneg_left hD)
    apply ratio_sum_le hv hg' hq hJ hδ _ hs
    · filter_upwards [he x hx] with y hy
      simp only [← Complex.ofReal_mul, hy]
    · simpa using (hl x hx).trans (le_abs_self _)
  · obtain ⟨a, ha, heq⟩ := ht x hx
    have hu: (fun y => (g y:ℂ)) =ᶠ[𝓝 x] fun _ => (a:ℂ) := by
      filter_upwards [heq] with y hy
      rw [hy]
    have hb:= gevrey.bound (realGevrey.constant hq.pos a) x n
    apply le_trans _ (hb.trans (ha.trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by norm_num) hq.nonneg) hδ.le))))
    exact le_of_eq (sum_congr rfl fun i _ => by unfold gevreyTerm; rw [hu.iteratedDeriv_eq i])

def margin:ℝ:= floorVal (bump 0.04)/2

lemma margin_pos: 0 < margin:= half_pos bump_four.floor_pos

def ratioScale (H A:ℝ):ℝ:= H+2*H*A/margin
def probCost (A:ℝ):ℝ:= 1+2*(6*A)/margin
def diffCost (A:ℝ):ℝ:= 2*(6+probCost A)/margin

lemma scale_spec (hH: 0 < H) (ha: 0 ≤ A) :
    H ≤ ratioScale H A ∧ (H/ratioScale H A)*A ≤ margin/2:= by
  have hm:= margin_pos
  have hl: H ≤ ratioScale H A:= by unfold ratioScale; exact le_add_of_nonneg_right (by positivity)
  refine ⟨hl, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (hH.trans_le hl)]
  unfold ratioScale
  field_simp
  nlinarith

structure RatioInput (B: Base) (v:ℝ → ℝ) (H A:ℝ): Prop where
  prepared: Prepared B v
  lower: ∀ x, |x| ≤ 2.51 → margin ≤ v x
  size: realGevrey H v A

namespace RatioInput

variable (p: RatioInput B v H A)
include p

lemma middle (x:ℝ) (hx: |x| ≤ 2.51) :
    (fun y => v y*prob B v y) =ᶠ[𝓝 x] centralFlow B v:= by
  have hp:= (margin_pos.trans_le (p.lower x hx)).ne'
  have hu: ∀ᶠ y in 𝓝 x, |y| < 3 :=
    continuous_abs.continuousAt (Iio_mem_nhds (show |x| < 3 by linarith))
  filter_upwards [hu, p.prepared.smooth.continuous.continuousAt.eventually_ne hp] with y hy hn
  rw [prob, if_neg hn, mul_div_cancel₀ _ hn, flow_central p.prepared.radius hy.le]

lemma exterior (x:ℝ) (hx: 2.51 < |x|) :
    prob B v =ᶠ[𝓝 x] fun _ => (if x < 0 then 0 else 1) := by
  rcases lt_or_ge x 0 with h|h
  · rw [abs_of_neg h] at hx
    filter_upwards [Iio_mem_nhds (show x < -2.51 by linarith)] with y hy
    rw [prob_left p.prepared.radius (le_of_lt hy), if_pos h]
  · rw [abs_of_nonneg h] at hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [prob_right p.prepared.balance p.prepared.radius (le_of_lt hy), if_neg h.not_gt]

lemma probability: realGevrey (ratioScale H A) (prob B v) (probCost A) := by
  obtain ⟨hJ, hs⟩ := scale_spec p.size.pos p.size.nonneg
  exact realGevrey.local_ratio p.size hJ
    (gevrey.mono_parameter (realGevrey.central p.size B) hJ) (p.prepared.probSmooth true)
    margin_pos hs (by norm_num) p.lower p.middle
    (fun x hx => ⟨_, by split <;> norm_num, p.exterior x hx⟩)

lemma probability_diff (r: RatioInput B w H A) (hd: realGevrey H (v-w) D) :
    realGevrey (ratioScale H A) (prob B v-prob B w) (diffCost A*D) := by
  obtain ⟨hJ, hs⟩ := scale_spec p.size.pos p.size.nonneg
  have hd' : realGevrey (ratioScale H A) (v-w) D:= gevrey.mono_parameter hd hJ
  have hq:= realGevrey.minus (realGevrey.central hd' B)
    (realGevrey.times hd' r.probability)
  have hc: ContDiff ℝ ∞ (prob B v-prob B w) :=
    (realGevrey.smooth p.probability).sub (realGevrey.smooth r.probability)
  have he (x:ℝ) (hx: |x| ≤ 2.51) :
      (fun y => v y*(prob B v-prob B w) y) =ᶠ[𝓝 x]
        centralFlow B (v-w)-(v-w)*prob B w:= by
    filter_upwards [p.middle x hx, r.middle x hx] with y hy hz
    rw [centralFlow_sub]
    simp only [Pi.sub_apply, Pi.mul_apply, ← hy, ← hz]
    ring
  have ht (x:ℝ) (hx: 2.51 < |x|) :
      ∃ a, |a| ≤ (0:ℝ) ∧ (prob B v-prob B w) =ᶠ[𝓝 x] fun _ => a:= by
    refine ⟨0, by simp, ?_⟩
    filter_upwards [p.exterior x hx, r.exterior x hx] with y hy hz
    rw [Pi.sub_apply, hy, hz, sub_self]
  have hb:= realGevrey.local_ratio p.size hJ hq hc margin_pos hs le_rfl p.lower he ht
  apply gevrey.mono hb
  unfold diffCost
  exact le_of_eq (by ring)

end RatioInput

end P61.Base.Seed
end

-- SeedBumpRatioPair
section
open MeasureTheory

namespace P61.Base.Seed

def pairCost (A:ℝ):ℝ:= A*probCost A*probCost A

def pairDiffCost (A:ℝ):ℝ:= probCost A^2+2*A*probCost A*diffCost A

def seedCost:ℝ:= (4/∫ t, raw 0.04 t)+1

variable {B: Base} {v w u:ℝ → ℝ} {H A D:ℝ}

namespace RatioInput

variable (p: RatioInput B v H A)
include p

lemma branch (a: Bool) :
    realGevrey (ratioScale H A) (kernel B v a) (probCost A) := by
  cases a with
  | true => exact p.probability
  | false =>
    have he: kernel B v false = fun x => prob B v (-1*x+0) := by
      funext x
      simp only [neg_one_mul, add_zero]
      exact (p.prepared.kernel_neg true x).symm
    rw [he]
    exact realGevrey.rescale p.probability (by norm_num)

lemma branch_diff (r: RatioInput B w H A) (hd: realGevrey H (v-w) D) (a: Bool) :
    realGevrey (ratioScale H A) (kernel B v a-kernel B w a) (diffCost A*D) := by
  cases a with
  | true => exact p.probability_diff r hd
  | false =>
    have he: kernel B v false-kernel B w false =
        fun x => (prob B v-prob B w) (-1*x+0) := by
      funext x
      simp only [neg_one_mul, add_zero, Pi.sub_apply]
      exact congrArg₂ (· - ·) (p.prepared.kernel_neg true x).symm (r.prepared.kernel_neg true x).symm
    rw [he]
    exact realGevrey.rescale (p.probability_diff r hd) (by norm_num)

lemma pair_bound (a b: Bool) :
    realGevrey (ratioScale H A) (pair B v a b) (pairCost A) := by
  have hv: realGevrey (ratioScale H A) v A :=
    gevrey.mono_parameter p.size (scale_spec p.size.pos p.size.nonneg).1
  exact realGevrey.times (realGevrey.times hv (p.branch a))
    (realGevrey.advance (p.branch b) B a)

lemma pair_diff (r: RatioInput B w H A) (hd: realGevrey H (v-w) D) (a b: Bool) :
    realGevrey (ratioScale H A) (pair B v a b-pair B w a b) (pairDiffCost A*D) := by
  have hj:= (scale_spec p.size.pos p.size.nonneg).1
  have hw: realGevrey (ratioScale H A) w A:= gevrey.mono_parameter r.size hj
  have hu: realGevrey (ratioScale H A) (v-w) D:= gevrey.mono_parameter hd hj
  have hb:= realGevrey.advance (p.branch b) B a
  have ha:= realGevrey.times (realGevrey.times hu (p.branch a)) hb
  have hc:= realGevrey.times (realGevrey.times hw (p.branch_diff r hd a)) hb
  have he:= realGevrey.times (realGevrey.times hw (r.branch a))
    (realGevrey.advance (p.branch_diff r hd b) B a)
  have eqn: pair B v a b-pair B w a b =
      ((v-w)*kernel B v a)*(fun x => kernel B v b (B.advance a x)) +
      (w*(kernel B v a-kernel B w a))*(fun x => kernel B v b (B.advance a x)) +
      (w*kernel B w a)*(fun x => (kernel B v b-kernel B w b) (B.advance a x)) := by
    funext x
    simp only [pair, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    ring
  rw [eqn]
  exact gevrey.mono (realGevrey.plus (realGevrey.plus ha hc) he)
    (le_of_eq (by unfold pairDiffCost; ring))

lemma defect_diff (r: RatioInput B w H A) (hd: realGevrey H (v-w) D) :
    realGevrey (8*ratioScale H A) (defect B v-defect B w)
      (32*ratioScale H A*(pairDiffCost A*D)*B.α⁻¹) := by
  have hf:= p.pair_diff r hd false true
  refine ⟨mul_pos (by norm_num) hf.pos,
    ofReal_smooth_iff.mpr (p.prepared.defect_smooth.sub r.prepared.defect_smooth), ?_⟩
  exact p.prepared.defect_complex_sum_le r.prepared hf.nonneg hf.pos (fun i y => gevrey.deriv_le hf y i)

end RatioInput

lemma ratio_seed (B: Base) (hH: 24 ≤ H) :
    RatioInput B (seed B (bump 0.04)) H seedCost:= by
  refine ⟨prepared_seed B, ?_, ?_⟩
  · intro x hx
    have hu:= bump_four.uniform B (hx.trans (inner_min B))
    unfold margin
    linarith [bump_four.floor_pos]
  · exact gevrey.mono (gevrey.mono_parameter (seed_gevrey B) hH)
      (le_add_of_nonneg_right (by norm_num))

lemma ratio_perturb (hH: 24 ≤ H) (p: Perturb B (bump 0.04) u)
    (hu: realGevrey H u D) (hd: D ≤ 1) :
    RatioInput B (seed B (bump 0.04)+u) H seedCost:= by
  refine ⟨prepared_perturb p (realGevrey.smooth hu), ?_, ?_⟩
  · exact fun _ hx => Perturb.lower bump_four p (hx.trans (inner_min B))
  · have hs: realGevrey H (seed B (bump 0.04)) (4/∫ t, raw 0.04 t) :=
      gevrey.mono_parameter (seed_gevrey B) hH
    exact gevrey.mono (realGevrey.plus hs hu) (add_le_add (le_refl _) hd)

lemma pair_seed (B: Base) (a b: Bool) :
    realGevrey (ratioScale 24 seedCost) (pair B (seed B (bump 0.04)) a b) (pairCost seedCost) :=
  (ratio_seed B le_rfl).pair_bound a b

lemma pair_perturb_diff (hH: 24 ≤ H) (p: Perturb B (bump 0.04) u)
    (hu: realGevrey H u D) (hd: D ≤ 1) (a b: Bool) :
    realGevrey (ratioScale H seedCost)
      (pair B (seed B (bump 0.04)+u) a b-pair B (seed B (bump 0.04)) a b)
      (pairDiffCost seedCost*D) :=
  (ratio_perturb hH p hu hd).pair_diff (ratio_seed B hH)
    (by rw [add_sub_cancel_left]; exact hu) a b

lemma gStar_gevrey (B: Base) :
    realGevrey (8*ratioScale 24 seedCost) (gStar B)
      (32*ratioScale 24 seedCost*pairCost seedCost*B.α⁻¹) := by
  have hf:= pair_seed B false true
  exact ⟨mul_pos (by norm_num) hf.pos, ofReal_smooth_iff.mpr (gStar_spec B).2.2.2,
    gStar_complex_sum_le B hf.nonneg hf.pos (fun i y => gevrey.deriv_le hf y i)⟩

end P61.Base.Seed
end

-- PellGrid
namespace P61.PellGrid

def pair:ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | j+1 =>
    let v:= pair j
    (3*v.1+4*v.2, 2*v.1+3*v.2)

def P (j:ℕ):ℕ:= (pair j).1
def Q (j:ℕ):ℕ:= (pair j).2

lemma P_succ (j:ℕ): P (j+1) = 3*P j+4*Q j:= rfl

lemma Q_succ (j:ℕ): Q (j+1) = 2*P j+3*Q j:= rfl

lemma pell (j:ℕ): P j^2 = 2*Q j^2+1:= by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [P_succ, Q_succ]
    nlinarith

lemma coprime (j:ℕ): (P j).Coprime (Q j) := by
  let g:= (P j).gcd (Q j)
  have h₁: g ∣ P j^2:= dvd_pow (Nat.gcd_dvd_left _ _) (by decide)
  have h₂: g ∣ 2*Q j^2 :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right _ _) (by decide)) _
  rw [pell] at h₁
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h₂).mp h₁)

lemma bounds (j:ℕ) :
    j+3 ≤ P j ∧ 2 ≤ Q j ∧ 2*P j ≤ 3*Q j ∧ 4*Q j ≤ 3*P j:= by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [P_succ, Q_succ]
    omega

lemma growth (j:ℕ) :
    3*P j ≤ P (j+1) ∧ P (j+1) ≤ 6*P j ∧
    3*Q j ≤ Q (j+1) ∧ Q (j+1) ≤ 6*Q j:= by
  rw [P_succ, Q_succ]
  have:= bounds j
  omega

structure Grid (α:ℝ) (J:ℕ) (h:ℝ) (N m:ℕ → ℕ): Prop where
  first: 2 ≤ N 0
  first_two: N 0+N 1 ≤ 21
  grow: ∀ j, 3*N j ≤ N (j+1)
  step: ∀ j, N (j+1) ≤ 6*N j
  coprime: ∀ j, (N j).Coprime (m j)
  error: ∀ j ≤ J, |h-1-(m j:ℝ)/N j| ≤ 5/(N j:ℝ)^2
  last: Real.sqrt α/9 < N J

lemma Grid.pos {α h:ℝ} {J:ℕ} {N m:ℕ → ℕ}
    (g: Grid α J h N m) (j:ℕ): 0 < N j:= by
  induction j with
  | zero => exact lt_of_lt_of_le (by decide) g.first
  | succ j ih => have:= g.grow j; omega

lemma defect (B: Base) :
    0 ≤ 1-2*B.q^2 ∧ 1-2*B.q^2 ≤ 2/B.α:= by
  have ha:= B.alpha_ge
  have hlo:= B.hq₁
  have hhi:= B.hq₂
  have hα:= B.alpha_pos
  have hp: (B.α-B.q)^2 = 2*(B.α*B.q)^2+1:= by
    rw [B.hmul, B.hα, add_sub_cancel_right]
    exact_mod_cast B.pell
  have hid: (1-2*B.q^2)*B.α^2 = 2*B.α*B.q-B.q^2+1:= by
    linarith only [hp]
  constructor
  · apply nonneg_of_mul_nonneg_left _ (pow_pos hα 2)
    rw [hid]
    nlinarith
  · rw [le_div_iff₀ hα]
    apply le_of_mul_le_mul_right _ hα
    nlinarith [mul_le_mul_of_nonneg_left hhi hα.le]

private lemma ratios (j:ℕ) :
    0 < (Q j:ℝ) ∧ (Q j:ℝ) ≤ P j ∧ (2:ℝ)*P j ≤ 3*Q j:= by
  have:= bounds j
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < Q j by omega)
  · exact_mod_cast (show Q j ≤ P j by omega)
  · exact_mod_cast this.2.2.1

lemma direct_error (B: Base) {j:ℕ} (hj: (P j:ℝ) ≤ Real.sqrt B.α) :
    |B.q-(Q j:ℝ)/P j| ≤ 2/(P j:ℝ)^2:= by
  obtain ⟨hq, hqp, hratio⟩ := ratios j
  have hp:= hq.trans_le hqp
  let y:= (Q j:ℝ)/P j
  have hy: 2/3 ≤ y:= (le_div_iff₀ hp).mpr (by linarith)
  have he: 1-2*y^2 = 1/(P j:ℝ)^2:= by
    have h: (P j:ℝ)^2 = 2*(Q j:ℝ)^2+1:= by exact_mod_cast pell j
    dsimp [y]
    field_simp
    linarith only [h]
  have hsq: (P j:ℝ)^2 ≤ B.α :=
    (pow_le_pow_left₀ hp.le hj 2).trans_eq (Real.sq_sqrt B.alpha_pos.le)
  obtain ⟨h₀, h₁⟩ := defect B
  have h₂:= h₁.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hp 2) hsq)
  have h₃: 0 ≤ 1/(P j:ℝ)^2:= by positivity
  have hmul: |(B.q-y)*(2*(B.q+y))| ≤ 2/(P j:ℝ)^2:= by
    rw [show 2/(P j:ℝ)^2 = 2*(1/(P j:ℝ)^2) by ring] at h₂ ⊢
    rw [abs_le]
    constructor <;> linarith only [he, h₀, h₂, h₃]
  have hsum: 1 ≤ 2*(B.q+y) := by linarith [B.hq₁]
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hsum)] at hmul
  exact (le_mul_of_one_le_right (abs_nonneg _) hsum).trans hmul

lemma reciprocal_error (B: Base) {j:ℕ} (hj: (P j:ℝ) ≤ Real.sqrt B.α) :
    |(1+B.q)/B.q-1-(P j:ℝ)/Q j| ≤ 5/(Q j:ℝ)^2:= by
  obtain ⟨hq, hqp, hratio⟩ := ratios j
  have hp:= hq.trans_le hqp
  have hq' := B.q_pos
  let y:= (Q j:ℝ)/P j
  have hy: 2/3 ≤ y:= (le_div_iff₀ hp).mpr (by linarith)
  have hprod: 2 ≤ 5*(B.q*y) := by nlinarith [B.hq₁]
  have hid: (1+B.q)/B.q-1-(P j:ℝ)/Q j =
      -(B.q-y)/(B.q*y) := by
    dsimp [y]
    field_simp
    ring
  have hpos: 0 < B.q*y:= by linarith
  rw [hid, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos, div_mul_eq_mul_div]
  exact (direct_error B hj).trans <|
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hq 2)
      (pow_le_pow_left₀ hq.le hqp 2)).trans <|
    div_le_div_of_nonneg_right hprod (sq_nonneg _)

lemma cutoff (B: Base) (ha: 289 ≤ B.α) :
    ∃ J:ℕ, 1 ≤ J ∧ (∀ j ≤ J, (P j:ℝ) ≤ Real.sqrt B.α) ∧
      Real.sqrt B.α < P (J+1) := by
  classical
  have h17: 17 ≤ Real.sqrt B.α:= by
    nlinarith [Real.sq_sqrt B.alpha_pos.le, Real.sqrt_nonneg B.α]
  have hex: ∃ j:ℕ, Real.sqrt B.α < P (j+1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt B.α)
    have h: n ≤ P (n+1) := by have:= (bounds (n+1)).1; omega
    exact ⟨n, hn.trans_le (by exact_mod_cast h)⟩
  let J:= Nat.find hex
  have hstop: Real.sqrt B.α < P (J+1) := Nat.find_spec hex
  refine ⟨J, ?_, ?_, hstop⟩
  · by_contra! h
    rw [show J = 0 by omega, show P (0+1) = 17 by decide] at hstop
    norm_num at hstop
    linarith
  · intro j hj
    cases j with
    | zero =>
      rw [show P 0 = 3 by decide]
      norm_num
      linarith
    | succ i => exact le_of_not_gt (Nat.find_min hex (show i < J by omega))

lemma grids (B: Base) (ha: 289 ≤ B.α) :
    ∃ J:ℕ, 1 ≤ J ∧ Grid B.α J (1+B.q) P Q ∧ Grid B.α J ((1+B.q)/B.q) Q P:= by
  obtain ⟨J, hJ, hsmall, hstop⟩ := cutoff B ha
  have hstep: (P (J+1):ℝ) ≤ 6*P J:= by exact_mod_cast (growth J).2.1
  have hlast: Real.sqrt B.α/9 < Q J:= by linarith [(ratios J).2.2]
  refine ⟨J, hJ, ⟨by decide, by decide, fun j => (growth j).1, fun j => (growth j).2.1,
    coprime, ?_, hlast.trans_le (ratios J).2.1⟩,
    ⟨by decide, by decide, fun j => (growth j).2.2.1, fun j => (growth j).2.2.2,
      fun j => (coprime j).symm, fun j hj => reciprocal_error B (hsmall j hj), hlast⟩⟩
  intro j hj
  rw [add_sub_cancel_left]
  exact (direct_error B (hsmall j hj)).trans
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

open Finset

lemma sum_rational_grid {N m:ℕ} (hN: 0 < N) (hc: N.Coprime m)
    {f:ℝ → ℝ} (hf: Function.Periodic f 1) (x:ℝ) :
    ∑ k ∈ range N, f (x+(k:ℝ)*(1+(m:ℝ)/N)) =
    ∑ k ∈ range N, f (x+(k:ℝ)/N) := by
  let r:= fun k:ℕ => k*m % N
  have inj: Set.InjOn r (range N) := by
    intro i hi j hj hij
    have h: Nat.ModEq N (i*m) (j*m) := hij
    exact (Nat.ModEq.cancel_right_of_coprime hc h).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hrange: (range N).image r = range N:= by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn inj).ge
    intro i hi
    obtain ⟨k, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hN)
  calc
    _ = ∑ k ∈ range N, f (x+(r k:ℝ)/N) := by
      refine sum_congr rfl fun k _ => ?_
      have hN' : (0:ℝ) < N:= by exact_mod_cast hN
      have hd: (r k:ℝ)+N*((k*m/N:ℕ):ℝ) = (k:ℝ)*m:= by
        exact_mod_cast Nat.mod_add_div (k*m) N
      have he: x+(k:ℝ)*(1+(m:ℝ)/N) =
          x+(r k:ℝ)/N+((k+k*m/N:ℕ):ℝ)*1:= by
        rw [Nat.cast_add]
        field_simp
        linarith only [hd]
      rw [he, hf.nat_mul]
    _ = ∑ k ∈ (range N).image r, f (x+(k:ℝ)/N) := by rw [sum_image inj]
    _ = _:= by rw [hrange]

end P61.PellGrid

-- SeedAverage
section
open Finset
open scoped ContDiff

namespace P61.Base.Seed.Average

def avg (h:ℝ) (n:ℕ) (f:ℝ → ℝ) (x:ℝ):ℝ :=
  (∑ k ∈ range n, f (x+k*h))/n

def stair (h:ℝ) (n:ℕ) (f:ℝ → ℝ) (x:ℝ):ℝ :=
  (∑ k ∈ range n, ∑ i ∈ range k, f (x+i*h))/n

def F (h:ℝ) (N:ℕ → ℕ) (f:ℝ → ℝ):ℕ → ℝ → ℝ
  | 0 => f
  | j+1 => avg h (N j) (F h N f j)

def U (h:ℝ) (N:ℕ → ℕ) (f:ℝ → ℝ) (j:ℕ) (x:ℝ):ℝ :=
  ∑ i ∈ range j, stair h (N i) (F h N f i) (x+h/2)

def delta (h:ℝ) (f:ℝ → ℝ) (x:ℝ):ℝ :=
  f (x-h/2)-f (x+h/2)

variable {h a b c α:ℝ} {n:ℕ} {N:ℕ → ℕ} {f g:ℝ → ℝ}

lemma stair_sub (hn: 0 < n) (h:ℝ) (f:ℝ → ℝ) (x:ℝ) :
    stair h n f x-stair h n f (x+h) = f x-avg h n f x:= by
  have step (k:ℕ) :
      (∑ i ∈ range k, f (x+i*h))-(∑ i ∈ range k, f (x+h+i*h)) =
      f x-f (x+k*h) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, add_sub_add_comm, ih]
      push_cast
      rw [show x+h+k*h = x+((k:ℝ)+1)*h by ring]
      ring
  unfold stair avg
  rw [← sub_div, ← sum_sub_distrib]
  simp only [step, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hn' : (n:ℝ) ≠ 0:= by positivity
  rw [sub_div, mul_div_cancel_left₀ _ hn']

lemma telescopes (pos: ∀ i, 0 < N i) (h:ℝ) (f:ℝ → ℝ) (j:ℕ) (x:ℝ) :
    delta h (U h N f j) x = f x-F h N f j x:= by
  unfold delta U
  rw [sub_add_cancel, show x+h/2+h/2 = x+h by ring, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range j, (F h N f i x-F h N f (i+1) x) :=
      sum_congr rfl fun i _ => stair_sub (pos i) h (F h N f i) x
    _ = _:= by
      induction j with
      | zero => simp [F]
      | succ j ih => rw [sum_range_succ, ih, sub_add_sub_cancel]

def Bound (f:ℝ → ℝ) (a:ℝ): Prop:= ∀ x, |f x| ≤ a

lemma Bound.nonneg (hf: Bound f a): 0 ≤ a:= (abs_nonneg _).trans (hf 0)

private lemma sum_bound {t:ℕ → ℝ} (ht: ∀ i ∈ range n, |t i| ≤ a) :
    |∑ i ∈ range n, t i| ≤ n*a:= by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum ht

private lemma mean_bound {t:ℕ → ℝ} (hn: 0 < n) (ht: ∀ i ∈ range n, |t i| ≤ a) :
    |(∑ i ∈ range n, t i)/n| ≤ a:= by
  have hn' : (0:ℝ) < n:= by positivity
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm a]
  exact sum_bound ht

lemma Bound.avg (hf: Bound f a) (h:ℝ) (hn: 0 < n) :
    Bound (avg h n f) a :=
  fun x => mean_bound hn fun k _ => hf (x+k*h)

lemma Bound.stair (hf: Bound f a) (h:ℝ) (hn: 0 < n) :
    Bound (stair h n f) (n*a) := by
  intro x
  refine mean_bound hn fun k hk => (sum_bound (fun i _ => hf (x+i*h))).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hk).le) hf.nonneg

lemma Bound.iterate (hf: Bound f a) (h:ℝ) (pos: ∀ i, 0 < N i) (j:ℕ) :
    Bound (F h N f j) a:= by
  induction j with
  | zero => exact hf
  | succ j ih => exact ih.avg h (pos j)

structure Jet (p:ℕ → ℝ → ℝ): Prop where
  D: ∀ l x, HasDerivAt (p l) (p (l+1) x) x
  periodic: ∀ l, Function.Periodic (p l) 1
  centered: ∀ l x, ∫ t in x..x+1, p l t = 0

variable {p:ℕ → ℝ → ℝ}

lemma jet_of_smooth (hf: ContDiff ℝ ∞ f) (hp: Function.Periodic f 1)
    (hz: ∫ t in (0:ℝ)..1, f t = 0): Jet (fun l => iteratedDeriv l f) := by
  have hd (l:ℕ) (x:ℝ) :
      HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l+1) f x) x:= by
    rw [iteratedDeriv_succ]
    exact ((contDiff_iff_iteratedDeriv.mp hf).2 l (ENat.natCast_lt_top l) x).hasDerivAt
  have hper (l:ℕ): Function.Periodic (iteratedDeriv l f) 1:= by
    intro x
    have he: (fun t => f (t+1)) = f:= funext hp
    have he' := iteratedDeriv_comp_add_const l f 1
    rw [he] at he'
    exact congrFun he'.symm x
  refine ⟨hd, hper, fun l x => ?_⟩
  cases l with
  | zero => rw [iteratedDeriv_zero, hp.intervalIntegral_add_eq x 0, zero_add, hz]
  | succ l =>
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd l t)
      ((hf.continuous_iteratedDeriv (l+1) (mod_cast le_top)).intervalIntegrable _ _),
      hper l x, sub_self]

lemma Jet.cont (hp: Jet p) (l:ℕ): Continuous (p l) :=
  continuous_iff_continuousAt.mpr fun x => (hp.D l x).continuousAt

lemma Jet.identify (hp: Jet p) (l:ℕ): iteratedDeriv l (p 0) = p l:= by
  induction l with
  | zero => rw [iteratedDeriv_zero]
  | succ l ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (hp.D l x).deriv

lemma Jet.smooth (hp: Jet p): ContDiff ℝ ∞ (p 0) := by
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro i _
    rw [hp.identify]
    exact hp.cont i
  · intro i _
    rw [hp.identify]
    exact fun x => (hp.D i x).differentiableAt

lemma Jet.shift (hp: Jet p) (z:ℝ): Jet (fun l x => p l (x+z)) := by
  refine ⟨fun l x => HasDerivAt.comp_add_const x z (hp.D l _), ?_, ?_⟩
  · intro l x
    change p l (x+1+z) = p l (x+z)
    rw [add_right_comm, hp.periodic l (x+z)]
  · intro l x
    rw [intervalIntegral.integral_comp_add_right, add_right_comm x 1 z, hp.centered]

lemma Jet.div (hp: Jet p) (z:ℝ): Jet (fun l x => p l x/z) := by
  refine ⟨fun l x => (hp.D l x).div_const z, ?_, ?_⟩
  · intro l x
    exact congrArg (· / z) (hp.periodic l x)
  · intro l x
    rw [intervalIntegral.integral_div, hp.centered, zero_div]

lemma Jet.sum (n:ℕ) (q:ℕ → ℕ → ℝ → ℝ) (hq: ∀ i, Jet (q i)) :
    Jet (fun l x => ∑ i ∈ range n, q i l x) := by
  refine ⟨fun l x => HasDerivAt.fun_sum (fun i _ => (hq i).D l x), ?_, ?_⟩
  · intro l x
    exact sum_congr rfl fun i _ => (hq i).periodic l x
  · intro l x
    rw [intervalIntegral.integral_finsetSum (fun i _ => ((hq i).cont l).intervalIntegrable _ _)]
    exact sum_eq_zero fun i _ => (hq i).centered l x

lemma Jet.average (hp: Jet p) (h:ℝ) (n:ℕ) :
    Jet (fun l => avg h n (p l)) :=
  (Jet.sum n (fun i l x => p l (x+i*h)) (fun _ => hp.shift _)).div n

lemma Jet.staircase (hp: Jet p) (h:ℝ) (n:ℕ) :
    Jet (fun l => stair h n (p l)) :=
  (Jet.sum n (fun k l x => ∑ i ∈ range k, p l (x+i*h))
    (fun k => Jet.sum k (fun i l x => p l (x+i*h)) (fun _ => hp.shift _))).div n

lemma Jet.iterate (hp: Jet p) (h:ℝ) (N:ℕ → ℕ) (j:ℕ) :
    Jet (fun l => F h N (p l) j) := by
  induction j with
  | zero => exact hp
  | succ j ih => exact ih.average h (N j)

lemma Jet.inverse (hp: Jet p) (h:ℝ) (N:ℕ → ℕ) (j:ℕ) :
    Jet (fun l => U h N (p l) j) :=
  Jet.sum j (fun i l x => stair h (N i) (F h N (p l) i) (x+h/2))
    (fun i => ((hp.iterate h N i).staircase h (N i)).shift (h/2))

lemma Jet.lip (hp: Jet p) (l:ℕ) (hb: Bound (p (l+1)) b) (x y:ℝ) :
    |p l x-p l y| ≤ b * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ: Convex ℝ (Set.univ: Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := p (l+1)) (fun t _ => (hp.D l t).hasDerivWithinAt)
      (fun t _ => show ‖p (l+1) t‖ ≤ b by rw [Real.norm_eq_abs]; exact hb t)
      (Set.mem_univ y) (Set.mem_univ x)

lemma Jet.grid (hp: Jet p) (l:ℕ) (hb: Bound (p (l+1)) b) (hn: 0 < n) (x:ℝ) :
    |(∑ k ∈ range n, p l (x+(k:ℝ)/n))/n| ≤ b/n:= by
  have hn' : (0:ℝ) < n:= by positivity
  let u (k:ℕ):ℝ:= x+(k:ℝ)/n
  let I (k:ℕ) := ∫ t in u k..u (k+1), p l t
  have hI: ∑ k ∈ range n, I k = 0:= by
    unfold I
    rw [intervalIntegral.sum_integral_adjacent_intervals (a:= u)
      (fun _ _ => (hp.cont l).intervalIntegrable _ _)]
    simpa only [u, Nat.cast_zero, zero_div, add_zero, div_self hn'.ne'] using hp.centered l x
  have cell (k:ℕ): |p l (u k)/n-I k| ≤ b/n*(1/(n:ℝ)) := by
    have width: u (k+1)-u k = 1/(n:ℝ) := by
      unfold u
      push_cast
      ring
    have inc: u k ≤ u (k+1) := by rw [← sub_nonneg, width]; positivity
    have est: ‖∫ t in u k..u (k+1), p l (u k)-p l t‖ ≤ b/n * |u (k+1)-u k| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le inc] at ht
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine (hp.lip l hb t (u k)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), div_eq_mul_one_div, ← width]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hb.nonneg
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((hp.cont l).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      width, abs_of_pos (by positivity: 0 < 1/(n:ℝ)), Real.norm_eq_abs,
      show (1/(n:ℝ))*p l (u k) = p l (u k)/n by ring] at est
    exact est
  change |(∑ k ∈ range n, p l (u k))/n| ≤ _
  rw [Finset.sum_div, ← sub_zero (∑ k ∈ range n, p l (u k)/n), ← hI, ← sum_sub_distrib]
  apply (sum_bound (fun k _ => cell k)).trans
  exact le_of_eq (by field_simp)

lemma Jet.avg_bound (hp: Jet p) (l:ℕ) (hb: Bound (p (l+1)) b)
    {m:ℕ} (hn: 0 < n) (perm: n.Coprime m)
    (herr: |h-1-(m:ℝ)/n| ≤ 5/(n:ℝ)^2) :
    Bound (avg h n (p l)) (6/n*b) := by
  have hn' : (0:ℝ) < n:= by positivity
  let r:= 1+(m:ℝ)/n
  intro x
  have grid: |avg r n (p l) x| ≤ b/n:= by
    unfold avg r
    rw [PellGrid.sum_rational_grid hn perm (hp.periodic l) x]
    exact hp.grid l hb hn x
  have diff: |avg h n (p l) x-avg r n (p l) x| ≤ b*(5/n) := by
    unfold avg
    rw [← sub_div, ← sum_sub_distrib]
    refine mean_bound hn fun k hk => (hp.lip l hb _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ hb.nonneg
    rw [show x+k*h-(x+k*r) = (k:ℝ)*(h-1-(m:ℝ)/n) by unfold r; ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg k)]
    calc
      _ ≤ (n:ℝ)*(5/(n:ℝ)^2) :=
        mul_le_mul (Nat.cast_le.mpr (mem_range.mp hk).le) herr (abs_nonneg _) hn'.le
      _ = _:= by field_simp
  calc
    _ = |avg h n (p l) x-avg r n (p l) x+avg r n (p l) x| := by rw [sub_add_cancel]
    _ ≤ _:= abs_add_le _ _
    _ ≤ b*(5/n)+b/n:= add_le_add diff grid
    _ = _:= by ring

open PellGrid

variable {J:ℕ} {m:ℕ → ℕ}

lemma Jet.two (hp: Jet p) (G: Grid α J h N m)
    (l:ℕ) (hc: Bound (p (l+2)) c) (j:ℕ) (hj: j+1 ≤ J) :
    Bound (F h N (p l) (j+2)) (36/((N (j+1):ℝ)*N j)*c) := by
  have prev:= (hp.iterate h N j).avg_bound (l+1) (hc.iterate h G.pos j)
    (G.pos j) (G.coprime j) (G.error j (by omega))
  have last:= (hp.iterate h N (j+1)).avg_bound l prev
    (G.pos (j+1)) (G.coprime (j+1)) (G.error (j+1) hj)
  rw [show 36/((N (j+1):ℝ)*N j)*c =
    6/(N (j+1):ℝ)*(6/(N j:ℝ)*c) by ring]
  exact last

private lemma final_factor (G: Grid α (J+1) h N m) (ha: 0 < α) :
    36/((N (J+1):ℝ)*N J) ≤ 17496/α:= by
  have h₀: (0:ℝ) < N J:= by exact_mod_cast G.pos J
  have h₁: (0:ℝ) < N (J+1) := by exact_mod_cast G.pos (J+1)
  have hs: (N (J+1):ℝ) ≤ 6*N J:= by exact_mod_cast G.step J
  have he:= pow_le_pow_left₀ (by positivity) G.last.le 2
  rw [div_pow, Real.sq_sqrt ha.le] at he
  rw [div_le_div_iff₀ (by positivity) ha]
  linarith only [he, mul_le_mul_of_nonneg_left hs h₁.le]

lemma Jet.remainder (hp: Jet p) (G: Grid α J h N m) (ha: 0 < α) (hJ: 1 ≤ J)
    (l:ℕ) (hc: Bound (p (l+2)) c) :
    Bound (F h N (p l) (J+1)) (17496/α*c) := by
  cases J with
  | zero => omega
  | succ j =>
    intro x
    exact (hp.two G l hc j le_rfl x).trans
      (mul_le_mul_of_nonneg_right (final_factor G ha) hc.nonneg)

private lemma cost (G: Grid α J h N m) (j:ℕ) :
    (N (j+2):ℝ)*(36/((N (j+1):ℝ)*N j))+324/(N (j+1):ℝ) ≤
      324/(N j:ℝ) := by
  have h₀: (0:ℝ) < N j:= by exact_mod_cast G.pos j
  have h₁: (0:ℝ) < N (j+1) := by exact_mod_cast G.pos (j+1)
  have hs: (N (j+2):ℝ) ≤ 6*N (j+1) := by exact_mod_cast G.step (j+1)
  have hg: (3:ℝ)*N j ≤ N (j+1) := by exact_mod_cast G.grow j
  field_simp
  linarith only [hs,hg]

lemma Jet.inverse_reserve (hp: Jet p) (G: Grid α J h N m)
    (l:ℕ) (ha: Bound (p l) a) (hc: Bound (p (l+2)) c)
    (j:ℕ) (hj: j+1 ≤ J) (x:ℝ) :
    |U h N (p l) (j+2) x| ≤ 21*a+(162-324/(N j:ℝ))*c:= by
  induction j with
  | zero =>
    have h₀: (2:ℝ) ≤ N 0:= by exact_mod_cast G.first
    have hs: (N 0:ℝ)+N 1 ≤ 21:= by exact_mod_cast G.first_two
    have hr: 324/(N 0:ℝ) ≤ 162 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    simp only [U, sum_range_succ, sum_range_zero, zero_add]
    refine (abs_add_le _ _).trans ((add_le_add
      ((ha.stair h (G.pos 0)) (x+h/2))
      (((ha.iterate h G.pos 1).stair h (G.pos 1)) (x+h/2))).trans ?_)
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right hs ha.nonneg).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr) hc.nonneg))
  | succ j ih =>
    have low:= ih (by omega)
    have high:= ((hp.two G l hc j (by omega)).stair h (G.pos (j+2))) (x+h/2)
    unfold U at low ⊢
    rw [sum_range_succ]
    refine (abs_add_le _ _).trans ((add_le_add low high).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (cost G j) hc.nonneg]

lemma Jet.inverse_bound (hp: Jet p) (G: Grid α J h N m) (hJ: 1 ≤ J)
    (l:ℕ) (ha: Bound (p l) a) (hc: Bound (p (l+2)) c) :
    Bound (U h N (p l) (J+1)) (21*a+162*c) := by
  cases J with
  | zero => omega
  | succ j =>
    intro x
    refine (hp.inverse_reserve G l ha hc j le_rfl x).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_self _ (by positivity)) hc.nonneg)

variable {d s:ℝ} {M:ℕ → ℕ}

def combined (d s:ℝ) (N M:ℕ → ℕ) (j:ℕ) (f:ℝ → ℝ) :=
  U d N (U s M f j) j

def residual (d s:ℝ) (N M:ℕ → ℕ) (j:ℕ) (f:ℝ → ℝ) (x:ℝ):ℝ :=
  f x-delta s (delta d (combined d s N M j f)) x

lemma F_delta (d s:ℝ) (N:ℕ → ℕ) (j:ℕ) (f:ℝ → ℝ) :
    delta s (F d N f j) = F d N (delta s f) j:= by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [F, ← ih]
    funext x
    simp only [delta, avg, ← sub_div, ← sum_sub_distrib]
    refine congrArg (· / (N j:ℝ)) (sum_congr rfl fun i _ => ?_)
    rw [show x-s/2+i*d = x+i*d-s/2 by ring, add_right_comm x (s/2)]

lemma F_sub (h:ℝ) (N:ℕ → ℕ) (j:ℕ) (f g:ℝ → ℝ) :
    F h N (fun x => f x-g x) j = fun x => F h N f j x-F h N g j x:= by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    simp only [F, ih, avg, sum_sub_distrib, sub_div]

lemma residual_eq (posN: ∀ i, 0 < N i) (posM: ∀ i, 0 < M i)
    (d s:ℝ) (j:ℕ) (f:ℝ → ℝ) (x:ℝ) :
    residual d s N M j f x =
      F s M f j x+F d N f j x-F d N (F s M f j) j x:= by
  have inner: delta s (U s M f j) = fun t => f t-F s M f j t :=
    funext (telescopes posM s f j)
  have outer: delta d (combined d s N M j f) =
      fun t => U s M f j t-F d N (U s M f j) j t :=
    funext (telescopes posN d (U s M f j) j)
  have split (u v:ℝ → ℝ) :
      delta s (fun t => u t-v t) x = delta s u x-delta s v x:= by
    unfold delta
    ring
  unfold residual
  rw [outer, split, F_delta, inner, F_sub]
  ring

lemma Jet.sub {q:ℕ → ℝ → ℝ} (hp: Jet p) (hq: Jet q) :
    Jet (fun l x => p l x-q l x) := by
  refine ⟨fun l x => (hp.D l x).sub (hq.D l x), ?_, ?_⟩
  · intro l x
    exact congrArg₂ (· - ·) (hp.periodic l x) (hq.periodic l x)
  · intro l x
    rw [intervalIntegral.integral_sub ((hp.cont l).intervalIntegrable _ _)
      ((hq.cont l).intervalIntegrable _ _), hp.centered, hq.centered, sub_zero]

lemma Jet.difference (hp: Jet p) (h:ℝ): Jet (fun l => delta h (p l)) := by
  change Jet (fun l x => p l (x-h/2)-p l (x+h/2))
  simpa only [sub_eq_add_neg] using (hp.shift (-(h/2))).sub (hp.shift (h/2))

lemma Jet.paired (hp: Jet p) (d s:ℝ) (N M:ℕ → ℕ) (j:ℕ) :
    Jet (fun l => combined d s N M j (p l)) :=
  (hp.inverse s M j).inverse d N j

lemma Jet.residuals (hp: Jet p) (d s:ℝ) (N M:ℕ → ℕ) (j:ℕ) :
    Jet (fun l => residual d s N M j (p l)) :=
  hp.sub (((hp.paired d s N M j).difference d).difference s)

structure PairBounds (α d s:ℝ) (N M:ℕ → ℕ) (j:ℕ): Prop where
  size: ∀ {f:ℝ → ℝ}, ContDiff ℝ ∞ f → Function.Periodic f 1 →
    (∫ t in (0:ℝ)..1, f t) = 0 → ∀ (l:ℕ) {a b c:ℝ},
    Bound (iteratedDeriv l f) a → Bound (iteratedDeriv (l+2) f) b →
    Bound (iteratedDeriv (l+4) f) c →
    Bound (iteratedDeriv l (combined d s N M j f)) (21^2*a+2*21*162*b+162^2*c)
  error: ∀ {f:ℝ → ℝ}, ContDiff ℝ ∞ f → Function.Periodic f 1 →
    (∫ t in (0:ℝ)..1, f t) = 0 → ∀ (l:ℕ) {b:ℝ},
    Bound (iteratedDeriv (l+2) f) b →
    Bound (iteratedDeriv l (residual d s N M j f)) (52488/α*b)

lemma pair_bounds (Gd: Grid α J d N M) (Gs: Grid α J s M N)
    (hα: 0 < α) (hJ: 1 ≤ J): PairBounds α d s N M (J+1) := by
  constructor
  · intro f hf hp hz l a b c ha hb hc
    have jet:= jet_of_smooth hf hp hz
    have hid:= (jet.paired d s N M (J+1)).identify l
    simp only [iteratedDeriv_zero] at hid
    rw [hid, show 21^2*a+2*21*162*b+162^2*c =
        21*(21*a+162*b)+162*(21*b+162*c) by ring]
    exact (jet.inverse s M (J+1)).inverse_bound Gd hJ l
      (jet.inverse_bound Gs hJ l ha hb) (jet.inverse_bound Gs hJ (l+2) hb hc)
  · intro f hf hp hz l b hb
    have jet:= jet_of_smooth hf hp hz
    have hid:= (jet.residuals d s N M (J+1)).identify l
    simp only [iteratedDeriv_zero] at hid
    have hs:= jet.remainder Gs hα hJ l hb
    have hd:= jet.remainder Gd hα hJ l hb
    intro x
    rw [hid, residual_eq Gd.pos Gs.pos]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    exact (add_le_add (add_le_add (hs x) (hd x)) (hs.iterate d Gd.pos (J+1) x)).trans
      (le_of_eq (by ring))

lemma simultaneous (B: Base) (hB: 289 ≤ B.α) :
    ∃ j:ℕ, 2 ≤ j ∧ PairBounds B.α (1+B.q) ((1+B.q)/B.q) P Q j:= by
  obtain ⟨J, hJ, Gd, Gs⟩ := grids B hB
  exact ⟨J+1, by omega, pair_bounds Gd Gs B.alpha_pos hJ⟩

def symm (f:ℝ → ℝ) (x:ℝ) := (f x+f (-x))/2

lemma symm_bound (hf: ContDiff ℝ ∞ f) (l:ℕ) (hb: Bound (iteratedDeriv l f) b) :
    Bound (iteratedDeriv l (symm f)) b:= by
  have hn: ContDiff ℝ ∞ (fun x => f (-x)) := hf.comp contDiff_id.neg
  intro x
  change |iteratedDeriv l (fun y => (f y+f (-y))/2) x| ≤ b
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_add (hf.contDiffAt.of_le (mod_cast le_top))
    (hn.contDiffAt.of_le (mod_cast le_top)), iteratedDeriv_comp_neg, smul_eq_mul, abs_div,
    abs_of_pos (by norm_num: (0:ℝ) < 2), div_le_iff₀ (by norm_num: (0:ℝ) < 2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith only [hb x, hb (-x)]

lemma PairBounds.even_error (H: PairBounds α d s N M J)
    (hf: ContDiff ℝ ∞ f) (hp: Function.Periodic f 1)
    (hz: ∫ t in (0:ℝ)..1, f t = 0) (he: ∀ x, f (-x) = f x)
    (l:ℕ) (hb: Bound (iteratedDeriv (l+2) f) b) :
    Bound (iteratedDeriv l (fun x => f x-symm (delta s (delta d
      (combined d s N M J f))) x)) (52488/α*b) := by
  have es: (fun x => f x-symm (delta s (delta d (combined d s N M J f))) x) =
      symm (residual d s N M J f) := by
    funext x
    unfold symm residual
    rw [he]
    ring
  rw [es]
  have hs:= ((jet_of_smooth hf hp hz).residuals d s N M J).smooth
  simp only [iteratedDeriv_zero] at hs
  exact symm_bound hs l (H.error hf hp hz l hb)

end P61.Base.Seed.Average
end

-- SeedCorrect25
section
open scoped ContDiff

namespace P61.Base.Seed.First

open Average

def input (B: Base) (j:ℕ):ℝ → ℝ :=
  combined (d B) (s B) PellGrid.P PellGrid.Q j (gStar B)

def corrected (B: Base) (j:ℕ):ℝ → ℝ :=
  seed B (bump 0.04)-lift B (input B j)

abbrev Valid (B: Base) (j:ℕ) :=
  PairBounds B.α (d B) (s B) PellGrid.P PellGrid.Q j

lemma exists_valid (B: Base) (hB: 289 ≤ B.α) :
    ∃ j, 2 ≤ j ∧ Valid B j:= simultaneous B hB

lemma input_spec (B: Base) (j:ℕ) :
    ContDiff ℝ ∞ (input B j) ∧ Function.Periodic (input B j) 1:= by
  obtain ⟨hp, _, hz, hs⟩ := gStar_spec B
  have h:= (jet_of_smooth hs hp hz).paired (d B) (s B) PellGrid.P PellGrid.Q j
  simpa only [input, iteratedDeriv_zero] using And.intro h.smooth (h.periodic 0)

variable {B: Base} {j:ℕ} {A C D:ℝ}

lemma prepared (small: Bound (input B j) (tolerance (bump 0.04)/4)) :
    Prepared B (corrected B j) :=
  prepared_corrected B (input_spec B j).1 small

lemma input_bound (H: Valid B j)
    (h₁: Bound (iteratedDeriv 1 (pair B (seed B (bump 0.04)) false true)) A)
    (h₃: Bound (iteratedDeriv 3 (pair B (seed B (bump 0.04)) false true)) A)
    (h₅: Bound (iteratedDeriv 5 (pair B (seed B (bump 0.04)) false true)) A) :
    Bound (input B j) (535824*A*B.α⁻¹) := by
  obtain ⟨hp, _, hz, hs⟩ := gStar_spec B
  have hu:= H.size hs hp hz 0 (gStar_deriv_le B h₁) (gStar_deriv_le B h₃) (gStar_deriv_le B h₅)
  rw [iteratedDeriv_zero] at hu
  intro x
  exact (hu x).trans (le_of_eq (by ring))

lemma commute (a b:ℝ) (f:ℝ → ℝ) :
    diff a (diff b f) = diff b (diff a f) := by
  funext x
  simp only [diff]
  rw [show x-a/2-b/2 = x-b/2-a/2 by ring, show x-a/2+b/2 = x+b/2-a/2 by ring,
    show x+a/2-b/2 = x-b/2+a/2 by ring, show x+a/2+b/2 = x+b/2+a/2 by ring]
  ring

def linearError (B: Base) (j:ℕ) :=
  gStar B-symmPart (diff (s B) (diff (d B) (input B j)))

lemma split (B: Base) (j:ℕ) :
    twoError B (corrected B j) = linearError B j +
      (defect B (corrected B j)-defect B (seed B (bump 0.04))) := by
  unfold corrected linearError
  rw [corrected_error B (input_spec B j).2, commute (d B) (s B)]

lemma linear_bound (H: Valid B j) (l:ℕ)
    (h: Bound (iteratedDeriv (l+3) (pair B (seed B (bump 0.04)) false true)) C) :
    Bound (iteratedDeriv l (linearError B j)) (839808*C*(B.α⁻¹)^2) := by
  obtain ⟨hp, he, hz, hs⟩ := gStar_spec B
  have hr:= H.even_error hs hp hz he l (gStar_deriv_le B h)
  intro x
  exact (hr x).trans (le_of_eq (by ring))

lemma quadratic (H: Valid B j) (p: Prepared B (corrected B j)) (l:ℕ)
    (h: Bound (iteratedDeriv (l+3) (pair B (seed B (bump 0.04)) false true)) C)
    (hd: Bound (iteratedDeriv (l+1) (pair B (corrected B j) false true -
      pair B (seed B (bump 0.04)) false true)) (D*B.α⁻¹)) :
    Bound (iteratedDeriv l (twoError B (corrected B j))) ((839808*C+16*D)*(B.α⁻¹)^2) := by
  have hc: ContDiff ℝ ∞ (defect B (corrected B j)-defect B (seed B (bump 0.04))) :=
    p.defect_smooth.sub (prepared_seed B).defect_smooth
  have hl: ContDiff ℝ ∞ (linearError B j) := by
    rw [eq_sub_of_add_eq (split B j).symm]
    exact p.twoError_spec.2.2.2.sub hc
  intro x
  rw [split, Pi.add_def, iteratedDeriv_fun_add (hl.contDiffAt.of_le (mod_cast le_top))
    (hc.contDiffAt.of_le (mod_cast le_top))]
  refine (abs_add_le _ _).trans ((add_le_add (linear_bound H l h x)
    (p.defect_deriv_le (prepared_seed B) hd x)).trans ?_)
  exact le_of_eq (by ring)

lemma first_correction (B: Base) (hB: 289 ≤ B.α)
    (h₁: Bound (iteratedDeriv 1 (pair B (seed B (bump 0.04)) false true)) A)
    (h₃: Bound (iteratedDeriv 3 (pair B (seed B (bump 0.04)) false true)) A)
    (h₅: Bound (iteratedDeriv 5 (pair B (seed B (bump 0.04)) false true)) A)
    (small: 535824*A*B.α⁻¹ ≤ tolerance (bump 0.04)/4) :
    ∃ j, 2 ≤ j ∧ Prepared B (corrected B j) ∧ ∀ (l:ℕ) {C D:ℝ},
      Bound (iteratedDeriv (l+3) (pair B (seed B (bump 0.04)) false true)) C →
      Bound (iteratedDeriv (l+1) (pair B (corrected B j) false true -
        pair B (seed B (bump 0.04)) false true)) (D*B.α⁻¹) →
      Bound (iteratedDeriv l (twoError B (corrected B j))) ((839808*C+16*D)*(B.α⁻¹)^2) := by
  obtain ⟨j, hj, H⟩ := exists_valid B hB
  have p: Prepared B (corrected B j) :=
    prepared fun x => (input_bound H h₁ h₃ h₅ x).trans small
  exact ⟨j, hj, p, fun l _ _ hc hd => quadratic H p l hc hd⟩

end P61.Base.Seed.First
end

-- SeedBumpRatioScale
section
open Finset MeasureTheory
open scoped ContDiff

namespace P61.Base.Seed

variable {f:ℝ → ℝ} {H A:ℝ}

lemma weight_shift (hH: 0 < H) (n k:ℕ) :
    gevreyWeight H (n+k) ≤ gevreyWeight (4*H) n*gevreyWeight (4*H) k:= by
  have he:= Nat.choose_mul_factorial_mul_factorial (show n ≤ n+k by omega)
  rw [Nat.add_sub_cancel_left] at he
  have hi: ((n+k).factorial:ℝ) ≤ (2:ℝ)^(n+k)*n.factorial*k.factorial:= by
    exact_mod_cast (he.symm.le.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (n+k) n))))
  unfold gevreyWeight
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2)
    (pow_nonneg hH.le (n+k))).trans
  refine le_of_eq ?_
  rw [mul_pow _ (k.factorial:ℝ), mul_pow _ (n.factorial:ℝ), ← pow_mul,
    mul_comm (n+k) 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num, pow_add, pow_add, mul_pow, mul_pow]
  ring

private lemma weighted_tail (N:ℕ) :
    (∑ n ∈ range N, (1/2:ℝ)^n) ≤ 2:= by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    linarith

lemma realGevrey.by_order (hf: ContDiff ℝ ∞ f) (hH: 0 < H) (ha: 0 ≤ A)
    (h: ∀ n x, |iteratedDeriv n f x| ≤ A*gevreyWeight H n) :
    realGevrey (2*H) f (2*A) := by
  refine ⟨by positivity, ofReal_smooth_iff.mpr hf, fun x N => ?_⟩
  calc
    _ ≤ ∑ n ∈ range (N+1), (1/2:ℝ)^n*A:= by
      apply sum_le_sum
      intro n _
      unfold gevreyTerm
      rw [ofReal_deriv_norm hf]
      apply (div_le_iff₀ (gevreyWeight_pos (by positivity: 0 < 2*H) n)).mpr
      apply (h n x).trans
      refine le_of_eq ?_
      unfold gevreyWeight
      rw [mul_pow, div_pow, one_pow]
      field_simp
    _ ≤ _:= by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (weighted_tail _) ha

lemma realGevrey.shifted (hf: realGevrey H f A) (n k:ℕ) (x:ℝ) :
    |iteratedDeriv (n+k) f x| ≤
      A*gevreyWeight (4*H) k*gevreyWeight (4*H) n:= by
  apply (realGevrey.deriv_le hf _ _).trans
  rw [mul_assoc, mul_comm (gevreyWeight (4*H) k)]
  exact mul_le_mul_of_nonneg_left (weight_shift hf.pos n k) hf.nonneg

lemma realGevrey.difference (hf: realGevrey H f A) (t:ℝ) :
    realGevrey H (diff t f) (2*A) := by
  have he: diff t f = (fun x => f (1*x+(-t/2)))-(fun x => f (1*x+t/2)) := by
    funext x
    simp [diff, sub_eq_add_neg, neg_div]
  rw [he]
  exact gevrey.mono (realGevrey.minus (realGevrey.rescale hf (by norm_num))
    (realGevrey.rescale hf (by norm_num))) (le_of_eq (by ring))

lemma realGevrey.symm (hf: realGevrey H f A): realGevrey H (symmPart f) A:= by
  have he: symmPart f = (f+(fun x => f (-1*x+0)))*(fun _ => (1/2:ℝ)) := by
    funext x
    simp only [symmPart, Pi.mul_apply, Pi.add_apply, neg_one_mul, add_zero]
    ring
  rw [he]
  have hb:= realGevrey.plus hf (realGevrey.rescale hf (a:= -1) (b:= 0) (by norm_num))
  exact gevrey.mono (realGevrey.times hb (realGevrey.constant hf.pos (1/2)))
    (by norm_num; linarith)

def liftCost:ℝ:= 4*(4/∫ t, raw 0.02 t)

lemma liftCost_pos: 0 < liftCost :=
  mul_pos (by norm_num) (div_pos (by norm_num) (raw_integral (by norm_num)))

lemma realGevrey.lift_bound (hf: realGevrey H f A) (hH: 24 ≤ H) (B: Base) :
    realGevrey H (lift B f) (liftCost*A) := by
  have hc: realGevrey H cutoff (4/∫ t, raw 0.02 t) :=
    gevrey.mono_parameter cutoff_gevrey hH
  have hd:= realGevrey.difference (realGevrey.times hc hf) (s B)
  exact gevrey.mono (realGevrey.symm (realGevrey.difference hd (d B)))
    (le_of_eq (by unfold liftCost; ring))

end P61.Base.Seed
end

-- SeedBumpRatioFirst
section
open scoped ContDiff

namespace P61.Base.Seed.First

open Average

def gScale:ℝ:= 8*ratioScale 24 seedCost
def gCost:ℝ:= 32*ratioScale 24 seedCost*pairCost seedCost
def correctionScale:ℝ:= 8*gScale

def inputCost:ℝ :=
  2*((21^2*gevreyWeight (4*gScale) 0 +
        2*21*162*gevreyWeight (4*gScale) 2 +
        162^2*gevreyWeight (4*gScale) 4)*gCost)

def correctionCost:ℝ:= liftCost*inputCost

def threshold:ℝ :=
  max 289 (max (4*inputCost/tolerance (bump 0.04)) correctionCost)

lemma seedCost_pos: 0 < seedCost:= by
  have hp:= raw_integral (by norm_num: (0:ℝ) < 0.04)
  unfold seedCost
  positivity

lemma probCost_pos: 0 < probCost seedCost:= by
  have hm:= margin_pos
  have hp:= seedCost_pos
  unfold probCost
  positivity

lemma pairCost_pos: 0 < pairCost seedCost :=
  mul_pos (mul_pos seedCost_pos probCost_pos) probCost_pos

lemma pairDiffCost_pos: 0 < pairDiffCost seedCost:= by
  have hp:= probCost_pos
  have hm:= margin_pos
  have hs:= seedCost_pos
  unfold pairDiffCost diffCost
  positivity

lemma base_scale: 24 ≤ ratioScale 24 seedCost :=
  (scale_spec (by norm_num: (0:ℝ) < 24) seedCost_pos.le).1

lemma gScale_pos: 0 < gScale:= by unfold gScale; linarith [base_scale]

lemma correctionScale_ge: 24 ≤ correctionScale:= by
  unfold correctionScale gScale
  linarith [base_scale]

lemma gCost_pos: 0 < gCost :=
  mul_pos (mul_pos (by norm_num) (by linarith [base_scale])) pairCost_pos

lemma inputCost_pos: 0 < inputCost:= by
  have h:= gevreyWeight_pos (show 0 < 4*gScale from mul_pos (by norm_num) gScale_pos)
  have h₀:= h 0
  have h₂:= h 2
  have h₄:= h 4
  have hg:= gCost_pos
  unfold inputCost
  positivity

lemma correctionCost_pos: 0 < correctionCost:= mul_pos liftCost_pos inputCost_pos

variable {B: Base} {j:ℕ}

lemma input_gevrey (h: Valid B j) :
    realGevrey correctionScale (input B j) (inputCost*B.α⁻¹) := by
  have hg: realGevrey gScale (gStar B) (gCost*B.α⁻¹) := gStar_gevrey B
  obtain ⟨hp, _, hz, hs⟩ := gStar_spec B
  have hH:= gScale_pos
  have hc: 0 ≤ (21^2*gevreyWeight (4*gScale) 0 +
        2*21*162*gevreyWeight (4*gScale) 2 +
        162^2*gevreyWeight (4*gScale) 4)*gCost*B.α⁻¹:= by
    have hpos:= mul_pos inputCost_pos B.r_pos
    unfold inputCost at hpos
    linarith only [hpos]
  unfold correctionScale inputCost
  rw [show 8*gScale = 2*(4*gScale) by ring, mul_assoc 2]
  apply realGevrey.by_order (input_spec B j).1 (by positivity) hc
  intro n x
  have hd:= h.size hs hp hz n (realGevrey.shifted hg n 0)
    (realGevrey.shifted hg n 2) (realGevrey.shifted hg n 4) x
  exact hd.trans (le_of_eq (by ring))

lemma small_input (h: Valid B j) (hB: threshold ≤ B.α) :
    Bound (input B j) (tolerance (bump 0.04)/4) := by
  have he: 4*inputCost/tolerance (bump 0.04) ≤ B.α :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hh: inputCost*B.α⁻¹ ≤ tolerance (bump 0.04)/4:= by
    rw [← div_eq_mul_inv, div_le_iff₀ B.alpha_pos]
    linarith [(div_le_iff₀ (tolerance_pos bump_four)).mp he]
  intro x
  apply le_trans _ hh
  simpa using (gevrey.norm_le (input_gevrey h) x)

lemma lift_limit (hB: threshold ≤ B.α): correctionCost*B.α⁻¹ ≤ 1:= by
  rw [← div_eq_mul_inv, div_le_iff₀ B.alpha_pos, one_mul]
  exact (le_max_right _ _).trans ((le_max_right _ _).trans hB)

lemma neg_lift_perturb (h: Valid B j) (hB: threshold ≤ B.α) :
    Perturb B (bump 0.04) (-lift B (input B j)) := by
  rw [← lift_neg]
  exact lift_perturb (g:= -(input B j)) B (input_spec B j).1.neg
    (fun x => by simpa using small_input h hB x)

lemma neg_lift_gevrey (h: Valid B j) :
    realGevrey correctionScale (-lift B (input B j)) (correctionCost*B.α⁻¹) := by
  rw [correctionCost, mul_assoc]
  exact realGevrey.negative (realGevrey.lift_bound (input_gevrey h) correctionScale_ge B)

lemma corrected_ratio (h: Valid B j) (hB: threshold ≤ B.α) :
    RatioInput B (corrected B j) correctionScale seedCost:= by
  rw [corrected, sub_eq_add_neg]
  exact ratio_perturb correctionScale_ge (neg_lift_perturb h hB)
    (neg_lift_gevrey h) (lift_limit hB)

lemma corrected_pair_diff (h: Valid B j) (hB: threshold ≤ B.α) (a b: Bool) :
    realGevrey (ratioScale correctionScale seedCost)
      (pair B (corrected B j) a b-pair B (seed B (bump 0.04)) a b)
      (pairDiffCost seedCost*(correctionCost*B.α⁻¹)) := by
  rw [corrected, sub_eq_add_neg]
  exact pair_perturb_diff correctionScale_ge (neg_lift_perturb h hB)
    (neg_lift_gevrey h) (lift_limit hB) a b

end P61.Base.Seed.First
end

-- SeedBumpRatioUniform
namespace P61.Base.Seed.First

open Average

def pairScale:ℝ:= ratioScale correctionScale seedCost
def errorScale:ℝ:= 8*pairScale
def errorCost:ℝ :=
  2*(839808*(pairCost seedCost*gevreyWeight (4*pairScale) 3) +
    16*(pairDiffCost seedCost*correctionCost*gevreyWeight (4*pairScale) 1))

lemma pairScale_ge: correctionScale ≤ pairScale :=
  (scale_spec (by linarith [correctionScale_ge]: 0 < correctionScale) seedCost_pos.le).1

lemma pairScale_pos: 0 < pairScale:= by linarith [pairScale_ge, correctionScale_ge]

lemma errorScale_pos: 0 < errorScale:= mul_pos (by norm_num) pairScale_pos

lemma errorCost_pos: 0 < errorCost:= by
  have hp:= mul_pos (by norm_num: (0:ℝ) < 4) pairScale_pos
  exact mul_pos (by norm_num) (add_pos
    (mul_pos (by norm_num) (mul_pos pairCost_pos (gevreyWeight_pos hp _)))
    (mul_pos (by norm_num) (mul_pos (mul_pos pairDiffCost_pos correctionCost_pos)
      (gevreyWeight_pos hp _))))

variable {B: Base} {j:ℕ}

lemma corrected_error_order (h: Valid B j) (hB: threshold ≤ B.α) (n:ℕ) :
    Bound (iteratedDeriv n (twoError B (corrected B j)))
      ((839808*(pairCost seedCost*gevreyWeight (4*pairScale) 3) +
          16*(pairDiffCost seedCost*correctionCost*gevreyWeight (4*pairScale) 1)) *
        (B.α⁻¹)^2*gevreyWeight (4*pairScale) n) := by
  have hs: realGevrey pairScale (pair B (seed B (bump 0.04)) false true)
      (pairCost seedCost) :=
    (ratio_seed B correctionScale_ge).pair_bound false true
  have hd: realGevrey pairScale
      (pair B (corrected B j) false true-pair B (seed B (bump 0.04)) false true)
      (pairDiffCost seedCost*(correctionCost*B.α⁻¹)) :=
    corrected_pair_diff h hB false true
  have he: Bound (iteratedDeriv (n+1)
      (pair B (corrected B j) false true-pair B (seed B (bump 0.04)) false true))
      ((pairDiffCost seedCost*correctionCost*gevreyWeight (4*pairScale) 1 *
        gevreyWeight (4*pairScale) n)*B.α⁻¹) :=
    fun x => (realGevrey.shifted hd n 1 x).trans (le_of_eq (by ring))
  intro x
  exact (quadratic h (corrected_ratio h hB).prepared n
    (realGevrey.shifted hs n 3) he x).trans (le_of_eq (by ring))

lemma corrected_error_gevrey (h: Valid B j) (hB: threshold ≤ B.α) :
    realGevrey errorScale (twoError B (corrected B j)) (errorCost*(B.α⁻¹)^2) := by
  have hn:= errorCost_pos
  unfold errorCost at hn
  unfold errorScale errorCost
  rw [show 8*pairScale = 2*(4*pairScale) by ring, mul_assoc 2]
  apply realGevrey.by_order (corrected_ratio h hB).prepared.twoError_spec.2.2.2
    (mul_pos (by norm_num) pairScale_pos) _ (corrected_error_order h hB)
  exact mul_nonneg (by linarith only [hn]) (sq_nonneg _)

lemma uniform (B: Base) (hB: threshold ≤ B.α) :
    ∃ j, 2 ≤ j ∧ Valid B j ∧ RatioInput B (corrected B j) correctionScale seedCost ∧
      realGevrey errorScale (twoError B (corrected B j)) (errorCost*(B.α⁻¹)^2) := by
  obtain ⟨j, hj, h⟩ := exists_valid B ((le_max_left _ _).trans hB)
  exact ⟨j, hj, h, corrected_ratio h hB, corrected_error_gevrey h hB⟩

lemma uniform_fourier (B: Base) (hB: threshold ≤ B.α) :
    ∃ j, 2 ≤ j ∧ Valid B j ∧ Prepared B (corrected B j) ∧
      realGevrey errorScale (corrected B j) seedCost ∧
      (∀ a, realGevrey errorScale (kernel B (corrected B j) a) (probCost seedCost)) ∧
      realGevrey errorScale (twoError B (corrected B j)) (errorCost*(B.α⁻¹)^2) := by
  obtain ⟨j, hj, h, hv, he⟩ := uniform B hB
  have hp: pairScale ≤ errorScale:= by unfold errorScale; linarith [pairScale_pos]
  exact ⟨j, hj, h, hv.prepared, gevrey.mono_parameter hv.size (pairScale_ge.trans hp),
    fun a => gevrey.mono_parameter (hv.branch a) hp, he⟩

end P61.Base.Seed.First

-- SeedBumpTailParams
namespace P61.Base

lemma SeedDecay.Moments.enlarge {B: Base} {H H' C C' : ℝ} {K:ℕ} {i:ℕ × ℤ} {X:ℝ}
    (hm: SeedDecay.Moments B H C K i X)
    (hp: 0 ≤ H) (hc: 0 ≤ C) (hH: H ≤ H') (hC: C ≤ C') :
    SeedDecay.Moments B H' C' K i X:= by
  intro n
  have hr:= B.r_pos
  have hi: 0 ≤ B.mass i:= abs_nonneg _
  have hw: 0 ≤ (if i.1 = 0 then B.α⁻¹^K else 1)*(1+B.mass i) := by
    split <;> positivity
  refine (hm n).trans ?_
  gcongr
  exact mul_nonneg (hc.trans hC) hw

namespace Seed.First

def waveCost:ℝ:= max seedCost (probCost seedCost)

lemma waveCost_pos: 0 < waveCost:= seedCost_pos.trans_le (le_max_left _ _)

lemma waveCost_ge: 1 ≤ waveCost:= by
  have hp:= raw_integral (by norm_num: (0:ℝ) < 0.04)
  exact le_trans (le_add_of_nonneg_left (by positivity: 0 ≤ (4/∫ t, raw 0.04 t)))
    (le_max_left _ _)

def waveThreshold:ℝ:= max threshold (4*waveCost)

variable {B: Base} {j:ℕ}

lemma wave_input (h: Valid B j) (hB: waveThreshold ≤ B.α) :
    Prepared B (corrected B j) ∧
    realGevrey errorScale (corrected B j) waveCost ∧
    (∀ a, realGevrey errorScale (kernel B (corrected B j) a) waveCost) ∧
    realGevrey errorScale (twoError B (corrected B j)) (errorCost*B.α⁻¹^2) ∧
    2*waveCost*B.α⁻¹ ≤ 1/2:= by
  obtain ⟨hb, hr⟩ := max_le_iff.mp hB
  have hv:= corrected_ratio h hb
  have hs: pairScale ≤ errorScale:= by unfold errorScale; linarith [pairScale_pos]
  refine ⟨hv.prepared, ?_, ?_, corrected_error_gevrey h hb, ?_⟩
  · exact gevrey.mono (gevrey.mono_parameter hv.size (pairScale_ge.trans hs)) (le_max_left _ _)
  · intro a
    exact gevrey.mono (gevrey.mono_parameter (hv.branch a) hs) (le_max_right _ _)
  · rw [mul_inv_le_iff₀ B.alpha_pos]
    linarith only [hr]

lemma exists_wave (B: Base) (hB: waveThreshold ≤ B.α) :
    ∃ j, 2 ≤ j ∧ Valid B j :=
  exists_valid B ((le_max_left _ _).trans ((le_max_left _ _).trans hB))

end Seed.First
end P61.Base

-- SeedTail27
section
open Finset MeasureTheory Real

namespace P61.Base.SeedDecay

open Seed

variable {B: Base} {v:ℝ → ℝ} {T D H:ℝ} {L:ℕ} {i:ℕ × ℤ}

private abbrev law (B: Base) (v:ℝ → ℝ) := B.alternating v (kernel B v) 0

private lemma coeff_identity (p: Prepared B v) (L:ℕ) (i:ℕ × ℤ) :
    B.blockCoeff v (kernel B v) 0 L i =
      ∫ x, (v x:ℂ)*(law B v).tail L x (B.mu i)*e (B.lam i*x) := by
  have h:= p.initial
  have c:= (SmallBlocks.zero h.δpos h.κpos).correction B h.δpos h.κpos
  rw [blockCoeff, BlockKernel.coeff_eq_integral_tail (h.regular c) (h.deletes c) (h.controlled c)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.real_smul]
  change (v x:ℂ)*_ = _
  ring

private lemma tail_bound (p: Prepared B v) (hT: 0 < T)
    (hp: ∀ a, gevrey H (fun x => (kernel B v a x:ℂ)) T)
    (hr: 2*T*B.α⁻¹ ≤ 1/2) (L:ℕ) (μ:ℝ) :
    gevrey H (fun x => (law B v).tail L x μ-1) (4*π*T * |μ|) := by
  have h:= p.initial
  have c:= (SmallBlocks.zero h.δpos h.κpos).correction B h.δpos h.κpos
  have s:= gevrey.productBounds B (hp false).pos
  apply (h.deletes c).bound_tail s.toSumBounds hT _ hr
  intro w
  simp only [F_zero_correction B v (kernel B v) 0]
  induction w with
  | nil => simpa only [BlockKernel.path, Complex.ofReal_one, List.length_nil, pow_zero] using s.one
  | cons a w ih =>
    rw [List.length_cons, pow_succ']
    simp only [BlockKernel.path, Complex.ofReal_mul]
    exact s.mul (hp a) (s.step ih a)

private lemma pair_bound (hv: gevrey H (fun x => (v x:ℂ)) T)
    (hp: ∀ a, gevrey H (fun x => (kernel B v a x:ℂ)) T) (a b: Bool) :
    gevrey H (fun x => (pair B v a b x:ℂ)) (T^3) := by
  have s:= gevrey.productBounds B hv.pos
  simp only [pair, Complex.ofReal_mul, show T^3 = T*T*T by ring]
  exact (hv.mul (hp a)).mul (s.step (hp b) a)

private def remPhase (B: Base) (v:ℝ → ℝ) (L:ℕ) (μ:ℝ)
    (a b: Bool) (x:ℝ):ℂ :=
  (law B v).tail L (B.advance b (B.advance a x)) (μ*B.α⁻¹^2) *
      e (μ*(-B.α⁻¹^2*bit b))-1

private lemma phase_bound (p: Prepared B v) (hT: 0 < T)
    (hp: ∀ a, gevrey H (fun x => (kernel B v a x:ℂ)) T)
    (hr: 2*T*B.α⁻¹ ≤ 1/2) (L:ℕ) (μ:ℝ) (a b: Bool) :
    gevrey H (remPhase B v L μ a b) ((4*π*T+2*π) * |μ| * B.α⁻¹^2) := by
  have s:= gevrey.productBounds B (hp false).pos
  let u:= e (μ*(-B.α⁻¹^2*bit b))
  have hu: ‖u-1‖ ≤ 2*π * |μ| * B.α⁻¹^2:= by
    have he:= e_mul_lipschitz μ (-B.α⁻¹^2*bit b) 0
    rw [mul_zero, show e 0 = 1 by simp [e], sub_zero, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg B.α⁻¹)] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_of_le_one_right (sq_nonneg _) (by cases b <;> norm_num [bit])
  have ht:= tail_bound p hT hp hr L (μ*B.α⁻¹^2)
  have hg:= (s.toSumBounds.scale (s.step (s.step ht b) a) u).add (gevrey.const ht.pos (u-1))
  simp only [sub_mul, one_mul, sub_add_sub_cancel, show ‖u‖ = 1 from norm_e _, mul_one,
    abs_mul, abs_of_nonneg (sq_nonneg B.α⁻¹)] at hg
  exact hg.mono (by linarith only [hu])

private def mainPart (B: Base) (v:ℝ → ℝ) (k:ℤ) (x:ℝ):ℂ :=
  ∑ a: Bool, ∑ b: Bool, (pair B v a b x:ℂ)*e (k*offset B a b)

private def remPart (B: Base) (v:ℝ → ℝ) (L:ℕ) (k:ℤ) (x:ℝ):ℂ :=
  ∑ a: Bool, ∑ b: Bool, (pair B v a b x:ℂ)*remPhase B v L k a b x *
    e (k*offset B a b)

private lemma split_two (B: Base) (v:ℝ → ℝ) (L:ℕ) (k:ℤ) (x:ℝ) :
    (v x:ℂ)*(law B v).tail (L+2) x k =
    mainPart B v k x+remPart B v L k x:= by
  let f:= fun (w: List Bool) =>
    ((law B v).F w x:ℂ)*e (k*futureList B.α⁻¹ w)
  have he: (law B v).tail (L+2) x k =
      ∑ a: Bool, ∑ b: Bool, ∑ w: Word L, f (a :: b :: List.ofFn w) := by
    simp only [BlockKernel.tail, ← futureList_ofFn, Complex.real_smul]
    rw [Word.sum_cons_list (L+1) f]
    exact sum_congr rfl fun a _ => Word.sum_cons_list L (fun w => f (a :: w))
  rw [he, mainPart, remPart, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hw (w: List Bool): e (k*futureList B.α⁻¹ (a :: b :: w)) =
      e (k*offset B a b)*(e (k*(-B.α⁻¹^2*bit b)) *
        e (k*B.α⁻¹^2*futureList B.α⁻¹ w)) := by
    have hbit: e (k*bit a) = 1:= by
      cases a
      · simp [bit, e]
      · simpa [bit] using e_int k
    rw [show (k:ℝ)*futureList B.α⁻¹ (a :: b :: w) =
        k*bit a+(k*offset B a b +
          (k*(-B.α⁻¹^2*bit b)+k*B.α⁻¹^2*futureList B.α⁻¹ w)) by
        rw [futureList, futureList, offset]; ring,
      e_add, hbit, one_mul, e_add, e_add]
  rw [remPhase, mul_sub, mul_one, sub_mul, ← add_sub_assoc, add_sub_cancel_left]
  simp only [BlockKernel.tail, Complex.real_smul, ← futureList_ofFn, mul_sum, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  unfold f
  rw [hw]
  simp only [law, F_zero_correction B v (kernel B v) 0, BlockKernel.path, pair,
    Complex.ofReal_mul]
  change (v x:ℂ)*((↑(kernel B v a x)*(↑(kernel B v b (B.advance a x))*_))*_) = _
  ring

def tailCost (T:ℝ) := 4*T^3*(4*π*T+2*π)

private lemma rem_bound (p: Prepared B v) (hT: 0 < T)
    (hv: gevrey H (fun x => (v x:ℂ)) T)
    (hp: ∀ a, gevrey H (fun x => (kernel B v a x:ℂ)) T)
    (hr: 2*T*B.α⁻¹ ≤ 1/2) (L:ℕ) (k:ℤ) :
    gevrey H (remPart B v L k) (tailCost T*B.α⁻¹^2 * |(k:ℝ)|) := by
  have hs:= (gevrey.productBounds B hv.pos).toSumBounds
  let c:= T^3*((4*π*T+2*π) * |(k:ℝ)| * B.α⁻¹^2)
  let f:= fun (a b: Bool) (x:ℝ) =>
    (pair B v a b x:ℂ)*remPhase B v L k a b x*e (k*offset B a b)
  have hf (a b: Bool): gevrey H (f a b) c:= by
    have h:= hs.scale ((pair_bound hv hp a b).mul (phase_bound p hT hp hr L k a b))
      (e (k*offset B a b))
    rw [norm_e, mul_one] at h
    exact h
  have h:= hs.sum univ (fun a x => ∑ b, f a b x) (fun _ => ∑ _: Bool, c)
    (fun a _ => hs.sum univ (f a) (fun _ => c) (fun b _ => hf a b))
  exact h.mono (le_of_eq (by simp only [Fintype.sum_bool, c, tailCost]; ring))

private lemma rem_radius (p: Prepared B v) (L:ℕ) (k:ℤ) :
    ∀ x, remPart B v L k x ≠ 0 → |x| ≤ 3:= by
  intro x hx
  apply (p.radius.mono (show outer B ≤ 3 by linarith [outer_max B])) x
  exact fun h => hx (by simp [remPart, pair, h])

private lemma integrable_three {f:ℝ → ℂ} (hc: Continuous f)
    (hr: ∀ x, f x ≠ 0 → |x| ≤ 3): Integrable f :=
  hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -3) (b:= 3))
      (fun x hx => abs_le.mp (hr x hx)))

private lemma main_integrable (p: Prepared B v) (k:ℤ) (a b: Bool) :
    Integrable (fun x => (pair B v a b x:ℂ)*e (k*offset B a b)*e (k*x)) := by
  apply integrable_three
  · have hc:= (p.pair_smooth a b).continuous
    unfold e
    fun_prop
  · intro x hx
    apply ((p.pair_radius a b).mono (show outer B ≤ 3 by linarith [outer_max B])) x
    exact fun h => hx (by simp [h])

private lemma main_fourier (p: Prepared B v) (k:ℤ) :
    (∫ x, mainPart B v k x*e (k*x)) = ∫ x, (two B v x:ℂ)*e (k*x) := by
  have hs (a b: Bool) :
      Integrable (fun x => (pair B v a b (x-offset B a b):ℂ)*e (k*x)) := by
    apply integrable_three
    · have hc:= (p.pair_smooth a b).continuous
      unfold e
      fun_prop
    · intro x hx
      exact p.pair_shift_radius a b x (fun h => hx (by simp [h]))
  simp only [mainPart, two, Complex.ofReal_sum, sum_mul]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => main_integrable p k a b)),
    integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hs a b))]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => main_integrable p k a b),
    integral_finsetSum _ (fun b _ => hs a b)]
  refine sum_congr rfl fun b _ => ?_
  rw [← integral_add_right_eq_self (fun x => (pair B v a b (x-offset B a b):ℂ)*e (k*x))
    (offset B a b)]
  simp only [add_sub_cancel_right, mul_add, e_add]
  exact integral_congr_ae (ae_of_all _ (fun x => by ring))

lemma two_tail (p: Prepared B v) (hT: 0 < T)
    (hv: gevrey H (fun x => (v x:ℂ)) T)
    (hp: ∀ a, gevrey H (fun x => (kernel B v a x:ℂ)) T)
    (hr: 2*T*B.α⁻¹ ≤ 1/2) (hL: 2 ≤ L) (k:ℤ) :
    ∃ f:ℝ → ℂ, (∀ x, f x ≠ 0 → |x| ≤ 3) ∧
      gevrey H f (tailCost T*B.α⁻¹^2 * |(k:ℝ)|) ∧
      B.blockCoeff v (kernel B v) 0 L (0,k) =
        (∫ x, (two B v x:ℂ)*e (k*x))+∫ x, f x*e (k*x) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hf:= rem_bound p hT hv hp hr l k
  refine ⟨_, rem_radius p l k, hf, ?_⟩
  have hi: Integrable (fun x => mainPart B v k x*e (k*x)) := by
    simp only [mainPart, sum_mul]
    exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
      main_integrable p k a b))
  have hj: Integrable (fun x => remPart B v l k x*e (k*x)) := by
    apply integrable_three
    · have hc:= hf.smooth.continuous
      unfold e
      fun_prop
    · exact fun x hx => rem_radius p l k x (fun h => hx (by simp [h]))
  rw [coeff_identity p]
  simp only [lam, mu, pow_zero, one_mul, split_two, add_mul]
  rw [integral_add hi hj, main_fourier p]

def lineCost (T:ℝ) := T*(1+4*π*T)

lemma line_tail (p: Prepared B v) (hT: 0 < T)
    (hv: gevrey H (fun x => (v x:ℂ)) T)
    (hp: ∀ a, gevrey H (fun x => (kernel B v a x:ℂ)) T)
    (hr: 2*T*B.α⁻¹ ≤ 1/2) (L:ℕ) (i:ℕ × ℤ) :
    ∃ f:ℝ → ℂ, (∀ x, f x ≠ 0 → |x| ≤ 3) ∧
      gevrey H f (lineCost T*(1+B.mass i)) ∧
      B.blockCoeff v (kernel B v) 0 L i = ∫ x, f x*e (B.lam i*x) := by
  refine ⟨fun x => (v x:ℂ)*(law B v).tail L x (B.mu i), ?_, ?_, coeff_identity p L i⟩
  · intro x hx
    apply (p.radius.mono (show outer B ≤ 3 by linarith [outer_max B])) x
    exact fun h => hx (by simp [h])
  · have ht:= (tail_bound p hT hp hr L (B.mu i)).add (gevrey.const hv.pos 1)
    simp only [sub_add_cancel, norm_one] at ht
    apply (hv.mul ht).mono
    rw [lineCost, mul_assoc T]
    apply mul_le_mul_of_nonneg_left _ hT.le
    have hm: 0 ≤ B.mass i:= abs_nonneg _
    have hc: 0 ≤ 4*π*T:= by positivity
    linarith only [hm, hc, mul_le_mul_of_nonneg_left (B.abs_mu_le_mass i) hc]

def budget (T D:ℝ) := D+8*tailCost T+8*lineCost T

lemma budget_nonneg (hT: 0 ≤ T) (hD: 0 ≤ D): 0 ≤ budget T D:= by
  unfold budget lineCost tailCost
  positivity

lemma moments_of_prepared (p: Prepared B v) (hT: 1 ≤ T) (hD: 0 ≤ D)
    (hv: gevrey H (fun x => (v x:ℂ)) T)
    (hp: ∀ a, gevrey H (fun x => (kernel B v a x:ℂ)) T)
    (hg: gevrey H (fun x => (twoError B v x:ℂ)) (D*B.α⁻¹^2))
    (hr: 2*T*B.α⁻¹ ≤ 1/2) (hL: 2 ≤ L) (hi: i.2 ≠ 0) :
    Moments B H (budget T D) 2 i ‖B.blockCoeff v (kernel B v) 0 L i‖ := by
  have hT' := lt_of_lt_of_le zero_lt_one hT
  exact moments_two p hg hD (by unfold tailCost; positivity) (by unfold lineCost; positivity)
    (two_tail p hT' hv hp hr hL) (line_tail p hT' hv hp hr L i) hi

end P61.Base.SeedDecay
end

-- PhaseBudgetFirst
namespace P61.Base.PhaseBudget

open Seed Seed.First

structure FourierData (B: Base) (j:ℕ): Prop where
  two_le: 2 ≤ j
  valid: First.Valid B j
  prepared: Prepared B (corrected B j)
  density: realGevrey errorScale (corrected B j) seedCost
  prob: ∀ a, realGevrey errorScale (kernel B (corrected B j) a) (probCost seedCost)
  error: realGevrey errorScale (twoError B (corrected B j)) (errorCost*(B.α⁻¹)^2)

lemma fourierData (B: Base) (hB: threshold ≤ B.α): ∃ j, FourierData B j:= by
  obtain ⟨j, hj, hv, hp, hd, hk, he⟩ := uniform_fourier B hB
  exact ⟨j, hj, hv, hp, hd, hk, he⟩

namespace Params

variable (P: Params) {B: Base} {j:ℕ}

abbrev correctedMoments (B: Base) (j:ℕ): Prop :=
  P.Moments B (corrected B j) (kernel B (corrected B j))

abbrev correctedResponses (B: Base) (j:ℕ): Prop :=
  P.Responses B (corrected B j) (kernel B (corrected B j)) margin 0.0001

lemma of_corrected (hB: P.cutoff ≤ B.α) (hp: Prepared B (corrected B j))
    (hm: P.correctedMoments B j) (hr: P.correctedResponses B j): B.DensityLaws :=
  P.densityLaws hB hp.initial hm hr

lemma exists_corrected (A₀:ℝ) :
    ∃ B: Base, A₀ ≤ B.α ∧ P.cutoff ≤ B.α ∧ threshold ≤ B.α ∧
      ∃ j, FourierData B j ∧
        (P.correctedMoments B j → P.correctedResponses B j → B.DensityLaws) := by
  obtain ⟨B, ha, hB⟩ := P.exists_large (max A₀ threshold)
  obtain ⟨h₀, ht⟩ := max_le_iff.mp ha
  obtain ⟨j, hf⟩ := fourierData B ht
  exact ⟨B, h₀, hB, ht, j, hf, P.of_corrected hB hf.prepared⟩

lemma exists_laws_of_joint (A₀:ℝ)
    (h: ∀ B: Base, A₀ ≤ B.α → P.cutoff ≤ B.α →
      ∃ j, Prepared B (corrected B j) ∧
        P.correctedMoments B j ∧ P.correctedResponses B j) :
    ∃ B: Base, B.DensityLaws:= by
  obtain ⟨B, ha, hB⟩ := P.exists_large A₀
  obtain ⟨j, hp, hm, hr⟩ := h B ha hB
  exact ⟨B, P.of_corrected hB hp hm hr⟩

lemma exists_laws (A₀:ℝ)
    (hm: ∀ B: Base, A₀ ≤ B.α → P.cutoff ≤ B.α → threshold ≤ B.α →
      ∀ j, FourierData B j → P.correctedMoments B j)
    (hr: ∀ B: Base, A₀ ≤ B.α → P.cutoff ≤ B.α → threshold ≤ B.α →
      ∀ j, FourierData B j → P.correctedResponses B j) :
    ∃ B: Base, B.DensityLaws:= by
  obtain ⟨B, ha, hB, ht, j, hf, h⟩ := P.exists_corrected A₀
  exact ⟨B, h (hm B ha hB ht j hf) (hr B ha hB ht j hf)⟩

end Params
end P61.Base.PhaseBudget

-- SeedBumpTailUniform
namespace P61.Base.Seed.First

open PhaseBudget

def momentCost:ℝ:= SeedDecay.budget waveCost errorCost

lemma momentCost_nonneg: 0 ≤ momentCost :=
  SeedDecay.budget_nonneg waveCost_pos.le errorCost_pos.le

variable {B: Base} {j L:ℕ} {i:ℕ × ℤ}

lemma actual_moments (h: Valid B j) (hB: waveThreshold ≤ B.α)
    (hL: 2 ≤ L) (hi: i.2 ≠ 0) :
    SeedDecay.Moments B errorScale momentCost 2 i
      ‖B.blockCoeff (corrected B j) (kernel B (corrected B j)) 0 L i‖ := by
  obtain ⟨p, hv, hp, hg, hr⟩ := wave_input h hB
  exact SeedDecay.moments_of_prepared p waveCost_ge errorCost_pos.le hv hp hg hr hL hi

lemma uniform_moments (B: Base) (hB: waveThreshold ≤ B.α) :
    ∃ j, FourierData B j ∧ ∀ L:ℕ, 2 ≤ L → ∀ i:ℕ × ℤ, i.2 ≠ 0 →
      SeedDecay.Moments B errorScale momentCost 2 i
        ‖B.blockCoeff (corrected B j) (kernel B (corrected B j)) 0 L i‖ := by
  obtain ⟨j, hf⟩ := fourierData B ((le_max_left _ _).trans hB)
  exact ⟨j, hf, fun _ hL _ hi => actual_moments hf.valid hB hL hi⟩

lemma actual_decay (h: Valid B j) (hB: waveThreshold ≤ B.α)
    (hL: 2 ≤ L) (hi: i.2 ≠ 0) {τ:ℝ} (ht: τ ≤ (Real.sqrt errorScale)⁻¹/2) :
    ‖B.blockCoeff (corrected B j) (kernel B (corrected B j)) 0 L i‖ *
      SeedDecay.weight B τ i ≤ SeedDecay.constant momentCost errorScale 2*B.α⁻¹^2 :=
  SeedDecay.weighted
    (mul_nonneg (SeedDecay.constant_nonneg momentCost_nonneg errorScale_pos 2) (sq_nonneg _))
    ht (SeedDecay.decay errorScale_pos momentCost_nonneg hi (actual_moments h hB hL hi))

variable (P: Params)

lemma phase_moments (hH: errorScale ≤ P.H) (hC: momentCost ≤ P.C)
    (h: Valid B j) (hB: waveThreshold ≤ B.α): P.correctedMoments B j :=
  fun _ hL _ hi =>
    (actual_moments h hB hL hi.1).enlarge errorScale_pos.le momentCost_nonneg hH hC

lemma phase_initial (hH: errorScale ≤ P.H) (hC: momentCost ≤ P.C)
    (h: Valid B j) (hB: waveThreshold ≤ B.α) (hb: P.cutoff ≤ B.α)
    (hL: 2 ≤ L) (hi: B.Valid i) :
    ‖B.blockCoeff (corrected B j) (kernel B (corrected B j)) 0 L i‖ *
      P.weight B i ≤ P.radius B/3 :=
  P.initial hb hi (phase_moments P hH hC h hB L hL i hi)

end P61.Base.Seed.First

-- SeedBumpTailPhase
namespace P61.Base.Seed.First

open PhaseBudget

def phaseBudget {τ β D:ℝ} (ht: 0 < τ) (ht' : τ ≤ (Real.sqrt errorScale)⁻¹/2)
    (hb: 0 < β) (hd: 0 ≤ D): Params :=
  ⟨errorScale, momentCost, τ, β, D, errorScale_pos, momentCost_nonneg, ht, ht', hb, hd⟩

variable (P: Params) {B: Base} {j L:ℕ} {E: Finset (ℕ × ℤ)}

lemma phase_estimate (hH: errorScale ≤ P.H) (hC: momentCost ≤ P.C)
    (h: Valid B j) (hB: waveThreshold ≤ B.α) (hb: P.cutoff ≤ B.α)
    (hL: 2 ≤ L) (hv: ∀ i ∈ E, B.Valid i)
    (hr: P.ResponseAt B (corrected B j) (kernel B (corrected B j)) margin 0.0001 E L) :
    B.PhaseBlockEstimate (corrected B j) (kernel B (corrected B j)) margin 0.0001 E
      (P.weight B) (P.radius B) L :=
  P.estimate hb hv (fun i hi => phase_moments P hH hC h hB L hL i (hv i hi)) hr

lemma phase_laws (hH: errorScale ≤ P.H) (hC: momentCost ≤ P.C)
    (h: Valid B j) (hB: waveThreshold ≤ B.α) (hb: P.cutoff ≤ B.α)
    (hr: P.correctedResponses B j): B.DensityLaws :=
  P.of_corrected hb (wave_input h hB).1 (phase_moments P hH hC h hB) hr

lemma exists_phase (hH: errorScale ≤ P.H) (hC: momentCost ≤ P.C) (A₀:ℝ) :
    ∃ B: Base, A₀ ≤ B.α ∧ waveThreshold ≤ B.α ∧ P.cutoff ≤ B.α ∧
      ∃ j, FourierData B j ∧ P.correctedMoments B j ∧
        (P.correctedResponses B j → B.DensityLaws) := by
  obtain ⟨B, ha, hb⟩ := P.exists_large (max A₀ waveThreshold)
  obtain ⟨h₀, hB⟩ := max_le_iff.mp ha
  obtain ⟨j, hf⟩ := fourierData B ((le_max_left _ _).trans hB)
  have hm:= phase_moments P hH hC hf.valid hB
  exact ⟨B, h₀, hB, hb, j, hf, hm, P.of_corrected hb hf.prepared hm⟩

lemma laws_of_responses (hH: errorScale ≤ P.H) (hC: momentCost ≤ P.C) (A₀:ℝ)
    (hr: ∀ B: Base, A₀ ≤ B.α → waveThreshold ≤ B.α → P.cutoff ≤ B.α →
      ∀ j, FourierData B j → P.correctedResponses B j) :
    ∃ B: Base, B.DensityLaws:= by
  obtain ⟨B, ha, hB, hb, j, hf, _, h⟩ := exists_phase P hH hC A₀
  exact ⟨B, h (hr B ha hB hb j hf)⟩

lemma laws_of_balls (hH: errorScale ≤ P.H) (hC: momentCost ≤ P.C)
    (h: Valid B j) (hB: waveThreshold ≤ B.α) (hb: P.cutoff ≤ B.α)
    (hr: ∀ E: Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) →
      (∀ i ∈ E, barFreq i ∈ E) → ∃ L₁, ∀ L ≥ L₁,
        P.BallAt B (corrected B j) (kernel B (corrected B j)) margin 0.0001 E L) :
    B.DensityLaws :=
  phase_laws P hH hC h hB hb (P.responses_of_balls hr)

end P61.Base.Seed.First

-- PhaseCostFirst
section
open Real

namespace P61.Base.PhaseCost

open PhaseBudget Seed Seed.First

lemma first_rate :
    ∃ τ:ℝ, 0 < τ ∧ τ ≤ (√errorScale)⁻¹/2 ∧ 24 ≤ 7*π/τ^2 ∧
      errorScale ≤ 7*π/τ^2 ∧ (errorScale/(7*π/τ^2))*waveCost ≤ margin/2:= by
  let M:= max 24 (ratioScale errorScale waveCost)
  have hm: 0 < M:= lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hh:= errorScale_pos
  have hc:= waveCost_pos
  let τ:= min ((√errorScale)⁻¹/2) (√(7*π/M))
  have ht: 0 < τ:= by unfold τ; positivity
  have hu: τ^2 ≤ 7*π/M:= by
    refine ((sq_le_sq₀ ht.le (sqrt_nonneg _)).mpr (min_le_right _ _)).trans_eq ?_
    exact sq_sqrt (by positivity)
  have hM: M ≤ 7*π/τ^2:= (le_div_iff₀ (by positivity)).mpr
    ((mul_comm _ _).le.trans ((le_div_iff₀ hm).mp hu))
  obtain ⟨hw, hq⟩ := max_le_iff.mp hM
  obtain ⟨hH, hs⟩ := scale_spec hh hc.le
  refine ⟨τ, ht, min_le_left _ _, hw, hH.trans hq, ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hh.le (hh.trans_le hH) hq) hc.le).trans hs

lemma exists_first_plan :
    ∃ P: Params, P.H = errorScale ∧ P.C = momentCost ∧
      errorScale ≤ 7*π/P.τ^2 ∧
      (errorScale/(7*π/P.τ^2))*waveCost ≤ margin/2 ∧
      ∃ T:ℝ, 1 ≤ T ∧ waveCost ≤ T ∧ 2/margin ≤ T ∧
        Nonempty (Plan P margin 0.0001 T (4*(8*π*T)*(1+7*π/P.τ^2))
          ((2*π+2*(8*π*T))*T^2)) := by
  obtain ⟨τ, ht, hr, hw, hH, hs⟩ := first_rate
  let T:= max waveCost (2/margin)
  have hM: waveCost ≤ T:= le_max_left _ _
  have hT:= waveCost_ge.trans hM
  have htp:= zero_lt_one.trans_le hT
  obtain ⟨P, h₁, h₂, hτ, hq⟩ := Plan.exists_plan errorScale_pos momentCost_nonneg ht hr hw
    margin_pos (by norm_num: (0:ℝ) < 0.0001) htp.le
    (by positivity: 0 ≤ 4*(8*π*T)*(1+7*π/τ^2))
    (by positivity: 0 ≤ (2*π+2*(8*π*T))*T^2)
  refine ⟨P, h₁, h₂, ?_, ?_, T, hT, hM, le_max_right _ _, ?_⟩ <;> rwa [hτ]

lemma laws_of_products (A₀:ℝ)
    (hp: ∀ (P: Params) (T:ℝ) (B: Base) (j:ℕ), FourierData B j →
      0 < P.τ → errorScale ≤ 7*π/P.τ^2 →
      (errorScale/(7*π/P.τ^2))*waveCost ≤ margin/2 →
      1 ≤ T → waveCost ≤ T → 2/margin ≤ T → 8*T ≤ B.α →
      Products P B (corrected B j) (kernel B (corrected B j)) margin 0.0001 T
        (4*(8*π*T)*(1+7*π/P.τ^2)) ((2*π+2*(8*π*T))*T^2)) :
    ∃ B: Base, A₀ ≤ B.α ∧ B.DensityLaws:= by
  obtain ⟨P, h₁, h₂, hH, hs, T, hT, hM, hd, ⟨Q⟩⟩ := exists_first_plan
  obtain ⟨B, hb, _, _, j, hf, _, h⟩ :=
    exists_phase P h₁.ge h₂.ge (max A₀ Q.threshold)
  obtain ⟨h₀, hB⟩ := max_le_iff.mp hb
  exact ⟨B, h₀, h (Q.responses hB hf.prepared.initial
    (hp P T B j hf P.τpos hH hs hT hM hd (Q.thresholds hB).2.2))⟩

end P61.Base.PhaseCost
end

-- PhaseModRatio
section
open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.gevrey

variable {H J A C δ:ℝ} {f g:ℝ → ℂ} {S: Set ℝ} {x:ℝ}

lemma zero_sum_of_zero_near (hH: 0 < H) (h: g =ᶠ[𝓝 x] fun _ => 0) (n:ℕ) :
    (∑ i ∈ range (n+1), gevreyTerm H g x i) ≤ 0:= by
  have hz:= (const hH 0).bound x n
  rw [norm_zero] at hz
  apply le_trans _ hz
  exact le_of_eq (sum_congr rfl fun i _ => by unfold gevreyTerm; rw [h.iteratedDeriv_eq i])

lemma zero_off (hS: IsClosed S) (hs: ∀ y, g y ≠ 0 → y ∈ S) (hx: x ∉ S) :
    g =ᶠ[𝓝 x] fun _ => 0:= by
  filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
  exact Classical.byContradiction fun h => hy (hs y h)

lemma div_supported (hg: gevrey J g C) (hf: gevrey H f A)
    (hJ: H ≤ J) (hδ: 0 < δ) (hs: (H/J)*A ≤ δ/2)
    (hS: IsClosed S) (hr: ∀ y, g y ≠ 0 → y ∈ S) (hl: ∀ y ∈ S, δ ≤ ‖f y‖) :
    gevrey J (fun y => g y/f y) (2*C/δ) := by
  have hn (y:ℝ) (hy: y ∈ S): f y ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hl y hy))
  have hz (y:ℝ) (hy: y ∉ S) :
      (fun z => g z/f z) =ᶠ[𝓝 y] fun _ => 0:= by
    filter_upwards [zero_off hS hr hy] with z he
    exact by rw [he, zero_div]
  have hc: ContDiff ℝ ∞ (fun y => g y/f y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy: y ∈ S
    · simp only [div_eq_mul_inv]
      exact hg.smooth.contDiffAt.mul (hf.smooth.contDiffAt.inv (hn y hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (hz y hy)
  have he (y:ℝ): f y*(g y/f y) = g y:= by
    by_cases hy: g y = 0
    · rw [hy, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ (hn y (hr y hy))
  refine ⟨hg.pos, hc, fun y n => ?_⟩
  by_cases hy: y ∈ S
  · exact Seed.ratio_sum_le hf hc hg hJ hδ (hl y hy) hs (Eventually.of_forall he) n
  · exact (zero_sum_of_zero_near hg.pos (hz y hy) n).trans
      (div_nonneg (mul_nonneg (by norm_num) hg.nonneg) hδ.le)

end P61.Base.gevrey
end

-- PhaseModFactors
section
open Finset

namespace P61.Base

open Seed

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {δ κ T H J K M:ℝ}
  {W:ℕ → ℝ → ℝ} {A:ℕ → ℝ}

lemma Initial.kappa_le_one (h: B.Initial v p δ κ): κ ≤ 1:= by
  refine (h.inside true 0 (by constructor <;> norm_num)).trans ?_
  rw [← h.total 0, Fintype.sum_bool]
  exact le_add_of_nonneg_right (h.nonneg _ _)

lemma Initial.normalized_majorant (h: B.Initial v p δ κ)
    (s: SmallBlocks W δ κ A) {n:ℕ} (hn: 0 < n): 2*A n/δ ≤ 1:= by
  have hκ:= h.κpos
  have hδ:= h.δpos
  have ha (i:ℕ): 0 ≤ A i:= (abs_nonneg _).trans (s.majorant i 0)
  have hc: 1 ≤ 2/κ:= by
    rw [le_div_iff₀ hκ]
    linarith [h.kappa_le_one]
  have hm: A n ≤ κ*δ/2:= by
    calc
      A n ≤ (2/κ)^n*A n:= le_mul_of_one_le_left (ha n) (one_le_pow₀ hc)
      _ = (2/κ)^(n-1+1)*A (n-1+1) := by rw [Nat.sub_add_cancel hn]
      _ ≤ _:= le_trans (single_le_sum (f:= fun i => (2/κ)^(i+1)*A (i+1))
          (fun i _ => mul_nonneg (by positivity) (ha _))
          (mem_range.mpr (show n-1 < n by omega))) (s.budget n)
  rw [div_le_iff₀ hδ]
  linarith only [hm, mul_le_of_le_one_left hδ.le h.kappa_le_one]

lemma Initial.long_gevrey (h: B.Initial v p δ κ) (s: SmallBlocks W δ κ A)
    (hv: realGevrey H v M) (hw: ∀ n, realGevrey K (W n) (A n))
    (hJ: H ≤ J) (hK: B.q*K ≤ J) (hs: (H/J)*M ≤ δ/2)
    (a: Bool) (u: List Bool) (hu: u ≠ []) :
    realGevrey J ((B.alternating v p W).K a u) 1:= by
  have hj:= hv.pos.trans_le hJ
  have he: realGevrey J (fun x => W u.length (B.advance a x)) (A u.length) :=
    gevrey.affine (hw _) (-B.q) ((1+B.q)*(bit a-1/2)) hj
      (by rw [abs_neg, abs_of_pos B.q_pos]; exact hK)
  have hd: gevrey J (fun x => (W u.length (B.advance a x):ℂ)/(v x:ℂ))
      (2*A u.length/δ) := by
    apply gevrey.div_supported he hv hJ h.δpos hs
      (S:= {x:ℝ | |x| ≤ 2}) (isClosed_le continuous_abs continuous_const)
    · intro x hx
      have hne: W u.length (B.advance a x) ≠ 0:= fun hz => hx (by simp [hz])
      exact B.enter_bound a x (s.support _ _ hne)
    · intro x hx
      simpa using (h.v_lower x hx).trans (le_abs_self _)
  let z:= Blocks.sign a*Blocks.mask u*B.q
  have hz: |z| ≤ 1:= by
    unfold z
    rw [abs_mul, abs_mul, Blocks.abs_sign, one_mul, abs_of_pos B.q_pos]
    by_cases hm: Blocks.mask u = 0
    · simp [hm]
    · rw [Blocks.abs_mask hm, one_mul]
      exact B.q_lt_one.le
  have hm:= (gevrey.const hj (z:ℂ)).mul hd
  have hu' : 0 < u.length:= List.length_pos_iff.mpr hu
  have hb: ‖(z:ℂ)‖ * (2*A u.length/δ) ≤ 1:= by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left hd.nonneg hz).trans (h.normalized_majorant s hu')
  have heq: (fun x => ((B.alternating v p W).K a u x:ℂ)) =
      fun x => (z:ℂ)*((W u.length (B.advance a x):ℂ)/(v x:ℂ)) := by
    funext x
    simp only [alternating, z, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  unfold realGevrey
  rw [heq]
  exact hm.mono hb

lemma Initial.factorBounds (h: B.Initial v p δ κ) (s: SmallBlocks W δ κ A)
    (hv: realGevrey H v M) (hp: ∀ a, realGevrey H (p a) M)
    (hw: ∀ n, realGevrey K (W n) (A n))
    (hJ: H ≤ J) (hK: B.q*K ≤ J) (hs: (H/J)*M ≤ δ/2)
    (hT: 1 ≤ T) (hM: M ≤ T) :
    (B.alternating v p W).FactorBounds (gevrey J) T where
  pos:= zero_lt_one.trans_le hT
  single a:= ((hp a).mono_parameter hJ).mono hM
  long a u hu:= (h.long_gevrey s hv hw hJ hK hs a u hu).mono (one_le_pow₀ hT)

end P61.Base
end

-- PhaseModPrefix
namespace P61.Base

open Seed

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {δ κ T H J M P:ℝ}
  {W:ℕ → ℝ → ℝ} {g:ℝ → ℂ}

lemma gevrey.start (hg: gevrey H g P) (B: Base) (u: List Bool) (a: Bool) :
    gevrey (H/B.q^(u.length+1)) (fun y => g (B.start u a y)) P:= by
  have he: (fun y => g (B.start u a y)) =
      fun y => g (((-B.q)^(u.length+1))⁻¹*y+B.start u a 0) := by
    funext y
    rw [B.start_eq u a y, add_comm]
  rw [he]
  refine hg.affine _ _ (div_pos hg.pos (pow_pos B.q_pos _)) ?_
  rw [abs_inv, abs_pow, abs_neg, abs_of_pos B.q_pos, div_eq_mul_inv, mul_comm]

lemma le_prefix_width (B: Base) (hJ: 0 < J) (k:ℕ): J ≤ J/B.q^(k+1) := by
  rw [le_div_iff₀ (pow_pos B.q_pos _)]
  exact mul_le_of_le_one_right hJ.le (pow_le_one₀ B.q_pos.le B.q_lt_one.le)

lemma gevrey.div_prestate (hg: gevrey J g P) (hv: realGevrey H v M)
    (h: B.Initial v p δ κ) (hJ: H ≤ J) (hs: (H/J)*M ≤ δ/2)
    (hr: ∀ y, g y ≠ 0 → |y| ≤ 1/2) (k:ℕ) (a: Bool) :
    gevrey (J/B.q^(k+1)) (fun y => g y/(v (B.prestate a y):ℂ)) (2*P/δ) := by
  have hq:= B.q_pos
  have hj:= hg.pos
  have hd: realGevrey (H/B.q) (fun y => v (B.prestate a y)) M:= by
    simpa only [List.length_nil, Nat.zero_add, pow_one, Base.start, before] using
      gevrey.start hv B [] a
  have hl: H/B.q ≤ J/B.q^(k+1) := by
    apply div_le_div₀ hj.le hJ (pow_pos hq _)
    rw [pow_succ]
    exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le B.q_lt_one.le)
  have hs' : (H/B.q)/(J/B.q^(k+1))*M ≤ δ/2:= by
    rw [show (H/B.q)/(J/B.q^(k+1)) = (H/J)*B.q^k by rw [pow_succ]; field_simp,
      mul_right_comm]
    exact (mul_le_of_le_one_right (mul_nonneg (div_nonneg hv.pos.le hj.le) hv.nonneg)
      (pow_le_one₀ hq.le B.q_lt_one.le)).trans hs
  apply (hg.mono_parameter (B.le_prefix_width hj k)).div_supported hd hl h.δpos hs'
    (S:= {y:ℝ | |y| ≤ 1/2}) (isClosed_le continuous_abs continuous_const) hr
  intro y hy
  have ht:= B.enter_bound a (B.prestate a y) (by rw [advance_prestate]; exact hy)
  simpa using (h.v_lower _ ht).trans (le_abs_self _)

lemma BlockKernel.path_gevrey {D: B.BlockKernel} (hp: ∀ a, realGevrey H (D.p a) T)
    (u: List Bool): realGevrey H (D.path u) (T^u.length) := by
  induction u with
  | nil =>
    simpa only [BlockKernel.path, List.length_nil, pow_zero, abs_one] using
      realGevrey.constant (hp true).pos 1
  | cons a u ih =>
    rw [List.length_cons, pow_succ']
    exact realGevrey.times (hp a) (realGevrey.advance ih B a)

lemma Initial.prefix_gevrey (h: B.Initial v p δ κ)
    (hv: realGevrey H v M) (hp: ∀ a, realGevrey H (p a) M)
    (hg: gevrey J g P) (hr: ∀ y, g y ≠ 0 → |y| ≤ 1/2)
    (hJ: H ≤ J) (hs: (H/J)*M ≤ δ/2) (hM: M ≤ T) (hd: 2/δ ≤ T)
    (W:ℕ → ℝ → ℝ) (u: List Bool) (a: Bool) :
    gevrey (J/B.q^(u.length+1))
      (fun y => g y*((B.alternating v p W).prefixWeight u a y:ℂ))
      (P*T^2*(2*T)^u.length) := by
  let D:= B.alternating v p W
  have ht: 0 ≤ T:= hv.nonneg.trans hM
  have hq:= B.q_pos
  have hf: realGevrey J (fun x => v x*D.path u x) (T*T^u.length) :=
    realGevrey.times ((hv.mono_parameter hJ).mono hM)
      (BlockKernel.path_gevrey (D:= D) (fun b => ((hp b).mono_parameter hJ).mono hM) u)
  have h₁:= hg.div_prestate hv h hJ hs hr u.length a
  have h₂:= (gevrey.start hf B u a)
  have h₃:= (h₁.mul h₂).mul (gevrey.const h₁.pos (((B.q^u.length)⁻¹:ℝ):ℂ))
  have he: (fun y => g y*(D.prefixWeight u a y:ℂ)) =
      fun y => (g y/(v (B.prestate a y):ℂ) *
        ((v (B.start u a y)*D.path u (B.start u a y):ℝ):ℂ)) *
        (((B.q^u.length)⁻¹:ℝ):ℂ) := by
    funext y
    simp only [BlockKernel.prefixWeight, Complex.ofReal_mul, Complex.ofReal_div]
    change g y*(_*((v (B.start u a y):ℂ)/(v (B.prestate a y):ℂ))*_) = _
    ring
  rw [he]
  apply h₃.mono
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity: 0 < (B.q^u.length)⁻¹)]
  have h₄: 2*P/δ ≤ P*T:= by
    rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd hg.nonneg
  have h₅: (B.q^u.length)⁻¹ ≤ (2:ℝ)^u.length:= by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ hq).mpr
      (by linarith [B.hq₁])) _
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₄ (by positivity: 0 ≤ T*T^u.length))
    h₅ (by positivity) (by have:= hg.nonneg; positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end P61.Base

-- PhaseModCenter
section
open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.gevrey

variable {H J C P:ℝ} {f g:ℝ → ℂ} {x:ℝ}

lemma centered_term_zero (hf: gevrey J f C) (hx: |x| ≤ 1/2) :
    ‖f x-f 0‖ ≤ J*C:= by
  have hd (y:ℝ): ‖deriv f y‖ ≤ C*J:= by
    simpa only [iteratedDeriv_one, gevreyWeight, pow_one, Nat.factorial_one,
      Nat.cast_one, one_pow, mul_one] using hf.deriv_le y 1
  have h:= Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hf.smooth.differentiable (by simp) y) (fun y _ => hd y)
    (convex_univ: Convex ℝ (Set.univ: Set ℝ)) (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero, Real.norm_eq_abs, mul_comm C] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hf.pos.le hf.nonneg) (by linarith))

lemma centered_sum (hf: gevrey J f C) (hJ: J ≤ H) (hx: |x| ≤ 1/2) (n:ℕ) :
    (∑ i ∈ range (n+1), gevreyTerm H (fun y => f y-f 0) x i) ≤
      (1+H)*(J/H)*C:= by
  have hH:= hf.pos.trans_le hJ
  have ht:= Seed.tail_sum_le hf hJ x n
  rw [sum_range_succ] at ht
  have hu:= (le_add_of_nonneg_right (gevreyTerm_nonneg hH f x (n+1))).trans ht
  have he (i:ℕ): gevreyTerm H (fun y => f y-f 0) x (i+1) =
      gevreyTerm H f x (i+1) := by
    unfold gevreyTerm
    rw [iteratedDeriv_fun_sub (hf.smooth.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
      iteratedDeriv_const, if_neg (Nat.succ_ne_zero i), sub_zero]
  rw [sum_range_succ']
  simp only [he]
  have hz: gevreyTerm H (fun y => f y-f 0) x 0 ≤ J*C:= by
    simpa [gevreyTerm, gevreyWeight] using hf.centered_term_zero hx
  exact (add_le_add hu hz).trans_eq (by field_simp)

lemma mul_on_support (hg: gevrey H g P) (hf: ContDiff ℝ ∞ f)
    (hs: ∀ y, g y ≠ 0 → |y| ≤ 1/2) (hc: 0 ≤ C)
    (hb: ∀ y, |y| ≤ 1/2 → ∀ n:ℕ, (∑ i ∈ range (n+1), gevreyTerm H f y i) ≤ C) :
    gevrey H (fun y => g y*f y) (P*C) := by
  refine ⟨hg.pos, hg.smooth.mul hf, fun y n => ?_⟩
  by_cases hy: |y| ≤ 1/2
  · have hu:= gevreyTerm_nonneg hg.pos g y
    have hv:= gevreyTerm_nonneg hg.pos f y
    refine le_trans ?_ ((triangle _ _ hu hv (n+1)).trans
      (mul_le_mul (hg.bound y n) (hb y hy n) (sum_nonneg fun i _ => hv i) hg.nonneg))
    refine sum_le_sum fun k _ => ?_
    unfold gevreyTerm
    rw [iteratedDeriv_fun_mul (hg.smooth.contDiffAt.of_le (mod_cast le_top))
      (hf.contDiffAt.of_le (mod_cast le_top))]
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (gevreyWeight_pos hg.pos k).le).trans ?_
    rw [sum_div]
    exact sum_le_sum fun i hi => leibniz_term hg.pos g f y (Nat.le_of_lt_succ (mem_range.mp hi))
  · have hz: (fun z => g z*f z) =ᶠ[𝓝 y] fun _ => 0:= by
      filter_upwards [zero_off (S:= {z:ℝ | |z| ≤ 1/2})
        (isClosed_le continuous_abs continuous_const) hs hy] with z he
      rw [he, zero_mul]
    exact (zero_sum_of_zero_near hg.pos hz n).trans (mul_nonneg hg.nonneg hc)

lemma mul_centered (hg: gevrey H g P) (hf: gevrey J f C) (hJ: J ≤ H)
    (hs: ∀ y, g y ≠ 0 → |y| ≤ 1/2) :
    gevrey H (fun y => g y*(f y-f 0)) (P*((1+H)*(J/H)*C)) := by
  have hH:= hg.pos
  have hj:= hf.pos
  have hc:= hf.nonneg
  exact hg.mul_on_support (hf.smooth.sub contDiff_const) hs (by positivity)
    (fun _ hy n => hf.centered_sum hJ hy n)

end P61.Base.gevrey
end

-- PhaseModResponse
section
open Finset Real

namespace P61.Base.BlockKernel

variable {B: Base} {D: B.BlockKernel} {T H J P:ℝ} {g:ℝ → ℂ}

def lastWave (B: Base) (k j:ℕ) (t:ℕ × ℤ):ℂ :=
  e (B.mu t*(1-B.α⁻¹)*B.α⁻¹^(k+j+1))

lemma lastWave_bound (B: Base) (k j:ℕ) (t:ℕ × ℤ) :
    ‖1-lastWave B k j t‖ ≤ 2*π*B.mass t*B.α⁻¹^(k+j+1) := by
  have hv:= e_lipschitz (B.mu t*(1-B.α⁻¹)*B.α⁻¹^(k+j+1)) 0
  rw [show e 0 = 1 by simp [e], sub_zero, abs_mul, abs_mul,
    abs_of_pos (sub_pos.mpr B.r_lt_one), abs_of_pos (pow_pos B.r_pos _)] at hv
  rw [norm_sub_rev]
  refine hv.trans ?_
  have hm:= (mul_le_of_le_one_right (abs_nonneg (B.mu t))
    (sub_le_self 1 B.r_pos.le)).trans (B.abs_mu_le_mass t)
  rw [mul_assoc (2*π) (B.mass t)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (pow_nonneg B.r_pos.le _))
    (by positivity)

lemma FactorBounds.response_diff (h: D.FactorBounds (gevrey J) T) (hd: D.Deletes)
    (hr: 4*T*B.α⁻¹ ≤ 1/2) (hH: B.q*J ≤ H)
    (k j d:ℕ) (t:ℕ × ℤ) :
    gevrey (H*B.q^j) (fun y => D.response k j d t y-(1-lastWave B k j t))
      (2*(8*π*T)*B.mass t*B.α⁻¹^(k+j+2)) := by
  let ν:= B.mu t*B.α⁻¹^(k+j+2)
  let F:= fun b y => D.tail d (B.lastState j b y) ν-1
  let z:= lastWave B k j t
  have hj:= (h.single false).pos
  have hq:= B.q_pos
  have hh: 0 < H:= (mul_pos hq hj).trans_le hH
  have hu: 0 < H*B.q^j:= by positivity
  have hv (b): gevrey (H*B.q^j) (F b) (8*π*T*|ν|) := by
    have he: F b = fun y => D.tail d ((-B.q)^(j+1)*y+B.lastState j b 0) ν-1:= by
      funext y
      have hm:= B.lastState_sub j b y 0
      rw [sub_zero] at hm
      unfold F
      rw [sub_eq_iff_eq_add.mp hm]
    rw [he]
    apply (h.gevrey_tail_bound hd hr d ν).affine _ _ hu
    rw [abs_pow, abs_neg, abs_of_pos hq, pow_succ, mul_assoc, mul_comm H]
    exact mul_le_mul_of_nonneg_left hH (pow_nonneg hq.le _)
  have he: (fun y => D.response k j d t y-(1-lastWave B k j t)) =
      fun y => F false y + -z*F true y:= by
    funext y
    simp only [response, Fintype.sum_bool, Blocks.sign, bit, lastPhase,
      Bool.false_eq_true, ite_true, ite_false, neg_smul, one_smul, mul_zero, mul_one,
      show e 0 = 1 by simp [e], one_mul, F, ν, z, lastWave]
    ring
  rw [he]
  apply ((hv false).add ((gevrey.const hu (-z)).mul (hv true))).mono
  rw [norm_neg, show ‖z‖ = 1 by exact norm_e _, one_mul, ← two_mul, show |ν| =
      |B.mu t| * B.α⁻¹^(k+j+2) by unfold ν; rw [abs_mul, abs_of_pos (pow_pos B.r_pos _)]]
  have ht:= h.pos
  refine le_trans (b:= 2*(8*π*T*(B.mass t*B.α⁻¹^(k+j+2)))) ?_ (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (B.abs_mu_le_mass t) (pow_nonneg B.r_pos.le _))
    (by positivity)) (by norm_num)

lemma FactorBounds.response_gevrey (h: D.FactorBounds (gevrey J) T) (hd: D.Deletes)
    (hr: 4*T*B.α⁻¹ ≤ 1/2) (hH: B.q*J ≤ H)
    (k j d:ℕ) (t:ℕ × ℤ) :
    gevrey H (D.response k j d t)
      ((2*π+2*(8*π*T))*B.mass t*B.α⁻¹^(k+j+1)) := by
  have hh:= (mul_pos B.q_pos (h.single false).pos).trans_le hH
  have hu:= (h.response_diff hd hr hH k j d t).mono_parameter
    (mul_le_of_le_one_right hh.le (pow_le_one₀ B.q_pos.le B.q_lt_one.le))
  have hs:= hu.add (gevrey.const hh (1-lastWave B k j t))
  simp only [sub_add_cancel] at hs
  apply hs.mono
  have ht:= h.pos
  have hm: 0 ≤ B.mass t:= abs_nonneg _
  have ha:= pow_le_pow_of_le_one B.r_pos.le B.r_lt_one.le (show k+j+1 ≤ k+j+2 by omega)
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (lastWave_bound B k j t)).trans_eq (by ring)

lemma FactorBounds.response_centered (h: D.FactorBounds (gevrey J) T) (hd: D.Deletes)
    (hr: 4*T*B.α⁻¹ ≤ 1/2) (hH: B.q*J ≤ H)
    (hg: gevrey H g P) (hs: ∀ x, g x ≠ 0 → |x| ≤ 1/2)
    (k j d:ℕ) (t:ℕ × ℤ) :
    gevrey H (fun y => g y*(D.response k j d t y-D.response k j d t 0))
      (2*(8*π*T)*(1+H)*P*B.q^j*B.mass t*B.α⁻¹^(k+j+2)) := by
  have hu:= hg.mul_centered (h.response_diff hd hr hH k j d t)
    (mul_le_of_le_one_right hg.pos.le (pow_le_one₀ B.q_pos.le B.q_lt_one.le)) hs
  simp only [sub_sub_sub_cancel_right] at hu
  apply hu.mono
  rw [mul_div_cancel_left₀ _ hg.pos.ne']
  exact le_of_eq (by ring)

end P61.Base.BlockKernel
end

-- PhaseModProduct
section
open Real

namespace P61.Base

open Seed Packet

variable {B: Base} {v:ℝ → ℝ} {p: Bool → ℝ → ℝ} {δ κ T H J M τ:ℝ}
  {W:ℕ → ℝ → ℝ} {A:ℕ → ℝ}
  {g:ℕ × ℤ → ℝ → ℂ} {G:ℕ × ℤ → ℝ} {i t:ℕ × ℤ}

lemma Initial.packet_of_factors (h: B.Initial v p δ κ)
    (s: SmallBlocks W δ κ A)
    (hv: realGevrey H v M) (hp: ∀ a, realGevrey H (p a) M)
    (hH: H ≤ 7*π/τ^2) (hs: (H/(7*π/τ^2))*M ≤ δ/2) (hM: M ≤ T) (hc: 2/δ ≤ T)
    (hf: (B.alternating v p W).FactorBounds (gevrey J) T)
    (hr: 4*T*B.α⁻¹ ≤ 1/2) (hJ: B.q*J ≤ 7*π/τ^2)
    (hg: gevrey (7*π/τ^2) (g i) (G i)) (hsu: ∀ y, g i y ≠ 0 → |y| ≤ 1/2) :
    ProductEstimate (B.alternating v p W) τ g G i t
      (4*(8*π*T)*(1+(7*π/τ^2))*B.α⁻¹) ((2*π+2*(8*π*T))*T^2) (4*T*B.α⁻¹) := by
  let D:= B.alternating v p W
  have hd: D.Deletes:= h.deletes (s.correction B h.δpos h.κpos)
  intro k u b d
  by_cases hk: k = 0
  · subst k
    have he: amplitude D (g i) u b (interior B τ i) d t =
        fun y => g i y*(D.response 0 (interior B τ i) d t y -
          D.response 0 (interior B τ i) d t 0) := by
      funext y
      by_cases hy: g i y = 0
      · simp only [amplitude, hy, zero_mul]
      · simp only [amplitude, center, ite_true, D, List.ofFn_zero,
          h.prefixWeight_nil W b (hsu y hy), Complex.ofReal_one, one_mul]
    have hz:= (hf.response_centered hd hr hJ hg hsu 0 (interior B τ i) d t).mono_parameter
      (B.le_prefix_width hg.pos 0)
    rw [he]
    apply hz.mono
    simp only [gain, cost, ite_true, Nat.zero_add]
    exact le_of_eq (by ring)
  · have h₁:= h.prefix_gevrey hv hp hg hsu hH hs hM hc W (List.ofFn u) b
    rw [List.length_ofFn] at h₁
    have h₂:= (hf.response_gevrey hd hr hJ k (interior B τ i) d t).mono_parameter
      (B.le_prefix_width hg.pos k)
    have he: amplitude D (g i) u b (interior B τ i) d t =
        fun y => (g i y*(D.prefixWeight (List.ofFn u) b y:ℂ)) *
          D.response k (interior B τ i) d t y:= by
      funext y
      rw [amplitude, center, if_neg hk, sub_zero, mul_assoc]
    rw [he]
    apply (h₁.mul h₂).mono
    simp only [gain, cost, if_neg hk, mul_one]
    rw [show 4*T*B.α⁻¹/2 = 2*T*B.α⁻¹ by ring, mul_pow (2*T) B.α⁻¹]
    exact le_of_eq (by ring)

end P61.Base
end

-- PhaseModPacket
section
open Real

namespace P61.Base.Seed.First

open Packet PhaseBudget

variable {B: Base} {j:ℕ} {T τ:ℝ} {H₀:ℕ → ℝ → ℝ} {A:ℕ → ℝ}
  {g:ℕ × ℤ → ℝ → ℂ} {G:ℕ × ℤ → ℝ} {i t:ℕ × ℤ}

lemma packet_widths (B: Base) (τ:ℝ) :
    7*π/τ^2 ≤ (19/2)*π/τ^2 ∧
    B.q*largeWidth τ ≤ (19/2)*π/τ^2 ∧
    B.q*((19/2)*π/τ^2) ≤ 7*π/τ^2:= by
  unfold largeWidth
  rw [← mul_div_assoc, ← mul_div_assoc]
  have h:= mul_le_mul_of_nonneg_right B.hq₂ Real.pi_pos.le
  refine ⟨?_, ?_, ?_⟩ <;>
    apply div_le_div_of_nonneg_right _ (sq_nonneg τ) <;> linarith only [h, Real.pi_pos]

lemma packet_product (hf: FourierData B j) (ht: 0 < τ)
    (hH: errorScale ≤ 7*π/τ^2) (hs: (errorScale/(7*π/τ^2))*waveCost ≤ margin/2)
    (hT: 1 ≤ T) (hM: waveCost ≤ T) (hd: 2/margin ≤ T) (hr: 8*T ≤ B.α)
    (s: SmallBlocks H₀ margin 0.0001 A)
    (hh: ∀ n, gevrey (largeWidth τ) (fun y => (H₀ n y:ℂ)) (A n))
    (hg: gevrey (7*π/τ^2) (g i) (G i)) (hsu: ∀ y, g i y ≠ 0 → |y| ≤ 1/2) :
    ProductEstimate (B.alternating (corrected B j) (kernel B (corrected B j)) H₀) τ g G i t
      (4*(8*π*T)*(1+(7*π/τ^2))*B.α⁻¹) ((2*π+2*(8*π*T))*T^2) (4*T*B.α⁻¹) := by
  have hv: realGevrey errorScale (corrected B j) waveCost :=
    hf.density.mono (le_max_left _ _)
  have hp (a: Bool): realGevrey errorScale (kernel B (corrected B j) a) waveCost :=
    (hf.prob a).mono (le_max_right _ _)
  have hl: 0 < 7*π/τ^2:= by positivity
  obtain ⟨h₁, h₂, h₃⟩ := packet_widths B τ
  have hs' : (errorScale/((19/2)*π/τ^2))*waveCost ≤ margin/2 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left errorScale_pos.le hl h₁)
      waveCost_pos.le).trans hs
  have hK:= hf.prepared.initial.factorBounds s hv hp hh (hH.trans h₁) h₂ hs' hT hM
  have hr' : 4*T*B.α⁻¹ ≤ 1/2:= by
    rw [mul_inv_le_iff₀ B.alpha_pos]
    linarith only [hr]
  intro k u b d
  exact hf.prepared.initial.packet_of_factors (t:= t) s hv hp hH hs hM hd hK hr' h₃ hg hsu u b d

end P61.Base.Seed.First
end

-- PhaseCostLaws
namespace P61.Base.PhaseCost

lemma large_laws (A₀:ℝ): ∃ B: Base, A₀ ≤ B.α ∧ B.DensityLaws:= by
  apply laws_of_products A₀
  intro P T B j hf ht hH hs hT hM hd hr H₀ A s hh g G i t hg hsu k u b d
  exact Seed.First.packet_product (t:= t) hf ht hH hs hT hM hd hr s hh hg hsu u b d

end P61.Base.PhaseCost

namespace P61

lemma Base.DensityLaws.exists_uniform {B: Base} (h: B.DensityLaws) :
    ∃ w:ℕ → Bool, IsEquidistributedModuloOne
      (fun n => point B.α w*B.α^(n+1)) := by
  obtain ⟨w, hw⟩ := join_words h.finiteLaws.goodMixtures.goodWords
  refine ⟨w, weyl_suffices _ ?_⟩
  have phase (m:ℤ) (t:ℝ) :
      e ((m:ℝ)*t) = Complex.exp (2*Real.pi*Complex.I*m*t) := by
    unfold e
    congr 1
    push_cast
    ring
  intro m hm
  simpa only [phase, div_eq_inv_mul] using hw m hm

/-- The construction supplies counterexamples for arbitrarily large bases.
For each base the same digit sequence works for every test interval. -/
lemma unbounded_counterexamples (A:ℝ) :
    ∃ α:ℝ, A < α ∧ IsPisot α ∧ 2 < α ∧
      (∃ a b:ℕ, α^2 = a*α+b) ∧
      ∃ ξ ∈ Bugeaud61.pisotCantorSet α,
        IsEquidistributedModuloOne (fun n:ℕ => ξ*α^(n+1)) := by
  obtain ⟨B, ha, hB⟩ := Base.PhaseCost.large_laws (A+1)
  obtain ⟨w, hw⟩ := hB.exists_uniform
  exact ⟨B.α, lt_of_lt_of_le (lt_add_one A) ha, B.isPisot, B.alpha_gt_two,
    ⟨B.a, B.b, B.alpha_quad⟩, Bugeaud61.cantorPoint B.α w, ⟨w, rfl⟩, hw⟩

end P61
end

theorem OMA.disproof: ¬ (type_of% @Bugeaud61.problem_10_61) := by
  intro hall
  obtain ⟨α, _, hα, h2, _, ξ, hξ, hu⟩ := P61.unbounded_counterexamples 2
  exact hall α hα h2 ξ hξ hu
